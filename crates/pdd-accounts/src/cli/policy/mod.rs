// Prompt: prompts/cli/accounts-cli.prompt.md

//! `pdd accounts policy <LABEL>` — inspect or update extra-credits and
//! reset-credits policy for a PDD Cloud account.

mod all;

use super::format::{extract_reset_credits_mode, format_credit_amount, sanitize_status_text};
use super::share::resolve_account;
use super::AccountsCliResult;
use crate::cloud::client::update_cloud_account_policy;
use crate::core::types::{
    iso_from_epoch_ms, now_epoch_ms, parse_iso_to_epoch_ms, CloudAccountsError,
};
use all::run_policy_all;
use chrono::{DateTime, NaiveDate, NaiveDateTime};
use pdd_infra::redact::{redact_json_value, redact_secrets};
use serde_json::{json, Map, Value};
use std::collections::BTreeMap;
use std::path::Path;

pub struct PolicyCommandInput<'a> {
    pub label: Option<&'a str>,
    pub all: bool,
    pub provider: Option<&'a str>,
    pub extra_credits: Option<&'a str>,
    pub shared_extra_credits: Option<&'a str>,
    pub reset_credits: Option<&'a str>,
    pub daily_cap: Option<&'a str>,
    pub balance_floor: Option<&'a str>,
    pub free_credits_until: Option<&'a str>,
    pub json: bool,
    pub cwd: &'a Path,
    pub env: &'a BTreeMap<String, String>,
}

const USAGE_TARGET: &str = "Specify either LABEL or --all on pdd accounts policy, not both.";
const USAGE_ALL: &str = "--all works only with --reset-credits auto|expiring|manual and --json.";
const FREE_UNTIL_CODEX_ONLY: &str = "--free-credits-until works only for Codex accounts.";
const FREE_UNTIL_UNSUPPORTED: &str =
    "This PDD Cloud does not support --free-credits-until yet. The free credits end was not saved.";
const FREE_UNTIL_NOT_CONFIRMED: &str = "PDD Cloud did not confirm the free credits end.";
const OTHERS_REFUSED: &str = "The other settings were not saved either.";
const OTHERS_SAVED: &str = "The other settings were saved.";
const OTHERS_NOT_CONFIRMED: &str = "PDD Cloud did not confirm the other settings either.";

const HOUR_MS: i64 = 3_600_000;
const DAY_MS: i64 = 24 * HOUR_MS;
/// Largest first, which is also the order that a person must type them in.
const TIME_UNITS: [(&str, i64); 3] = [("mo", 30 * DAY_MS), ("d", DAY_MS), ("h", HOUR_MS)];
/// 9999-12-31T23:59:59Z, the last time that has a plain ISO form.
const LAST_TIME_MS: i64 = 253_402_300_799_000;

fn parse_on_off(flag: &str, raw: &str) -> Result<bool, String> {
    match raw.trim().to_ascii_lowercase().as_str() {
        "on" | "true" => Ok(true),
        "off" | "false" => Ok(false),
        _ => Err(format!(
            "Invalid {flag} value \"{raw}\": expected \"on\" or \"off\"."
        )),
    }
}

fn parse_reset_credits_mode(raw: &str) -> Result<&'static str, String> {
    match raw.trim().to_ascii_lowercase().as_str() {
        "auto" => Ok("auto"),
        "expiring" | "expiring_only" => Ok("expiring_only"),
        "manual" => Ok("manual"),
        _ => Err(format!(
            "Invalid --reset-credits value \"{raw}\": expected \"auto\", \"expiring\", or \"manual\"."
        )),
    }
}

fn parse_non_negative_amount(flag: &str, raw: &str) -> Result<f64, String> {
    let trimmed = raw.trim();
    let parsed: f64 = trimmed
        .parse()
        .map_err(|_| format!("Invalid {flag} value \"{raw}\": expected a non-negative number."))?;
    if !parsed.is_finite() || parsed < 0.0 {
        return Err(format!(
            "Invalid {flag} value \"{raw}\": expected a finite non-negative number."
        ));
    }
    Ok(parsed)
}

/// `18d`, `36h`, `2mo` or `1d6h` in milliseconds. None for any other text.
fn parse_time_from_now(text: &str) -> Option<i64> {
    let lower = text.to_ascii_lowercase();
    let mut rest = lower.as_str();
    let mut units = TIME_UNITS.iter();
    let mut total = 0_i64;
    while !rest.is_empty() {
        let (digits, tail) = rest.split_at(rest.find(|c: char| !c.is_ascii_digit())?);
        let amount: i64 = digits.parse().ok()?;
        // Taking units from one iterator keeps the order and refuses a repeated unit.
        let (unit, ms) = units.find(|(unit, _)| tail.starts_with(unit))?;
        total = total.checked_add(amount.checked_mul(*ms)?)?;
        rest = &tail[unit.len()..];
    }
    (!lower.is_empty()).then_some(total)
}

/// An ISO 8601 date or time, with or without seconds. Without a zone it is UTC, and a date is
/// the start of that day.
fn parse_iso_time(text: &str) -> Option<i64> {
    if text.contains(char::is_whitespace) {
        return None;
    }
    let with_offset = || {
        ["%Y-%m-%dT%H:%M:%S%.f%z", "%Y-%m-%dT%H:%M%z"]
            .iter()
            .find_map(|format| DateTime::parse_from_str(text, format).ok())
            .map(|time| time.timestamp_millis())
    };
    let in_utc = || {
        let time = text.strip_suffix(['Z', 'z']).unwrap_or(text);
        ["%Y-%m-%dT%H:%M:%S%.f", "%Y-%m-%dT%H:%M"]
            .iter()
            .find_map(|format| NaiveDateTime::parse_from_str(time, format).ok())
            .or_else(|| {
                NaiveDate::parse_from_str(text, "%Y-%m-%d")
                    .ok()?
                    .and_hms_opt(0, 0, 0)
            })
            .map(|time| time.and_utc().timestamp_millis())
    };
    with_offset().or_else(in_utc)
}

/// The value for `free_until`: an ISO time in UTC, or null for `off`.
fn parse_free_credits_until(raw: &str, now_ms: i64) -> Result<Value, String> {
    let text = raw.trim();
    if text.eq_ignore_ascii_case("off") {
        return Ok(Value::Null);
    }
    let until_ms = parse_time_from_now(text)
        .and_then(|from_now| now_ms.checked_add(from_now))
        .or_else(|| parse_iso_time(text))
        .filter(|ms| *ms <= LAST_TIME_MS)
        .ok_or_else(|| {
            format!(
                "Invalid --free-credits-until value \"{raw}\": use a time such as 18d, 36h, \
                 2mo or 1d6h, an ISO date, or off."
            )
        })?;
    if until_ms <= now_ms {
        return Err(format!(
            "Invalid --free-credits-until value \"{raw}\": the time must be in the future."
        ));
    }
    Ok(Value::String(iso_from_epoch_ms(
        until_ms - until_ms.rem_euclid(1000),
    )))
}

/// The policy field in a seat or in a reply of Cloud. An explicit null is not missing.
fn policy_field<'a>(source: &'a Value, key: &str) -> Option<&'a Value> {
    [
        "/account/paid_credits_policy",
        "/paid_credits_policy",
        "/account/policy",
        "/policy",
    ]
    .iter()
    .find_map(|path| source.pointer(path)?.get(key))
}

/// What is wrong with the reply to a `--free-credits-until` request, if anything.
fn free_until_problem(sent: &Value, reply: &Value) -> Option<&'static str> {
    let seconds = |value: &Value| {
        value
            .as_str()
            .and_then(parse_iso_to_epoch_ms)
            .map(|ms| ms.div_euclid(1000))
    };
    match policy_field(reply, "free_until") {
        None => Some(FREE_UNTIL_UNSUPPORTED),
        Some(saved) if sent.is_null() && saved.is_null() => None,
        Some(saved) if seconds(saved).is_some() && seconds(saved) == seconds(sent) => None,
        Some(_) => Some(FREE_UNTIL_NOT_CONFIRMED),
    }
}

fn join_sentences(first: &str, second: Option<&str>) -> String {
    match second {
        Some(second) => format!("{first} {second}"),
        None => first.to_string(),
    }
}

/// What the reply shows about the settings that were sent next to `free_until`. None without any.
fn other_settings_note(patch: &Value, reply: &Value) -> Option<&'static str> {
    let shows = |wanted: &Value, saved: Option<&Value>| match (wanted.as_f64(), saved) {
        (Some(wanted), Some(saved)) => saved.as_f64() == Some(wanted),
        (_, saved) => saved == Some(wanted),
    };
    let mode = patch
        .get("reset_credits_mode")
        .map(|mode| shows(mode, reply.pointer("/account/reset_credits_mode")));
    let paid = patch
        .get("paid_credits_policy")
        .and_then(Value::as_object)
        .into_iter()
        .flatten()
        .filter(|(key, _)| *key != "free_until")
        .map(|(key, wanted)| shows(wanted, policy_field(reply, key)));
    let shown: Vec<bool> = mode.into_iter().chain(paid).collect();
    if shown.is_empty() {
        None
    } else if shown.iter().all(|shown| *shown) {
        Some(OTHERS_SAVED)
    } else {
        Some(OTHERS_NOT_CONFIRMED)
    }
}

/// True when Cloud refused the request because it does not know the field.
fn refuses_unknown_free_until(err: &CloudAccountsError) -> bool {
    let text = format!(
        "{} {}",
        err.message(),
        err.payload().map(Value::to_string).unwrap_or_default()
    );
    matches!(err.status(), 400 | 422)
        && text.contains("free_until")
        && [
            "extra_forbidden",
            "Extra inputs are not permitted",
            "Unknown paid_credits_policy field",
        ]
        .iter()
        .any(|sign| text.contains(sign))
}

fn json_number_from_f64(value: f64) -> Value {
    let rounded = value.round();
    if (value - rounded).abs() < 1e-9 && rounded >= 0.0 && rounded <= (i64::MAX as f64) {
        Value::from(rounded as i64)
    } else {
        serde_json::Number::from_f64(value)
            .map(Value::Number)
            .unwrap_or(Value::Null)
    }
}

#[derive(Debug, Default)]
struct ResolvedPolicyView {
    paid_credits_enabled: Option<bool>,
    allow_shared_overage: Option<bool>,
    reset_credits_mode: Option<String>,
    max_daily_spend_delta: Option<f64>,
    min_balance_floor: Option<f64>,
    free_until: Option<String>,
    funding_mode: Option<String>,
}

fn extract_policy_view(sources: &[&Value]) -> ResolvedPolicyView {
    let mut view = ResolvedPolicyView::default();

    let lookup_bool = |keys: &[&str]| -> Option<bool> {
        for src in sources {
            for container in [
                Some(*src),
                src.get("policy"),
                src.get("paid_credits_policy"),
                src.get("account"),
                src.pointer("/account/policy"),
                src.pointer("/account/paid_credits_policy"),
            ]
            .into_iter()
            .flatten()
            {
                for key in keys {
                    if let Some(b) = container.get(*key).and_then(Value::as_bool) {
                        return Some(b);
                    }
                }
            }
        }
        None
    };

    let lookup_num = |keys: &[&str]| -> Option<f64> {
        for src in sources {
            for container in [
                Some(*src),
                src.get("policy"),
                src.get("paid_credits_policy"),
                src.get("account"),
                src.pointer("/account/policy"),
                src.pointer("/account/paid_credits_policy"),
            ]
            .into_iter()
            .flatten()
            {
                for key in keys {
                    if let Some(n) = container
                        .get(*key)
                        .and_then(Value::as_f64)
                        .filter(|v| v.is_finite())
                    {
                        return Some(n);
                    }
                }
            }
        }
        None
    };

    view.paid_credits_enabled = lookup_bool(&["paid_credits_enabled", "enabled"]);
    view.allow_shared_overage = lookup_bool(&["allow_shared_overage"]);
    for src in sources {
        if let Some(mode) = extract_reset_credits_mode(src)
            .or_else(|| src.get("account").and_then(extract_reset_credits_mode))
        {
            view.reset_credits_mode = Some(mode.to_string());
            break;
        }
    }
    view.max_daily_spend_delta = lookup_num(&["max_daily_spend_delta"]);
    view.min_balance_floor = lookup_num(&["min_balance_floor"]);
    view.free_until = sources
        .iter()
        .find_map(|src| policy_field(src, "free_until"))
        .and_then(Value::as_str)
        .map(str::to_string);
    for src in sources {
        if let Some(fm) = src
            .get("funding_mode")
            .or_else(|| src.pointer("/account/funding_mode"))
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
        {
            view.funding_mode = Some(fm.to_string());
            break;
        }
    }
    view
}

fn render_policy_lines(
    heading: &str,
    label: &str,
    provider: &str,
    view: &ResolvedPolicyView,
) -> String {
    let clean_label = sanitize_status_text(Some(label));
    let clean_provider = sanitize_status_text(Some(provider));
    let extra = match view.paid_credits_enabled {
        Some(true) => "on",
        Some(false) => "off",
        None => "off (default)",
    };
    let shared = match view.allow_shared_overage {
        Some(true) => "on",
        Some(false) => "off",
        None => "off (default)",
    };
    let reset_mode = sanitize_status_text(Some(
        view.reset_credits_mode.as_deref().unwrap_or("auto"),
    ));
    let daily_cap = view
        .max_daily_spend_delta
        .map(format_credit_amount)
        .unwrap_or_else(|| "none".to_string());
    let floor = view
        .min_balance_floor
        .map(format_credit_amount)
        .unwrap_or_else(|| "none".to_string());

    let mut lines = vec![
        format!("{heading} \"{clean_label}\" ({clean_provider}):"),
        format!("  {:<22} {}", "Extra credits:", extra),
        format!("  {:<22} {}", "Shared extra credits:", shared),
        format!("  {:<22} {}", "Reset credits mode:", reset_mode),
        format!("  {:<22} {}", "Daily cap:", daily_cap),
        format!("  {:<22} {}", "Balance floor:", floor),
    ];
    if let Some(ms) = view.free_until.as_deref().and_then(parse_iso_to_epoch_ms) {
        let iso = iso_from_epoch_ms(ms);
        lines.push(format!(
            "  {:<22} {} {} UTC",
            "Free credits end:",
            &iso[..10],
            &iso[11..16]
        ));
    }
    if let Some(ref fm) = view.funding_mode {
        lines.push(format!(
            "  {:<22} {}",
            "Funding mode:",
            sanitize_status_text(Some(fm))
        ));
    }
    redact_secrets(
        &lines.join(
            "
",
        ),
        &[],
    )
}

pub fn run_policy_command(
    input: &PolicyCommandInput<'_>,
) -> Result<AccountsCliResult, CloudAccountsError> {
    if input.label.is_some_and(|label| !label.trim().is_empty()) == input.all {
        return Ok(AccountsCliResult::new(2, USAGE_TARGET));
    }
    if !input.all {
        let (code, message) = run_policy_for_label(input)?;
        return Ok(AccountsCliResult::new(code, message));
    }
    let other_flags = [
        input.provider,
        input.extra_credits,
        input.shared_extra_credits,
        input.daily_cap,
        input.balance_floor,
        input.free_credits_until,
    ];
    let Some(raw) = input
        .reset_credits
        .filter(|_| other_flags.iter().all(Option::is_none))
    else {
        return Ok(AccountsCliResult::new(2, USAGE_ALL));
    };
    match parse_reset_credits_mode(raw) {
        Ok(mode) => run_policy_all(mode, input.json, input.cwd, input.env),
        Err(msg) => Ok(AccountsCliResult::new(2, redact_secrets(&msg, &[]))),
    }
}

fn run_policy_for_label(
    input: &PolicyCommandInput<'_>,
) -> Result<(i32, String), CloudAccountsError> {
    let mut patch = Map::new();
    let mut paid = Map::new();
    if let Some(raw) = input.extra_credits {
        match parse_on_off("--extra-credits", raw) {
            Ok(v) => {
                paid.insert("enabled".to_string(), Value::Bool(v));
            }
            Err(msg) => return Ok((2, redact_secrets(&msg, &[]))),
        }
    }
    if let Some(raw) = input.shared_extra_credits {
        match parse_on_off("--shared-extra-credits", raw) {
            Ok(v) => {
                paid.insert("allow_shared_overage".to_string(), Value::Bool(v));
            }
            Err(msg) => return Ok((2, redact_secrets(&msg, &[]))),
        }
    }
    if let Some(raw) = input.reset_credits {
        match parse_reset_credits_mode(raw) {
            Ok(mode) => {
                patch.insert(
                    "reset_credits_mode".to_string(),
                    Value::String(mode.to_string()),
                );
            }
            Err(msg) => return Ok((2, redact_secrets(&msg, &[]))),
        }
    }
    if let Some(raw) = input.daily_cap {
        match parse_non_negative_amount("--daily-cap", raw) {
            Ok(v) => {
                paid.insert("max_daily_spend_delta".to_string(), json_number_from_f64(v));
            }
            Err(msg) => return Ok((2, redact_secrets(&msg, &[]))),
        }
    }
    if let Some(raw) = input.balance_floor {
        match parse_non_negative_amount("--balance-floor", raw) {
            Ok(v) => {
                paid.insert("min_balance_floor".to_string(), json_number_from_f64(v));
            }
            Err(msg) => return Ok((2, redact_secrets(&msg, &[]))),
        }
    }
    let mut free_until = None;
    if let Some(raw) = input.free_credits_until {
        match parse_free_credits_until(raw, now_epoch_ms()) {
            Ok(value) => free_until = Some(value),
            Err(msg) => return Ok((2, redact_secrets(&msg, &[]))),
        }
    }
    let has_other_settings = !patch.is_empty() || !paid.is_empty();
    if let Some(ref value) = free_until {
        paid.insert("free_until".to_string(), value.clone());
    }
    if !paid.is_empty() {
        patch.insert("paid_credits_policy".to_string(), Value::Object(paid));
    }

    let resolved = resolve_account(input.label, input.cwd, input.env, input.provider)?;
    let account = resolved.account();
    let acc_id = account
        .get("account_id")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .ok_or_else(|| CloudAccountsError::new("Cloud account has no ID.", "invalid_account"))?;
    let acc_label = account
        .get("label")
        .and_then(Value::as_str)
        .unwrap_or(acc_id);
    let acc_provider = account
        .get("provider")
        .and_then(Value::as_str)
        .unwrap_or("codex");
    if free_until.is_some() && acc_provider != "codex" {
        return Ok((2, FREE_UNTIL_CODEX_ONLY.to_string()));
    }

    if patch.is_empty() {
        let view = extract_policy_view(&[account]);
        if input.json {
            let payload = json!({
                "account_id": acc_id,
                "label": acc_label,
                "provider": acc_provider,
                "funding_mode": view.funding_mode,
                "reset_credits_mode": view.reset_credits_mode.as_deref().unwrap_or("auto"),
                "policy": {
                    "paid_credits_enabled": view.paid_credits_enabled.unwrap_or(false),
                    "allow_shared_overage": view.allow_shared_overage.unwrap_or(false),
                    "reset_credits_mode": view.reset_credits_mode.as_deref().unwrap_or("auto"),
                    "max_daily_spend_delta": view.max_daily_spend_delta,
                    "min_balance_floor": view.min_balance_floor,
                    "free_until": view.free_until,
                },
            });
            let body = serde_json::to_string_pretty(&redact_json_value(&payload, &[]))
                .unwrap_or_else(|_| "{}".to_string());
            return Ok((0, body));
        }
        return Ok((
            0,
            render_policy_lines("Policy for", acc_label, acc_provider, &view),
        ));
    }

    let patch_val = Value::Object(patch);
    let reply = match update_cloud_account_policy(acc_id, &patch_val, input.cwd, input.env, 20_000)
    {
        Err(err) if free_until.is_some() && refuses_unknown_free_until(&err) => {
            let rest = has_other_settings.then_some(OTHERS_REFUSED);
            return Ok((1, join_sentences(FREE_UNTIL_UNSUPPORTED, rest)));
        }
        other => other?,
    };
    if patch_val.get("paid_credits_policy").is_some() {
        super::invalidate_seat_runtime(acc_provider, input.env);
    }

    if let Some(problem) = free_until
        .as_ref()
        .and_then(|sent| free_until_problem(sent, &reply))
    {
        let rest = other_settings_note(&patch_val, &reply);
        return Ok((1, join_sentences(problem, rest)));
    }

    if input.json {
        let body = serde_json::to_string_pretty(&redact_json_value(&reply, &[]))
            .unwrap_or_else(|_| "{}".to_string());
        return Ok((0, body));
    }

    let view = extract_policy_view(&[&reply, &patch_val, account]);
    Ok((
        0,
        render_policy_lines("Updated policy for", acc_label, acc_provider, &view),
    ))
}

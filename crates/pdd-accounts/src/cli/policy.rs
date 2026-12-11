// Prompt: prompts/cli/accounts-cli.prompt.md

//! `pdd accounts policy <LABEL>` — inspect or update extra-credits and
//! reset-credits policy for a PDD Cloud account.

use super::format::{
    extract_reset_credits_mode, format_credit_amount, sanitize_status_text,
    strip_non_owner_overage_balance,
};
use super::share::{is_owned_account, resolve_account};
use crate::cloud::client::update_cloud_account_policy;
use crate::core::types::CloudAccountsError;
use pdd_infra::redact::{redact_json_value, redact_secrets};
use serde_json::{json, Map, Value};
use std::collections::BTreeMap;
use std::path::Path;

pub struct PolicyCommandInput<'a> {
    pub label: Option<&'a str>,
    pub provider: Option<&'a str>,
    pub extra_credits: Option<&'a str>,
    pub shared_extra_credits: Option<&'a str>,
    pub reset_credits: Option<&'a str>,
    pub daily_cap: Option<&'a str>,
    pub balance_floor: Option<&'a str>,
    pub json: bool,
    pub cwd: &'a Path,
    pub env: &'a BTreeMap<String, String>,
}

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
    let reset_mode = view.reset_credits_mode.as_deref().unwrap_or("manual");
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
) -> Result<(i32, String), CloudAccountsError> {
    let mut patch = Map::new();
    if let Some(raw) = input.extra_credits {
        match parse_on_off("--extra-credits", raw) {
            Ok(v) => {
                patch.insert("paid_credits_enabled".to_string(), Value::Bool(v));
            }
            Err(msg) => return Ok((2, redact_secrets(&msg, &[]))),
        }
    }
    if let Some(raw) = input.shared_extra_credits {
        match parse_on_off("--shared-extra-credits", raw) {
            Ok(v) => {
                patch.insert("allow_shared_overage".to_string(), Value::Bool(v));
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
                patch.insert("max_daily_spend_delta".to_string(), json_number_from_f64(v));
            }
            Err(msg) => return Ok((2, redact_secrets(&msg, &[]))),
        }
    }
    if let Some(raw) = input.balance_floor {
        match parse_non_negative_amount("--balance-floor", raw) {
            Ok(v) => {
                patch.insert("min_balance_floor".to_string(), json_number_from_f64(v));
            }
            Err(msg) => return Ok((2, redact_secrets(&msg, &[]))),
        }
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
    let owned = is_owned_account(account);

    if patch.is_empty() {
        let view = extract_policy_view(&[account]);
        if input.json {
            let mut acc_obj = account.as_object().cloned().unwrap_or_default();
            strip_non_owner_overage_balance(&mut acc_obj, owned);
            let payload = json!({
                "account_id": acc_id,
                "label": acc_label,
                "provider": acc_provider,
                "funding_mode": view.funding_mode,
                "reset_credits_mode": view.reset_credits_mode.as_deref().unwrap_or("manual"),
                "policy": {
                    "paid_credits_enabled": view.paid_credits_enabled.unwrap_or(false),
                    "allow_shared_overage": view.allow_shared_overage.unwrap_or(false),
                    "reset_credits_mode": view.reset_credits_mode.as_deref().unwrap_or("manual"),
                    "max_daily_spend_delta": view.max_daily_spend_delta,
                    "min_balance_floor": view.min_balance_floor,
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
    let mut reply = update_cloud_account_policy(acc_id, &patch_val, input.cwd, input.env, 20_000)?;
    if let Some(obj) = reply.as_object_mut() {
        strip_non_owner_overage_balance(obj, owned);
        if let Some(acc_obj) = obj.get_mut("account").and_then(Value::as_object_mut) {
            strip_non_owner_overage_balance(acc_obj, owned);
        }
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

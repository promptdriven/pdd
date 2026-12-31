// Prompt: prompts/cli/billing.prompt.md

//! PDD Cloud Billing v2 CLI commands and shared Tier 1 / Tier 2 MCP backend.

pub mod redact;
pub mod sourcing;
pub mod stripe_url;

use crate::dispatch::RunCliOptions;
use crate::parser::{OptionValue, ParsedPlan};
use pdd_accounts::cloud::client::{
    cloud_accounts_request_with_headers, encode_path_segment, CloudRequestOptions,
};
use pdd_accounts::core::types::CloudAccountsError;
use pdd_infra::redact::known_secret_values;
use pdd_infra::subprocess::{lookup_env_ci, write_stderr_safe, write_stdout_epipe_safe};
use pdd_runtime::code_jit::should_open_browser;
use redact::{redact_billing_text, scrub_billing_json};
use serde_json::{json, Map, Value};
use sourcing::{
    read_saved_billing_location, validate_billing_sourcing, write_saved_billing_location,
    SourcingError, ValidatedSourcing,
};
use std::collections::BTreeMap;
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};
use stripe_url::validate_stripe_checkout_url;

const DEFAULT_BILLING_TIMEOUT_MS: i64 = 25_000;
const RESERVE_LOW_WARNING: &str = "A reserve below 30% may leave little room for your own jobs.";

pub struct BillingOutput {
    pub exit_code: i32,
    pub stdout: String,
    pub stderr: String,
}

impl BillingOutput {
    fn ok_text(text: String) -> Self {
        let stdout = if text.is_empty() || text.ends_with('\n') {
            text
        } else {
            format!("{text}\n")
        };
        Self {
            exit_code: 0,
            stdout,
            stderr: String::new(),
        }
    }

    fn ok_json(mut value: Value, secrets: &[String]) -> Self {
        scrub_billing_json(&mut value, secrets);
        let text = serde_json::to_string(&value).unwrap_or_else(|_| "{}".to_string());
        let safe = redact_billing_text(&text, secrets);
        Self {
            exit_code: 0,
            stdout: format!("{safe}\n"),
            stderr: String::new(),
        }
    }

    fn err(exit_code: i32, message: &str, json_mode: bool, code: &str, secrets: &[String]) -> Self {
        let safe_msg = redact_billing_text(message, secrets);
        if json_mode {
            let mut payload = json!({
                "ok": false,
                "error": code,
                "detail": safe_msg,
            });
            scrub_billing_json(&mut payload, secrets);
            let text = serde_json::to_string(&payload).unwrap_or_else(|_| "{}".to_string());
            Self {
                exit_code,
                stdout: format!("{text}\n"),
                stderr: String::new(),
            }
        } else {
            Self {
                exit_code,
                stdout: String::new(),
                stderr: format!("{safe_msg}\n"),
            }
        }
    }
}

fn resolve_home(env: &BTreeMap<String, String>) -> Option<PathBuf> {
    lookup_env_ci(env, "HOME")
        .or_else(|| lookup_env_ci(env, "USERPROFILE"))
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .or_else(dirs::home_dir)
}

fn format_usd_cents(cents: i64) -> String {
    let sign = if cents < 0 { "-" } else { "" };
    let abs = cents.unsigned_abs();
    format!("{sign}${}.{:02}", abs / 100, abs % 100)
}

fn format_u64_commas(abs: u64) -> String {
    let digits = abs.to_string();
    let mut out = String::with_capacity(digits.len() + digits.len() / 3);
    for (idx, ch) in digits.chars().enumerate() {
        let rem = digits.len() - idx;
        if idx > 0 && rem.is_multiple_of(3) {
            out.push(',');
        }
        out.push(ch);
    }
    out
}

fn format_pddc(amount: i64) -> String {
    let sign = if amount < 0 { "-" } else { "" };
    format!("{sign}{}", format_u64_commas(amount.unsigned_abs()))
}

fn is_valid_idempotency_key(key: &str) -> bool {
    !key.is_empty() && key.len() <= 255 && key.bytes().all(|b| (0x21..=0x7e).contains(&b))
}

fn collect_env_secrets(env: &BTreeMap<String, String>) -> Vec<String> {
    known_secret_values(env, &[])
}

fn billing_request(
    method: &str,
    path: &str,
    body: Option<&Value>,
    extra_headers: &[(&str, &str)],
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<Value, CloudAccountsError> {
    let max_retries = if method.eq_ignore_ascii_case("GET") {
        Some(1)
    } else {
        Some(0)
    };
    cloud_accounts_request_with_headers(
        method,
        path,
        &CloudRequestOptions {
            body,
            cwd,
            env,
            timeout_ms: DEFAULT_BILLING_TIMEOUT_MS,
            max_retries,
            deadline_ms: None,
        },
        extra_headers,
    )
}

fn map_billing_cloud_error(
    err: &CloudAccountsError,
    json_mode: bool,
    secrets: &[String],
) -> BillingOutput {
    let code = err.code();
    let msg = match (err.status(), code) {
        (401, _) | (_, "missing_auth_token") => {
            "Sign in with `gh auth login` or set PDD_TOKEN before using `pdd billing`.".to_string()
        }
        (_, "sourcing_unresolved" | "sourcing_address_required") => {
            "Enter your billing location (country, and US state and ZIP code for US addresses) before checkout.".to_string()
        }
        (_, "ca_checkout_gated") => {
            "California credit purchases are temporarily paused while tax registration is finalized. Your existing credits remain usable.".to_string()
        }
        (_, "ca_auto_reload_gated") => {
            "California automatic reload is temporarily paused while tax registration is finalized.".to_string()
        }
        (_, "ca_historical_address_conflict") => {
            "Your billing location conflicts with recent California billing history. Contact support if you have moved out of state.".to_string()
        }
        (_, "direct_pay_review_required") => {
            "This purchase requires California direct-pay review. Contact support to continue.".to_string()
        }
        (_, "tax_service_unavailable") => {
            "Tax calculation is temporarily unavailable. Please try again shortly.".to_string()
        }
        (_, "receipt_not_found") => "Receipt not found for your account.".to_string(),
        (_, "seat_not_found") => "Shared seat not found for your account.".to_string(),
        (_, "card_required") => {
            "Save a card first with `pdd billing auto-reload setup` before turning on auto-reload."
                .to_string()
        }
        (_, "stale_reload_quote") => {
            "Prices or consent state changed. Refresh `pdd billing auto-reload status` and try again."
                .to_string()
        }
        _ => err.message().to_string(),
    };
    BillingOutput::err(1, &msg, json_mode, code, secrets)
}

fn open_checkout_url_in_browser(url: &str, env: &BTreeMap<String, String>) -> bool {
    if !should_open_browser(false, Some(env)) {
        return false;
    }
    #[cfg(target_os = "macos")]
    let mut cmd = {
        let mut c = Command::new("open");
        c.arg(url);
        c
    };
    #[cfg(target_os = "windows")]
    let mut cmd = {
        let mut c = Command::new("rundll32.exe");
        c.args(["url.dll,FileProtocolHandler", url]);
        c
    };
    #[cfg(all(unix, not(target_os = "macos")))]
    let mut cmd = {
        let mut c = Command::new("xdg-open");
        c.arg(url);
        c
    };
    cmd.env_clear()
        .envs(env)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    if let Ok(mut child) = cmd.spawn() {
        thread::spawn(move || {
            let _ = child.wait();
        });
        true
    } else {
        false
    }
}

fn prompt_line<R: BufRead, W: Write>(
    reader: &mut R,
    writer: &mut W,
    prompt: &str,
) -> Option<String> {
    let _ = write!(writer, "{prompt}");
    let _ = writer.flush();
    let mut line = String::new();
    match reader.read_line(&mut line) {
        Ok(0) | Err(_) => None,
        Ok(_) => Some(line.trim().to_string()),
    }
}

fn opt_flag(options: &BTreeMap<String, OptionValue>, key: &str) -> bool {
    options.get(key).is_some_and(OptionValue::is_flag)
}

fn opt_text<'a>(options: &'a BTreeMap<String, OptionValue>, key: &str) -> Option<&'a str> {
    options.get(key).and_then(OptionValue::as_str)
}

fn parse_positive_i64(raw: &str) -> Option<i64> {
    let trimmed = raw.trim();
    if trimmed.is_empty() || !trimmed.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    trimmed.parse::<i64>().ok().filter(|&v| v > 0)
}

fn parse_usd_dollars_to_cents(raw: &str) -> Option<i64> {
    let trimmed = raw.trim().trim_start_matches('$');
    if trimmed.is_empty() {
        return None;
    }
    if let Some((whole_str, frac_str)) = trimmed.split_once('.') {
        if whole_str.is_empty()
            || !whole_str.bytes().all(|b| b.is_ascii_digit())
            || frac_str.is_empty()
            || frac_str.len() > 2
            || !frac_str.bytes().all(|b| b.is_ascii_digit())
        {
            return None;
        }
        let whole = whole_str.parse::<i64>().ok()?;
        let frac = if frac_str.len() == 1 {
            frac_str.parse::<i64>().ok()? * 10
        } else {
            frac_str.parse::<i64>().ok()?
        };
        whole.checked_mul(100)?.checked_add(frac)
    } else if trimmed.bytes().all(|b| b.is_ascii_digit()) {
        trimmed.parse::<i64>().ok()?.checked_mul(100)
    } else {
        None
    }
}

fn sourcing_error_output(
    err: &SourcingError,
    json_mode: bool,
    secrets: &[String],
) -> BillingOutput {
    let safe_detail = redact_billing_text(&err.detail, secrets);
    if json_mode {
        let mut payload = json!({
            "ok": false,
            "error": "sourcing_address_required",
            "missing_fields": err.missing_fields,
            "detail": safe_detail,
        });
        scrub_billing_json(&mut payload, secrets);
        BillingOutput {
            exit_code: 2,
            stdout: format!("{}\n", serde_json::to_string(&payload).unwrap_or_default()),
            stderr: String::new(),
        }
    } else {
        let fields = err.missing_fields.join(", ");
        BillingOutput {
            exit_code: 2,
            stdout: String::new(),
            stderr: format!(
                "{safe_detail}\nRequired billing location field(s): {fields}. Pass --country (and --state --zip for US) or run interactively.\n"
            ),
        }
    }
}

enum CheckoutSourcingError {
    Sourcing(SourcingError),
    SaveFailed(String),
}

#[allow(clippy::too_many_arguments)]
fn resolve_sourcing_for_checkout(
    country: Option<&str>,
    state: Option<&str>,
    postal_code: Option<&str>,
    city: Option<&str>,
    use_kind: Option<&str>,
    home: Option<&Path>,
    save_location: bool,
    interactive: bool,
) -> Result<(ValidatedSourcing, bool), CheckoutSourcingError> {
    let any_explicit =
        country.is_some() || state.is_some() || postal_code.is_some() || city.is_some();

    if any_explicit {
        let validated = validate_billing_sourcing(country, state, postal_code, city, use_kind)
            .map_err(CheckoutSourcingError::Sourcing)?;
        let mut saved = false;
        if save_location {
            if let Some(h) = home {
                write_saved_billing_location(h, &validated.location)
                    .map_err(CheckoutSourcingError::SaveFailed)?;
                saved = true;
            }
        }
        return Ok((validated, saved));
    }

    if let Some(saved_loc) = home.and_then(read_saved_billing_location) {
        let effective_use = use_kind.unwrap_or(&saved_loc.r#use);
        let validated = validate_billing_sourcing(
            Some(&saved_loc.country),
            saved_loc.state.as_deref(),
            saved_loc.postal_code.as_deref(),
            saved_loc.city.as_deref(),
            Some(effective_use),
        )
        .map_err(CheckoutSourcingError::Sourcing)?;
        return Ok((validated, false));
    }

    if interactive {
        let stdin = io::stdin();
        let mut reader = stdin.lock();
        let mut stdout = io::stdout();
        let raw_country = prompt_line(
            &mut reader,
            &mut stdout,
            "Billing country (2-letter code, e.g. US) [US]: ",
        )
        .unwrap_or_default();
        let chosen_country = if raw_country.is_empty() {
            "US".to_string()
        } else {
            raw_country
        };
        let (chosen_state, chosen_zip) = if chosen_country.eq_ignore_ascii_case("US") {
            let st = prompt_line(
                &mut reader,
                &mut stdout,
                "US state (2-letter code, e.g. CA): ",
            )
            .unwrap_or_default();
            let zp = prompt_line(
                &mut reader,
                &mut stdout,
                "US 5-digit ZIP code (e.g. 94105): ",
            )
            .unwrap_or_default();
            (Some(st), Some(zp))
        } else {
            let zp = prompt_line(&mut reader, &mut stdout, "Postal code (optional): ")
                .filter(|s| !s.is_empty());
            (None, zp)
        };
        let validated = validate_billing_sourcing(
            Some(&chosen_country),
            chosen_state.as_deref(),
            chosen_zip.as_deref(),
            city,
            use_kind,
        )
        .map_err(CheckoutSourcingError::Sourcing)?;
        let mut saved = false;
        if let Some(h) = home {
            let should_save = save_location
                || matches!(
                    prompt_line(
                        &mut reader,
                        &mut stdout,
                        "Save non-sensitive billing location to ~/.pdd/billing-location.json? [Y/n] ",
                    )
                    .map(|v| v.to_ascii_lowercase())
                    .as_deref(),
                    Some("" | "y" | "yes")
                );
            if should_save {
                match write_saved_billing_location(h, &validated.location) {
                    Ok(()) => saved = true,
                    Err(err) => {
                        write_stderr_safe(&format!("Warning: {err}\n"));
                    }
                }
            }
        }
        return Ok((validated, saved));
    }

    Err(CheckoutSourcingError::Sourcing(SourcingError {
        missing_fields: vec!["country".to_string()],
        detail: "Billing location is required for tax calculation (CA SB 122). Provide country (and state + postal_code for US)."
            .to_string(),
    }))
}

fn handle_status(
    json_mode: bool,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    secrets: &[String],
) -> BillingOutput {
    let mut summary = match billing_request("GET", "/v2/billing/wallet", None, &[], cwd, env) {
        Ok(val) => val,
        Err(err) => return map_billing_cloud_error(&err, json_mode, secrets),
    };
    scrub_billing_json(&mut summary, secrets);
    if json_mode {
        return BillingOutput::ok_json(
            json!({
                "ok": true,
                "command": "status",
                "wallet": summary.get("wallet").cloned().unwrap_or(Value::Null),
                "pricing_model": summary.get("pricing_model").cloned().unwrap_or(Value::Null),
                "buy_credits_per_usd": summary.get("buy_credits_per_usd").cloned().unwrap_or(Value::Null),
                "spend_multiplier": summary.get("spend_multiplier").cloned().unwrap_or(Value::Null),
                "starter_grant_pddc": summary.get("starter_grant_pddc").cloned().unwrap_or(Value::Null),
                "auto_reload": summary.get("auto_reload").cloned().unwrap_or(Value::Null),
                "shared_seats": summary.get("shared_seats").cloned().unwrap_or_else(|| json!([])),
                "custom_topup": summary.get("custom_topup").cloned().unwrap_or(Value::Null),
            }),
            secrets,
        );
    }

    let wallet = summary.get("wallet").unwrap_or(&Value::Null);
    let balance_pddc = wallet["balance_pddc"].as_i64().unwrap_or(0);
    let balance_credits = wallet["balance_credits"]
        .as_i64()
        .unwrap_or(balance_pddc.max(0));
    let gift = wallet["gift_credits"].as_i64().unwrap_or(0);
    let earned = wallet["earned_credits"].as_i64().unwrap_or(0);
    let paid = wallet["paid_credits"].as_i64().unwrap_or(0);
    let pending_earn = wallet["pending_earn_credits"].as_i64().unwrap_or(0);
    let gift_expires = wallet["gift_expires_at"].as_str().unwrap_or("");
    let approved = wallet["approved"].as_bool().unwrap_or(false);
    let starter_granted = wallet["starter_granted"].as_bool().unwrap_or(false);
    let company_covered = wallet["company_covered"].as_bool().unwrap_or(false);

    let mut lines = Vec::new();
    lines.push(format!(
        "PDD Billing Wallet: {} credits{}",
        format_pddc(balance_credits),
        if company_covered {
            " (company-covered)"
        } else {
            ""
        }
    ));
    let mut gift_line = format!("  Gift:      {} credits", format_pddc(gift));
    if !gift_expires.is_empty() {
        gift_line.push_str(&format!(" (expires {gift_expires})"));
    }
    lines.push(gift_line);
    let mut earned_line = format!("  Earned:    {} credits", format_pddc(earned));
    if pending_earn > 0 {
        earned_line.push_str(&format!(" (+{} pending)", format_pddc(pending_earn)));
    }
    lines.push(earned_line);
    lines.push(format!("  Purchased: {} credits", format_pddc(paid)));
    if balance_pddc < 0 {
        lines.push(format!(
            "  Unpaid debt: {} credits",
            format_u64_commas(balance_pddc.unsigned_abs())
        ));
    }

    let buy_rate = summary["buy_credits_per_usd"].as_i64().unwrap_or(1000);
    let mult = summary["spend_multiplier"].as_str().unwrap_or("1.00");
    lines.push(format!(
        "Rate: {} credits/$1 (spend multiplier {mult}x)",
        format_pddc(buy_rate)
    ));
    lines.push(format!(
        "Access: {} · Starter grant: {}",
        if approved { "approved" } else { "pending" },
        if starter_granted {
            "claimed".to_string()
        } else {
            format!(
                "eligible ({} credits via `pdd billing claim-starter`)",
                format_pddc(summary["starter_grant_pddc"].as_i64().unwrap_or(3000))
            )
        }
    ));

    if let Some(ar) = summary.get("auto_reload").and_then(Value::as_object) {
        let enabled = ar.get("enabled").and_then(Value::as_bool).unwrap_or(false);
        let threshold = ar
            .get("threshold_pddc")
            .and_then(Value::as_i64)
            .unwrap_or(0);
        let amount = ar.get("amount_pddc").and_then(Value::as_i64).unwrap_or(0);
        let card_str = ar
            .get("card")
            .and_then(Value::as_object)
            .map(|c| {
                format!(
                    "{} •••• {}",
                    c.get("brand").and_then(Value::as_str).unwrap_or("card"),
                    c.get("last4").and_then(Value::as_str).unwrap_or("????")
                )
            })
            .unwrap_or_else(|| "no saved card".to_string());
        let reconfirm = if ar
            .get("needs_reconfirm")
            .and_then(Value::as_bool)
            .unwrap_or(false)
        {
            " [reconfirm required]"
        } else {
            ""
        };
        lines.push(format!(
            "Auto-reload: {} (below {} add {}, card: {}){}",
            if enabled { "on" } else { "off" },
            format_pddc(threshold),
            format_pddc(amount),
            card_str,
            reconfirm
        ));
    }

    if let Some(seats) = summary.get("shared_seats").and_then(Value::as_array) {
        if !seats.is_empty() {
            let desc: Vec<String> = seats
                .iter()
                .map(|s| {
                    format!(
                        "{} ({}%)",
                        s["seat_id"].as_str().unwrap_or("seat"),
                        s["reserve_percent"].as_i64().unwrap_or(50)
                    )
                })
                .collect();
            lines.push(format!("Shared seats reserve: {}", desc.join(", ")));
        }
    }

    BillingOutput::ok_text(redact_billing_text(&lines.join("\n"), secrets))
}

fn handle_packs(
    json_mode: bool,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    secrets: &[String],
) -> BillingOutput {
    let mut summary = match billing_request("GET", "/v2/billing/wallet", None, &[], cwd, env) {
        Ok(val) => val,
        Err(err) => return map_billing_cloud_error(&err, json_mode, secrets),
    };
    scrub_billing_json(&mut summary, secrets);
    let packs = summary
        .get("packs")
        .cloned()
        .unwrap_or_else(|| Value::Array(Vec::new()));
    let custom_topup = summary.get("custom_topup").cloned().unwrap_or(Value::Null);
    let buy_rate = summary["buy_credits_per_usd"].as_i64().unwrap_or(1000);
    if json_mode {
        return BillingOutput::ok_json(
            json!({
                "ok": true,
                "command": "packs",
                "buy_credits_per_usd": buy_rate,
                "packs": packs,
                "custom_topup": custom_topup,
            }),
            secrets,
        );
    }

    let mut lines = vec![format!(
        "Credit packs ({} credits/$1):",
        format_pddc(buy_rate)
    )];
    if let Some(arr) = packs.as_array() {
        if arr.is_empty() {
            lines.push("  (no published packs available)".to_string());
        } else {
            for p in arr {
                let id = p["pack_id"].as_str().unwrap_or("pack");
                let usd_cents = p["usd_cents"].as_i64().unwrap_or(0);
                let total = p["total_pddc"].as_i64().unwrap_or(0);
                lines.push(format!(
                    "  {:<12} {:>8}  ->  {} credits",
                    id,
                    format_usd_cents(usd_cents),
                    format_pddc(total)
                ));
            }
        }
    }
    if let Some(ct) = custom_topup.as_object() {
        let min_c = ct
            .get("min_usd_cents")
            .and_then(Value::as_i64)
            .unwrap_or(500);
        let max_c = ct
            .get("max_usd_cents")
            .and_then(Value::as_i64)
            .unwrap_or(10000);
        let rem_c = ct.get("remaining_usd_cents").and_then(Value::as_i64);
        let mut line = format!(
            "Custom top-up: {} to {} (whole dollars via `pdd billing buy --usd N`)",
            format_usd_cents(min_c),
            format_usd_cents(max_c)
        );
        if let Some(rem) = rem_c {
            line.push_str(&format!(" · remaining cap: {}", format_usd_cents(rem)));
        }
        lines.push(line);
    }
    BillingOutput::ok_text(redact_billing_text(&lines.join("\n"), secrets))
}

fn handle_history(
    limit: i64,
    raw: bool,
    json_mode: bool,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    secrets: &[String],
) -> BillingOutput {
    if !(1..=200).contains(&limit) {
        return BillingOutput::err(
            2,
            "Invalid --limit value. Expected an integer from 1 to 200.",
            json_mode,
            "invalid_limit",
            secrets,
        );
    }
    let path = format!("/v2/billing/wallet?limit={limit}");
    let mut summary = match billing_request("GET", &path, None, &[], cwd, env) {
        Ok(val) => val,
        Err(err) => return map_billing_cloud_error(&err, json_mode, secrets),
    };
    scrub_billing_json(&mut summary, secrets);
    let items = if raw {
        summary
            .get("recent_ledger")
            .cloned()
            .unwrap_or_else(|| json!([]))
    } else {
        match summary.get("recent_activity").and_then(Value::as_array) {
            Some(arr) if !arr.is_empty() => Value::Array(arr.clone()),
            _ => summary
                .get("recent_ledger")
                .cloned()
                .unwrap_or_else(|| json!([])),
        }
    };
    if json_mode {
        return BillingOutput::ok_json(
            json!({
                "ok": true,
                "command": "history",
                "raw": raw,
                "limit": limit,
                "items": items,
            }),
            secrets,
        );
    }
    let Some(arr) = items.as_array() else {
        return BillingOutput::ok_text("No billing history yet.".to_string());
    };
    if arr.is_empty() {
        return BillingOutput::ok_text("No billing history yet.".to_string());
    }
    let mut lines = vec![format!(
        "Billing {} (showing up to {limit}):",
        if raw { "ledger" } else { "activity" }
    )];
    for item in arr {
        let when = item["created_at"]
            .as_str()
            .or_else(|| item["started_at"].as_str())
            .unwrap_or("-");
        let kind = item["kind"].as_str().unwrap_or("event");
        let delta = item["delta_pddc"].as_i64().unwrap_or(0);
        let after = item["balance_after_pddc"].as_i64().unwrap_or(0);
        let sign = if delta > 0 { "+" } else { "" };
        let detail = item["story_title"]
            .as_str()
            .or_else(|| item["target"].as_str())
            .or_else(|| item["repo_slug"].as_str())
            .filter(|s| !s.is_empty())
            .map(|s| format!(" · {s}"))
            .unwrap_or_default();
        lines.push(format!(
            "  {when}  {kind:<14} {sign}{} credits (bal: {}){detail}",
            format_pddc(delta),
            format_pddc(after)
        ));
    }
    BillingOutput::ok_text(redact_billing_text(&lines.join("\n"), secrets))
}

fn handle_claim_starter(
    json_mode: bool,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    secrets: &[String],
) -> BillingOutput {
    let mut res = match billing_request(
        "POST",
        "/v2/billing/wallet/starter-grant",
        None,
        &[],
        cwd,
        env,
    ) {
        Ok(val) => val,
        Err(err) => return map_billing_cloud_error(&err, json_mode, secrets),
    };
    scrub_billing_json(&mut res, secrets);
    let credited = res["credited_pddc"].as_i64().unwrap_or(0);
    let already = res["already_granted"].as_bool().unwrap_or(false);
    let balance = res["balance_pddc"].as_i64().unwrap_or(0);
    if json_mode {
        return BillingOutput::ok_json(
            json!({
                "ok": true,
                "command": "claim-starter",
                "credited_pddc": credited,
                "already_granted": already,
                "balance_pddc": balance,
            }),
            secrets,
        );
    }
    let msg = if already {
        format!(
            "Starter credits already claimed. Current balance: {} credits.",
            format_pddc(balance)
        )
    } else {
        format!(
            "Claimed {} starter credits! Current balance: {} credits.",
            format_pddc(credited),
            format_pddc(balance)
        )
    };
    BillingOutput::ok_text(redact_billing_text(&msg, secrets))
}

fn handle_receipt(
    payment_ref: &str,
    json_mode: bool,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    secrets: &[String],
) -> BillingOutput {
    let clean_ref = payment_ref.trim();
    if clean_ref.is_empty() {
        return BillingOutput::err(
            2,
            "Payment reference is required. Usage: pdd billing receipt <PAYMENT_REF> [--json]",
            json_mode,
            "invalid_request",
            secrets,
        );
    }
    let path = format!("/v2/billing/receipts/{}", encode_path_segment(clean_ref));
    let mut res = match billing_request("GET", &path, None, &[], cwd, env) {
        Ok(val) => val,
        Err(err) => return map_billing_cloud_error(&err, json_mode, secrets),
    };
    scrub_billing_json(&mut res, secrets);
    let receipt = res.get("receipt").cloned().unwrap_or(res);
    if json_mode {
        return BillingOutput::ok_json(
            json!({
                "ok": true,
                "command": "receipt",
                "receipt": receipt,
            }),
            secrets,
        );
    }
    let mut lines = Vec::new();
    lines.push(format!(
        "Receipt: {}",
        receipt["receipt_id"].as_str().unwrap_or(clean_ref)
    ));
    lines.push(format!(
        "  Payment ref: {}",
        receipt["transaction_ref"].as_str().unwrap_or(clean_ref)
    ));
    if let Some(issued) = receipt["issued_at"].as_str().filter(|s| !s.is_empty()) {
        lines.push(format!("  Issued at:   {issued}"));
    }
    if let Some(desc) = receipt["item_description"]
        .as_str()
        .filter(|s| !s.is_empty())
    {
        lines.push(format!("  Item:        {desc}"));
    }
    let sale = receipt["sale_price_cents"].as_i64().unwrap_or(0);
    let discount = receipt["discount_cents"].as_i64().unwrap_or(0);
    let tax = receipt["tax_collected_cents"].as_i64().unwrap_or(0);
    let gross = receipt["gross_total_cents"].as_i64().unwrap_or(0);
    lines.push(format!("  Subtotal:    {}", format_usd_cents(sale)));
    if discount > 0 {
        lines.push(format!("  Discount:   -{}", format_usd_cents(discount)));
    }
    let juris = receipt["jurisdiction"].as_str().unwrap_or("");
    let rate_bps = receipt["rate_bps"].as_i64().unwrap_or(0);
    let tax_suffix = if !juris.is_empty() {
        format!(" ({juris}, {:.2}%)", rate_bps as f64 / 100.0)
    } else {
        String::new()
    };
    lines.push(format!(
        "  Tax:         {}{tax_suffix}",
        format_usd_cents(tax)
    ));
    lines.push(format!("  Total paid:  {}", format_usd_cents(gross)));
    if let Some(notice) = receipt["statutory_notice"]
        .as_str()
        .filter(|s| !s.trim().is_empty())
    {
        lines.push(format!("  Notice:      {notice}"));
    }
    BillingOutput::ok_text(redact_billing_text(&lines.join("\n"), secrets))
}

#[derive(Debug, Clone)]
pub struct BuyParams {
    pub pack_id: Option<String>,
    pub custom_usd_cents: Option<i64>,
    pub custom_pddc: Option<i64>,
    pub country: Option<String>,
    pub state: Option<String>,
    pub postal_code: Option<String>,
    pub city: Option<String>,
    pub use_kind: Option<String>,
    pub save_location: bool,
    pub idempotency_key: Option<String>,
    pub no_open: bool,
    pub wait: bool,
    pub json_mode: bool,
    pub interactive: bool,
    pub allow_browser_open: bool,
}

fn handle_buy(
    params: &BuyParams,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    home: Option<&Path>,
    secrets: &[String],
) -> BillingOutput {
    let provided = usize::from(params.pack_id.is_some())
        + usize::from(params.custom_usd_cents.is_some())
        + usize::from(params.custom_pddc.is_some());
    if provided != 1 {
        return BillingOutput::err(
            2,
            "Choose exactly one target: <PACK>, --usd <DOLLARS>, or --credits <CREDITS>.",
            params.json_mode,
            "invalid_request",
            secrets,
        );
    }
    if let Some(cents) = params.custom_usd_cents {
        if !(500..=10000).contains(&cents) || cents % 100 != 0 {
            return BillingOutput::err(
                2,
                "Choose a whole-dollar top-up from $5 to $100.",
                params.json_mode,
                "invalid_custom_amount",
                secrets,
            );
        }
    }
    if let Some(pddc) = params.custom_pddc {
        if pddc <= 0 {
            return BillingOutput::err(
                2,
                "Credits amount must be a positive integer.",
                params.json_mode,
                "invalid_custom_amount",
                secrets,
            );
        }
    }

    let (validated, saved_location) = match resolve_sourcing_for_checkout(
        params.country.as_deref(),
        params.state.as_deref(),
        params.postal_code.as_deref(),
        params.city.as_deref(),
        params.use_kind.as_deref(),
        home,
        params.save_location,
        params.interactive,
    ) {
        Ok(res) => res,
        Err(CheckoutSourcingError::Sourcing(err)) => {
            return sourcing_error_output(&err, params.json_mode, secrets);
        }
        Err(CheckoutSourcingError::SaveFailed(detail)) => {
            return BillingOutput::err(
                1,
                &detail,
                params.json_mode,
                "location_save_failed",
                secrets,
            );
        }
    };

    let idem_key = match params.idempotency_key.as_deref() {
        Some(raw) => {
            let trimmed = raw.trim();
            if !is_valid_idempotency_key(trimmed) {
                return BillingOutput::err(
                    2,
                    "Idempotency key must be 1..=255 printable ASCII characters with no whitespace.",
                    params.json_mode,
                    "invalid_request",
                    secrets,
                );
            }
            trimmed.to_string()
        }
        None => uuid::Uuid::new_v4().to_string(),
    };

    let pre_wait_snapshot = if params.wait {
        billing_request("GET", "/v2/billing/wallet", None, &[], cwd, env)
            .ok()
            .and_then(|w| {
                Some((
                    w["wallet"]["paid_credits"].as_i64()?,
                    w["wallet"]["balance_pddc"].as_i64()?,
                ))
            })
    } else {
        None
    };

    let mut body_map = Map::new();
    if let Some(ref pack_id) = params.pack_id {
        body_map.insert("pack_id".to_string(), Value::String(pack_id.clone()));
    } else if let Some(cents) = params.custom_usd_cents {
        body_map.insert("custom_usd_cents".to_string(), json!(cents));
    } else if let Some(pddc) = params.custom_pddc {
        body_map.insert("custom_pddc".to_string(), json!(pddc));
    }
    body_map.insert("sourcing".to_string(), validated.sourcing_payload.clone());
    body_map.insert(
        "use".to_string(),
        Value::String(validated.location.r#use.clone()),
    );
    body_map.insert(
        "requested_tax_mode".to_string(),
        Value::String("exclusive".to_string()),
    );
    let req_body = Value::Object(body_map);

    let mut res = match billing_request(
        "POST",
        "/v2/billing/checkout",
        Some(&req_body),
        &[("Idempotency-Key", idem_key.as_str())],
        cwd,
        env,
    ) {
        Ok(val) => val,
        Err(err) => return map_billing_cloud_error(&err, params.json_mode, secrets),
    };
    let raw_url = res["checkout_url"].as_str().unwrap_or("");
    let checkout_url = match validate_stripe_checkout_url(raw_url) {
        Ok(u) => u,
        Err(msg) => {
            return BillingOutput::err(
                1,
                &msg,
                params.json_mode,
                "untrusted_checkout_url",
                secrets,
            );
        }
    };
    scrub_billing_json(&mut res, secrets);

    let opened_browser = if params.allow_browser_open && !params.no_open {
        open_checkout_url_in_browser(&checkout_url, env)
    } else {
        false
    };

    let mut settled_wallet: Option<Value> = None;
    let mut waited_timed_out = false;
    let mut wait_baseline_unavailable = false;
    let mut printed_wait_url = false;
    if params.wait {
        if let Some((base_paid, base_bal)) = pre_wait_snapshot {
            let timeout_secs = lookup_env_ci(env, "PDD_BILLING_WAIT_TIMEOUT_SECS")
                .and_then(|v| v.trim().parse::<u64>().ok())
                .filter(|&v| v > 0)
                .unwrap_or(300);
            let poll_ms = lookup_env_ci(env, "PDD_BILLING_WAIT_POLL_MS")
                .and_then(|v| v.trim().parse::<u64>().ok())
                .filter(|&v| v >= 25)
                .unwrap_or(3000);
            let deadline = Instant::now() + Duration::from_secs(timeout_secs);
            if !params.json_mode {
                let _ = write_stdout_epipe_safe(&format!(
                    "Complete payment in your browser:\n  {checkout_url}\nWaiting for Stripe settlement...\n"
                ));
                printed_wait_url = true;
            }
            loop {
                if Instant::now() >= deadline {
                    waited_timed_out = true;
                    break;
                }
                thread::sleep(
                    Duration::from_millis(poll_ms)
                        .min(deadline.saturating_duration_since(Instant::now())),
                );
                if let Ok(mut w) = billing_request("GET", "/v2/billing/wallet", None, &[], cwd, env)
                {
                    scrub_billing_json(&mut w, secrets);
                    let paid_now = w["wallet"]["paid_credits"].as_i64().unwrap_or(base_paid);
                    let bal_now = w["wallet"]["balance_pddc"].as_i64().unwrap_or(base_bal);
                    if paid_now > base_paid || bal_now > base_bal {
                        settled_wallet = Some(w["wallet"].clone());
                        break;
                    }
                }
            }
        } else {
            // Never fall back to (0, 0) baseline and falsely report settlement.
            wait_baseline_unavailable = true;
        }
    }

    if params.json_mode {
        let mut out = json!({
            "ok": true,
            "command": "buy",
            "session_id": res.get("session_id").cloned().unwrap_or(Value::Null),
            "checkout_url": checkout_url,
            "pack_id": res.get("pack_id").cloned().unwrap_or(Value::Null),
            "usd_cents": res.get("usd_cents").cloned().unwrap_or(Value::Null),
            "base_pddc": res.get("base_pddc").cloned().unwrap_or(Value::Null),
            "bonus_pddc": res.get("bonus_pddc").cloned().unwrap_or(Value::Null),
            "total_pddc": res.get("total_pddc").cloned().unwrap_or(Value::Null),
            "tax_quote": res.get("tax_quote").cloned().unwrap_or(Value::Null),
            "jurisdiction": validated.jurisdiction,
            "idempotency_key": idem_key,
            "saved_location": saved_location,
            "opened_browser": opened_browser,
        });
        if params.wait {
            out["settled"] = Value::Bool(settled_wallet.is_some());
            out["timed_out"] = Value::Bool(waited_timed_out);
            if wait_baseline_unavailable {
                out["wait_skipped_reason"] = Value::String(
                    "Unable to read pre-checkout wallet baseline; verify settlement via `pdd billing status`."
                        .to_string(),
                );
            }
            if let Some(w) = settled_wallet {
                out["wallet"] = w;
            }
        }
        return BillingOutput::ok_json(out, secrets);
    }

    let mut lines = Vec::new();
    let total_pddc = res["total_pddc"].as_i64().unwrap_or(0);
    let usd_cents = res["usd_cents"].as_i64().unwrap_or(0);
    lines.push(format!(
        "Stripe Checkout ready: {} credits ({} pre-tax, jurisdiction {})",
        format_pddc(total_pddc),
        format_usd_cents(usd_cents),
        validated.jurisdiction
    ));
    if let Some(tq) = res.get("tax_quote").and_then(Value::as_object) {
        let tax_cents = tq.get("tax_cents").and_then(Value::as_i64).unwrap_or(0);
        let gross_cents = tq
            .get("expected_gross_cents")
            .and_then(Value::as_i64)
            .unwrap_or(usd_cents.saturating_add(tax_cents));
        let rate_bps = tq
            .get("effective_rate_bps")
            .and_then(Value::as_i64)
            .unwrap_or(0);
        lines.push(format!(
            "  Tax quote: {} ({:.2}%) -> Gross total: {}",
            format_usd_cents(tax_cents),
            rate_bps as f64 / 100.0,
            format_usd_cents(gross_cents)
        ));
        if let Some(notice) = tq
            .get("statutory_notice")
            .and_then(Value::as_str)
            .filter(|s| !s.trim().is_empty())
        {
            lines.push(format!("  Notice: {notice}"));
        }
    }
    if !printed_wait_url {
        lines.push(format!("Checkout URL: {checkout_url}"));
    }
    if opened_browser {
        lines.push("Opened Stripe Checkout in your browser.".to_string());
    }
    if let Some(w) = settled_wallet {
        lines.push(format!(
            "Payment settled! Updated balance: {} credits.",
            format_pddc(w["balance_pddc"].as_i64().unwrap_or(0))
        ));
    } else if wait_baseline_unavailable {
        lines.push(
            "Unable to read pre-checkout wallet baseline for --wait. Run `pdd billing status` after paying."
                .to_string(),
        );
    } else if waited_timed_out {
        lines.push(
            "Timed out waiting for settlement. Run `pdd billing status` after paying.".to_string(),
        );
    }
    BillingOutput::ok_text(redact_billing_text(&lines.join("\n"), secrets))
}

fn handle_auto_reload_status(
    json_mode: bool,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    secrets: &[String],
) -> BillingOutput {
    let mut summary = match billing_request("GET", "/v2/billing/wallet", None, &[], cwd, env) {
        Ok(val) => val,
        Err(err) => return map_billing_cloud_error(&err, json_mode, secrets),
    };
    scrub_billing_json(&mut summary, secrets);
    let ar = summary.get("auto_reload").cloned().unwrap_or(Value::Null);
    if json_mode {
        return BillingOutput::ok_json(
            json!({
                "ok": true,
                "command": "auto-reload",
                "subcommand": "status",
                "auto_reload": ar,
            }),
            secrets,
        );
    }
    let enabled = ar["enabled"].as_bool().unwrap_or(false);
    let threshold = ar["threshold_pddc"].as_i64().unwrap_or(0);
    let amount = ar["amount_pddc"].as_i64().unwrap_or(0);
    let auth_cents = ar["authorized_usd_cents"].as_i64();
    let card_desc = ar
        .get("card")
        .and_then(Value::as_object)
        .map(|c| {
            format!(
                "{} •••• {}",
                c.get("brand").and_then(Value::as_str).unwrap_or("card"),
                c.get("last4").and_then(Value::as_str).unwrap_or("????")
            )
        })
        .unwrap_or_else(|| "none".to_string());
    let mut lines = vec![
        format!("Auto-reload: {}", if enabled { "on" } else { "off" }),
        format!("  Threshold: {} credits", format_pddc(threshold)),
        format!("  Top-up:    {} credits", format_pddc(amount)),
        format!("  Card:      {card_desc}"),
        format!("  Status:    {}", ar["status"].as_str().unwrap_or("idle")),
    ];
    if let Some(cents) = auth_cents {
        lines.push(format!("  Authorized charge: {}", format_usd_cents(cents)));
    }
    if ar["needs_reconfirm"].as_bool().unwrap_or(false) {
        let reason = ar["reconfirm_reason"]
            .as_str()
            .unwrap_or("reconfirmation required");
        lines.push(format!(
            "  Action needed: reconfirm auto-reload ({reason}) via `pdd billing auto-reload set --on ...`"
        ));
    }
    BillingOutput::ok_text(redact_billing_text(&lines.join("\n"), secrets))
}

#[allow(clippy::too_many_arguments)]
fn handle_auto_reload_setup(
    threshold_opt: Option<i64>,
    amount_opt: Option<i64>,
    country: Option<&str>,
    state: Option<&str>,
    postal_code: Option<&str>,
    city: Option<&str>,
    no_open: bool,
    json_mode: bool,
    allow_browser_open: bool,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    home: Option<&Path>,
    secrets: &[String],
) -> BillingOutput {
    let mut summary = match billing_request("GET", "/v2/billing/wallet", None, &[], cwd, env) {
        Ok(val) => val,
        Err(err) => return map_billing_cloud_error(&err, json_mode, secrets),
    };
    scrub_billing_json(&mut summary, secrets);
    let buy_rate = summary["buy_credits_per_usd"]
        .as_i64()
        .unwrap_or(1000)
        .max(1);
    let ar = &summary["auto_reload"];
    let consent_epoch = ar["consent_epoch"].as_i64().unwrap_or(0);
    let threshold_pddc = threshold_opt
        .or_else(|| ar["threshold_pddc"].as_i64())
        .unwrap_or(buy_rate);
    let default_amount = buy_rate.checked_mul(10).unwrap_or(i64::MAX);
    let amount_pddc = amount_opt
        .or_else(|| ar["amount_pddc"].as_i64())
        .unwrap_or(default_amount);

    let max_threshold = buy_rate.checked_mul(100);
    if threshold_pddc <= 0 || max_threshold.is_none_or(|cap| threshold_pddc > cap) {
        return BillingOutput::err(
            2,
            "Choose a positive auto-reload threshold within the $100 credit limit.",
            json_mode,
            "invalid_auto_reload_threshold",
            secrets,
        );
    }
    if amount_pddc <= 0 || amount_pddc % buy_rate != 0 {
        return BillingOutput::err(
            2,
            "Choose a whole-dollar auto-reload amount from $10 to $100.",
            json_mode,
            "invalid_auto_reload_amount",
            secrets,
        );
    }
    let Some(authorized_usd_cents) = (amount_pddc / buy_rate).checked_mul(100) else {
        return BillingOutput::err(
            2,
            "Choose a whole-dollar auto-reload amount from $10 to $100.",
            json_mode,
            "invalid_auto_reload_amount",
            secrets,
        );
    };
    if !(1000..=10000).contains(&authorized_usd_cents) {
        return BillingOutput::err(
            2,
            "Choose a whole-dollar auto-reload amount from $10 to $100.",
            json_mode,
            "invalid_auto_reload_amount",
            secrets,
        );
    }

    let sourcing_val =
        if country.is_some() || state.is_some() || postal_code.is_some() || city.is_some() {
            match validate_billing_sourcing(country, state, postal_code, city, None) {
                Ok(v) => Some(v.sourcing_payload),
                Err(err) => return sourcing_error_output(&err, json_mode, secrets),
            }
        } else {
            home.and_then(read_saved_billing_location).and_then(|loc| {
                validate_billing_sourcing(
                    Some(&loc.country),
                    loc.state.as_deref(),
                    loc.postal_code.as_deref(),
                    loc.city.as_deref(),
                    Some(&loc.r#use),
                )
                .ok()
                .map(|v| v.sourcing_payload)
            })
        };

    let mut body = json!({
        "threshold_pddc": threshold_pddc,
        "amount_pddc": amount_pddc,
        "authorized_usd_cents": authorized_usd_cents,
        "consent_epoch": consent_epoch,
    });
    if let Some(s) = sourcing_val {
        body["sourcing"] = s;
    }

    let mut res = match billing_request(
        "POST",
        "/v2/billing/auto-reload/setup",
        Some(&body),
        &[],
        cwd,
        env,
    ) {
        Ok(val) => val,
        Err(err) => return map_billing_cloud_error(&err, json_mode, secrets),
    };
    let raw_url = res["checkout_url"].as_str().unwrap_or("");
    let checkout_url = match validate_stripe_checkout_url(raw_url) {
        Ok(u) => u,
        Err(msg) => {
            return BillingOutput::err(1, &msg, json_mode, "untrusted_checkout_url", secrets);
        }
    };
    scrub_billing_json(&mut res, secrets);
    let opened_browser = if allow_browser_open && !no_open {
        open_checkout_url_in_browser(&checkout_url, env)
    } else {
        false
    };

    if json_mode {
        return BillingOutput::ok_json(
            json!({
                "ok": true,
                "command": "auto-reload",
                "subcommand": "setup",
                "session_id": res.get("session_id").cloned().unwrap_or(Value::Null),
                "checkout_url": checkout_url,
                "threshold_pddc": threshold_pddc,
                "amount_pddc": amount_pddc,
                "authorized_usd_cents": authorized_usd_cents,
                "opened_browser": opened_browser,
            }),
            secrets,
        );
    }
    let mut lines = vec![
        format!("Stripe card setup URL ($0 authorization): {checkout_url}"),
        "Saving a card does not turn on auto-reload by itself.".to_string(),
    ];
    if opened_browser {
        lines.push("Opened Stripe Setup in your browser.".to_string());
    }
    BillingOutput::ok_text(redact_billing_text(&lines.join("\n"), secrets))
}

#[allow(clippy::too_many_arguments)]
fn handle_auto_reload_set(
    turn_on: bool,
    turn_off: bool,
    threshold_opt: Option<i64>,
    amount_opt: Option<i64>,
    max_gross_cents_opt: Option<i64>,
    country: Option<&str>,
    state: Option<&str>,
    postal_code: Option<&str>,
    city: Option<&str>,
    confirm_tax_consent: bool,
    yes: bool,
    json_mode: bool,
    interactive: bool,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    home: Option<&Path>,
    secrets: &[String],
) -> BillingOutput {
    if turn_on == turn_off {
        return BillingOutput::err(
            2,
            "Pass exactly one of --on or --off to `pdd billing auto-reload set`.",
            json_mode,
            "invalid_request",
            secrets,
        );
    }
    let enabled = turn_on;

    if enabled && !interactive && !(confirm_tax_consent && yes) {
        return BillingOutput::err(
            2,
            "Enabling auto-reload authorizes future off-session Stripe charges and requires interactive terminal confirmation (or explicit --confirm-tax-consent --yes).",
            json_mode,
            "confirmation_required",
            secrets,
        );
    }

    let sourcing_val =
        if country.is_some() || state.is_some() || postal_code.is_some() || city.is_some() {
            match validate_billing_sourcing(country, state, postal_code, city, None) {
                Ok(v) => Some(v.sourcing_payload),
                Err(err) => return sourcing_error_output(&err, json_mode, secrets),
            }
        } else if enabled {
            home.and_then(read_saved_billing_location).and_then(|loc| {
                validate_billing_sourcing(
                    Some(&loc.country),
                    loc.state.as_deref(),
                    loc.postal_code.as_deref(),
                    loc.city.as_deref(),
                    Some(&loc.r#use),
                )
                .ok()
                .map(|v| v.sourcing_payload)
            })
        } else {
            None
        };

    let mut summary = match billing_request("GET", "/v2/billing/wallet", None, &[], cwd, env) {
        Ok(val) => val,
        Err(err) => return map_billing_cloud_error(&err, json_mode, secrets),
    };
    scrub_billing_json(&mut summary, secrets);
    let buy_rate = summary["buy_credits_per_usd"]
        .as_i64()
        .unwrap_or(1000)
        .max(1);
    let ar = &summary["auto_reload"];
    let consent_epoch = ar["consent_epoch"].as_i64().unwrap_or(0);
    let threshold_pddc = threshold_opt
        .or_else(|| ar["threshold_pddc"].as_i64())
        .unwrap_or(buy_rate);
    let default_amount = buy_rate.checked_mul(10).unwrap_or(i64::MAX);
    let amount_pddc = amount_opt
        .or_else(|| ar["amount_pddc"].as_i64())
        .unwrap_or(default_amount);

    let max_threshold = buy_rate.checked_mul(100);
    if threshold_pddc <= 0 || max_threshold.is_none_or(|cap| threshold_pddc > cap) {
        return BillingOutput::err(
            2,
            "Choose a positive auto-reload threshold within the $100 credit limit.",
            json_mode,
            "invalid_auto_reload_threshold",
            secrets,
        );
    }

    let mut body = Map::new();
    body.insert("enabled".to_string(), Value::Bool(enabled));
    body.insert("threshold_pddc".to_string(), json!(threshold_pddc));
    body.insert("amount_pddc".to_string(), json!(amount_pddc));
    body.insert("consent_epoch".to_string(), json!(consent_epoch));

    if enabled {
        if amount_pddc <= 0 || amount_pddc % buy_rate != 0 {
            return BillingOutput::err(
                2,
                "Choose a whole-dollar auto-reload amount from $10 to $100.",
                json_mode,
                "invalid_auto_reload_amount",
                secrets,
            );
        }
        let Some(authorized_usd_cents) = (amount_pddc / buy_rate).checked_mul(100) else {
            return BillingOutput::err(
                2,
                "Choose a whole-dollar auto-reload amount from $10 to $100.",
                json_mode,
                "invalid_auto_reload_amount",
                secrets,
            );
        };
        if !(1000..=10000).contains(&authorized_usd_cents) {
            return BillingOutput::err(
                2,
                "Choose a whole-dollar auto-reload amount from $10 to $100.",
                json_mode,
                "invalid_auto_reload_amount",
                secrets,
            );
        }
        let default_max_gross = authorized_usd_cents
            .checked_mul(115)
            .and_then(|v| v.checked_add(99))
            .map(|v| v / 100)
            .unwrap_or(authorized_usd_cents);
        let max_gross_cents = max_gross_cents_opt.unwrap_or(default_max_gross);
        if max_gross_cents < authorized_usd_cents {
            return BillingOutput::err(
                2,
                "--max-gross must be at least the pre-tax reload amount.",
                json_mode,
                "invalid_auto_reload_amount",
                secrets,
            );
        }

        if interactive && !(confirm_tax_consent && yes) {
            let stdin = io::stdin();
            let mut reader = stdin.lock();
            let mut stdout = io::stdout();
            let _ = writeln!(
                stdout,
                "Enable automatic reload:\n  Trigger below: {} credits\n  Reload amount: {} credits ({} pre-tax)\n  Max gross charge cap (including applicable CA SB 122 sales/use tax): {}",
                format_pddc(threshold_pddc),
                format_pddc(amount_pddc),
                format_usd_cents(authorized_usd_cents),
                format_usd_cents(max_gross_cents),
            );
            let _ = writeln!(
                stdout,
                "  Tax disclosure: Applicable sales or California use tax is calculated separately at each reload within the authorized max gross cap."
            );
            let reply = prompt_line(
                &mut reader,
                &mut stdout,
                "Authorize recurring off-session charges and accept tax disclosure? [y/N] ",
            );
            if !matches!(
                reply.map(|s| s.to_ascii_lowercase()).as_deref(),
                Some("y" | "yes")
            ) {
                return BillingOutput::err(
                    2,
                    "Auto-reload update canceled.",
                    json_mode,
                    "confirmation_canceled",
                    secrets,
                );
            }
        }

        body.insert(
            "authorized_usd_cents".to_string(),
            json!(authorized_usd_cents),
        );
        body.insert(
            "authorized_max_gross_usd_cents".to_string(),
            json!(max_gross_cents),
        );
        body.insert("tax_consent_accepted".to_string(), Value::Bool(true));
        body.insert("use_tax_disclosure_accepted".to_string(), Value::Bool(true));
        if let Some(s) = sourcing_val {
            body.insert("sourcing".to_string(), s);
        }
    } else if let Some(saved_cents) = ar["authorized_usd_cents"].as_i64() {
        body.insert("authorized_usd_cents".to_string(), json!(saved_cents));
    }

    let req_body = Value::Object(body);
    let mut res = match billing_request(
        "PUT",
        "/v2/billing/auto-reload",
        Some(&req_body),
        &[],
        cwd,
        env,
    ) {
        Ok(val) => val,
        Err(err) => return map_billing_cloud_error(&err, json_mode, secrets),
    };
    scrub_billing_json(&mut res, secrets);
    let updated = res.get("auto_reload").cloned().unwrap_or(res);
    if json_mode {
        return BillingOutput::ok_json(
            json!({
                "ok": true,
                "command": "auto-reload",
                "subcommand": "set",
                "auto_reload": updated,
            }),
            secrets,
        );
    }
    let state_word = if updated["enabled"].as_bool().unwrap_or(enabled) {
        "on"
    } else {
        "off"
    };
    BillingOutput::ok_text(redact_billing_text(
        &format!(
            "Auto-reload is now {state_word} (below {} add {}).",
            format_pddc(updated["threshold_pddc"].as_i64().unwrap_or(threshold_pddc)),
            format_pddc(updated["amount_pddc"].as_i64().unwrap_or(amount_pddc)),
        ),
        secrets,
    ))
}

fn handle_auto_reload_remove_card(
    yes: bool,
    json_mode: bool,
    interactive: bool,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    secrets: &[String],
) -> BillingOutput {
    if !yes {
        if !interactive {
            return BillingOutput::err(
                2,
                "Removing the saved card requires confirmation (pass --yes or confirm on an interactive terminal).",
                json_mode,
                "confirmation_required",
                secrets,
            );
        }
        let stdin = io::stdin();
        let mut reader = stdin.lock();
        let mut stdout = io::stdout();
        let reply = prompt_line(
            &mut reader,
            &mut stdout,
            "Remove saved auto-reload card and disable auto-reload? [y/N] ",
        );
        if !matches!(
            reply.map(|s| s.to_ascii_lowercase()).as_deref(),
            Some("y" | "yes")
        ) {
            return BillingOutput::err(
                2,
                "Card removal canceled.",
                json_mode,
                "confirmation_canceled",
                secrets,
            );
        }
    }

    let mut res = match billing_request(
        "DELETE",
        "/v2/billing/auto-reload/card",
        None,
        &[],
        cwd,
        env,
    ) {
        Ok(val) => val,
        Err(err) => return map_billing_cloud_error(&err, json_mode, secrets),
    };
    scrub_billing_json(&mut res, secrets);
    let updated = res.get("auto_reload").cloned().unwrap_or(res);
    if json_mode {
        return BillingOutput::ok_json(
            json!({
                "ok": true,
                "command": "auto-reload",
                "subcommand": "remove-card",
                "auto_reload": updated,
            }),
            secrets,
        );
    }
    BillingOutput::ok_text("Saved card removed. Auto-reload is off.".to_string())
}

enum SeatResolveResult {
    Found(String),
    Ambiguous(Vec<String>),
    NotFound,
}

fn resolve_seat_id_from_accounts(
    label_or_id: &str,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> SeatResolveResult {
    let Ok(accounts_resp) = billing_request("GET", "/v1/accounts", None, &[], cwd, env) else {
        return SeatResolveResult::NotFound;
    };
    let Some(accounts) = accounts_resp.get("accounts").and_then(Value::as_array) else {
        return SeatResolveResult::NotFound;
    };
    let mut owned_label_matches: Vec<String> = Vec::new();
    let mut all_label_matches: Vec<String> = Vec::new();
    for acc in accounts {
        let id = acc["account_id"]
            .as_str()
            .or_else(|| acc["id"].as_str())
            .unwrap_or("");
        if id.is_empty() {
            continue;
        }
        if id == label_or_id {
            return SeatResolveResult::Found(id.to_string());
        }
        let label = acc["label"].as_str().unwrap_or("");
        if !label.is_empty() && label.eq_ignore_ascii_case(label_or_id) {
            all_label_matches.push(id.to_string());
            if acc["is_owner"].as_bool() == Some(true) {
                owned_label_matches.push(id.to_string());
            }
        }
    }
    let candidates = if !owned_label_matches.is_empty() {
        owned_label_matches
    } else {
        all_label_matches
    };
    match candidates.len() {
        0 => SeatResolveResult::NotFound,
        1 => SeatResolveResult::Found(candidates.into_iter().next().unwrap()),
        _ => SeatResolveResult::Ambiguous(candidates),
    }
}

fn handle_reserve(
    seat_or_label: &str,
    raw_percent: &str,
    json_mode: bool,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    secrets: &[String],
) -> BillingOutput {
    let clean_seat = seat_or_label.trim();
    if clean_seat.is_empty() {
        return BillingOutput::err(
            2,
            "Usage: pdd billing reserve <LABEL|SEAT_ID> <PERCENT> [--json]",
            json_mode,
            "invalid_request",
            secrets,
        );
    }
    let parsed_percent = raw_percent
        .trim()
        .strip_suffix('%')
        .unwrap_or(raw_percent.trim());
    let valid_percent =
        if !parsed_percent.is_empty() && parsed_percent.bytes().all(|b| b.is_ascii_digit()) {
            parsed_percent
                .parse::<i64>()
                .ok()
                .filter(|&p| (1..=99).contains(&p))
        } else {
            None
        };
    let Some(percent) = valid_percent else {
        return BillingOutput::err(
            2,
            "Choose a whole reserve percentage from 1 to 99.",
            json_mode,
            "invalid_reserve_percent",
            secrets,
        );
    };

    let body = json!({ "reserve_percent": percent });
    let direct_path = format!(
        "/v2/billing/seats/{}/reserve",
        encode_path_segment(clean_seat)
    );
    let mut res = match billing_request("PUT", &direct_path, Some(&body), &[], cwd, env) {
        Ok(val) => val,
        Err(err) if err.status() == 404 || err.code() == "seat_not_found" => {
            match resolve_seat_id_from_accounts(clean_seat, cwd, env) {
                SeatResolveResult::Found(resolved_id) if resolved_id != clean_seat => {
                    let resolved_path = format!(
                        "/v2/billing/seats/{}/reserve",
                        encode_path_segment(&resolved_id)
                    );
                    match billing_request("PUT", &resolved_path, Some(&body), &[], cwd, env) {
                        Ok(val) => val,
                        Err(e2) => return map_billing_cloud_error(&e2, json_mode, secrets),
                    }
                }
                SeatResolveResult::Ambiguous(ids) => {
                    return BillingOutput::err(
                        2,
                        &format!(
                            "Seat label \"{clean_seat}\" matched multiple seats ({}). Pass the explicit seat_id instead.",
                            ids.join(", ")
                        ),
                        json_mode,
                        "ambiguous_seat_label",
                        secrets,
                    );
                }
                _ => return map_billing_cloud_error(&err, json_mode, secrets),
            }
        }
        Err(err) => return map_billing_cloud_error(&err, json_mode, secrets),
    };
    scrub_billing_json(&mut res, secrets);
    let saved_seat_id = res["seat_id"].as_str().unwrap_or(clean_seat).to_string();
    let saved_pct = res["reserve_percent"].as_i64().unwrap_or(percent);
    let warning = (saved_pct < 30).then_some(RESERVE_LOW_WARNING);

    if json_mode {
        let mut out = json!({
            "ok": true,
            "command": "reserve",
            "seat_id": saved_seat_id,
            "reserve_percent": saved_pct,
        });
        if let Some(w) = warning {
            out["warning"] = Value::String(w.to_string());
        }
        return BillingOutput::ok_json(out, secrets);
    }

    let mut lines = vec![format!(
        "Saved reserve for {saved_seat_id}: keeping {saved_pct}% for your own jobs."
    )];
    if let Some(w) = warning {
        lines.push(format!("Warning: {w}"));
    }
    BillingOutput::ok_text(redact_billing_text(&lines.join("\n"), secrets))
}

/// Top-level CLI dispatcher for `pdd billing ...`.
pub(crate) fn dispatch_billing(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let secrets = collect_env_secrets(opts.env);
    let home = resolve_home(opts.env);
    let json_mode = opt_flag(&plan.options, "--json");
    let interactive = opts.stdin_is_tty && opts.stdout_is_tty && !json_mode;

    let out = match plan.command_id.as_str() {
        "billing" | "billing.status" => handle_status(json_mode, opts.cwd, opts.env, &secrets),
        "billing.packs" => handle_packs(json_mode, opts.cwd, opts.env, &secrets),
        "billing.history" => {
            let limit = match opt_text(&plan.options, "--limit") {
                Some(raw) => raw.trim().parse::<i64>().unwrap_or(-1),
                None => 50,
            };
            let raw = opt_flag(&plan.options, "--raw");
            handle_history(limit, raw, json_mode, opts.cwd, opts.env, &secrets)
        }
        "billing.claim-starter" => handle_claim_starter(json_mode, opts.cwd, opts.env, &secrets),
        "billing.receipt" => {
            let payment_ref = plan.operands.first().map(String::as_str).unwrap_or("");
            handle_receipt(payment_ref, json_mode, opts.cwd, opts.env, &secrets)
        }
        "billing.buy" => {
            let pack_id = plan
                .operands
                .first()
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty());
            let custom_usd_cents = match opt_text(&plan.options, "--usd") {
                Some(raw) => match parse_usd_dollars_to_cents(raw) {
                    Some(c) => Some(c),
                    None => {
                        let o = BillingOutput::err(
                            2,
                            "Choose a whole-dollar top-up from $5 to $100.",
                            json_mode,
                            "invalid_custom_amount",
                            &secrets,
                        );
                        return emit_output(o);
                    }
                },
                None => None,
            };
            let custom_pddc = match opt_text(&plan.options, "--credits") {
                Some(raw) => match parse_positive_i64(raw) {
                    Some(p) => Some(p),
                    None => {
                        let o = BillingOutput::err(
                            2,
                            "Credits amount must be a positive integer.",
                            json_mode,
                            "invalid_custom_amount",
                            &secrets,
                        );
                        return emit_output(o);
                    }
                },
                None => None,
            };
            let postal = opt_text(&plan.options, "--zip")
                .or_else(|| opt_text(&plan.options, "--postal-code"))
                .map(str::to_string);
            let params = BuyParams {
                pack_id,
                custom_usd_cents,
                custom_pddc,
                country: opt_text(&plan.options, "--country").map(str::to_string),
                state: opt_text(&plan.options, "--state").map(str::to_string),
                postal_code: postal,
                city: opt_text(&plan.options, "--city").map(str::to_string),
                use_kind: opt_text(&plan.options, "--use").map(str::to_string),
                save_location: opt_flag(&plan.options, "--save-location"),
                idempotency_key: opt_text(&plan.options, "--idempotency-key").map(str::to_string),
                no_open: opt_flag(&plan.options, "--no-open"),
                wait: opt_flag(&plan.options, "--wait"),
                json_mode,
                interactive,
                allow_browser_open: true,
            };
            handle_buy(&params, opts.cwd, opts.env, home.as_deref(), &secrets)
        }
        "billing.auto-reload" | "billing.auto-reload.status" => {
            handle_auto_reload_status(json_mode, opts.cwd, opts.env, &secrets)
        }
        "billing.auto-reload.setup" => {
            let threshold = opt_text(&plan.options, "--threshold").and_then(parse_positive_i64);
            if opt_text(&plan.options, "--threshold").is_some() && threshold.is_none() {
                return emit_output(BillingOutput::err(
                    2,
                    "Threshold must be a positive integer number of credits.",
                    json_mode,
                    "invalid_auto_reload_threshold",
                    &secrets,
                ));
            }
            let amount = opt_text(&plan.options, "--amount").and_then(parse_positive_i64);
            if opt_text(&plan.options, "--amount").is_some() && amount.is_none() {
                return emit_output(BillingOutput::err(
                    2,
                    "Amount must be a positive integer number of credits.",
                    json_mode,
                    "invalid_auto_reload_amount",
                    &secrets,
                ));
            }
            let postal = opt_text(&plan.options, "--zip")
                .or_else(|| opt_text(&plan.options, "--postal-code"));
            handle_auto_reload_setup(
                threshold,
                amount,
                opt_text(&plan.options, "--country"),
                opt_text(&plan.options, "--state"),
                postal,
                opt_text(&plan.options, "--city"),
                opt_flag(&plan.options, "--no-open"),
                json_mode,
                true,
                opts.cwd,
                opts.env,
                home.as_deref(),
                &secrets,
            )
        }
        "billing.auto-reload.set" => {
            let threshold = opt_text(&plan.options, "--threshold").and_then(parse_positive_i64);
            if opt_text(&plan.options, "--threshold").is_some() && threshold.is_none() {
                return emit_output(BillingOutput::err(
                    2,
                    "Threshold must be a positive integer number of credits.",
                    json_mode,
                    "invalid_auto_reload_threshold",
                    &secrets,
                ));
            }
            let amount = opt_text(&plan.options, "--amount").and_then(parse_positive_i64);
            if opt_text(&plan.options, "--amount").is_some() && amount.is_none() {
                return emit_output(BillingOutput::err(
                    2,
                    "Amount must be a positive integer number of credits.",
                    json_mode,
                    "invalid_auto_reload_amount",
                    &secrets,
                ));
            }
            let max_gross_cents = match opt_text(&plan.options, "--max-gross") {
                Some(raw) => match parse_usd_dollars_to_cents(raw) {
                    Some(c) if c > 0 => Some(c),
                    _ => {
                        return emit_output(BillingOutput::err(
                            2,
                            "Invalid --max-gross dollar cap (expected positive USD amount, e.g. 15 or 15.00).",
                            json_mode,
                            "invalid_auto_reload_amount",
                            &secrets,
                        ));
                    }
                },
                None => None,
            };
            let postal = opt_text(&plan.options, "--zip")
                .or_else(|| opt_text(&plan.options, "--postal-code"));
            handle_auto_reload_set(
                opt_flag(&plan.options, "--on"),
                opt_flag(&plan.options, "--off"),
                threshold,
                amount,
                max_gross_cents,
                opt_text(&plan.options, "--country"),
                opt_text(&plan.options, "--state"),
                postal,
                opt_text(&plan.options, "--city"),
                opt_flag(&plan.options, "--confirm-tax-consent"),
                opt_flag(&plan.options, "--yes"),
                json_mode,
                interactive,
                opts.cwd,
                opts.env,
                home.as_deref(),
                &secrets,
            )
        }
        "billing.auto-reload.remove-card" => handle_auto_reload_remove_card(
            opt_flag(&plan.options, "--yes"),
            json_mode,
            interactive,
            opts.cwd,
            opts.env,
            &secrets,
        ),
        "billing.reserve" => {
            let seat = plan.operands.first().map(String::as_str).unwrap_or("");
            let pct = plan.operands.get(1).map(String::as_str).unwrap_or("");
            handle_reserve(seat, pct, json_mode, opts.cwd, opts.env, &secrets)
        }
        _ => BillingOutput::err(
            2,
            "Unsupported billing subcommand. Run pdd billing --help.",
            json_mode,
            "unknown_command",
            &secrets,
        ),
    };
    emit_output(out)
}

fn emit_output(out: BillingOutput) -> i32 {
    if !out.stdout.is_empty() {
        let _ = write_stdout_epipe_safe(&out.stdout);
    }
    if !out.stderr.is_empty() {
        write_stderr_safe(&out.stderr);
    }
    out.exit_code
}

fn reject_unknown_mcp_keys(arg_map: &Map<String, Value>, allowed: &[&str]) -> Result<(), String> {
    for key in arg_map.keys() {
        if !allowed.contains(&key.as_str()) {
            return Err(format!("invalid_arguments: unknown parameter \"{key}\"."));
        }
    }
    Ok(())
}

fn opt_strict_i64(arg_map: &Map<String, Value>, key: &str) -> Result<Option<i64>, String> {
    match arg_map.get(key) {
        None | Some(Value::Null) => Ok(None),
        Some(v) => v
            .as_i64()
            .ok_or_else(|| format!("invalid_arguments: \"{key}\" must be an integer."))
            .map(Some),
    }
}

fn opt_strict_bool(arg_map: &Map<String, Value>, key: &str) -> Result<Option<bool>, String> {
    match arg_map.get(key) {
        None | Some(Value::Null) => Ok(None),
        Some(Value::Bool(b)) => Ok(Some(*b)),
        Some(_) => Err(format!("invalid_arguments: \"{key}\" must be a boolean.")),
    }
}

fn opt_strict_str(arg_map: &Map<String, Value>, key: &str) -> Result<Option<String>, String> {
    match arg_map.get(key) {
        None | Some(Value::Null) => Ok(None),
        Some(Value::String(s)) => {
            let t = s.trim();
            if t.is_empty() {
                Ok(None)
            } else {
                Ok(Some(t.to_string()))
            }
        }
        Some(_) => Err(format!("invalid_arguments: \"{key}\" must be a string.")),
    }
}

fn read_nested_sourcing_field(
    arg_map: &Map<String, Value>,
    nested_addr: Option<&Map<String, Value>>,
    key: &str,
    alt: Option<&str>,
) -> Result<Option<String>, String> {
    if let Some(v) = opt_strict_str(arg_map, key)? {
        return Ok(Some(v));
    }
    if let Some(k2) = alt {
        if let Some(v) = opt_strict_str(arg_map, k2)? {
            return Ok(Some(v));
        }
    }
    if let Some(addr) = nested_addr {
        if let Some(v) = opt_strict_str(addr, key)? {
            return Ok(Some(v));
        }
        if let Some(k2) = alt {
            if let Some(v) = opt_strict_str(addr, k2)? {
                return Ok(Some(v));
            }
        }
    }
    Ok(None)
}

/// Shared execution entrypoint for the 7 safe Tier 1 / Tier 2 MCP billing tools.
/// NEVER opens a browser and NEVER exposes Tier 3 mutators (`auto-reload set`,
/// `auto-reload remove-card`, or `reserve`).
pub fn execute_billing_mcp_tool(
    tool_name: &str,
    args: &Value,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<Value, String> {
    let secrets = collect_env_secrets(env);
    let home = resolve_home(env);
    let Some(arg_map) = args.as_object() else {
        return Err("invalid_arguments: arguments must be a JSON object.".to_string());
    };

    let out = match tool_name {
        "pdd_billing_status" => {
            reject_unknown_mcp_keys(arg_map, &[])?;
            handle_status(true, cwd, env, &secrets)
        }
        "pdd_billing_packs" => {
            reject_unknown_mcp_keys(arg_map, &[])?;
            handle_packs(true, cwd, env, &secrets)
        }
        "pdd_billing_history" => {
            reject_unknown_mcp_keys(arg_map, &["limit", "raw"])?;
            let limit = opt_strict_i64(arg_map, "limit")?.unwrap_or(50);
            let raw = opt_strict_bool(arg_map, "raw")?.unwrap_or(false);
            handle_history(limit, raw, true, cwd, env, &secrets)
        }
        "pdd_billing_receipt" => {
            reject_unknown_mcp_keys(arg_map, &["payment_ref"])?;
            let payment_ref = opt_strict_str(arg_map, "payment_ref")?.unwrap_or_default();
            handle_receipt(&payment_ref, true, cwd, env, &secrets)
        }
        "pdd_billing_claim_starter" => {
            reject_unknown_mcp_keys(arg_map, &[])?;
            handle_claim_starter(true, cwd, env, &secrets)
        }
        "pdd_billing_checkout" => {
            reject_unknown_mcp_keys(
                arg_map,
                &[
                    "pack_id",
                    "usd",
                    "custom_usd_cents",
                    "credits",
                    "custom_pddc",
                    "country",
                    "state",
                    "postal_code",
                    "zip",
                    "city",
                    "use",
                    "idempotency_key",
                    "sourcing",
                ],
            )?;
            let has_pack = arg_map.get("pack_id").is_some_and(|v| !v.is_null());
            let has_usd = arg_map.get("usd").is_some_and(|v| !v.is_null());
            let has_cents = arg_map
                .get("custom_usd_cents")
                .is_some_and(|v| !v.is_null());
            let has_credits = arg_map.get("credits").is_some_and(|v| !v.is_null());
            let has_pddc = arg_map.get("custom_pddc").is_some_and(|v| !v.is_null());
            let target_count = usize::from(has_pack)
                + usize::from(has_usd)
                + usize::from(has_cents)
                + usize::from(has_credits)
                + usize::from(has_pddc);
            if target_count != 1 {
                return Err(
                    "invalid_arguments: provide exactly one of pack_id, usd, custom_usd_cents, credits, or custom_pddc."
                        .to_string(),
                );
            }

            let pack_id = opt_strict_str(arg_map, "pack_id")?;
            let custom_usd_cents = if has_cents {
                opt_strict_i64(arg_map, "custom_usd_cents")?
            } else if has_usd {
                let dollars = opt_strict_i64(arg_map, "usd")?.ok_or_else(|| {
                    "invalid_arguments: \"usd\" must be a whole-dollar integer.".to_string()
                })?;
                Some(
                    dollars
                        .checked_mul(100)
                        .ok_or_else(|| "invalid_arguments: \"usd\" is out of range.".to_string())?,
                )
            } else {
                None
            };
            let custom_pddc = if has_pddc {
                opt_strict_i64(arg_map, "custom_pddc")?
            } else if has_credits {
                opt_strict_i64(arg_map, "credits")?
            } else {
                None
            };

            let nested_addr = match arg_map.get("sourcing") {
                None | Some(Value::Null) => None,
                Some(s) => Some(
                    s.get("first_use_address")
                        .and_then(Value::as_object)
                        .ok_or_else(|| {
                            "invalid_arguments: \"sourcing\" must be an object containing \"first_use_address\"."
                                .to_string()
                        })?,
                ),
            };

            let params = BuyParams {
                pack_id,
                custom_usd_cents,
                custom_pddc,
                country: read_nested_sourcing_field(arg_map, nested_addr, "country", None)?,
                state: read_nested_sourcing_field(arg_map, nested_addr, "state", None)?,
                postal_code: read_nested_sourcing_field(
                    arg_map,
                    nested_addr,
                    "postal_code",
                    Some("zip"),
                )?,
                city: read_nested_sourcing_field(arg_map, nested_addr, "city", None)?,
                use_kind: opt_strict_str(arg_map, "use")?,
                save_location: false,
                idempotency_key: opt_strict_str(arg_map, "idempotency_key")?,
                no_open: true,
                wait: false,
                json_mode: true,
                interactive: false,
                allow_browser_open: false,
            };
            handle_buy(&params, cwd, env, home.as_deref(), &secrets)
        }
        "pdd_billing_setup_card" => {
            reject_unknown_mcp_keys(
                arg_map,
                &[
                    "threshold_pddc",
                    "amount_pddc",
                    "country",
                    "state",
                    "postal_code",
                    "zip",
                    "city",
                    "sourcing",
                ],
            )?;
            let threshold = opt_strict_i64(arg_map, "threshold_pddc")?;
            let amount = opt_strict_i64(arg_map, "amount_pddc")?;
            let nested_addr = match arg_map.get("sourcing") {
                None | Some(Value::Null) => None,
                Some(s) => Some(
                    s.get("first_use_address")
                        .and_then(Value::as_object)
                        .ok_or_else(|| {
                            "invalid_arguments: \"sourcing\" must be an object containing \"first_use_address\"."
                                .to_string()
                        })?,
                ),
            };
            let country = read_nested_sourcing_field(arg_map, nested_addr, "country", None)?;
            let state = read_nested_sourcing_field(arg_map, nested_addr, "state", None)?;
            let postal =
                read_nested_sourcing_field(arg_map, nested_addr, "postal_code", Some("zip"))?;
            let city = read_nested_sourcing_field(arg_map, nested_addr, "city", None)?;
            handle_auto_reload_setup(
                threshold,
                amount,
                country.as_deref(),
                state.as_deref(),
                postal.as_deref(),
                city.as_deref(),
                true,
                true,
                false,
                cwd,
                env,
                home.as_deref(),
                &secrets,
            )
        }
        _ => {
            return Err(format!("Unsupported MCP billing tool: {tool_name}"));
        }
    };

    if out.exit_code == 0 {
        let mut parsed: Value = serde_json::from_str(out.stdout.trim())
            .unwrap_or_else(|_| json!({ "ok": true, "output": out.stdout.trim() }));
        scrub_billing_json(&mut parsed, &secrets);
        Ok(parsed)
    } else {
        let err_text = if !out.stdout.trim().is_empty() {
            out.stdout.trim().to_string()
        } else {
            out.stderr.trim().to_string()
        };
        Err(redact_billing_text(&err_text, &secrets))
    }
}

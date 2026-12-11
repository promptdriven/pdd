// Prompt: prompts/cli/accounts-cli.prompt.md

//! Quota and status formatting, account display state, JWT decoding, and label helpers
//! matching `src/accounts/cli-format.mjs`.

use crate::cloud::classify::{is_local_reauth_unresolved, is_reauth_required_account};
pub(crate) use crate::cloud::state::{account_provider_email, normalize_provider_email};
use crate::core::types::{base64url_decode, iso_from_epoch_ms, parse_iso_to_epoch_ms};
use crate::wrappers::seat_visibility::sanitize_inline_text;
use regex::Regex;
use serde_json::{Map, Value};
use std::collections::BTreeSet;
use std::sync::OnceLock;

pub fn format_short_reset(iso: Option<&str>) -> String {
    static SEC_RE: OnceLock<Regex> = OnceLock::new();
    let Some(raw) = iso.map(str::trim).filter(|s| !s.is_empty()) else {
        return String::new();
    };
    let Some(ms) = parse_iso_to_epoch_ms(raw) else {
        return raw.chars().take(19).collect();
    };
    let formatted = iso_from_epoch_ms(ms);
    let re = SEC_RE.get_or_init(|| Regex::new(r":\d{2}(?:\.\d+)?Z$").expect("re"));
    re.replace(&formatted, "Z").into_owned()
}

pub fn compute_left_percent(used_pct: Option<f64>) -> Option<i64> {
    let v = used_pct.filter(|x| x.is_finite())?;
    Some((100.0 - v).round().clamp(0.0, 100.0) as i64)
}

pub fn format_window(pct: Option<f64>, reset_at: Option<&str>) -> String {
    let Some(left) = compute_left_percent(pct) else {
        return "-".to_string();
    };
    let reset = format_short_reset(reset_at);
    if reset.is_empty() {
        format!("{left}% left")
    } else {
        format!("{left}% left ({reset})")
    }
}

pub fn format_account_quota_summary(acc: &Value) -> String {
    let five_h = format_window(
        acc.get("five_hour_used_percent").and_then(Value::as_f64),
        acc.get("five_hour_reset_at").and_then(Value::as_str),
    );
    let seven_d = format_window(
        acc.get("weekly_used_percent").and_then(Value::as_f64),
        acc.get("weekly_reset_at").and_then(Value::as_str),
    );
    if five_h == "-" && seven_d == "-" {
        String::new()
    } else {
        format!(" (5h: {five_h}, 7d: {seven_d})")
    }
}

pub fn with_left_percent_fields(entry: &Value) -> Value {
    let Some(obj) = entry.as_object() else {
        return entry.clone();
    };
    let mut out = obj.clone();
    let five = compute_left_percent(obj.get("five_hour_used_percent").and_then(Value::as_f64));
    let weekly = compute_left_percent(obj.get("weekly_used_percent").and_then(Value::as_f64));
    out.insert(
        "five_hour_left_percent".to_string(),
        five.map(Value::from).unwrap_or(Value::Null),
    );
    out.insert(
        "weekly_left_percent".to_string(),
        weekly.map(Value::from).unwrap_or(Value::Null),
    );
    Value::Object(out)
}

pub fn with_left_percent_active_map(
    active_map: &Map<String, Value>,
    accounts: &[Value],
) -> Map<String, Value> {
    let mut out = Map::new();
    for (prov, entry) in active_map {
        let mut row = entry.clone();
        if let Some(id) = entry
            .get("account_id")
            .and_then(Value::as_str)
            .filter(|id| !id.is_empty())
        {
            if let Some(live) = accounts.iter().find(|acc| {
                acc.get("account_id").and_then(Value::as_str) == Some(id)
                    && acc.get("quota_as_of").is_some()
            }) {
                if let Some(row) = row.as_object_mut() {
                    for key in [
                        "five_hour_used_percent",
                        "five_hour_reset_at",
                        "weekly_used_percent",
                        "weekly_reset_at",
                        "quota_as_of",
                        "quota_unknown_reasons",
                        "agy_quota_groups",
                    ] {
                        if let Some(value) = live.get(key) {
                            row.insert(key.to_string(), value.clone());
                        }
                    }
                }
            }
        }
        out.insert(prov.clone(), with_left_percent_fields(&row));
    }
    out
}

pub fn has_unresolved_local_reauth(
    acc: &Value,
    active_entry: Option<&Map<String, Value>>,
    local_reauth: Option<&Map<String, Value>>,
) -> bool {
    let Some(acc_id) = acc
        .get("account_id")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
    else {
        return false;
    };
    let refreshed_iso = acc
        .get("last_refresh_at")
        .or_else(|| acc.get("refreshed_at"))
        .and_then(Value::as_str);
    if is_local_reauth_unresolved(Some(acc_id), refreshed_iso, local_reauth) {
        return true;
    }
    if local_reauth.is_some_and(|m| m.get(acc_id).is_some_and(Value::is_object)) {
        return false;
    }
    if let Some(active) = active_entry {
        if active.get("account_id").and_then(Value::as_str) == Some(acc_id)
            && active.get("state").and_then(Value::as_str) == Some("reauth_required")
        {
            let refreshed_ms = refreshed_iso.and_then(parse_iso_to_epoch_ms);
            let leased_ms = active
                .get("leased_at")
                .and_then(Value::as_str)
                .and_then(parse_iso_to_epoch_ms);
            return !matches!((refreshed_ms, leased_ms), (Some(r), Some(l)) if r > l);
        }
    }
    false
}

pub fn account_display_state(
    acc: &Value,
    active_entry: Option<&Map<String, Value>>,
    local_reauth: Option<&Map<String, Value>>,
) -> String {
    if is_reauth_required_account(acc) {
        return "reauth_required".to_string();
    }
    let raw_state = acc
        .get("state")
        .and_then(Value::as_str)
        .map(str::trim)
        .unwrap_or("");
    if !raw_state.is_empty() && raw_state != "ready" {
        return raw_state.to_string();
    }
    if has_unresolved_local_reauth(acc, active_entry, local_reauth) {
        return "reauth_required".to_string();
    }
    if raw_state.is_empty() {
        "ready".to_string()
    } else {
        raw_state.to_string()
    }
}

pub fn sanitize_status_text(value: Option<&str>) -> String {
    sanitize_inline_text(value)
}

pub fn format_utc_timestamp(iso: Option<&str>) -> String {
    static SEC_RE: OnceLock<Regex> = OnceLock::new();
    let Some(raw) = iso.map(str::trim).filter(|s| !s.is_empty()) else {
        return String::new();
    };
    let Some(ms) = parse_iso_to_epoch_ms(raw) else {
        let clean = sanitize_status_text(Some(raw));
        let truncated: String = clean.chars().take(19).collect();
        return truncated.trim_end().to_string();
    };
    let formatted = iso_from_epoch_ms(ms).replacen('T', " ", 1);
    let re = SEC_RE.get_or_init(|| Regex::new(r":\d{2}(?:\.\d+)?Z$").expect("re"));
    re.replace(&formatted, " UTC").into_owned()
}

pub fn format_human_duration(ms: i64) -> String {
    if ms <= 0 || ms < 60_000 {
        return "<1m".to_string();
    }
    let total_minutes = ((ms as f64) / 60_000.0).round() as i64;
    if total_minutes < 60 {
        return format!("{total_minutes}m");
    }
    if total_minutes < 24 * 60 {
        let hours = total_minutes / 60;
        let mins = total_minutes % 60;
        return if mins > 0 {
            format!("{hours}h {mins}m")
        } else {
            format!("{hours}h")
        };
    }
    let total_hours = ((ms as f64) / 3_600_000.0).round() as i64;
    let days = total_hours / 24;
    let hours = total_hours % 24;
    if hours > 0 {
        format!("{days}d {hours}h")
    } else {
        format!("{days}d")
    }
}

fn format_status_window(pct: Option<f64>, reset_at: Option<&str>) -> Option<String> {
    let left = compute_left_percent(pct)?;
    let reset = format_utc_timestamp(reset_at);
    if reset.is_empty() {
        Some(format!("{left}% left"))
    } else {
        Some(format!("{left}% left (resets {reset})"))
    }
}

pub fn format_status_quota(
    five_hour_used: Option<f64>,
    five_hour_reset_at: Option<&str>,
    weekly_used: Option<f64>,
    weekly_reset_at: Option<&str>,
) -> String {
    let five_h = format_status_window(five_hour_used, five_hour_reset_at);
    let seven_d = format_status_window(weekly_used, weekly_reset_at);
    if five_h.is_none() && seven_d.is_none() {
        return "-".to_string();
    }
    format!(
        "5h {} | 7d {}",
        five_h.as_deref().unwrap_or("-"),
        seven_d.as_deref().unwrap_or("-"),
    )
}

pub fn format_seat_access(source: &Value) -> String {
    let Some(obj) = source.as_object() else {
        return String::new();
    };
    let owner_login = sanitize_status_text(obj.get("owner_login").and_then(Value::as_str));
    let kind = if let Some(is_owner) = obj.get("is_owner").and_then(Value::as_bool) {
        if is_owner {
            "owner"
        } else {
            "shared"
        }
    } else if let Some(shared) = obj.get("shared").and_then(Value::as_bool) {
        if shared {
            "shared"
        } else {
            "owner"
        }
    } else {
        return String::new();
    };
    if owner_login.is_empty() {
        kind.to_string()
    } else {
        format!("{kind} ({owner_login})")
    }
}

pub fn format_expiry_remaining(iso: Option<&str>, now_ms: i64) -> String {
    let Some(raw) = iso.map(str::trim).filter(|s| !s.is_empty()) else {
        return "unknown".to_string();
    };
    let Some(exp_ms) = parse_iso_to_epoch_ms(raw) else {
        let clean = sanitize_status_text(Some(raw));
        return if clean.is_empty() {
            "unknown".to_string()
        } else {
            clean
        };
    };
    let remaining_ms = exp_ms - now_ms;
    if remaining_ms <= 0 {
        "expired".to_string()
    } else {
        format!("valid ({} left)", format_human_duration(remaining_ms))
    }
}

pub fn decode_jwt_payload(jwt: Option<&str>) -> Option<Value> {
    let token = jwt?;
    let mut parts = token.split('.');
    let _header = parts.next()?;
    let payload_b64 = parts.next()?;
    let bytes = base64url_decode(payload_b64)?;
    serde_json::from_slice(&bytes).ok()
}

pub fn detect_codex_plan(auth_json: &Value) -> String {
    let payload = decode_jwt_payload(
        auth_json
            .pointer("/tokens/id_token")
            .and_then(Value::as_str),
    )
    .or_else(|| {
        decode_jwt_payload(
            auth_json
                .pointer("/tokens/access_token")
                .and_then(Value::as_str),
        )
    });
    let plan = payload
        .as_ref()
        .and_then(|p| {
            p.get("https://api.openai.com/auth")
                .and_then(|a| a.get("chatgpt_plan_type"))
                .or_else(|| p.get("chatgpt_plan_type"))
                .and_then(Value::as_str)
        })
        .or_else(|| auth_json.get("plan").and_then(Value::as_str))
        .map(str::trim)
        .filter(|s| !s.is_empty());
    plan.map(|s| s.to_ascii_lowercase())
        .unwrap_or_else(|| "pro".to_string())
}

pub fn sanitize_label(raw: &str, fallback: &str) -> String {
    static BAD_RE: OnceLock<Regex> = OnceLock::new();
    let re = BAD_RE.get_or_init(|| Regex::new(r"[^a-z0-9._-]+").expect("re"));
    let lower = raw.trim().to_ascii_lowercase();
    let replaced = re.replace_all(&lower, "-");
    let trimmed = replaced.trim_matches('-');
    let truncated: String = trimmed.chars().take(48).collect();
    if truncated.is_empty() {
        fallback.to_string()
    } else {
        truncated
    }
}

pub(crate) fn account_email_metadata(account: &Value) -> Option<Value> {
    account.get("provider_email")?;
    Some(account_provider_email(account).map_or(Value::Null, Value::String))
}

pub fn extract_codex_email(auth_json: &Value) -> String {
    for key in ["id_token", "access_token"] {
        let token = auth_json.get("tokens").and_then(|tokens| tokens.get(key));
        if let Some(claims) = decode_jwt_payload(token.and_then(Value::as_str)) {
            for source in [Some(&claims), claims.get("https://api.openai.com/profile")]
                .into_iter()
                .flatten()
            {
                if let Some(email) = source
                    .get("email")
                    .and_then(Value::as_str)
                    .and_then(normalize_provider_email)
                {
                    return email;
                }
            }
        }
    }
    for source in [auth_json.get("account"), Some(auth_json)]
        .into_iter()
        .flatten()
    {
        if let Some(email) = source
            .get("provider_email")
            .or_else(|| source.get("email"))
            .and_then(Value::as_str)
            .and_then(normalize_provider_email)
        {
            return email;
        }
    }
    String::new()
}

pub fn derive_email_base_label(auth_json: &Value) -> String {
    let email = extract_codex_email(auth_json);
    let prefix = email.split('@').next().unwrap_or("");
    sanitize_label(prefix, "")
}

pub fn default_account_label(provider: &str, auth_json: Option<&Value>) -> String {
    if provider == "codex" {
        if let Some(aj) = auth_json {
            let slug = derive_email_base_label(aj);
            if !slug.is_empty() {
                return slug;
            }
        }
    }
    format!("{provider}-main")
}

pub fn next_disambiguated_label(
    base_label: &str,
    used_labels: &BTreeSet<String>,
    start_suffix: usize,
) -> String {
    let clean_base = sanitize_label(base_label, "account");
    if !used_labels.contains(&clean_base.to_ascii_lowercase()) {
        return clean_base;
    }
    let mut idx = start_suffix.max(2);
    while used_labels.contains(&format!("{clean_base}-{idx}").to_ascii_lowercase()) {
        idx += 1;
    }
    format!("{clean_base}-{idx}")
}

/// Quote a shell argument so it evaluates to `value` verbatim in `sh`, `bash`, `zsh`, and `fish`.
///
/// Leaves safe unquoted ASCII tokens bare; otherwise single-quotes segments and places every
/// `'` (`\'`) and `\` (`\\`) outside single quotes so fish's single-quote escapes (`\'`, `\\`)
/// agree with POSIX shells.
pub fn quote_shell_arg_portable(value: &str) -> String {
    if !value.is_empty()
        && value.bytes().all(|b| {
            b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.' | b'@' | b'+' | b'/' | b':')
        })
    {
        return value.to_string();
    }
    if value.is_empty() {
        return "''".to_string();
    }
    let mut out = String::with_capacity(value.len() + 2);
    let mut in_single = false;
    for ch in value.chars() {
        match ch {
            '\'' => {
                if in_single {
                    out.push('\'');
                    in_single = false;
                }
                out.push_str("\\'");
            }
            '\\' => {
                if in_single {
                    out.push('\'');
                    in_single = false;
                }
                out.push_str("\\\\");
            }
            _ => {
                if !in_single {
                    out.push('\'');
                    in_single = true;
                }
                out.push(ch);
            }
        }
    }
    if in_single {
        out.push('\'');
    }
    out
}

pub fn format_agy_select_hint(label: Option<&str>) -> String {
    let target = match label.filter(|s| !s.is_empty()) {
        Some(resolved) => quote_shell_arg_portable(resolved),
        None => "LABEL".to_string(),
    };
    format!(
        "Select an agy account with: pdd agy --account {target}\nPut --account before Antigravity flags (for example: pdd agy --account {target} --conversation=ID)."
    )
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExtraCreditsIndicator {
    Active,
    Eligible,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExtraCreditsDisplay {
    pub indicator: ExtraCreditsIndicator,
    pub owner_balance: Option<String>,
}

pub fn format_credit_amount(value: f64) -> String {
    if !value.is_finite() {
        return String::new();
    }
    let rounded = value.round();
    if (value - rounded).abs() < 1e-6 {
        format!("{}", rounded as i64)
    } else {
        format!("{value:.2}")
    }
}

/// Extract extra-credits visibility metadata for an account.
/// Owner balance is ONLY populated when `is_owner` is `true` so borrower views
/// never display an owner's balance.
pub fn extract_extra_credits_display(
    account: &Value,
    is_owner: bool,
) -> Option<ExtraCreditsDisplay> {
    let funding_mode = account.get("funding_mode").and_then(Value::as_str);
    let overage = account.get("overage_credits").and_then(Value::as_object);
    let policy = account
        .get("paid_credits_policy")
        .or_else(|| account.get("policy"))
        .and_then(Value::as_object);

    let indicator = match funding_mode {
        Some("paid_active") => ExtraCreditsIndicator::Active,
        Some("paid_eligible") => ExtraCreditsIndicator::Eligible,
        _ => {
            let overage_enabled = overage
                .and_then(|o| o.get("enabled"))
                .and_then(Value::as_bool)
                == Some(true);
            let policy_enabled = policy
                .and_then(|p| p.get("enabled").or_else(|| p.get("paid_credits_enabled")))
                .and_then(Value::as_bool)
                == Some(true);
            if !(overage_enabled && policy_enabled) {
                return None;
            }
            if overage
                .and_then(|o| o.get("active_now"))
                .and_then(Value::as_bool)
                == Some(true)
            {
                ExtraCreditsIndicator::Active
            } else {
                ExtraCreditsIndicator::Eligible
            }
        }
    };

    let owner_balance = if !is_owner {
        None
    } else {
        overage.and_then(|o| {
            if o.get("unlimited").and_then(Value::as_bool) == Some(true) {
                return Some("unlimited".to_string());
            }
            if let Some(raw) = o.get("balance") {
                if let Some(s) = raw.as_str() {
                    let clean =
                        pdd_infra::redact::redact_secrets(&sanitize_status_text(Some(s)), &[])
                            .trim()
                            .to_string();
                    if !clean.is_empty() {
                        return Some(clean);
                    }
                } else if let Some(n) = raw.as_f64().filter(|v| v.is_finite()) {
                    return Some(format_credit_amount(n));
                }
            }
            if let Some(micro) = o
                .get("balance_micro")
                .and_then(Value::as_f64)
                .filter(|v| v.is_finite())
            {
                return Some(format_credit_amount(micro / 1_000_000.0));
            }
            None
        })
    };

    Some(ExtraCreditsDisplay {
        indicator,
        owner_balance,
    })
}

/// Extract optional `reset_credits_mode` (`"auto"`, `"expiring_only"`, `"manual"`)
/// from an account payload.
pub fn extract_reset_credits_mode(account: &Value) -> Option<&str> {
    account
        .get("reset_credits_mode")
        .or_else(|| account.pointer("/policy/reset_credits_mode"))
        .or_else(|| account.pointer("/reset_credits_policy/mode"))
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
}

/// Defense-in-depth: strip owner balance fields from `overage_credits` when the
/// current caller does not own the account.
pub fn strip_non_owner_overage_balance(account: &mut Map<String, Value>, is_owner: bool) {
    if is_owner {
        return;
    }
    if let Some(overage) = account
        .get_mut("overage_credits")
        .and_then(Value::as_object_mut)
    {
        overage.remove("balance");
        overage.remove("balance_micro");
        overage.remove("used_micro");
        overage.remove("limit_micro");
    }
}

#[cfg(test)]
mod tests {
    use super::{format_agy_select_hint, quote_shell_arg_portable};

    /// Evaluates a single shell token using fish's single-quote + unquoted-escape rules
    /// (inside `'...'`, `\'` and `\\` are escapes in fish, so portable quoting must never place
    /// `\` or `'` inside single quotes).
    fn eval_fish_token(token: &str) -> String {
        let mut out = String::new();
        let mut chars = token.chars().peekable();
        let mut in_single = false;
        while let Some(ch) = chars.next() {
            if in_single {
                assert_ne!(
                    ch, '\\',
                    "portable shell token must not place backslash inside single quotes: {token}"
                );
                if ch == '\'' {
                    in_single = false;
                } else {
                    out.push(ch);
                }
            } else {
                match ch {
                    '\'' => in_single = true,
                    '\\' => {
                        let escaped = chars
                            .next()
                            .unwrap_or_else(|| panic!("dangling backslash in token: {token}"));
                        out.push(escaped);
                    }
                    c => {
                        assert!(
                            c.is_ascii_alphanumeric()
                                || matches!(c, '_' | '-' | '.' | '@' | '+' | '/' | ':'),
                            "unexpected unquoted char {c:?} in token: {token}"
                        );
                        out.push(c);
                    }
                }
            }
        }
        assert!(!in_single, "unterminated single quote in token: {token}");
        out
    }

    #[test]
    fn quote_shell_arg_portable_round_trips_in_sh_bash_zsh_and_fish() {
        let cases = [
            "test-agy2",
            "alice@example.com",
            "team seat",
            "o'reilly",
            r"a\b",
            r"a\\b",
            r"a\",
            r"\",
            "'",
            "",
            r"legacy\seat's 1",
            r"a\'b",
            r"a'\b",
            r#"$(id) $HOME `uname`; "quoted""#,
            "#comment",
            "~user",
            "key=val",
        ];

        assert_eq!(quote_shell_arg_portable("test-agy2"), "test-agy2");
        assert_eq!(quote_shell_arg_portable("team seat"), "'team seat'");
        assert_eq!(
            quote_shell_arg_portable(r"legacy\seat's 1"),
            r"'legacy'\\'seat'\''s 1'"
        );
        assert_eq!(quote_shell_arg_portable(""), "''");

        for &raw in &cases {
            let quoted = quote_shell_arg_portable(raw);
            assert_eq!(
                eval_fish_token(&quoted),
                raw,
                "fish lexer mismatch for {raw:?}"
            );

            #[cfg(unix)]
            for shell in ["sh", "bash", "zsh", "fish"] {
                let script = format!("printf '%s' {quoted}");
                match std::process::Command::new(shell)
                    .args(["-c", &script])
                    .output()
                {
                    Ok(out) => {
                        assert!(
                            out.status.success(),
                            "{shell} failed on {quoted}: {}",
                            String::from_utf8_lossy(&out.stderr)
                        );
                        assert_eq!(
                            String::from_utf8_lossy(&out.stdout),
                            raw,
                            "{shell} round-trip failed for {raw:?} -> {quoted}"
                        );
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
                    Err(e) => panic!("failed to run {shell}: {e}"),
                }
            }
        }
    }

    #[test]
    fn format_agy_select_hint_emits_ready_command_and_ordering_reminder() {
        let simple = format_agy_select_hint(Some("test-agy2"));
        let lines: Vec<&str> = simple.lines().collect();
        assert_eq!(lines.len(), 2);
        assert_eq!(
            lines[0],
            "Select an agy account with: pdd agy --account test-agy2"
        );
        assert!(lines[1].contains("--account"));
        assert!(lines[1].contains("--conversation=ID"));
        assert!(!simple.contains("pdd-agy"));

        let quoted = format_agy_select_hint(Some(r"legacy\seat's 1"));
        assert!(quoted
            .starts_with(r"Select an agy account with: pdd agy --account 'legacy'\\'seat'\''s 1'"));
        assert!(quoted.contains("--conversation=ID"));

        let generic = format_agy_select_hint(None);
        assert!(generic.starts_with("Select an agy account with: pdd agy --account LABEL\n"));
    }
}

//! Quota/table formatting, account display state, JWT decoding, and label helpers
//! matching `src/accounts/cli-format.mjs`.

use crate::cloud::classify::{is_local_reauth_unresolved, is_reauth_required_account};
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

pub fn format_refresh_column(
    acc: &Value,
    active_entry: Option<&Map<String, Value>>,
    now_ms: i64,
) -> String {
    let state = account_display_state(acc, active_entry, None);
    if state == "reauth_required" {
        return "reauth required".to_string();
    }
    let acc_id = acc.get("account_id").and_then(Value::as_str);
    let is_same_active = active_entry
        .and_then(|a| a.get("account_id").and_then(Value::as_str))
        .is_some_and(|aid| Some(aid) == acc_id);

    let last_refresh = acc
        .get("last_refresh_at")
        .or_else(|| acc.get("refreshed_at"))
        .and_then(Value::as_str)
        .or_else(|| {
            is_same_active
                .then(|| {
                    active_entry.and_then(|a| a.get("last_refresh_at").and_then(Value::as_str))
                })
                .flatten()
        });
    let expires_at = acc
        .get("access_token_expires_at")
        .and_then(Value::as_str)
        .or_else(|| {
            is_same_active
                .then(|| {
                    active_entry.and_then(|a| {
                        a.get("access_token_expires_at")
                            .or_else(|| a.get("expires_at"))
                            .and_then(Value::as_str)
                    })
                })
                .flatten()
        });

    let ref_short = format_short_reset(last_refresh);
    let exp_short = format_short_reset(expires_at);
    let exp_ms = expires_at.and_then(parse_iso_to_epoch_ms);
    let exp_part = if exp_short.is_empty() {
        String::new()
    } else if exp_ms.is_some_and(|ms| ms <= now_ms) {
        format!("expired {exp_short}")
    } else {
        format!("exp {exp_short}")
    };

    if !ref_short.is_empty() && !exp_part.is_empty() {
        format!("refreshed {ref_short} ({exp_part})")
    } else if !ref_short.is_empty() {
        format!("refreshed {ref_short}")
    } else if !exp_part.is_empty() {
        exp_part
    } else {
        "-".to_string()
    }
}

pub fn render_accounts_table(
    accounts: &[Value],
    pending_invites: &[Value],
    active_by_provider: &Map<String, Value>,
    now_ms: i64,
) -> String {
    let mut lines = Vec::new();
    let mut reauth_accounts: Vec<&Value> = Vec::new();

    if accounts.is_empty() {
        lines.push(
            "No Cloud accounts enrolled. Run pdd accounts add or pdd accounts import.".to_string(),
        );
    } else {
        let mut rows: Vec<[String; 8]> = Vec::with_capacity(accounts.len());
        for acc in accounts {
            let provider = acc.get("provider").and_then(Value::as_str).unwrap_or("-");
            let active_entry = active_by_provider.get(provider).and_then(Value::as_object);
            let acc_id = acc.get("account_id").and_then(Value::as_str);
            let is_active = acc_id.is_some()
                && active_entry.and_then(|a| a.get("account_id").and_then(Value::as_str)) == acc_id;
            let is_shared_borrower = match acc.get("is_owner").and_then(Value::as_bool) {
                Some(owner) => !owner,
                None => acc.get("shared").and_then(Value::as_bool) == Some(true),
            };
            let owner_suffix = acc
                .get("owner_login")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
                .map(|o| format!(" ({o})"))
                .unwrap_or_default();
            let access = if is_shared_borrower {
                format!("shared{owner_suffix}")
            } else {
                format!("owner{owner_suffix}")
            };
            let disp_state = account_display_state(acc, active_entry, None);
            if disp_state == "reauth_required" {
                reauth_accounts.push(acc);
            }
            let label = acc
                .get("label")
                .and_then(Value::as_str)
                .or(acc_id)
                .unwrap_or("-");
            rows.push([
                if is_active { "*" } else { " " }.to_string(),
                label.to_string(),
                provider.to_string(),
                access,
                format_window(
                    acc.get("five_hour_used_percent").and_then(Value::as_f64),
                    acc.get("five_hour_reset_at").and_then(Value::as_str),
                ),
                format_window(
                    acc.get("weekly_used_percent").and_then(Value::as_f64),
                    acc.get("weekly_reset_at").and_then(Value::as_str),
                ),
                disp_state,
                format_refresh_column(acc, active_entry, now_ms),
            ]);
        }

        let headers = [
            " ", "LABEL", "PROVIDER", "ACCESS", "5H", "7D", "STATE", "REFRESH",
        ];
        let mut widths = [0usize; 8];
        for col in 0..8 {
            widths[col] = headers[col].len();
            for row in &rows {
                widths[col] = widths[col].max(row[col].len());
            }
        }
        let format_row = |cols: &[&str; 8]| -> String {
            let mut parts = Vec::with_capacity(8);
            for (col, val) in cols.iter().enumerate() {
                if col == 7 {
                    parts.push((*val).to_string());
                } else {
                    parts.push(format!("{val:<width$}", width = widths[col]));
                }
            }
            parts.join("  ").trim_end().to_string()
        };
        lines.push(format_row(&headers));
        for row in &rows {
            let refs = [
                row[0].as_str(),
                row[1].as_str(),
                row[2].as_str(),
                row[3].as_str(),
                row[4].as_str(),
                row[5].as_str(),
                row[6].as_str(),
                row[7].as_str(),
            ];
            lines.push(format_row(&refs));
        }

        if !reauth_accounts.is_empty() {
            lines.push(String::new());
            for acc in reauth_accounts {
                let lbl = acc
                    .get("label")
                    .or_else(|| acc.get("account_id"))
                    .and_then(Value::as_str)
                    .unwrap_or("account");
                let prov = acc
                    .get("provider")
                    .and_then(Value::as_str)
                    .unwrap_or("codex");
                lines.push(format!(
                    "Re-authentication required for \"{lbl}\": run pdd accounts add --provider {prov} --label {lbl}"
                ));
            }
        }
    }

    let listed_ids: BTreeSet<&str> = accounts
        .iter()
        .filter_map(|a| a.get("account_id").and_then(Value::as_str))
        .collect();
    let visible_invites: Vec<&Value> = pending_invites
        .iter()
        .filter(|inv| {
            inv.get("account_id")
                .and_then(Value::as_str)
                .is_none_or(|id| !listed_ids.contains(id))
        })
        .collect();
    if !visible_invites.is_empty() {
        lines.push(String::new());
        lines.push("Pending share invites:".to_string());
        for inv in visible_invites {
            let inv_id = inv.get("invite_id").and_then(Value::as_str).unwrap_or("-");
            let lbl = inv.get("label").and_then(Value::as_str).unwrap_or("-");
            let prov = inv.get("provider").and_then(Value::as_str).unwrap_or("-");
            let owner = inv
                .get("owner_login")
                .and_then(Value::as_str)
                .unwrap_or("unknown");
            lines.push(format!(
                "  {inv_id}  {lbl}  {prov}  from {owner}  (accept: pdd accounts accept {inv_id})"
            ));
        }
    }
    lines.join("\n")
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

pub fn extract_codex_email(auth_json: &Value) -> String {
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
    payload
        .as_ref()
        .and_then(|p| p.get("email").and_then(Value::as_str))
        .map(str::trim)
        .unwrap_or("")
        .to_string()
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

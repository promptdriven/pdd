// Prompt: prompts/cli/accounts-cli.prompt.md

//! Read-only Codex and Claude reset-credit normalization, billing health, 24h/3h/45m expiry alerts,
//! and advisory-only next-reset optimizer math (zero network calls, zero spend risk),
//! matching `src/accounts/reset-advisory.mjs`.

use super::format::{
    compute_left_percent, format_human_duration, format_local_timestamp, sanitize_status_text,
};
use crate::core::types::{iso_from_epoch_ms, parse_iso_to_epoch_ms};
use regex::Regex;
use serde_json::{json, Map, Value};
use std::cmp::Ordering;
use std::sync::OnceLock;

pub const RESET_EXPIRY_CRITICAL_45M_MS: i64 = 45 * 60 * 1000;
pub const RESET_EXPIRY_URGENT_3H_MS: i64 = 3 * 60 * 60 * 1000;
pub const RESET_EXPIRY_WARNING_24H_MS: i64 = 24 * 60 * 60 * 1000;
const NATURAL_RESET_SOON_MS: i64 = 2 * 60 * 60 * 1000;

#[derive(Debug, Clone, PartialEq)]
pub struct AccountResetCredits {
    known: bool,
    available_count: Option<i64>,
    earliest_expires_at: Option<String>,
    earliest_expires_in_ms: Option<i64>,
    earliest_expires_in: Option<String>,
    credits: Vec<Value>,
    now_ms: i64,
}

impl AccountResetCredits {
    pub fn known(&self) -> bool {
        self.known
    }

    pub fn available_count(&self) -> Option<i64> {
        self.available_count
    }

    pub fn earliest_expires_at(&self) -> Option<&str> {
        self.earliest_expires_at.as_deref()
    }

    pub fn earliest_expires_in_ms(&self) -> Option<i64> {
        self.earliest_expires_in_ms
    }

    pub fn earliest_expires_in(&self) -> Option<&str> {
        self.earliest_expires_in.as_deref()
    }

    pub fn credits(&self) -> &[Value] {
        &self.credits
    }

    pub fn format_countdown(&self) -> String {
        if !self.known {
            return String::new();
        }
        let count = self.available_count.unwrap_or(0);
        let count_label = format!("{count} left");
        let Some(ref exp_at) = self.earliest_expires_at else {
            return count_label;
        };
        if count <= 0 {
            return count_label;
        }
        let local_ts = format_local_timestamp(Some(exp_at), self.now_ms);
        let in_text = self.earliest_expires_in.as_deref().unwrap_or("");
        if !in_text.is_empty() && !local_ts.is_empty() {
            format!("{count_label} (earliest expires in {in_text}, {local_ts})")
        } else if !in_text.is_empty() {
            format!("{count_label} (earliest expires in {in_text})")
        } else if !local_ts.is_empty() {
            format!("{count_label} (earliest expires {local_ts})")
        } else {
            count_label
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AccountBillingStatus {
    known: bool,
    plan: Option<String>,
    status: Option<String>,
    has_issue: bool,
    detail: Option<String>,
}

impl AccountBillingStatus {
    pub(crate) fn from_issue_item(item: &Value) -> Self {
        Self {
            known: true,
            plan: item.get("plan").and_then(Value::as_str).map(String::from),
            status: item.get("status").and_then(Value::as_str).map(String::from),
            has_issue: true,
            detail: item.get("detail").and_then(Value::as_str).map(String::from),
        }
    }

    pub fn known(&self) -> bool {
        self.known
    }

    pub fn plan(&self) -> Option<&str> {
        self.plan.as_deref()
    }

    pub fn status(&self) -> Option<&str> {
        self.status.as_deref()
    }

    pub fn has_issue(&self) -> bool {
        self.has_issue
    }

    pub fn detail(&self) -> Option<&str> {
        self.detail.as_deref()
    }

    pub fn format_line(&self) -> String {
        if !self.known {
            return String::new();
        }
        let status_part = self.status.as_deref().unwrap_or("issue");
        let plan_part = self
            .plan
            .as_deref()
            .filter(|s| !s.is_empty())
            .map(|p| format!(" ({p})"))
            .unwrap_or_default();
        let detail_part = self
            .detail
            .as_deref()
            .filter(|s| !s.is_empty())
            .map(|d| format!(" — {d}"))
            .unwrap_or_default();
        format!("{status_part}{plan_part}{detail_part}")
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct ResetStatusSummary {
    has_any_reset_data: bool,
    total_available: i64,
    reset_accounts: Vec<Value>,
    billing_issues: Vec<Value>,
    expiry_alerts: Vec<Value>,
    recommended_next_reset: Option<Value>,
}

impl ResetStatusSummary {
    pub fn has_any_reset_data(&self) -> bool {
        self.has_any_reset_data
    }

    pub fn reset_accounts(&self) -> &[Value] {
        &self.reset_accounts
    }

    pub fn billing_issues(&self) -> &[Value] {
        &self.billing_issues
    }

    pub fn expiry_alerts(&self) -> &[Value] {
        &self.expiry_alerts
    }

    pub fn recommended_next_reset(&self) -> Option<&Value> {
        self.recommended_next_reset.as_ref()
    }

    pub fn to_reset_credits_json(&self) -> Value {
        json!({
            "total_available": self.total_available,
            "accounts": self.reset_accounts,
        })
    }
}

fn parse_timestamp_ms(raw: Option<&Value>) -> Option<i64> {
    let val = raw?;
    if let Some(num) = val.as_f64().filter(|n| n.is_finite() && *n > 0.0) {
        return Some(if num < 1e11 {
            (num * 1000.0).round() as i64
        } else {
            num.round() as i64
        });
    }
    if let Some(s) = val.as_str() {
        let trimmed = s.trim();
        if trimmed.is_empty() {
            return None;
        }
        static NUM_RE: OnceLock<Regex> = OnceLock::new();
        let re = NUM_RE.get_or_init(|| Regex::new(r"^\d+(?:\.\d+)?$").expect("re"));
        if re.is_match(trimmed) {
            let num = trimmed.parse::<f64>().ok()?;
            if num.is_finite() && num > 0.0 {
                return Some(if num < 1e11 {
                    (num * 1000.0).round() as i64
                } else {
                    num.round() as i64
                });
            }
            return None;
        }
        return parse_iso_to_epoch_ms(trimmed);
    }
    None
}

fn parse_non_neg_int(raw: Option<&Value>) -> Option<i64> {
    let val = raw?;
    if let Some(i) = val.as_i64().filter(|n| *n >= 0) {
        return Some(i);
    }
    if let Some(u) = val.as_u64() {
        return i64::try_from(u).ok();
    }
    if let Some(f) = val.as_f64().filter(|n| n.is_finite() && *n >= 0.0) {
        return Some(f.floor() as i64);
    }
    if let Some(s) = val.as_str() {
        let trimmed = s.trim();
        if !trimmed.is_empty() && trimmed.bytes().all(|b| b.is_ascii_digit()) {
            return trimmed.parse::<i64>().ok();
        }
    }
    None
}

fn clamp_used_percent(raw: Option<&Value>) -> Option<i64> {
    let num = raw?.as_f64().filter(|n| n.is_finite())?;
    Some(num.round().clamp(0.0, 100.0) as i64)
}

fn clean_opt_text(raw: Option<&Value>) -> Option<String> {
    let s = raw?.as_str()?.trim();
    if s.is_empty() {
        return None;
    }
    let clean = sanitize_status_text(Some(s));
    if clean.is_empty() {
        None
    } else {
        Some(clean)
    }
}

fn sanitize_credit_entry(raw: &Value, now_ms: i64) -> Option<(Option<i64>, Value)> {
    let obj = raw.as_object()?;
    let raw_status = clean_opt_text(obj.get("status"))
        .map(|s| s.to_ascii_lowercase())
        .unwrap_or_else(|| "available".to_string());
    if raw_status != "available" {
        return None;
    }
    if obj.get("is_supported_by_plan").and_then(Value::as_bool) == Some(false) {
        return None;
    }
    if obj.get("paused").and_then(Value::as_bool) == Some(true) {
        return None;
    }
    let resets_left = if let Some(raw_left) = obj.get("resets_left").filter(|v| !v.is_null()) {
        let count = parse_non_neg_int(Some(raw_left))?;
        if count <= 0 {
            return None;
        }
        Some(count)
    } else {
        None
    };
    if parse_timestamp_ms(obj.get("starts_at")).is_some_and(|ms| ms > now_ms)
        || parse_timestamp_ms(obj.get("granted_at")).is_some_and(|ms| ms > now_ms)
    {
        return None;
    }

    let exp_ms = parse_timestamp_ms(
        obj.get("expires_at")
            .or_else(|| obj.get("ends_at"))
            .or_else(|| obj.get("expiry_at"))
            .or_else(|| obj.get("expiration_at")),
    );
    if exp_ms.is_some_and(|ms| ms <= now_ms) {
        return None;
    }

    let id = clean_opt_text(obj.get("id"));
    let title = clean_opt_text(obj.get("title").or_else(|| obj.get("label")));
    let reset_type = clean_opt_text(obj.get("reset_type"));
    let expires_in_ms = exp_ms.map(|ms| (ms - now_ms).max(0));

    let mut entry = Map::new();
    entry.insert(
        "id".to_string(),
        id.map(Value::String).unwrap_or(Value::Null),
    );
    entry.insert(
        "expires_at".to_string(),
        exp_ms
            .map(|ms| Value::String(iso_from_epoch_ms(ms)))
            .unwrap_or(Value::Null),
    );
    entry.insert(
        "expires_in_ms".to_string(),
        expires_in_ms.map(Value::from).unwrap_or(Value::Null),
    );
    entry.insert(
        "expires_in".to_string(),
        expires_in_ms
            .map(|ms| Value::String(format_human_duration(ms)))
            .unwrap_or(Value::Null),
    );
    entry.insert("status".to_string(), Value::String("available".to_string()));
    if let Some(t) = title {
        entry.insert("title".to_string(), Value::String(t));
    }
    if let Some(rt) = reset_type {
        entry.insert("reset_type".to_string(), Value::String(rt));
    }
    if let Some(left) = resets_left {
        entry.insert("resets_left".to_string(), Value::from(left));
    }
    for bool_key in ["gives_back_weekly", "usable_now", "use_requires_limit"] {
        if let Some(b) = obj.get(bool_key).and_then(Value::as_bool) {
            entry.insert(bool_key.to_string(), Value::Bool(b));
        }
    }
    if let Some(raw_clears) = obj.get("clears") {
        if let Some(s) = clean_opt_text(Some(raw_clears)) {
            entry.insert("clears".to_string(), Value::String(s));
        } else if let Some(arr) = raw_clears.as_array() {
            let items: Vec<Value> = arr
                .iter()
                .filter_map(|v| clean_opt_text(Some(v)).map(Value::String))
                .collect();
            if !items.is_empty() {
                entry.insert("clears".to_string(), Value::Array(items));
            }
        }
    }

    Some((exp_ms, Value::Object(entry)))
}

fn unknown_reset_credits() -> AccountResetCredits {
    AccountResetCredits {
        known: false,
        available_count: None,
        earliest_expires_at: None,
        earliest_expires_in_ms: None,
        earliest_expires_in: None,
        credits: Vec::new(),
        now_ms: 0,
    }
}

pub fn extract_account_reset_credits(account: &Value, now_ms: i64) -> AccountResetCredits {
    let Some(obj) = account.as_object() else {
        return unknown_reset_credits();
    };

    let rc_obj = obj.get("reset_credits").and_then(Value::as_object);
    let rl_obj = obj
        .get("rate_limit_reset_credits")
        .and_then(Value::as_object);
    let raw_list = obj
        .get("reset_credits")
        .and_then(Value::as_array)
        .or_else(|| rc_obj.and_then(|rc| rc.get("credits").and_then(Value::as_array)))
        .or_else(|| rl_obj.and_then(|rl| rl.get("credits").and_then(Value::as_array)));

    let explicit_count = [
        rc_obj.and_then(|rc| rc.get("available_count")),
        rc_obj.and_then(|rc| rc.get("count")),
        obj.get("reset_credits_available"),
        obj.get("reset_credits_count"),
        rl_obj.and_then(|rl| rl.get("available_count")),
        rl_obj.and_then(|rl| rl.get("applicable_available_count")),
    ]
    .into_iter()
    .find_map(parse_non_neg_int);

    let flat_expiry_raw = [
        rc_obj.and_then(|rc| rc.get("earliest_expires_at")),
        rc_obj.and_then(|rc| rc.get("next_expires_at")),
        rc_obj.and_then(|rc| rc.get("expires_at")),
        obj.get("earliest_reset_credit_expires_at"),
        obj.get("next_reset_credit_expires_at"),
        obj.get("reset_credit_expires_at"),
        rl_obj.and_then(|rl| rl.get("next_expires_at")),
        rl_obj.and_then(|rl| rl.get("expires_at")),
    ]
    .into_iter()
    .flatten()
    .find(|v| !v.is_null());
    let flat_exp_ms = parse_timestamp_ms(flat_expiry_raw);

    let has_any_field = raw_list.is_some()
        || explicit_count.is_some()
        || flat_expiry_raw.is_some()
        || rc_obj.is_some()
        || rl_obj.is_some();

    if !has_any_field {
        return unknown_reset_credits();
    }

    if let Some(list) = raw_list {
        let mut cleaned: Vec<(Option<i64>, Value)> = list
            .iter()
            .filter_map(|entry| sanitize_credit_entry(entry, now_ms))
            .collect();
        cleaned.sort_by(|a, b| {
            let a_has = i32::from(a.0.is_none());
            let b_has = i32::from(b.0.is_none());
            if a_has != b_has {
                return a_has.cmp(&b_has);
            }
            if let (Some(ams), Some(bms)) = (a.0, b.0) {
                if ams != bms {
                    return ams.cmp(&bms);
                }
            }
            let aid = a.1.get("id").and_then(Value::as_str).unwrap_or("");
            let bid = b.1.get("id").and_then(Value::as_str).unwrap_or("");
            aid.cmp(bid)
        });

        let credits: Vec<Value> = cleaned.into_iter().map(|(_, v)| v).collect();
        let earliest = credits
            .iter()
            .find(|c| c.get("expires_at").and_then(Value::as_str).is_some());
        let earliest_exp_at = earliest
            .and_then(|c| {
                c.get("expires_at")
                    .and_then(Value::as_str)
                    .map(String::from)
            })
            .or_else(|| {
                if !credits.is_empty() {
                    flat_exp_ms.filter(|ms| *ms > now_ms).map(iso_from_epoch_ms)
                } else {
                    None
                }
            });
        let earliest_in_ms = earliest
            .and_then(|c| c.get("expires_in_ms").and_then(Value::as_i64))
            .or_else(|| {
                earliest_exp_at
                    .as_deref()
                    .and_then(parse_iso_to_epoch_ms)
                    .map(|ms| (ms - now_ms).max(0))
            });
        let earliest_in = earliest_in_ms.map(format_human_duration);

        let total_count: i64 = credits
            .iter()
            .map(|c| {
                c.get("resets_left")
                    .and_then(Value::as_i64)
                    .filter(|n| *n > 0)
                    .unwrap_or(1)
            })
            .sum();

        return AccountResetCredits {
            known: true,
            available_count: Some(total_count),
            earliest_expires_at: earliest_exp_at,
            earliest_expires_in_ms: earliest_in_ms,
            earliest_expires_in: earliest_in,
            credits,
            now_ms,
        };
    }

    let mut count = explicit_count.unwrap_or_else(|| {
        if flat_exp_ms.is_some_and(|ms| ms > now_ms) {
            1
        } else {
            0
        }
    });
    let mut earliest_exp_at = None;
    let mut earliest_in_ms = None;
    if let Some(ms) = flat_exp_ms {
        if ms > now_ms && count > 0 {
            earliest_exp_at = Some(iso_from_epoch_ms(ms));
            earliest_in_ms = Some((ms - now_ms).max(0));
        } else if ms <= now_ms && count == 1 {
            count = 0;
        }
    }

    AccountResetCredits {
        known: true,
        available_count: Some(count),
        earliest_expires_at: earliest_exp_at,
        earliest_expires_in_ms: earliest_in_ms,
        earliest_expires_in: earliest_in_ms.map(format_human_duration),
        credits: Vec::new(),
        now_ms,
    }
}

pub fn extract_account_billing_status(account: &Value) -> AccountBillingStatus {
    let Some(obj) = account.as_object() else {
        return AccountBillingStatus {
            known: false,
            plan: None,
            status: None,
            has_issue: false,
            detail: None,
        };
    };

    let billing_obj = obj.get("billing").and_then(Value::as_object);
    let plan = [
        obj.get("plan"),
        obj.get("plan_type"),
        billing_obj.and_then(|b| b.get("plan")),
        billing_obj.and_then(|b| b.get("plan_type")),
    ]
    .into_iter()
    .find_map(clean_opt_text)
    .map(|s| s.to_ascii_lowercase());

    let clean_raw_status = [
        billing_obj.and_then(|b| b.get("payment_status")),
        billing_obj.and_then(|b| b.get("status")),
        obj.get("payment_status"),
        obj.get("billing_status"),
        obj.get("subscription_status"),
    ]
    .into_iter()
    .find_map(clean_opt_text)
    .map(|s| s.to_ascii_lowercase())
    .unwrap_or_default();

    let flag_payment_failed = obj.get("payment_failed").and_then(Value::as_bool) == Some(true)
        || billing_obj.and_then(|b| b.get("payment_failed").and_then(Value::as_bool)) == Some(true);
    let flag_past_due = obj.get("past_due").and_then(Value::as_bool) == Some(true)
        || billing_obj.and_then(|b| b.get("past_due").and_then(Value::as_bool)) == Some(true);
    let flag_unpaid = obj.get("unpaid").and_then(Value::as_bool) == Some(true)
        || billing_obj.and_then(|b| b.get("unpaid").and_then(Value::as_bool)) == Some(true);
    let flag_billing_issue = obj.get("billing_issue").and_then(Value::as_bool) == Some(true)
        || billing_obj.and_then(|b| b.get("has_issue").and_then(Value::as_bool)) == Some(true)
        || billing_obj.and_then(|b| b.get("billing_issue").and_then(Value::as_bool)) == Some(true);

    let detail = [
        billing_obj.and_then(|b| b.get("detail")),
        billing_obj.and_then(|b| b.get("message")),
        billing_obj.and_then(|b| b.get("issue")),
        obj.get("billing_issue_message"),
        obj.get("payment_error"),
    ]
    .into_iter()
    .find_map(clean_opt_text);

    static FAILED_RE: OnceLock<Regex> = OnceLock::new();
    static PAST_DUE_RE: OnceLock<Regex> = OnceLock::new();
    static UNPAID_RE: OnceLock<Regex> = OnceLock::new();
    static CANCELED_RE: OnceLock<Regex> = OnceLock::new();
    static ISSUE_RE: OnceLock<Regex> = OnceLock::new();
    static ACTIVE_RE: OnceLock<Regex> = OnceLock::new();

    let failed_re = FAILED_RE.get_or_init(|| {
        Regex::new(
            r"(?i)(?:payment[_ -]?failed|card[_ -]?declined|declined|billing[_ -]?failed|^failed$)",
        )
        .expect("re")
    });
    let past_due_re = PAST_DUE_RE.get_or_init(|| {
        Regex::new(r"(?i)(?:past[_ -]?due|overdue|delinquent|grace[_ -]?period)").expect("re")
    });
    let unpaid_re = UNPAID_RE
        .get_or_init(|| Regex::new(r"(?i)(?:unpaid|incomplete(?:_expired)?)").expect("re"));
    let canceled_re = CANCELED_RE.get_or_init(|| {
        Regex::new(r"(?i)(?:cancel(?:ed|led)|expired|suspended|disabled|deactivated)").expect("re")
    });
    let issue_re = ISSUE_RE.get_or_init(|| {
        Regex::new(r"(?i)(?:issue|error|action[_ -]?required|invalid|blocked|problem)").expect("re")
    });
    let active_re = ACTIVE_RE.get_or_init(|| {
        Regex::new(r"(?i)^(?:active|ok|paid|healthy|trialing|current|good[_ -]?standing)$")
            .expect("re")
    });

    let (status, has_issue) = if flag_payment_failed || failed_re.is_match(&clean_raw_status) {
        (Some("payment_failed".to_string()), true)
    } else if flag_past_due || past_due_re.is_match(&clean_raw_status) {
        (Some("past_due".to_string()), true)
    } else if flag_unpaid || unpaid_re.is_match(&clean_raw_status) {
        (Some("unpaid".to_string()), true)
    } else if canceled_re.is_match(&clean_raw_status) {
        (Some("canceled".to_string()), true)
    } else if flag_billing_issue || issue_re.is_match(&clean_raw_status) {
        (Some("issue".to_string()), true)
    } else if active_re.is_match(&clean_raw_status) {
        (Some("active".to_string()), false)
    } else if !clean_raw_status.is_empty() {
        (Some(clean_raw_status), false)
    } else {
        (None, false)
    };

    let effective_detail = if has_issue { detail } else { None };
    let known = status.is_some() || has_issue;
    AccountBillingStatus {
        known,
        plan,
        status,
        has_issue,
        detail: effective_detail,
    }
}

fn is_account_resettable_now(account: &Value, state: &str) -> bool {
    let five_h_used = clamp_used_percent(account.get("five_hour_used_percent"));
    let weekly_used = clamp_used_percent(account.get("weekly_used_percent"));
    state == "cooling"
        || five_h_used.is_some_and(|v| v >= 100)
        || weekly_used.is_some_and(|v| v >= 100)
}

fn classify_expiry_tier(expires_in_ms: Option<i64>) -> Option<(&'static str, &'static str)> {
    let ms = expires_in_ms.filter(|v| *v > 0)?;
    if ms <= RESET_EXPIRY_CRITICAL_45M_MS {
        return Some(("45m", "critical"));
    }
    if ms <= RESET_EXPIRY_URGENT_3H_MS {
        return Some(("3h", "urgent"));
    }
    if ms <= RESET_EXPIRY_WARNING_24H_MS {
        return Some(("24h", "warning"));
    }
    None
}

fn clean_state(acc: &Value) -> String {
    let raw = acc.get("state").and_then(Value::as_str).unwrap_or("ready");
    let clean = sanitize_status_text(Some(raw)).to_ascii_lowercase();
    if clean.is_empty() {
        "ready".to_string()
    } else {
        clean
    }
}

fn clean_label(acc: &Value) -> String {
    let raw = acc
        .get("label")
        .and_then(Value::as_str)
        .or_else(|| acc.get("account_id").and_then(Value::as_str))
        .unwrap_or("-");
    let clean = sanitize_status_text(Some(raw));
    if clean.is_empty() {
        "-".to_string()
    } else {
        clean
    }
}

fn clean_provider(acc: &Value) -> String {
    let raw = acc
        .get("provider")
        .and_then(Value::as_str)
        .unwrap_or("codex");
    let clean = sanitize_status_text(Some(raw));
    if clean.is_empty() {
        "codex".to_string()
    } else {
        clean
    }
}

pub fn evaluate_reset_expiry_alerts(accounts: &[Value], now_ms: i64) -> Vec<Value> {
    let mut alerts: Vec<(i64, String, Value)> = Vec::new();

    for acc in accounts {
        if !acc.is_object() {
            continue;
        }
        let state = clean_state(acc);
        if state == "removed" {
            continue;
        }
        let credits = extract_account_reset_credits(acc, now_ms);
        let available_count = credits.available_count.unwrap_or(0);
        if !credits.known || available_count <= 0 {
            continue;
        }
        let Some((tier, severity)) = classify_expiry_tier(credits.earliest_expires_in_ms) else {
            continue;
        };
        let Some(expires_in_ms) = credits.earliest_expires_in_ms else {
            continue;
        };

        let billing = extract_account_billing_status(acc);
        let label = clean_label(acc);
        let provider = clean_provider(acc);
        let resettable_now = is_account_resettable_now(acc, &state);
        let five_h_left =
            compute_left_percent(acc.get("five_hour_used_percent").and_then(Value::as_f64));
        let weekly_left =
            compute_left_percent(acc.get("weekly_used_percent").and_then(Value::as_f64));

        let advisory = if billing.has_issue {
            format!(
                "resolve billing issue ({}) before resetting",
                billing.status.as_deref().unwrap_or("issue")
            )
        } else if state == "reauth_required" {
            format!(
                "re-authenticate before resetting: pdd accounts add --provider {provider} --label {label}"
            )
        } else if state == "paused" {
            format!("unpause before resetting: pdd accounts unpause {label}")
        } else if resettable_now {
            format!("ready to reset now: pdd accounts reset {label}")
        } else {
            format!("use down quota before expiry, then run pdd accounts reset {label}")
        };

        let credit_id = credits
            .credits
            .first()
            .and_then(|c| c.get("id").and_then(Value::as_str))
            .map(String::from);

        let item = json!({
            "account_id": acc.get("account_id").and_then(Value::as_str),
            "label": label,
            "provider": provider,
            "tier": tier,
            "severity": severity,
            "available_count": available_count,
            "credit_id": credit_id,
            "expires_at": credits.earliest_expires_at,
            "expires_in_ms": expires_in_ms,
            "expires_in": credits.earliest_expires_in,
            "five_hour_left_percent": five_h_left,
            "weekly_left_percent": weekly_left,
            "state": state,
            "billing_issue": billing.has_issue,
            "advisory": advisory,
        });
        alerts.push((expires_in_ms, label, item));
    }

    alerts.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    alerts.into_iter().map(|(_, _, item)| item).collect()
}

pub fn compute_recommended_next_reset(accounts: &[Value], now_ms: i64) -> Option<Value> {
    struct Candidate {
        score: f64,
        expiry_sort: i64,
        used_pct: i64,
        label: String,
        payload: Value,
    }

    let mut candidates: Vec<Candidate> = Vec::new();

    for acc in accounts {
        if !acc.is_object() {
            continue;
        }
        let provider = clean_provider(acc).to_ascii_lowercase();
        if !matches!(provider.as_str(), "codex" | "claude") {
            continue;
        }
        let state = clean_state(acc);
        if matches!(state.as_str(), "paused" | "removed" | "reauth_required") {
            continue;
        }

        let billing = extract_account_billing_status(acc);
        if billing.has_issue {
            continue;
        }

        let credits = extract_account_reset_credits(acc, now_ms);
        let available_count = credits.available_count.unwrap_or(0);
        if !credits.known || available_count <= 0 {
            continue;
        }
        if !credits.credits.is_empty()
            && credits
                .credits
                .iter()
                .all(|c| c.get("usable_now").and_then(Value::as_bool) == Some(false))
        {
            continue;
        }

        let five_h_used = clamp_used_percent(acc.get("five_hour_used_percent"));
        let weekly_used = clamp_used_percent(acc.get("weekly_used_percent"));
        let five_h_left =
            compute_left_percent(acc.get("five_hour_used_percent").and_then(Value::as_f64));
        let weekly_left =
            compute_left_percent(acc.get("weekly_used_percent").and_then(Value::as_f64));
        let resettable_now = is_account_resettable_now(acc, &state);
        let cooling_fallback =
            if state == "cooling" && five_h_used.is_none() && weekly_used.is_none() {
                100
            } else {
                0
            };
        let used_pct = five_h_used
            .unwrap_or(0)
            .max(weekly_used.unwrap_or(0))
            .max(cooling_fallback);

        let expiry_in_ms = credits.earliest_expires_in_ms;
        let expiry_hours = expiry_in_ms
            .map(|ms| (ms as f64) / 3_600_000.0)
            .unwrap_or(f64::INFINITY);

        let expiry_urgency = if expiry_hours <= 0.75 {
            100.0
        } else if expiry_hours <= 3.0 {
            75.0
        } else if expiry_hours <= 24.0 {
            50.0
        } else if expiry_hours.is_finite() {
            (480.0 / expiry_hours.max(12.0)).min(40.0)
        } else {
            0.0
        };

        let quota_score = (used_pct as f64) * 0.6;
        let resettable_bonus = if resettable_now { 35.0 } else { 0.0 };

        let mut natural_reset_penalty = 0.0;
        if resettable_now && expiry_hours > 24.0 {
            let limiting_reset_at = if weekly_used.is_some_and(|v| v >= 100) {
                acc.get("weekly_reset_at")
            } else if five_h_used.is_some_and(|v| v >= 100) {
                acc.get("five_hour_reset_at")
            } else {
                acc.get("weekly_reset_at")
                    .or_else(|| acc.get("five_hour_reset_at"))
            };
            if let Some(natural_reset_ms) = parse_timestamp_ms(limiting_reset_at) {
                let natural_in_ms = natural_reset_ms - now_ms;
                if natural_in_ms > 0 && natural_in_ms <= NATURAL_RESET_SOON_MS {
                    natural_reset_penalty = 25.0;
                }
            }
        }

        let score = ((expiry_urgency + quota_score + resettable_bonus - natural_reset_penalty)
            * 10.0)
            .round()
            / 10.0;
        let action = if resettable_now {
            "reset_now"
        } else if expiry_hours <= 24.0 {
            "use_down_then_reset"
        } else {
            "wait_until_exhausted"
        };

        let label = clean_label(acc);
        let remaining_min_left = if five_h_left.is_some() || weekly_left.is_some() {
            Some(five_h_left.unwrap_or(100).min(weekly_left.unwrap_or(100)))
        } else if state == "cooling" {
            Some(0)
        } else {
            None
        };
        let quota_text = match remaining_min_left {
            Some(left) => format!("{left}% left"),
            None => format!("{used_pct}% used"),
        };
        let count_text = format!(
            "{available_count} reset{}",
            if available_count == 1 { "" } else { "s" }
        );
        let exp_text = credits
            .earliest_expires_in
            .as_deref()
            .map(|e| format!(", expires in {e}"))
            .unwrap_or_default();
        let action_phrase = match action {
            "reset_now" => "exhausted and ready to reset",
            "use_down_then_reset" => "credit expiring soon — use down quota first, then reset",
            _ => "use down quota before spending a reset credit",
        };
        let credit_id = credits
            .credits
            .iter()
            .find(|c| c.get("usable_now").and_then(Value::as_bool) != Some(false))
            .or_else(|| credits.credits.first())
            .and_then(|c| c.get("id").and_then(Value::as_str))
            .map(String::from);

        let payload = json!({
            "advisory_only": true,
            "account_id": acc.get("account_id").and_then(Value::as_str),
            "label": label,
            "provider": provider,
            "action": action,
            "score": score,
            "available_count": available_count,
            "credit_id": credit_id,
            "expires_at": credits.earliest_expires_at,
            "expires_in_ms": expiry_in_ms,
            "expires_in": credits.earliest_expires_in,
            "five_hour_left_percent": five_h_left,
            "weekly_left_percent": weekly_left,
            "state": state,
            "reason": format!("{quota_text}, {count_text}{exp_text} — {action_phrase}"),
            "command": format!("pdd accounts reset {label}"),
        });

        candidates.push(Candidate {
            score,
            expiry_sort: expiry_in_ms.unwrap_or(i64::MAX),
            used_pct,
            label,
            payload,
        });
    }

    if candidates.is_empty() {
        return None;
    }

    candidates.sort_by(|a, b| {
        b.score
            .partial_cmp(&a.score)
            .unwrap_or(Ordering::Equal)
            .then_with(|| a.expiry_sort.cmp(&b.expiry_sort))
            .then_with(|| b.used_pct.cmp(&a.used_pct))
            .then_with(|| a.label.cmp(&b.label))
    });

    candidates.into_iter().next().map(|c| c.payload)
}

pub fn summarize_accounts_reset_status(accounts: &[Value], now_ms: i64) -> ResetStatusSummary {
    let mut reset_rows: Vec<(i64, String, Value)> = Vec::new();
    let mut billing_issues: Vec<Value> = Vec::new();
    let mut total_available: i64 = 0;

    for acc in accounts {
        if !acc.is_object() {
            continue;
        }
        let state = clean_state(acc);
        if state == "removed" {
            continue;
        }
        let label = clean_label(acc);
        let provider = clean_provider(acc);
        let credits = extract_account_reset_credits(acc, now_ms);
        let billing = extract_account_billing_status(acc);

        if billing.has_issue {
            billing_issues.push(json!({
                "account_id": acc.get("account_id").and_then(Value::as_str),
                "label": label,
                "provider": provider,
                "plan": billing.plan,
                "status": billing.status,
                "detail": billing.detail,
            }));
        }

        if credits.known {
            let count = credits.available_count.unwrap_or(0);
            total_available += count;
            let exp_sort = credits.earliest_expires_in_ms.unwrap_or(i64::MAX);
            reset_rows.push((
                exp_sort,
                label.clone(),
                json!({
                    "account_id": acc.get("account_id").and_then(Value::as_str),
                    "label": label,
                    "provider": provider,
                    "state": state,
                    "plan": billing.plan,
                    "billing_status": billing.status,
                    "billing_issue": billing.has_issue,
                    "available_count": count,
                    "earliest_expires_at": credits.earliest_expires_at,
                    "earliest_expires_in_ms": credits.earliest_expires_in_ms,
                    "earliest_expires_in": credits.earliest_expires_in,
                    "credits": credits.credits,
                }),
            ));
        }
    }

    reset_rows.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    let reset_accounts: Vec<Value> = reset_rows.into_iter().map(|(_, _, v)| v).collect();

    let expiry_alerts = evaluate_reset_expiry_alerts(accounts, now_ms);
    let recommended_next_reset = compute_recommended_next_reset(accounts, now_ms);
    let has_any_reset_data = !reset_accounts.is_empty() || recommended_next_reset.is_some();

    ResetStatusSummary {
        has_any_reset_data,
        total_available,
        reset_accounts,
        billing_issues,
        expiry_alerts,
        recommended_next_reset,
    }
}

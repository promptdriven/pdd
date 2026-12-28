// Prompt: prompts/cli/accounts-cli.prompt.md

//! Quota and status formatting, account display state, JWT decoding, and label helpers
//! matching `src/accounts/cli-format.mjs`.

use crate::cloud::classify::{account_reauth_recovered, is_reauth_required_account};
pub(crate) use crate::cloud::state::{account_provider_email, normalize_provider_email};
use crate::core::types::{
    base64url_decode, iso_from_epoch_ms, now_epoch_ms, parse_iso_to_epoch_ms,
};
use chrono::{DateTime, Datelike, FixedOffset, Local, Timelike};
use pdd_infra::redact::redact_secrets;
use regex::Regex;
use serde_json::{Map, Value};
use std::collections::BTreeSet;
use std::sync::OnceLock;

pub fn format_short_reset(iso: Option<&str>) -> String {
    format_local_timestamp_with_relative(iso, now_epoch_ms())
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
    local_reauth
        .and_then(|marks| marks.get(acc_id))
        .filter(|mark| mark.is_object())
        .map_or_else(
            || {
                matching_legacy_mark(active_entry, acc_id).is_some_and(|entry| {
                    !account_reauth_recovered(
                        Some(acc),
                        None,
                        &serde_json::json!({ "marked_at": entry.get("leased_at") }),
                        now_epoch_ms(),
                    )
                })
            },
            |mark| !account_reauth_recovered(Some(acc), None, mark, now_epoch_ms()),
        )
}

fn matching_legacy_mark<'a>(
    active: Option<&'a Map<String, Value>>,
    account_id: &str,
) -> Option<&'a Map<String, Value>> {
    active.filter(|entry| {
        entry.get("account_id").and_then(Value::as_str) == Some(account_id)
            && entry.get("state").and_then(Value::as_str) == Some("reauth_required")
    })
}

pub fn account_display_state(
    acc: &Value,
    active_entry: Option<&Map<String, Value>>,
    local_reauth: Option<&Map<String, Value>>,
) -> String {
    display_account_state(acc, || {
        has_unresolved_local_reauth(acc, active_entry, local_reauth)
    })
}

/// Render a snapshot after reconciliation, or a saved response that cannot resolve marks.
pub(crate) fn account_display_state_with_saved_marks(
    acc: &Value,
    active_entry: Option<&Map<String, Value>>,
    local_reauth: Option<&Map<String, Value>>,
) -> String {
    display_account_state(acc, || {
        acc["account_id"].as_str().is_some_and(|id| {
            local_reauth.is_some_and(|marks| marks.contains_key(id))
                || matching_legacy_mark(active_entry, id).is_some()
        })
    })
}

fn display_account_state(acc: &Value, locally_marked: impl FnOnce() -> bool) -> String {
    let state = acc["state"]
        .as_str()
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or("ready");
    if is_reauth_required_account(acc)
        || (matches!(state, "ready" | "cooling" | "paused") && locally_marked())
    {
        "reauth_required".to_string()
    } else {
        state.to_string()
    }
}

pub use crate::core::types::sanitize_status_text;

/// A quota check older than this is `old`.
pub const QUOTA_OLD_AFTER_MS: i64 = 15 * 60_000;
/// With no known token expiry, a sign-in renewal older than this is `old`.
pub const SIGNIN_OLD_AFTER_MS: i64 = 24 * 3_600_000;

/// How long ago Cloud last checked a seat's quota and renewed its sign-in.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SeatCheckAges {
    quota_at: Option<i64>,
    signin_at: Option<i64>,
    now_ms: i64,
    quota_old: bool,
    signin_old: bool,
}

fn account_time(acc: &Value, key: &str) -> Option<i64> {
    acc.get(key)
        .and_then(Value::as_str)
        .and_then(parse_iso_to_epoch_ms)
}

/// `45s`, `3m`, `2h`, `3d`: whole units rounded down; a future time counts as `0s`.
pub fn format_compact_age(age_ms: i64) -> String {
    let secs = age_ms.max(0) / 1000;
    match secs {
        s if s < 60 => format!("{s}s"),
        s if s < 3_600 => format!("{}m", s / 60),
        s if s < 86_400 => format!("{}h", s / 3_600),
        s => format!("{}d", s / 86_400),
    }
}

impl SeatCheckAges {
    pub fn of(acc: &Value, now_ms: i64) -> Self {
        let quota_at = if acc.get("quota_checked_at").is_some() {
            account_time(acc, "quota_checked_at")
        } else {
            account_time(acc, "quota_as_of")
        };
        let signin_at = if acc.get("signin_verified_at").is_some() {
            account_time(acc, "signin_verified_at")
        } else {
            acc.get("last_refresh_at")
                .and_then(Value::as_str)
                .filter(|s| !s.trim().is_empty())
                .or_else(|| acc.get("refreshed_at").and_then(Value::as_str))
                .and_then(parse_iso_to_epoch_ms)
        };
        let quota_old = quota_at.is_some_and(|at| now_ms - at > QUOTA_OLD_AFTER_MS);
        let signin_old =
            signin_at.is_some_and(|at| match account_time(acc, "access_token_expires_at") {
                Some(expires) => expires < now_ms,
                None => now_ms - at > SIGNIN_OLD_AFTER_MS,
            });
        Self {
            quota_at,
            signin_at,
            now_ms,
            quota_old,
            signin_old,
        }
    }

    pub fn stale(&self) -> bool {
        self.quota_old || self.signin_old
    }

    fn part(&self, name: &str, at: Option<i64>, old: bool) -> String {
        match at {
            None => format!("{name} unknown"),
            Some(at) => {
                let age = format_compact_age(self.now_ms - at);
                if old {
                    format!("{name} {age} old")
                } else {
                    format!("{name} {age}")
                }
            }
        }
    }

    /// `quota 3m · sign-in 2h`, with `old` after a part that is too old.
    pub fn text(&self) -> String {
        format!(
            "{} · {}",
            self.part("quota", self.quota_at, self.quota_old),
            self.part("sign-in", self.signin_at, self.signin_old)
        )
    }

    /// Adds `quota_checked_at`, `quota_age_seconds`, `signin_verified_at`,
    /// `signin_age_seconds` and `stale` to one JSON seat.
    pub fn insert_json_fields(&self, obj: &mut Map<String, Value>) {
        let time =
            |at: Option<i64>| at.map_or(Value::Null, |at| Value::String(iso_from_epoch_ms(at)));
        let age = |at: Option<i64>| {
            at.map_or(Value::Null, |at| {
                Value::from((self.now_ms - at).max(0) / 1000)
            })
        };
        obj.insert("quota_checked_at".into(), time(self.quota_at));
        obj.insert("quota_age_seconds".into(), age(self.quota_at));
        obj.insert("signin_verified_at".into(), time(self.signin_at));
        obj.insert("signin_age_seconds".into(), age(self.signin_at));
        obj.insert("stale".into(), Value::Bool(self.stale()));
    }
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

pub(in crate::cli) fn detect_local_tz_name() -> Option<String> {
    if let Ok(tz) = std::env::var("TZ") {
        let trimmed = tz.trim().trim_start_matches(':');
        if !trimmed.is_empty() {
            return Some(trimmed.to_string());
        }
    }
    #[cfg(unix)]
    {
        if let Ok(target) = std::fs::read_link("/etc/localtime") {
            let s = target.to_string_lossy();
            if let Some((_, zone)) = s.rsplit_once("zoneinfo/") {
                if !zone.is_empty() {
                    return Some(zone.to_string());
                }
            }
        }
    }
    None
}

pub(in crate::cli) fn tz_abbr_from_name_and_offset(
    tz_name: Option<&str>,
    offset_secs: i32,
) -> String {
    if let Some(name) = tz_name {
        let abbr = match (name, offset_secs) {
            ("UTC" | "Etc/UTC" | "Etc/GMT" | "GMT" | "Z", 0) => Some("UTC"),
            (
                "America/Los_Angeles" | "US/Pacific" | "America/Vancouver" | "America/Tijuana",
                -28_800,
            ) => Some("PST"),
            (
                "America/Los_Angeles" | "US/Pacific" | "America/Vancouver" | "America/Tijuana",
                -25_200,
            ) => Some("PDT"),
            (
                "America/Denver" | "US/Mountain" | "America/Phoenix" | "America/Edmonton",
                -25_200,
            ) => Some("MST"),
            ("America/Denver" | "US/Mountain" | "America/Edmonton", -21_600) => Some("MDT"),
            (
                "America/Chicago" | "US/Central" | "America/Mexico_City" | "America/Winnipeg",
                -21_600,
            ) => Some("CST"),
            ("America/Chicago" | "US/Central" | "America/Winnipeg", -18_000) => Some("CDT"),
            (
                "America/New_York" | "US/Eastern" | "America/Toronto" | "America/Detroit",
                -18_000,
            ) => Some("EST"),
            (
                "America/New_York" | "US/Eastern" | "America/Toronto" | "America/Detroit",
                -14_400,
            ) => Some("EDT"),
            ("America/Anchorage" | "US/Alaska", -32_400) => Some("AKST"),
            ("America/Anchorage" | "US/Alaska", -28_800) => Some("AKDT"),
            ("Pacific/Honolulu" | "US/Hawaii", -36_000) => Some("HST"),
            ("Europe/London" | "Europe/Dublin", 0) => Some("GMT"),
            ("Europe/London", 3_600) => Some("BST"),
            ("Europe/Dublin", 3_600) => Some("IST"),
            (
                "Europe/Paris" | "Europe/Berlin" | "Europe/Amsterdam" | "Europe/Madrid"
                | "Europe/Rome" | "Europe/Zurich" | "Europe/Stockholm" | "Europe/Warsaw",
                3_600,
            ) => Some("CET"),
            (
                "Europe/Paris" | "Europe/Berlin" | "Europe/Amsterdam" | "Europe/Madrid"
                | "Europe/Rome" | "Europe/Zurich" | "Europe/Stockholm" | "Europe/Warsaw",
                7_200,
            ) => Some("CEST"),
            ("Europe/Athens" | "Europe/Helsinki" | "Europe/Bucharest", 7_200) => Some("EET"),
            ("Europe/Athens" | "Europe/Helsinki" | "Europe/Bucharest", 10_800) => Some("EEST"),
            ("Asia/Tokyo", 32_400) => Some("JST"),
            ("Asia/Seoul", 32_400) => Some("KST"),
            ("Asia/Shanghai" | "Asia/Taipei", 28_800) => Some("CST"),
            ("Asia/Hong_Kong", 28_800) => Some("HKT"),
            ("Asia/Singapore", 28_800) => Some("SGT"),
            ("Asia/Kolkata" | "Asia/Calcutta", 19_800) => Some("IST"),
            ("Australia/Sydney" | "Australia/Melbourne" | "Australia/Brisbane", 36_000) => {
                Some("AEST")
            }
            ("Australia/Sydney" | "Australia/Melbourne", 39_600) => Some("AEDT"),
            ("Pacific/Auckland", 43_200) => Some("NZST"),
            ("Pacific/Auckland", 46_800) => Some("NZDT"),
            _ => None,
        };
        if let Some(a) = abbr {
            return a.to_string();
        }
    }
    if offset_secs == 0 {
        return "UTC".to_string();
    }
    let sign = if offset_secs >= 0 { '+' } else { '-' };
    let abs = offset_secs.unsigned_abs();
    let hrs = abs / 3600;
    let mins = (abs % 3600) / 60;
    if mins == 0 {
        format!("UTC{sign}{hrs}")
    } else {
        format!("UTC{sign}{hrs}:{mins:02}")
    }
}

fn local_tz_abbreviation(offset_secs: i32) -> String {
    let tz_name = detect_local_tz_name();
    tz_abbr_from_name_and_offset(tz_name.as_deref(), offset_secs)
}

fn format_datetime_parts(
    dt: &DateTime<FixedOffset>,
    now_dt: &DateTime<FixedOffset>,
    ts_ms: i64,
    now_ms: i64,
    tz_label: &str,
) -> String {
    const WEEKDAYS: [&str; 7] = ["Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun"];
    const MONTHS: [&str; 12] = [
        "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
    ];
    let wday = WEEKDAYS[dt.weekday().num_days_from_monday() as usize];
    let mon = MONTHS[(dt.month().saturating_sub(1) as usize).min(11)];
    let day = dt.day();
    let (is_pm, hour12) = dt.hour12();
    let ampm = if is_pm { "PM" } else { "AM" };
    let include_year = dt.year() != now_dt.year() && (ts_ms - now_ms).abs() > 180_i64 * 86_400_000;
    if include_year {
        format!(
            "{wday}, {mon} {day}, {} at {hour12}:{:02} {ampm} {tz_label}",
            dt.year(),
            dt.minute()
        )
    } else {
        format!(
            "{wday}, {mon} {day} at {hour12}:{:02} {ampm} {tz_label}",
            dt.minute()
        )
    }
}

/// Deterministic helper for formatting an epoch-ms timestamp with independent target and
/// reference timezone offsets (preserving accurate local calendar-year boundaries across DST).
pub fn format_human_time_with_offsets(
    ts_ms: i64,
    now_ms: i64,
    ts_offset_secs: i32,
    now_offset_secs: i32,
    tz_label: &str,
    include_relative: bool,
) -> String {
    let (Some(ts_offset), Some(now_offset)) = (
        FixedOffset::east_opt(ts_offset_secs),
        FixedOffset::east_opt(now_offset_secs),
    ) else {
        return iso_from_epoch_ms(ts_ms);
    };
    let Some(utc_dt) = DateTime::from_timestamp_millis(ts_ms) else {
        return iso_from_epoch_ms(ts_ms);
    };
    let now_utc = DateTime::from_timestamp_millis(now_ms).unwrap_or(utc_dt);
    let dt = utc_dt.with_timezone(&ts_offset);
    let now_dt = now_utc.with_timezone(&now_offset);
    let base = format_datetime_parts(&dt, &now_dt, ts_ms, now_ms, tz_label);
    if !include_relative {
        return base;
    }
    let delta = ts_ms - now_ms;
    if delta > 0 {
        format!("{base} ({} left)", format_human_duration(delta))
    } else if -delta < 60_000 {
        format!("{base} (just now)")
    } else {
        format!("{base} ({} ago)", format_human_duration(-delta))
    }
}

/// Deterministic helper for formatting an epoch-ms timestamp in a fixed timezone offset + label.
pub fn format_human_time_in_offset(
    ts_ms: i64,
    now_ms: i64,
    offset_secs: i32,
    tz_label: &str,
    include_relative: bool,
) -> String {
    format_human_time_with_offsets(
        ts_ms,
        now_ms,
        offset_secs,
        offset_secs,
        tz_label,
        include_relative,
    )
}

fn format_local_timestamp_ms_inner(ts_ms: i64, now_ms: i64, include_relative: bool) -> String {
    let Some(utc_dt) = DateTime::from_timestamp_millis(ts_ms) else {
        return iso_from_epoch_ms(ts_ms);
    };
    let now_utc = DateTime::from_timestamp_millis(now_ms).unwrap_or(utc_dt);
    let local_dt = utc_dt.with_timezone(&Local);
    let local_now_dt = now_utc.with_timezone(&Local);
    let ts_offset_secs = local_dt.offset().local_minus_utc();
    let now_offset_secs = local_now_dt.offset().local_minus_utc();
    let tz_label = local_tz_abbreviation(ts_offset_secs);
    format_human_time_with_offsets(
        ts_ms,
        now_ms,
        ts_offset_secs,
        now_offset_secs,
        &tz_label,
        include_relative,
    )
}

/// Format an epoch-ms timestamp in the user's local OS timezone (without relative suffix).
pub fn format_local_timestamp_ms(ts_ms: i64, now_ms: i64) -> String {
    format_local_timestamp_ms_inner(ts_ms, now_ms, false)
}

/// Format an epoch-ms timestamp in the user's local OS timezone with relative countdown/elapsed.
pub fn format_local_timestamp_ms_with_relative(ts_ms: i64, now_ms: i64) -> String {
    format_local_timestamp_ms_inner(ts_ms, now_ms, true)
}

/// Format an optional ISO-8601 timestamp in the user's local OS timezone (without relative suffix).
pub fn format_local_timestamp(iso: Option<&str>, now_ms: i64) -> String {
    let Some(raw) = iso.map(str::trim).filter(|s| !s.is_empty()) else {
        return String::new();
    };
    let Some(ms) = parse_iso_to_epoch_ms(raw) else {
        let clean = sanitize_status_text(Some(raw));
        let truncated: String = clean.chars().take(19).collect();
        return truncated.trim_end().to_string();
    };
    format_local_timestamp_ms(ms, now_ms)
}

/// Pre-resolved local timezone context captured at the CLI boundary so overview rendering
/// executes the same deterministic offset path in production and tests.
#[derive(Debug, Clone)]
pub struct LocalTzContext {
    pub tz_name: Option<String>,
    pub offsets_by_ms: std::collections::BTreeMap<i64, (i32, String)>,
    pub now_offset_secs: i32,
}

fn collect_iso_timestamps_from_value(value: &Value, out: &mut std::collections::BTreeSet<i64>) {
    match value {
        Value::String(s) => {
            if let Some(ms) = parse_iso_to_epoch_ms(s) {
                out.insert(ms);
            }
        }
        Value::Array(items) => {
            for item in items {
                collect_iso_timestamps_from_value(item, out);
            }
        }
        Value::Object(map) => {
            for v in map.values() {
                collect_iso_timestamps_from_value(v, out);
            }
        }
        _ => {}
    }
}

/// Resolve the local OS timezone name, reference offset at `now_ms`, and per-timestamp
/// `(offset_secs, tz_label)` offsets for every ISO-8601 timestamp in `accounts` once at the CLI
/// boundary.
pub fn resolve_local_tz_context(accounts: &[Value], now_ms: i64) -> LocalTzContext {
    let tz_name = detect_local_tz_name();
    let now_offset_secs = DateTime::from_timestamp_millis(now_ms)
        .map(|u| u.with_timezone(&Local).offset().local_minus_utc())
        .unwrap_or(0);
    let mut timestamps = std::collections::BTreeSet::new();
    for account in accounts {
        collect_iso_timestamps_from_value(account, &mut timestamps);
    }
    let mut offsets_by_ms = std::collections::BTreeMap::new();
    for ms in timestamps {
        if let Some(utc) = DateTime::from_timestamp_millis(ms) {
            let off_secs = utc.with_timezone(&Local).offset().local_minus_utc();
            let label = tz_abbr_from_name_and_offset(tz_name.as_deref(), off_secs);
            offsets_by_ms.insert(ms, (off_secs, label));
        }
    }
    LocalTzContext {
        tz_name,
        offsets_by_ms,
        now_offset_secs,
    }
}

/// Format an optional ISO-8601 timestamp using a pre-resolved timezone name and optional
/// per-timestamp `(offset_secs, tz_label)` map. When `tz_overrides_ms` contains `ms` and
/// `now_offset_override` is `Some`, no OS timezone lookup occurs; otherwise it falls back to
/// `chrono::Local`.
pub fn format_timestamp_with_tz_and_relative(
    iso: Option<&str>,
    now_ms: i64,
    tz_name: Option<&str>,
    tz_overrides_ms: Option<&std::collections::BTreeMap<i64, (i32, String)>>,
    now_offset_override: Option<i32>,
) -> String {
    let Some(raw) = iso.map(str::trim).filter(|s| !s.is_empty()) else {
        return String::new();
    };
    let Some(ms) = parse_iso_to_epoch_ms(raw) else {
        let clean = sanitize_status_text(Some(raw));
        let truncated: String = clean.chars().take(19).collect();
        return truncated.trim_end().to_string();
    };
    if let Some((ts_offset, tz_label)) = tz_overrides_ms.and_then(|m| m.get(&ms)) {
        let now_off = now_offset_override.unwrap_or(*ts_offset);
        return format_human_time_with_offsets(ms, now_ms, *ts_offset, now_off, tz_label, true);
    }
    if tz_overrides_ms.is_some() {
        if let Some(fallback_off) = now_offset_override {
            let tz_label = tz_abbr_from_name_and_offset(tz_name, fallback_off);
            return format_human_time_with_offsets(
                ms,
                now_ms,
                fallback_off,
                fallback_off,
                &tz_label,
                true,
            );
        }
    }
    let Some(utc_dt) = DateTime::from_timestamp_millis(ms) else {
        return iso_from_epoch_ms(ms);
    };
    let now_utc = DateTime::from_timestamp_millis(now_ms).unwrap_or(utc_dt);
    let local_dt = utc_dt.with_timezone(&Local);
    let local_now_dt = now_utc.with_timezone(&Local);
    let ts_offset_secs = local_dt.offset().local_minus_utc();
    let now_offset_secs =
        now_offset_override.unwrap_or_else(|| local_now_dt.offset().local_minus_utc());
    let tz_label = tz_abbr_from_name_and_offset(tz_name, ts_offset_secs);
    format_human_time_with_offsets(ms, now_ms, ts_offset_secs, now_offset_secs, &tz_label, true)
}

/// Format an optional ISO-8601 timestamp in the user's local OS timezone with relative countdown/elapsed.
pub fn format_local_timestamp_with_relative(iso: Option<&str>, now_ms: i64) -> String {
    let Some(raw) = iso.map(str::trim).filter(|s| !s.is_empty()) else {
        return String::new();
    };
    let Some(ms) = parse_iso_to_epoch_ms(raw) else {
        let clean = sanitize_status_text(Some(raw));
        let truncated: String = clean.chars().take(19).collect();
        return truncated.trim_end().to_string();
    };
    format_local_timestamp_ms_with_relative(ms, now_ms)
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

fn format_status_window(pct: Option<f64>, reset_at: Option<&str>, now_ms: i64) -> Option<String> {
    let left = compute_left_percent(pct)?;
    let reset = format_local_timestamp_with_relative(reset_at, now_ms);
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
    format_status_quota_at(
        five_hour_used,
        five_hour_reset_at,
        weekly_used,
        weekly_reset_at,
        now_epoch_ms(),
    )
}

pub fn format_status_quota_at(
    five_hour_used: Option<f64>,
    five_hour_reset_at: Option<&str>,
    weekly_used: Option<f64>,
    weekly_reset_at: Option<&str>,
    now_ms: i64,
) -> String {
    let five_h = format_status_window(five_hour_used, five_hour_reset_at, now_ms);
    let seven_d = format_status_window(weekly_used, weekly_reset_at, now_ms);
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

pub(crate) fn sanitize_enrolled_email(raw: &str) -> Option<String> {
    let normalized = normalize_provider_email(raw)?;
    let sanitized = sanitize_status_text(Some(&normalized));
    if sanitized.is_empty() || pdd_infra::redact::redact_secrets(&sanitized, &[]) != sanitized {
        return None;
    }
    Some(sanitized)
}

pub(crate) fn extract_agy_email(bundle: &Value) -> Option<String> {
    for candidate in [
        bundle.get("id_token_email").and_then(Value::as_str),
        bundle.get("provider_email").and_then(Value::as_str),
        bundle.get("email").and_then(Value::as_str),
        bundle.get("account_email").and_then(Value::as_str),
    ]
    .into_iter()
    .flatten()
    {
        if let Some(email) = sanitize_enrolled_email(candidate) {
            return Some(email);
        }
    }
    if let Some(claims) = decode_jwt_payload(
        bundle
            .pointer("/token/id_token")
            .or_else(|| bundle.get("id_token"))
            .and_then(Value::as_str),
    ) {
        if let Some(email) = claims
            .get("email")
            .and_then(Value::as_str)
            .and_then(sanitize_enrolled_email)
        {
            return Some(email);
        }
    }
    None
}

pub(crate) fn extract_account_response_email(account: &Value) -> Option<String> {
    for key in ["provider_email", "email", "account_email", "id_token_email"] {
        if let Some(email) = account
            .get(key)
            .and_then(Value::as_str)
            .and_then(sanitize_enrolled_email)
        {
            return Some(email);
        }
    }
    None
}

pub(crate) fn resolve_enrolled_email(local_email: Option<&str>, account: &Value) -> Option<String> {
    local_email
        .and_then(sanitize_enrolled_email)
        .or_else(|| extract_account_response_email(account))
}

pub(crate) fn format_enrolled_email_suffix(
    final_label: &str,
    display_email: Option<&str>,
) -> String {
    match display_email {
        Some(email) if !email.is_empty() && !final_label.eq_ignore_ascii_case(email) => {
            format!(" ({email})")
        }
        _ => String::new(),
    }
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
    /// A balance is known, but extra credits are not switched on.
    Off,
    /// Extra credits are on, but the server blocks them now (cap, floor, block).
    Blocked,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExtraCreditsDisplay {
    pub indicator: ExtraCreditsIndicator,
    pub balance: Option<String>,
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

/// Credit balance shown in the CREDITS column (`None` when the server sent none).
pub fn extract_credit_balance(account: &Value) -> Option<String> {
    let o = account.get("overage_credits").and_then(Value::as_object)?;
    if o.get("unlimited").and_then(Value::as_bool) == Some(true) {
        return Some("unlimited".to_string());
    }
    if let Some(raw) = o.get("balance") {
        if let Some(s) = raw.as_str() {
            let clean = pdd_infra::redact::redact_secrets(&sanitize_status_text(Some(s)), &[])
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
}

/// Extract extra-credits visibility metadata for an account.
/// Everyone who can see the seat sees its balance.
pub fn extract_extra_credits_display(account: &Value) -> Option<ExtraCreditsDisplay> {
    let funding_mode = account.get("funding_mode").and_then(Value::as_str);
    let overage = account.get("overage_credits").and_then(Value::as_object);
    let policy = account
        .get("paid_credits_policy")
        .or_else(|| account.get("policy"))
        .and_then(Value::as_object);

    let balance = extract_credit_balance(account);

    let flag = |key: &str| {
        overage
            .and_then(|o| o.get(key))
            .and_then(Value::as_bool)
            .unwrap_or(false)
    };
    // No credits on the account: no label, whatever the policy or funding mode says.
    let has_credits = matches!(funding_mode, Some("paid_active" | "paid_eligible"))
        || flag("enabled")
        || flag("unlimited")
        || overage
            .and_then(|o| o.get("balance"))
            .and_then(Value::as_f64)
            .is_some_and(|b| b > 0.0);
    if !has_credits {
        return None;
    }
    let policy_enabled = policy
        .and_then(|p| p.get("enabled").or_else(|| p.get("paid_credits_enabled")))
        .and_then(Value::as_bool)
        == Some(true);
    let indicator = match funding_mode {
        Some("paid_active") => ExtraCreditsIndicator::Active,
        Some("paid_eligible") => ExtraCreditsIndicator::Eligible,
        _ if !policy_enabled || !flag("enabled") => ExtraCreditsIndicator::Off,
        Some("paid_blocked") => ExtraCreditsIndicator::Blocked,
        _ if flag("active_now") => ExtraCreditsIndicator::Active,
        _ => ExtraCreditsIndicator::Eligible,
    };

    Some(ExtraCreditsDisplay { indicator, balance })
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

const MAX_REAUTH_REASON_DISPLAY_CHARS: usize = 80;
const MAX_REAUTH_FIELD_CHARS: usize = 256;

fn sanitize_reauth_field(raw: Option<&str>) -> Option<String> {
    let clean = sanitize_status_text(raw);
    let safe: String = redact_secrets(&clean, &[])
        .trim()
        .chars()
        .take(MAX_REAUTH_FIELD_CHARS)
        .collect::<String>()
        .trim_end()
        .to_string();
    (!safe.is_empty()).then_some(safe)
}

/// Extract sanitized `reauth_reason` from an account payload (`None` when absent, null, or blank).
pub fn extract_reauth_reason(account: &Value) -> Option<String> {
    sanitize_reauth_field(account.get("reauth_reason").and_then(Value::as_str))
}

/// Extract sanitized RFC 3339 `reauth_at` from an account payload verbatim
/// (`None` when absent, null, blank, or not a valid RFC 3339 timestamp).
pub fn extract_reauth_at(account: &Value) -> Option<String> {
    let safe = sanitize_reauth_field(account.get("reauth_at").and_then(Value::as_str))?;
    parse_iso_to_epoch_ms(&safe).map(|_| safe)
}

/// Extract the effective re-auth reason for human display: `reauth_reason` first,
/// falling back to owner-only `last_refresh_error` only when `owned` is true.
pub fn extract_effective_reauth_reason(account: &Value, owned: bool) -> Option<String> {
    extract_reauth_reason(account).or_else(|| {
        owned
            .then(|| {
                sanitize_reauth_field(account.get("last_refresh_error").and_then(Value::as_str))
            })
            .flatten()
    })
}

/// Normalize and sanitize server-supplied `reauth_reason` and `reauth_at` on a JSON
/// account object (preserving omission for older servers that do not send them, and
/// clearing them to `null` when `display_state != "reauth_required"`), while removing
/// owner-only `last_refresh_error` for borrowed seats.
pub fn insert_reauth_json_fields(
    obj: &mut Map<String, Value>,
    source: &Value,
    display_state: &str,
    owned: bool,
) {
    if source.get("reauth_reason").is_some() {
        let val = if display_state == "reauth_required" {
            extract_reauth_reason(source).map_or(Value::Null, Value::String)
        } else {
            Value::Null
        };
        obj.insert("reauth_reason".to_string(), val);
    }
    if source.get("reauth_at").is_some() {
        let val = if display_state == "reauth_required" {
            extract_reauth_at(source).map_or(Value::Null, Value::String)
        } else {
            Value::Null
        };
        obj.insert("reauth_at".to_string(), val);
    }
    if !owned {
        obj.remove("last_refresh_error");
    }
}

fn canonical_reauth_reason_key(raw: &str) -> String {
    let lower = sanitize_status_text(Some(raw)).trim().to_ascii_lowercase();
    for prefix in [
        "codex_oauth_",
        "agy_oauth_",
        "claude_oauth_",
        "codex_",
        "agy_",
        "claude_",
    ] {
        if let Some(rest) = lower.strip_prefix(prefix) {
            if matches!(
                rest,
                "refresh_token_reused"
                    | "refresh_token_invalidated"
                    | "refresh_token_expired"
                    | "token_revoked"
                    | "oauth_token_revoked"
                    | "invalid_grant"
                    | "oauth_not_allowed_for_organization"
                    | "oauth_org_not_allowed"
                    | "refresh_outcome_uncertain"
                    | "oauth_unauthorized"
                    | "unknown"
            ) {
                return rest.to_string();
            }
        }
    }
    lower
}

/// Convert a sanitized `reauth_reason` (or owner-only `last_refresh_error` fallback)
/// into a concise, single-line human-readable label.
pub fn humanize_reauth_reason(raw: &str) -> String {
    let Some(safe) = sanitize_reauth_field(Some(raw)) else {
        return String::new();
    };
    match canonical_reauth_reason_key(&safe).as_str() {
        "refresh_token_reused" => "refresh token reused".to_string(),
        "refresh_token_invalidated" => "refresh token invalidated".to_string(),
        "refresh_token_expired" => "refresh token expired".to_string(),
        "token_revoked" | "oauth_token_revoked" => "token revoked".to_string(),
        "invalid_grant" => "invalid grant".to_string(),
        "oauth_not_allowed_for_organization" | "oauth_org_not_allowed" => {
            "org OAuth not allowed".to_string()
        }
        "refresh_outcome_uncertain" => "refresh outcome uncertain".to_string(),
        "oauth_unauthorized" => "OAuth unauthorized".to_string(),
        "unknown" => "unknown".to_string(),
        _ => {
            let spaced = sanitize_status_text(Some(&safe.replace('_', " ")));
            let redacted = redact_secrets(&spaced, &[]);
            redacted
                .trim()
                .chars()
                .take(MAX_REAUTH_REASON_DISPLAY_CHARS)
                .collect::<String>()
                .trim_end()
                .to_string()
        }
    }
}

/// Return a crisp actionable hint for specific re-auth causes, or `None` when the
/// standard re-sign-in command is already sufficient.
pub fn reauth_reason_action_hint(raw: &str, provider: Option<&str>) -> Option<String> {
    let safe = sanitize_reauth_field(Some(raw))?;
    let prov = match provider.map(|p| p.trim().to_ascii_lowercase()).as_deref() {
        Some("claude") => "claude",
        Some("agy") => "agy",
        _ => "codex",
    };
    match canonical_reauth_reason_key(&safe).as_str() {
        "refresh_token_reused" => Some(format!(
            "Check for older pdd versions or stock {prov} logins on machines sharing this seat."
        )),
        "refresh_token_invalidated" => Some(format!(
            "The provider ended this session (common on busy Team/Business workspaces or security sign-outs); re-authenticate with pdd accounts add --provider {prov} --label <label> --replace."
        )),
        "oauth_not_allowed_for_organization" | "oauth_org_not_allowed" => {
            Some("Check organization/workspace OAuth settings.".to_string())
        }
        _ => None,
    }
}

/// Format optional `Re-auth:` / `Hint:` lines appended to `pdd accounts show` when a seat
/// requires sign-in.
pub fn format_reauth_show_lines(account: &Value, display_state: &str, owned: bool) -> String {
    if display_state != "reauth_required" {
        return String::new();
    }
    let raw_reason = extract_effective_reauth_reason(account, owned);
    let since = extract_reauth_at(account)
        .as_deref()
        .map(|iso| format_local_timestamp_with_relative(Some(iso), now_epoch_ms()))
        .filter(|s| !s.is_empty());
    let mut out = String::new();
    if let Some(raw) = raw_reason {
        let human = humanize_reauth_reason(&raw);
        if !human.is_empty() {
            match since {
                Some(ts) => out.push_str(&format!("\nRe-auth:       {human} (since {ts})")),
                None => out.push_str(&format!("\nRe-auth:       {human}")),
            }
            if let Some(hint) =
                reauth_reason_action_hint(&raw, account.get("provider").and_then(Value::as_str))
            {
                out.push_str(&format!("\nHint:          {hint}"));
            }
        } else if let Some(ts) = since {
            out.push_str(&format!("\nRe-auth since: {ts}"));
        }
    } else if let Some(ts) = since {
        out.push_str(&format!("\nRe-auth since: {ts}"));
    }
    out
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

    mod check_ages {
        use super::super::{account_display_state, format_compact_age, SeatCheckAges};
        use crate::core::types::parse_iso_to_epoch_ms;
        use serde_json::{json, Map, Value};

        fn at(iso: &str) -> i64 {
            parse_iso_to_epoch_ms(iso).unwrap()
        }

        #[test]
        fn compact_ages_round_down_and_clamp_the_future() {
            for (ms, text) in [
                (-5_000, "0s"),
                (45_999, "45s"),
                (60_000, "1m"),
                (3_599_999, "59m"),
                (7_200_000, "2h"),
                (86_399_999, "23h"),
                (3 * 86_400_000, "3d"),
            ] {
                assert_eq!(format_compact_age(ms), text, "{ms}");
            }
        }

        #[test]
        fn old_quota_and_expired_sign_in_show_ages_and_old_markers() {
            let now = at("2026-12-12T12:00:00Z");
            let seat = json!({
                "state": "cooling",
                "quota_as_of": "2026-12-12T11:40:00Z",
                "last_refresh_at": "2026-12-12T10:00:00Z",
                "access_token_expires_at": "2026-12-12T11:00:00Z",
            });
            let ages = SeatCheckAges::of(&seat, now);
            assert_eq!(ages.text(), "quota 20m old · sign-in 2h old");
            assert!(ages.stale());

            let fresh = json!({
                "quota_as_of": "2026-12-12T11:57:00Z",
                "last_refresh_at": "2026-12-12T10:00:00Z",
                "access_token_expires_at": "2026-12-12T13:00:00Z",
            });
            let ages = SeatCheckAges::of(&fresh, now);
            assert_eq!(ages.text(), "quota 3m · sign-in 2h");
            assert!(!ages.stale());

            // Exactly 15 minutes is not yet old; one second more is.
            let edge = json!({ "quota_as_of": "2026-12-12T11:45:00Z" });
            assert!(!SeatCheckAges::of(&edge, now).stale());
            let past = json!({ "quota_as_of": "2026-12-12T11:44:59Z" });
            assert_eq!(
                SeatCheckAges::of(&past, now).text(),
                "quota 15m old · sign-in unknown"
            );
        }

        #[test]
        fn sign_in_without_known_expiry_is_old_after_24_hours_and_unknown_is_never_old() {
            let now = at("2026-12-12T12:00:00Z");
            let day = json!({ "refreshed_at": "2026-12-11T12:00:00Z" });
            assert_eq!(
                SeatCheckAges::of(&day, now).text(),
                "quota unknown · sign-in 1d"
            );
            let older = json!({ "last_refresh_at": null, "refreshed_at": "2026-12-11T11:59:59Z" });
            assert_eq!(
                SeatCheckAges::of(&older, now).text(),
                "quota unknown · sign-in 1d old"
            );
            // A future token expiry keeps a 31-hour-old renewal fresh.
            let long_token = json!({
                "last_refresh_at": "2026-12-11T05:00:00Z",
                "access_token_expires_at": "2026-12-20T05:00:00Z",
            });
            assert!(!SeatCheckAges::of(&long_token, now).stale());
            let unknown = json!({
                "quota_as_of": "not a time",
                "access_token_expires_at": "2026-12-01T00:00:00Z",
            });
            let ages = SeatCheckAges::of(&unknown, now);
            assert_eq!(ages.text(), "quota unknown · sign-in unknown");
            assert!(!ages.stale());
        }

        #[test]
        fn json_fields_give_times_whole_second_ages_and_null_when_unknown() {
            let now = at("2026-12-12T12:00:00.900Z");
            let seat = json!({
                "quota_as_of": "2026-12-12T11:40:00Z",
                "last_refresh_at": "2026-12-12T11:59:00+00:00",
            });
            let mut obj = Map::new();
            SeatCheckAges::of(&seat, now).insert_json_fields(&mut obj);
            assert_eq!(
                Value::Object(obj),
                json!({
                    "quota_checked_at": "2026-12-12T11:40:00.000Z",
                    "quota_age_seconds": 1200,
                    "signin_verified_at": "2026-12-12T11:59:00.000Z",
                    "signin_age_seconds": 60,
                    "stale": true,
                })
            );
            let mut obj = Map::new();
            SeatCheckAges::of(&json!({}), now).insert_json_fields(&mut obj);
            assert_eq!(
                Value::Object(obj),
                json!({
                    "quota_checked_at": null,
                    "quota_age_seconds": null,
                    "signin_verified_at": null,
                    "signin_age_seconds": null,
                    "stale": false,
                })
            );
        }

        #[test]
        fn cloud_recovery_requires_a_newer_renewal_without_a_refresh_error() {
            let marks = Map::from_iter([(
                "seat".into(),
                json!({ "marked_at": "2026-12-12T11:30:00Z" }),
            )]);
            let older = "2026-12-12T10:00:00Z";
            let newer = "2026-12-12T11:45:00Z";
            for (renewal, quota, error, expected) in [
                (older, newer, Value::Null, "reauth_required"),
                (newer, older, Value::Null, "cooling"),
                (newer, older, json!(" "), "cooling"),
                (
                    older,
                    "2026-12-12T11:30:00Z",
                    Value::Null,
                    "reauth_required",
                ),
                (older, "unknown", Value::Null, "reauth_required"),
                (newer, newer, json!("refresh_timeout"), "reauth_required"),
                (
                    newer,
                    newer,
                    json!("agy_oauth_invalid_grant"),
                    "reauth_required",
                ),
            ] {
                let account = json!({
                    "account_id": "seat", "state": "cooling", "last_refresh_at": renewal,
                    "quota_as_of": quota, "last_refresh_error": error
                });
                assert_eq!(
                    account_display_state(&account, None, Some(&marks)),
                    expected
                );
            }
        }

        #[test]
        fn known_sign_in_problems_win_over_cooling_and_paused() {
            let revoked = json!({
                "account_id": "agy-1", "state": "cooling",
                "last_refresh_error": "agy_oauth_invalid_grant",
            });
            assert_eq!(
                account_display_state(&revoked, None, None),
                "reauth_required"
            );

            let mut marks = Map::new();
            marks.insert(
                "agy-1".into(),
                json!({ "marked_at": "2026-12-12T11:30:00Z" }),
            );
            for state in ["cooling", "paused"] {
                let seat = json!({
                    "account_id": "agy-1", "state": state,
                    "last_refresh_at": "2026-12-12T10:00:00Z",
                });
                assert_eq!(
                    account_display_state(&seat, None, Some(&marks)),
                    "reauth_required",
                    "{state}"
                );
            }
            // A renewal after the mark clears it.
            let renewed = json!({
                "account_id": "agy-1", "state": "cooling",
                "last_refresh_at": "2026-12-12T11:45:00Z",
            });
            assert_eq!(
                account_display_state(&renewed, None, Some(&marks)),
                "cooling"
            );
            // Other server states keep their word.
            let revoked = json!({ "account_id": "agy-1", "state": "revoked" });
            assert_eq!(
                account_display_state(&revoked, None, Some(&marks)),
                "revoked"
            );
            // A null `last_refresh_at` falls back to `refreshed_at`, like the CHECKED cell.
            let fallback = json!({
                "account_id": "agy-1", "state": "cooling",
                "last_refresh_at": null, "refreshed_at": "2026-12-12T11:45:00Z",
            });
            assert_eq!(
                account_display_state(&fallback, None, Some(&marks)),
                "cooling"
            );
            let other = json!({ "account_id": "agy-2", "state": "cooling" });
            assert_eq!(account_display_state(&other, None, Some(&marks)), "cooling");
        }

        #[test]
        fn reauth_reason_humanizes_enum_aliases_sanitizes_and_scopes_hints() {
            use super::super::{
                extract_effective_reauth_reason, extract_reauth_at, extract_reauth_reason,
                format_reauth_show_lines, humanize_reauth_reason, insert_reauth_json_fields,
                reauth_reason_action_hint,
            };

            let cases = [
                ("refresh_token_reused", "refresh token reused"),
                ("refresh_token_invalidated", "refresh token invalidated"),
                ("refresh_token_expired", "refresh token expired"),
                ("token_revoked", "token revoked"),
                ("oauth_token_revoked", "token revoked"),
                ("invalid_grant", "invalid grant"),
                ("agy_oauth_invalid_grant", "invalid grant"),
                ("codex_invalid_grant", "invalid grant"),
                (
                    "oauth_not_allowed_for_organization",
                    "org OAuth not allowed",
                ),
                ("oauth_org_not_allowed", "org OAuth not allowed"),
                ("refresh_outcome_uncertain", "refresh outcome uncertain"),
                ("oauth_unauthorized", "OAuth unauthorized"),
                ("unknown", "unknown"),
                ("future_policy_block", "future policy block"),
            ];
            for (raw, expected) in cases {
                assert_eq!(humanize_reauth_reason(raw), expected, "{raw}");
            }

            assert_eq!(
                reauth_reason_action_hint("refresh_token_reused", Some("codex")).as_deref(),
                Some("Check for older pdd versions or stock codex logins on machines sharing this seat.")
            );
            for (prov, expected_prov) in [
                (Some("codex"), "codex"),
                (Some("claude"), "claude"),
                (Some("agy"), "agy"),
                (None, "codex"),
            ] {
                let hint = reauth_reason_action_hint("refresh_token_invalidated", prov)
                    .expect("invalidated hint");
                assert_eq!(
                    hint,
                    format!(
                        "The provider ended this session (common on busy Team/Business workspaces or security sign-outs); re-authenticate with pdd accounts add --provider {expected_prov} --label <label> --replace."
                    )
                );
                assert!(!hint.contains("older pdd"));
                assert!(!hint.contains("stock "));
            }
            assert_eq!(
                reauth_reason_action_hint("oauth_not_allowed_for_organization", Some("codex"))
                    .as_deref(),
                Some("Check organization/workspace OAuth settings.")
            );
            assert_eq!(
                reauth_reason_action_hint("token_revoked", Some("codex")),
                None
            );
            assert_eq!(reauth_reason_action_hint("unknown", Some("codex")), None);

            // ANSI CSI sequences, control chars, and bearer secrets are stripped/redacted.
            let hostile = "\x1b[31mfuture_err\x1b[0m\nAuthorization: Bearer ghp_SYNTHETIC_FIXTURE";
            let humanized = humanize_reauth_reason(hostile);
            assert!(humanized.contains("future err"), "{humanized}");
            assert!(!humanized.contains('\x1b'));
            assert!(!humanized.contains('\n'));
            assert!(!humanized.contains("SYNTHETIC_FIXTURE"));
            assert!(humanized.chars().count() <= 80);

            // Oversized reauth_reason is bounded to 256 chars and invalid reauth_at is dropped.
            let huge = json!({
                "state": "reauth_required",
                "reauth_reason": "x".repeat(500),
                "reauth_at": "not-a-timestamp",
            });
            assert_eq!(extract_reauth_reason(&huge).unwrap().chars().count(), 256);
            assert_eq!(extract_reauth_at(&huge), None);

            // Owner-only fallback to last_refresh_error when reauth_reason is null/absent.
            let legacy = json!({
                "state": "reauth_required",
                "reauth_reason": null,
                "reauth_at": null,
                "last_refresh_error": "refresh_token_reused",
                "provider": "codex"
            });
            assert_eq!(extract_reauth_reason(&legacy), None);
            assert_eq!(extract_reauth_at(&legacy), None);
            assert_eq!(
                extract_effective_reauth_reason(&legacy, true).as_deref(),
                Some("refresh_token_reused")
            );
            assert_eq!(extract_effective_reauth_reason(&legacy, false), None);

            // insert_reauth_json_fields strips last_refresh_error for non-owners and clears fields on healthy seats.
            let mut obj = legacy.as_object().unwrap().clone();
            insert_reauth_json_fields(&mut obj, &legacy, "reauth_required", false);
            assert_eq!(obj.get("reauth_reason"), Some(&Value::Null));
            assert_eq!(obj.get("reauth_at"), Some(&Value::Null));
            assert!(!obj.contains_key("last_refresh_error"));

            let with_reason = json!({
                "state": "reauth_required",
                "provider": "codex",
                "reauth_reason": "refresh_token_reused",
                "reauth_at": "2026-12-14T10:30:00Z"
            });
            let show_lines = format_reauth_show_lines(&with_reason, "reauth_required", true);
            assert!(
                show_lines.contains("Re-auth:       refresh token reused (since ")
                    && !show_lines.contains("2026-12-14T10:30:00Z"),
                "{show_lines}"
            );
            assert!(show_lines.contains("Hint:          Check for older pdd versions or stock codex logins on machines sharing this seat."), "{show_lines}");
            let with_inv = json!({
                "state": "reauth_required",
                "provider": "codex",
                "reauth_reason": "refresh_token_invalidated",
                "reauth_at": "2026-12-14T10:45:00Z"
            });
            let inv_lines = format_reauth_show_lines(&with_inv, "reauth_required", true);
            assert!(
                inv_lines.contains("Re-auth:       refresh token invalidated (since ")
                    && !inv_lines.contains("2026-12-14T10:45:00Z"),
                "{inv_lines}"
            );

            // Deterministic local-timezone human formatting with relative countdown:
            let ts_ms = crate::core::types::parse_iso_to_epoch_ms("2027-01-11T00:00:00Z").unwrap();
            let now_ms = crate::core::types::parse_iso_to_epoch_ms("2026-12-24T00:00:00Z").unwrap();
            assert_eq!(
                super::super::format_human_time_in_offset(ts_ms, now_ms, -8 * 3600, "PST", true),
                "Sun, Jan 10 at 4:00 PM PST (18d left)"
            );
            let past_ms =
                crate::core::types::parse_iso_to_epoch_ms("2026-12-23T22:00:00Z").unwrap();
            assert_eq!(
                super::super::format_human_time_in_offset(past_ms, now_ms, -8 * 3600, "PST", true),
                "Wed, Dec 23 at 2:00 PM PST (2h ago)"
            );
            let far_ms = crate::core::types::parse_iso_to_epoch_ms("2099-01-01T12:00:00Z").unwrap();
            assert!(
                super::super::format_human_time_in_offset(far_ms, now_ms, 0, "UTC", true)
                    .starts_with("Thu, Jan 1, 2099 at 12:00 PM UTC ("),
            );
            // Safe DST & unknown-zone abbreviation resolution (zero unsafe libc):
            assert_eq!(
                super::super::tz_abbr_from_name_and_offset(Some("America/Los_Angeles"), -28_800),
                "PST"
            );
            assert_eq!(
                super::super::tz_abbr_from_name_and_offset(Some("America/Los_Angeles"), -25_200),
                "PDT"
            );
            assert_eq!(
                super::super::tz_abbr_from_name_and_offset(Some("America/New_York"), -18_000),
                "EST"
            );
            assert_eq!(
                super::super::tz_abbr_from_name_and_offset(Some("America/New_York"), -14_400),
                "EDT"
            );
            assert_eq!(
                super::super::tz_abbr_from_name_and_offset(Some("Europe/London"), 0),
                "GMT"
            );
            assert_eq!(
                super::super::tz_abbr_from_name_and_offset(Some("Europe/London"), 3_600),
                "BST"
            );
            assert_eq!(
                super::super::tz_abbr_from_name_and_offset(Some("Asia/Singapore"), 28_800),
                "SGT"
            );
            assert_eq!(
                super::super::tz_abbr_from_name_and_offset(Some("Asia/Hong_Kong"), 28_800),
                "HKT"
            );
            assert_eq!(
                super::super::tz_abbr_from_name_and_offset(Some("Custom/Zone"), 19_800),
                "UTC+5:30"
            );
            assert_eq!(super::super::tz_abbr_from_name_and_offset(None, 0), "UTC");
            // Summer PDT instant formats with daylight offset (-7h):
            let summer_ts =
                crate::core::types::parse_iso_to_epoch_ms("2026-07-15T20:30:00Z").unwrap();
            let summer_now =
                crate::core::types::parse_iso_to_epoch_ms("2026-07-15T18:00:00Z").unwrap();
            assert_eq!(
                super::super::format_human_time_in_offset(
                    summer_ts,
                    summer_now,
                    -7 * 3600,
                    "PDT",
                    true
                ),
                "Wed, Jul 15 at 1:30 PM PDT (2h 30m left)"
            );
            // Cross-DST calendar-year boundary: in Los Angeles, 2027-01-01T07:30:00Z is still
            // Dec 31, 2026 PST (-8h), while July 2027 is PDT (-7h) >180d away -> must include 2027.
            let dec31_pst_now =
                crate::core::types::parse_iso_to_epoch_ms("2027-01-01T07:30:00Z").unwrap();
            let jul_pdt_ts =
                crate::core::types::parse_iso_to_epoch_ms("2027-07-15T20:00:00Z").unwrap();
            assert!(super::super::format_human_time_with_offsets(
                jul_pdt_ts,
                dec31_pst_now,
                -7 * 3600,
                -8 * 3600,
                "PDT",
                false
            )
            .contains("Jul 15, 2027 at 1:00 PM PDT"));
            // Platform-independent local wall-clock verification via chrono::Local:
            let local_rendered =
                super::super::format_local_timestamp_ms_with_relative(summer_ts, summer_now);
            let expected_local = chrono::DateTime::from_timestamp_millis(summer_ts)
                .unwrap()
                .with_timezone(&chrono::Local);
            let (is_pm, h12) = chrono::Timelike::hour12(&expected_local);
            let expected_clock = format!(
                "{h12}:{:02} {}",
                chrono::Timelike::minute(&expected_local),
                if is_pm { "PM" } else { "AM" }
            );
            assert!(
                local_rendered.contains(&expected_clock)
                    && local_rendered.ends_with("(2h 30m left)"),
                "expected local wall clock {expected_clock} in {local_rendered}"
            );
            assert!(
                inv_lines.contains("Hint:          The provider ended this session (common on busy Team/Business workspaces or security sign-outs); re-authenticate with pdd accounts add --provider codex --label <label> --replace."),
                "{inv_lines}"
            );
            assert!(!inv_lines.contains("older pdd"));
            assert_eq!(format_reauth_show_lines(&with_reason, "ready", true), "");
        }

        #[test]
        fn resolve_and_format_enrolled_email_sanitizes_and_dedupes() {
            use super::super::{
                extract_agy_email, format_enrolled_email_suffix, resolve_enrolled_email,
            };
            use base64::Engine;

            // Local email takes precedence over server email and is normalized/sanitized.
            let acc = json!({ "provider_email": "old@example.com" });
            assert_eq!(
                resolve_enrolled_email(Some("\x1b[31mMaya@Example.com\x1b[0m"), &acc),
                Some("maya@example.com".to_string())
            );

            // Falls back to server acc fields when local email is missing or invalid.
            for (field, val) in [
                ("provider_email", "Maya@Example.com"),
                ("email", "maya2@example.com"),
                ("account_email", "maya3@example.com"),
                ("id_token_email", "maya4@example.com"),
            ] {
                let server_acc = json!({ field: val });
                assert_eq!(
                    resolve_enrolled_email(None, &server_acc),
                    Some(val.to_ascii_lowercase()),
                    "fallback field {field}"
                );
            }

            // Rejects non-email / secret-shaped values cleanly.
            let secret_acc = json!({
                "provider_email": "sk-ant-oat01-SYNTHETIC_SECRET_TOKEN_123456"
            });
            assert_eq!(resolve_enrolled_email(None, &secret_acc), None);
            assert_eq!(
                resolve_enrolled_email(Some("not-an-email"), &json!({})),
                None
            );

            // Antigravity email extracts id_token_email and falls back to JWT /token/id_token.
            assert_eq!(
                extract_agy_email(&json!({ "id_token_email": "Maya@Example.com" })),
                Some("maya@example.com".to_string())
            );
            let payload = base64::engine::general_purpose::URL_SAFE_NO_PAD
                .encode(r#"{"email":"jwt-maya@example.com"}"#);
            let fake_jwt = format!("eyJhbGciOiJub25lIn0.{payload}.sig");
            assert_eq!(
                extract_agy_email(&json!({ "token": { "id_token": fake_jwt } })),
                Some("jwt-maya@example.com".to_string())
            );

            // Suffix formatting: includes email when distinct, omits when missing or equal to label.
            assert_eq!(
                format_enrolled_email_suffix("maya-work", Some("maya@example.com")),
                " (maya@example.com)"
            );
            assert_eq!(format_enrolled_email_suffix("maya-work", None), "");
            assert_eq!(format_enrolled_email_suffix("maya-work", Some("")), "");
            assert_eq!(
                format_enrolled_email_suffix("Maya@Example.com", Some("maya@example.com")),
                ""
            );
        }
    }
}

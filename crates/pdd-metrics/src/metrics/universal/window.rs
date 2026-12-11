// Prompt: prompts/cli/metrics-model.prompt.md

//! Timezone validation, custom day-start rollover, and daily/weekly window resolution.

use crate::core::tz::{
    format_local_datetime, local_date_parts, local_wall_to_utc_ms, parse_timestamp_ms,
    shift_calendar_days, utc_ms_to_iso, validate_timezone, HOUR_MS,
};
use chrono::{Datelike, NaiveDate};
use regex::Regex;
use serde::Serialize;
use std::sync::OnceLock;

pub(crate) const MAX_DATE_MS: i64 = 8_640_000_000_000_000;
const MAX_DAILY_BUCKETS: usize = 366;
const MAX_WEEKLY_BUCKETS: usize = 54;
const WEEKDAYS: [&str; 7] = ["Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun"];
const MONTHS: [&str; 12] = [
    "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
];

fn day_start_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^([01]\d|2[0-3]):([0-5]\d)$").expect("re"))
}

fn window_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)^(today|yesterday|([1-9]\d{0,3})([hdw]))$").expect("re"))
}

fn iso_date_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^(\d{4})-(\d{2})-(\d{2})$").expect("re"))
}

fn iso_ts_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(
            r"(?i)^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}(?::\d{2}(?:\.\d{1,9})?)?(?:Z|[+-]\d{2}:\d{2})$",
        )
        .expect("re")
    })
}

pub(crate) fn has_ctrl(s: &str) -> bool {
    s.chars().any(|c| {
        let code = c as u32;
        code < 0x20 || code == 0x7f
    })
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MetricsInputError {
    pub code: String,
    pub message: String,
    pub exit_code: i32,
}

impl MetricsInputError {
    pub fn new(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            message: message.into(),
            exit_code: 2,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DayStart {
    pub hour: u32,
    pub minute: u32,
    pub text: String,
}

pub fn validate_universal_timezone(tz: &str) -> Result<String, MetricsInputError> {
    let clean = tz.trim();
    if clean.is_empty() || has_ctrl(tz) {
        return Err(MetricsInputError::new(
            "invalid_timezone",
            format!("Invalid timezone \"{tz}\". Use an IANA name like America/Los_Angeles or UTC."),
        ));
    }
    validate_timezone(Some(clean)).map_err(|_| {
        MetricsInputError::new(
            "invalid_timezone",
            format!(
                "Unknown timezone \"{clean}\". Use an IANA name like America/Los_Angeles or UTC."
            ),
        )
    })
}

pub fn parse_day_start(raw: &str) -> Result<DayStart, MetricsInputError> {
    let trimmed = raw.trim();
    let Some(cap) = day_start_re().captures(trimmed) else {
        return Err(MetricsInputError::new(
            "invalid_day_start",
            format!("Invalid --day-start \"{raw}\". Use 24-hour HH:MM (for example 09:00)."),
        ));
    };
    let hour: u32 = cap[1].parse().unwrap_or(0);
    let minute: u32 = cap[2].parse().unwrap_or(0);
    Ok(DayStart {
        hour,
        minute,
        text: format!("{hour:02}:{minute:02}"),
    })
}

pub fn parse_positive_int_option(
    raw: &str,
    flag_name: &str,
    min: i64,
    max: i64,
    code: &str,
) -> Result<i64, MetricsInputError> {
    let trimmed = raw.trim();
    if trimmed.is_empty() || !trimmed.bytes().all(|b| b.is_ascii_digit()) {
        return Err(MetricsInputError::new(
            code,
            format!("Invalid {flag_name} \"{raw}\". Use an integer between {min} and {max}."),
        ));
    }
    let Ok(n) = trimmed.parse::<i64>() else {
        return Err(MetricsInputError::new(
            code,
            format!("Invalid {flag_name} \"{raw}\". Use an integer between {min} and {max}."),
        ));
    };
    if !(min..=max).contains(&n) {
        return Err(MetricsInputError::new(
            code,
            format!("Invalid {flag_name} \"{raw}\". Use an integer between {min} and {max}."),
        ));
    }
    Ok(n)
}

pub fn parse_group_by(raw: &str) -> Result<String, MetricsInputError> {
    let clean = raw.trim().to_ascii_lowercase();
    if clean == "day" || clean == "week" {
        Ok(clean)
    } else {
        Err(MetricsInputError::new(
            "invalid_group_by",
            format!("Invalid --by \"{raw}\". Use day or week."),
        ))
    }
}

pub fn parse_scope(raw: &str) -> Result<String, MetricsInputError> {
    let clean = raw.trim().to_ascii_lowercase();
    if clean == "autopilot" || clean == "all" {
        Ok(clean)
    } else {
        Err(MetricsInputError::new(
            "invalid_scope",
            format!("Invalid --scope \"{raw}\". Use autopilot or all."),
        ))
    }
}

pub fn format_day_boundary_label(ds: &DayStart) -> String {
    if ds.minute != 0 || ds.hour == 0 {
        return format!("{}-{}", ds.text, ds.text);
    }
    let tag = if ds.hour < 12 {
        format!("{}am", ds.hour)
    } else if ds.hour == 12 {
        "12pm".to_string()
    } else {
        format!("{}pm", ds.hour - 12)
    };
    format!("{tag}-{tag}")
}

pub fn short_timezone_label(tz: &str) -> String {
    match tz.trim() {
        "UTC" | "Etc/UTC" | "Etc/GMT" | "GMT" => "UTC".to_string(),
        "America/Los_Angeles" | "US/Pacific" => "PT".to_string(),
        "America/Denver" | "US/Mountain" => "MT".to_string(),
        "America/Chicago" | "US/Central" => "CT".to_string(),
        "America/New_York" | "US/Eastern" => "ET".to_string(),
        other => other.to_string(),
    }
}

fn cal_weekday_mon0(year: i32, month: u32, day: u32) -> u32 {
    NaiveDate::from_ymd_opt(year, month, day)
        .map(|d| d.weekday().num_days_from_monday())
        .unwrap_or(0)
}

pub(crate) fn format_day_label_from_cal(year: i32, month: u32, day: u32) -> String {
    let wd = WEEKDAYS
        .get(cal_weekday_mon0(year, month, day) as usize)
        .copied()
        .unwrap_or("Mon");
    let mo = MONTHS
        .get(month.saturating_sub(1) as usize)
        .copied()
        .unwrap_or("Jan");
    format!("{wd} {mo} {day}")
}

pub(crate) fn format_header_date(utc_ms: i64, timezone: &str) -> String {
    let Ok(p) = local_date_parts(utc_ms, timezone) else {
        return String::new();
    };
    let wd = WEEKDAYS
        .get(cal_weekday_mon0(p.year, p.month, p.day) as usize)
        .copied()
        .unwrap_or("Mon");
    let mo = MONTHS
        .get(p.month.saturating_sub(1) as usize)
        .copied()
        .unwrap_or("Jan");
    format!("{wd}, {mo} {}", p.day)
}

fn format_week_label(mon: (i32, u32, u32), sun: (i32, u32, u32)) -> String {
    let m1 = MONTHS
        .get(mon.1.saturating_sub(1) as usize)
        .copied()
        .unwrap_or("Jan");
    if mon.1 == sun.1 {
        format!("{m1} {}-{}", mon.2, sun.2)
    } else {
        let m2 = MONTHS
            .get(sun.1.saturating_sub(1) as usize)
            .copied()
            .unwrap_or("Jan");
        format!("{m1} {}-{m2} {}", mon.2, sun.2)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BucketDay {
    pub year: i32,
    pub month: u32,
    pub day: u32,
    pub iso_date: String,
}

pub fn bucket_day_for_ms(
    utc_ms: i64,
    timezone: &str,
    day_start: &DayStart,
) -> Result<BucketDay, MetricsInputError> {
    let p = local_date_parts(utc_ms, timezone)
        .map_err(|e| MetricsInputError::new("invalid_timezone", e))?;
    let (year, month, day) = if p.hour * 60 + p.minute < day_start.hour * 60 + day_start.minute {
        shift_calendar_days(p.year, p.month, p.day, -1)
    } else {
        (p.year, p.month, p.day)
    };
    Ok(BucketDay {
        year,
        month,
        day,
        iso_date: format!("{year:04}-{month:02}-{day:02}"),
    })
}

pub fn week_start_for_bucket_day(day: &BucketDay) -> BucketDay {
    let offset = i64::from(cal_weekday_mon0(day.year, day.month, day.day));
    let (year, month, d) = shift_calendar_days(day.year, day.month, day.day, -offset);
    BucketDay {
        year,
        month,
        day: d,
        iso_date: format!("{year:04}-{month:02}-{d:02}"),
    }
}

fn parse_bound(
    raw: &str,
    flag_name: &str,
    timezone: &str,
    ds: &DayStart,
) -> Result<i64, MetricsInputError> {
    let text = raw.trim();
    if text.is_empty() || has_ctrl(raw) {
        return Err(MetricsInputError::new(
            "invalid_bound",
            format!(
                "Invalid {flag_name} \"{raw}\". Use ISO-8601 (with Z or offset) or YYYY-MM-DD."
            ),
        ));
    }
    if let Some(cap) = iso_date_re().captures(text) {
        let y: i32 = cap[1].parse().unwrap_or(0);
        let m: u32 = cap[2].parse().unwrap_or(0);
        let d: u32 = cap[3].parse().unwrap_or(0);
        if NaiveDate::from_ymd_opt(y, m, d).is_none() {
            return Err(MetricsInputError::new(
                "invalid_bound",
                format!("Invalid calendar date \"{text}\" for {flag_name}."),
            ));
        }
        return local_wall_to_utc_ms(y, m, d, ds.hour, ds.minute, timezone)
            .map_err(|e| MetricsInputError::new("invalid_bound", e));
    }
    if !iso_ts_re().is_match(text) {
        return Err(MetricsInputError::new(
            "invalid_bound",
            format!("Invalid {flag_name} \"{text}\". Include timezone (Z or +/-HH:MM) or use YYYY-MM-DD."),
        ));
    }
    parse_timestamp_ms(text).ok_or_else(|| {
        MetricsInputError::new(
            "invalid_bound",
            format!("Invalid timestamp \"{text}\" for {flag_name}."),
        )
    })
}

#[derive(Debug, Clone, Default)]
pub struct TimeWindowRequest<'a> {
    pub now_ms: i64,
    pub tz: &'a str,
    pub day_start: &'a str,
    pub window: Option<&'a str>,
    pub days: Option<&'a str>,
    pub weeks: Option<&'a str>,
    pub group_by: Option<&'a str>,
    pub since: Option<&'a str>,
    pub until: Option<&'a str>,
}

#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct DailyBucketSpec {
    pub iso_date: String,
    pub end_iso_date: String,
    pub label: String,
    pub start_iso: String,
    pub end_iso: String,
    #[serde(skip_serializing)]
    pub start_ms: i64,
    #[serde(skip_serializing)]
    pub end_ms: i64,
}

#[derive(Debug, Clone)]
pub struct UniversalWindowSpec {
    pub label: String,
    pub group_by: String,
    pub timezone: String,
    pub timezone_label: String,
    pub day_start: String,
    pub day_boundary_label: String,
    pub since_ms: i64,
    pub until_ms: i64,
    pub inclusive_end: bool,
    pub since_iso: String,
    pub until_iso: String,
    pub since_local: String,
    pub until_local: String,
    pub buckets: Vec<DailyBucketSpec>,
    pub week_buckets: Vec<DailyBucketSpec>,
}

pub fn resolve_time_window(
    req: &TimeWindowRequest<'_>,
) -> Result<UniversalWindowSpec, MetricsInputError> {
    if req.now_ms.abs() > MAX_DATE_MS {
        return Err(MetricsInputError::new(
            "invalid_time",
            "Invalid reference clock timestamp.",
        ));
    }
    let timezone = validate_universal_timezone(req.tz)?;
    let ds = parse_day_start(req.day_start)?;
    let explicit_group_by = match req.group_by.map(str::trim).filter(|s| !s.is_empty()) {
        Some(g) => Some(parse_group_by(g)?),
        None => None,
    };
    let since_opt = req.since.map(str::trim).filter(|s| !s.is_empty());
    let until_opt = req.until.map(str::trim).filter(|s| !s.is_empty());
    let window_opt = req.window.map(str::trim).filter(|s| !s.is_empty());
    let days_opt = req.days.map(str::trim).filter(|s| !s.is_empty());
    let weeks_opt = req.weeks.map(str::trim).filter(|s| !s.is_empty());
    let has_bounds = since_opt.is_some() || until_opt.is_some();

    let selector_count = usize::from(window_opt.is_some())
        + usize::from(days_opt.is_some())
        + usize::from(weeks_opt.is_some())
        + usize::from(has_bounds);
    if selector_count > 1 {
        return Err(MetricsInputError::new(
            "conflicting_window",
            "Choose only one of --window, --days, --weeks, or --since/--until.",
        ));
    }
    if until_opt.is_some() && since_opt.is_none() {
        return Err(MetricsInputError::new(
            "missing_since",
            "Option --until requires --since.",
        ));
    }

    let mut resolved_group_by = explicit_group_by
        .clone()
        .unwrap_or_else(|| "day".to_string());
    let (since_ms, until_ms, label, inclusive_end) = if let Some(since_raw) = since_opt {
        let s_ms = parse_bound(since_raw, "--since", &timezone, &ds)?;
        let u_ms = match until_opt {
            Some(until_raw) => parse_bound(until_raw, "--until", &timezone, &ds)?,
            None => req.now_ms,
        };
        if s_ms >= u_ms {
            return Err(MetricsInputError::new(
                "invalid_window_range",
                "Window start (--since) must be earlier than end (--until).",
            ));
        }
        (s_ms, u_ms, "custom".to_string(), until_opt.is_none())
    } else if let Some(days_raw) = days_opt {
        let n = parse_positive_int_option(days_raw, "--days", 1, 365, "invalid_days")?;
        let d0 = bucket_day_for_ms(req.now_ms, &timezone, &ds)?;
        let (fy, fm, fd) = shift_calendar_days(d0.year, d0.month, d0.day, -(n - 1));
        let s_ms = local_wall_to_utc_ms(fy, fm, fd, ds.hour, ds.minute, &timezone)
            .map_err(|e| MetricsInputError::new("invalid_time", e))?;
        (s_ms, req.now_ms, format!("{n}d"), true)
    } else if let Some(weeks_raw) = weeks_opt {
        let n = parse_positive_int_option(weeks_raw, "--weeks", 1, 52, "invalid_weeks")?;
        let cur_mon = week_start_for_bucket_day(&bucket_day_for_ms(req.now_ms, &timezone, &ds)?);
        let (fy, fm, fd) =
            shift_calendar_days(cur_mon.year, cur_mon.month, cur_mon.day, -(n - 1) * 7);
        let s_ms = local_wall_to_utc_ms(fy, fm, fd, ds.hour, ds.minute, &timezone)
            .map_err(|e| MetricsInputError::new("invalid_time", e))?;
        if explicit_group_by.is_none() {
            resolved_group_by = "week".to_string();
        }
        (s_ms, req.now_ms, format!("{n}w"), true)
    } else {
        let default_spec = if explicit_group_by.as_deref() == Some("week") {
            "4w"
        } else {
            "7d"
        };
        let spec = window_opt.unwrap_or(default_spec);
        let Some(cap) = window_re().captures(spec) else {
            return Err(MetricsInputError::new(
                "invalid_window",
                format!(
                    "Invalid --window \"{spec}\". Use today, yesterday, <N>h (e.g. 24h), <N>d (e.g. 7d), or <N>w (e.g. 4w)."
                ),
            ));
        };
        let lower = cap[1].to_ascii_lowercase();
        if lower == "today" || lower == "yesterday" {
            let d0 = bucket_day_for_ms(req.now_ms, &timezone, &ds)?;
            let d0_ms =
                local_wall_to_utc_ms(d0.year, d0.month, d0.day, ds.hour, ds.minute, &timezone)
                    .map_err(|e| MetricsInputError::new("invalid_time", e))?;
            if lower == "today" {
                (d0_ms, req.now_ms, lower, true)
            } else {
                let (py, pm, pd) = shift_calendar_days(d0.year, d0.month, d0.day, -1);
                let prev_ms = local_wall_to_utc_ms(py, pm, pd, ds.hour, ds.minute, &timezone)
                    .map_err(|e| MetricsInputError::new("invalid_time", e))?;
                (prev_ms, d0_ms, lower, false)
            }
        } else {
            let n: i64 = cap[2].parse().unwrap_or(0);
            let unit = cap[3].to_ascii_lowercase();
            if unit == "h" {
                if !(1..=8760).contains(&n) {
                    return Err(MetricsInputError::new(
                        "invalid_window",
                        "Hour window must be between 1h and 8760h.",
                    ));
                }
                (req.now_ms - n * HOUR_MS, req.now_ms, format!("{n}h"), true)
            } else if unit == "d" {
                if !(1..=365).contains(&n) {
                    return Err(MetricsInputError::new(
                        "invalid_window",
                        "Day window must be between 1d and 365d.",
                    ));
                }
                let d0 = bucket_day_for_ms(req.now_ms, &timezone, &ds)?;
                let (fy, fm, fd) = shift_calendar_days(d0.year, d0.month, d0.day, -(n - 1));
                let s_ms = local_wall_to_utc_ms(fy, fm, fd, ds.hour, ds.minute, &timezone)
                    .map_err(|e| MetricsInputError::new("invalid_time", e))?;
                (s_ms, req.now_ms, format!("{n}d"), true)
            } else {
                if !(1..=52).contains(&n) {
                    return Err(MetricsInputError::new(
                        "invalid_window",
                        "Week window must be between 1w and 52w.",
                    ));
                }
                let cur_mon =
                    week_start_for_bucket_day(&bucket_day_for_ms(req.now_ms, &timezone, &ds)?);
                let (fy, fm, fd) =
                    shift_calendar_days(cur_mon.year, cur_mon.month, cur_mon.day, -(n - 1) * 7);
                let s_ms = local_wall_to_utc_ms(fy, fm, fd, ds.hour, ds.minute, &timezone)
                    .map_err(|e| MetricsInputError::new("invalid_time", e))?;
                if explicit_group_by.is_none() {
                    resolved_group_by = "week".to_string();
                }
                (s_ms, req.now_ms, format!("{n}w"), true)
            }
        }
    };

    let first_day = bucket_day_for_ms(since_ms, &timezone, &ds)?;
    let last_probe = if inclusive_end {
        until_ms
    } else {
        (until_ms - 1).max(since_ms)
    };
    let last_day = bucket_day_for_ms(last_probe, &timezone, &ds)?;
    let mut buckets = Vec::new();
    let mut cur = first_day.clone();
    for _ in 0..MAX_DAILY_BUCKETS {
        let start_ms =
            local_wall_to_utc_ms(cur.year, cur.month, cur.day, ds.hour, ds.minute, &timezone)
                .map_err(|e| MetricsInputError::new("invalid_time", e))?;
        let (ny, nm, nd) = shift_calendar_days(cur.year, cur.month, cur.day, 1);
        let end_ms = local_wall_to_utc_ms(ny, nm, nd, ds.hour, ds.minute, &timezone)
            .map_err(|e| MetricsInputError::new("invalid_time", e))?;
        buckets.push(DailyBucketSpec {
            iso_date: cur.iso_date.clone(),
            end_iso_date: cur.iso_date.clone(),
            label: format_day_label_from_cal(cur.year, cur.month, cur.day),
            start_iso: utc_ms_to_iso(start_ms),
            end_iso: utc_ms_to_iso(end_ms),
            start_ms,
            end_ms,
        });
        if cur.iso_date == last_day.iso_date {
            break;
        }
        cur = BucketDay {
            year: ny,
            month: nm,
            day: nd,
            iso_date: format!("{ny:04}-{nm:02}-{nd:02}"),
        };
    }

    let mut week_buckets = Vec::new();
    if resolved_group_by == "week" {
        let first_mon = week_start_for_bucket_day(&first_day);
        let last_mon = week_start_for_bucket_day(&last_day);
        let mut mon = first_mon;
        for _ in 0..MAX_WEEKLY_BUCKETS {
            let sun = shift_calendar_days(mon.year, mon.month, mon.day, 6);
            let next_mon = shift_calendar_days(mon.year, mon.month, mon.day, 7);
            let start_ms =
                local_wall_to_utc_ms(mon.year, mon.month, mon.day, ds.hour, ds.minute, &timezone)
                    .map_err(|e| MetricsInputError::new("invalid_time", e))?;
            let end_ms = local_wall_to_utc_ms(
                next_mon.0, next_mon.1, next_mon.2, ds.hour, ds.minute, &timezone,
            )
            .map_err(|e| MetricsInputError::new("invalid_time", e))?;
            week_buckets.push(DailyBucketSpec {
                iso_date: mon.iso_date.clone(),
                end_iso_date: format!("{:04}-{:02}-{:02}", sun.0, sun.1, sun.2),
                label: format_week_label((mon.year, mon.month, mon.day), sun),
                start_iso: utc_ms_to_iso(start_ms),
                end_iso: utc_ms_to_iso(end_ms),
                start_ms,
                end_ms,
            });
            if mon.iso_date == last_mon.iso_date {
                break;
            }
            mon = BucketDay {
                year: next_mon.0,
                month: next_mon.1,
                day: next_mon.2,
                iso_date: format!("{:04}-{:02}-{:02}", next_mon.0, next_mon.1, next_mon.2),
            };
        }
    }

    Ok(UniversalWindowSpec {
        label,
        group_by: resolved_group_by,
        timezone_label: short_timezone_label(&timezone),
        day_boundary_label: format_day_boundary_label(&ds),
        timezone: timezone.clone(),
        day_start: ds.text,
        since_ms,
        until_ms,
        inclusive_end,
        since_iso: utc_ms_to_iso(since_ms),
        until_iso: utc_ms_to_iso(until_ms),
        since_local: format_local_datetime(since_ms, &timezone),
        until_local: format_local_datetime(until_ms, &timezone),
        buckets,
        week_buckets,
    })
}

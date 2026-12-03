//! Universal `pdd metrics` model, formatter, and command runner (PR #3776).
//! Supports `--tz`, `--day-start`, `--window`, `--since`, `--until`, `--repo`,
//! `--markdown`, `--json`, and `--offline`, producing `pdd.metrics.v1`.

use crate::core::tz::{
    format_day_label, format_local_datetime, local_date_parts, local_wall_to_utc_ms, now_utc_ms,
    parse_timestamp_ms, shift_calendar_days, utc_ms_to_iso, validate_timezone, HOUR_MS,
};
use crate::metrics::model::validate_repo_name;
use chrono::NaiveDate;
use pdd_infra::git::git_exec;
use pdd_infra::github::{github_origin_repository, github_reply};
use pdd_infra::subprocess::run_direct_command;
use regex::Regex;
use serde::Serialize;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

pub const METRICS_SCHEMA: &str = "pdd.metrics.v1";
const MAX_DATE_MS: i64 = 8_640_000_000_000_000;
const MAX_DAILY_BUCKETS: usize = 366;
const MAX_PR_PAGES: usize = 10;

const REPO_PRS_QUERY: &str = r#"query($owner: String!, $repo: String!, $cursor: String) {
  repository(owner: $owner, name: $repo) {
    issues(states: OPEN) { totalCount }
    pullRequests(first: 100, after: $cursor, orderBy: { field: UPDATED_AT, direction: DESC }) {
      pageInfo { hasNextPage endCursor }
      nodes { number title state headRefName createdAt updatedAt mergedAt closedAt url body mergeCommit { oid } labels(first: 20) { nodes { name } } }
    }
  }
}"#;

fn day_start_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^([01]\d|2[0-3]):([0-5]\d)$").expect("re"))
}

fn window_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)^(today|yesterday|([1-9]\d{0,3})([hd]))$").expect("re"))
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

fn ap_branch_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)^pdd/(?:[^/]+/)?issue-\d+(?:[-/].*)?$").expect("re"))
}

fn ap_break_it_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?m)^- \*\*Break-It:\*\*").expect("re"))
}

fn ap_review_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?m)^- \*\*Blind Review:\*\*").expect("re"))
}

fn git_revert_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)\bThis reverts (?:merge )?commit ([0-9a-f]{7,40})\b").expect("re")
    })
}

fn gh_revert_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(
            r#"(?i)^Revert\s+(?:"[^"\r\n]*\(#(\d+)\)"|'[^'\r\n]*\(#(\d+)\)'|[^\r\n]*?\(#(\d+)\))"#,
        )
        .expect("re")
    })
}

fn hex_sha_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)^[0-9a-f]{7,40}$").expect("re"))
}

fn has_ctrl(s: &str) -> bool {
    s.chars().any(|c| {
        let code = c as u32;
        code < 0x20 || code == 0x7f
    })
}

fn round1(n: f64) -> f64 {
    (n * 10.0).round() / 10.0
}

fn norm_sha(v: Option<&str>) -> Option<String> {
    let t = v?.trim();
    if hex_sha_re().is_match(t) {
        Some(t.to_ascii_lowercase())
    } else {
        None
    }
}

fn same_sha_prefix(a: &str, b: &str) -> bool {
    !a.is_empty() && !b.is_empty() && (a.starts_with(b) || b.starts_with(a))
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

#[derive(Debug, Clone)]
pub struct TimeWindowRequest<'a> {
    pub now_ms: i64,
    pub tz: &'a str,
    pub day_start: &'a str,
    pub window: Option<&'a str>,
    pub since: Option<&'a str>,
    pub until: Option<&'a str>,
}

#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct DailyBucketSpec {
    pub iso_date: String,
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
    pub timezone: String,
    pub day_start: String,
    pub since_ms: i64,
    pub until_ms: i64,
    pub inclusive_end: bool,
    pub since_iso: String,
    pub until_iso: String,
    pub since_local: String,
    pub until_local: String,
    pub buckets: Vec<DailyBucketSpec>,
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
    let since_opt = req.since.map(str::trim).filter(|s| !s.is_empty());
    let until_opt = req.until.map(str::trim).filter(|s| !s.is_empty());
    let window_opt = req.window.map(str::trim).filter(|s| !s.is_empty());

    if window_opt.is_some() && (since_opt.is_some() || until_opt.is_some()) {
        return Err(MetricsInputError::new(
            "conflicting_window",
            "Choose either --window or --since/--until, not both.",
        ));
    }
    if until_opt.is_some() && since_opt.is_none() {
        return Err(MetricsInputError::new(
            "missing_since",
            "Option --until requires --since.",
        ));
    }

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
        (s_ms, u_ms, "custom".to_string(), true)
    } else {
        let spec = window_opt.unwrap_or("7d");
        let Some(cap) = window_re().captures(spec) else {
            return Err(MetricsInputError::new(
                "invalid_window",
                format!(
                    "Invalid --window \"{spec}\". Use today, yesterday, <N>h (e.g. 24h), or <N>d (e.g. 7d)."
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
            } else {
                if !(1..=365).contains(&n) {
                    return Err(MetricsInputError::new(
                        "invalid_window",
                        "Day window must be between 1d and 365d.",
                    ));
                }
                let p = local_date_parts(req.now_ms, &timezone)
                    .map_err(|e| MetricsInputError::new("invalid_timezone", e))?;
                let (sy, sm, sd) = shift_calendar_days(p.year, p.month, p.day, -n);
                let s_ms = local_wall_to_utc_ms(sy, sm, sd, p.hour, p.minute, &timezone)
                    .map_err(|e| MetricsInputError::new("invalid_time", e))?;
                (s_ms, req.now_ms, format!("{n}d"), true)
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
    let mut cur = first_day;
    for _ in 0..MAX_DAILY_BUCKETS {
        let start_ms =
            local_wall_to_utc_ms(cur.year, cur.month, cur.day, ds.hour, ds.minute, &timezone)
                .map_err(|e| MetricsInputError::new("invalid_time", e))?;
        let (ny, nm, nd) = shift_calendar_days(cur.year, cur.month, cur.day, 1);
        let end_ms = local_wall_to_utc_ms(ny, nm, nd, ds.hour, ds.minute, &timezone)
            .map_err(|e| MetricsInputError::new("invalid_time", e))?;
        buckets.push(DailyBucketSpec {
            iso_date: cur.iso_date.clone(),
            label: format_day_label(start_ms, &timezone),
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

    Ok(UniversalWindowSpec {
        label,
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
    })
}

#[derive(Debug, Clone, Default)]
pub struct UniversalPrInput {
    pub number: u64,
    pub title: String,
    pub state: String,
    pub head_ref: String,
    pub created_at: Option<String>,
    pub merged_at: Option<String>,
    pub closed_at: Option<String>,
    pub url: Option<String>,
    pub body: String,
    pub merge_commit_sha: Option<String>,
    pub labels: Vec<String>,
}

#[derive(Debug, Clone, Default)]
pub struct UniversalRepoInput {
    pub repo: String,
    pub autopilot_label: String,
    pub ledger_available: bool,
    pub ledger_entries: Vec<Value>,
    pub github_status: String,
    pub warning: Option<String>,
    pub prs: Vec<UniversalPrInput>,
    pub commit_messages: Vec<String>,
    pub open_issues: Option<u64>,
}

#[derive(Debug, Clone, Default)]
struct RawCounts {
    opened: u64,
    merged: u64,
    open: u64,
    closed_unmerged: u64,
    reverted: u64,
    merged_in_window: u64,
}

#[derive(Debug, Clone, Default, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct MetricsCountSummary {
    pub opened: u64,
    pub merged: u64,
    pub open: u64,
    pub closed_unmerged: u64,
    pub decided: u64,
    pub reverted: u64,
    pub clean_merged: u64,
    pub merged_in_window: u64,
    pub merge_rate_decided_pct: Option<f64>,
    pub merge_rate_opened_pct: Option<f64>,
    pub regression_rate_pct: Option<f64>,
}

impl RawCounts {
    fn finalize(&self) -> MetricsCountSummary {
        let decided = self.merged + self.closed_unmerged;
        MetricsCountSummary {
            opened: self.opened,
            merged: self.merged,
            open: self.open,
            closed_unmerged: self.closed_unmerged,
            decided,
            reverted: self.reverted,
            clean_merged: self.merged.saturating_sub(self.reverted),
            merged_in_window: self.merged_in_window,
            merge_rate_decided_pct: (decided > 0)
                .then(|| round1((self.merged as f64 / decided as f64) * 100.0)),
            merge_rate_opened_pct: (self.opened > 0)
                .then(|| round1((self.merged as f64 / self.opened as f64) * 100.0)),
            regression_rate_pct: (self.merged > 0)
                .then(|| round1((self.reverted as f64 / self.merged as f64) * 100.0)),
        }
    }
}

#[derive(Debug, Clone, Default, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct LedgerRunCounts {
    pub total: u64,
    pub eligible: u64,
    pub pr_opened: u64,
    pub already_fixed: u64,
    pub needs_person: u64,
    pub verify_hold: u64,
    pub repair_exhausted: u64,
    pub failed: u64,
    pub out_of_scope: u64,
    pub other: u64,
    pub pr_rate_eligible_pct: Option<f64>,
}

impl LedgerRunCounts {
    fn bump(&mut self, bucket: &str) {
        self.total += 1;
        match bucket {
            "prOpened" => self.pr_opened += 1,
            "outOfScope" => self.out_of_scope += 1,
            "alreadyFixed" => self.already_fixed += 1,
            "needsPerson" => self.needs_person += 1,
            "verifyHold" => self.verify_hold += 1,
            "repairExhausted" => self.repair_exhausted += 1,
            "failed" => self.failed += 1,
            _ => self.other += 1,
        }
    }

    fn finalize(&mut self) {
        self.eligible = self.total.saturating_sub(self.out_of_scope);
        self.pr_rate_eligible_pct = (self.eligible > 0)
            .then(|| round1((self.pr_opened as f64 / self.eligible as f64) * 100.0));
    }
}

#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct UniversalPrRow {
    pub repo: String,
    pub number: u64,
    pub title: String,
    pub state: String,
    pub reverted: bool,
    pub url: String,
    pub head_ref: String,
    pub created_at: String,
    pub merged_at: Option<String>,
    pub closed_at: Option<String>,
    pub day: String,
    pub detected_by: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct UniversalRepoSummary {
    pub repo: String,
    pub open_issues: Option<u64>,
    pub ledger_available: bool,
    pub github_status: String,
    #[serde(flatten)]
    pub counts: MetricsCountSummary,
    pub runs: LedgerRunCounts,
}

#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct UniversalDailyRow {
    pub iso_date: String,
    pub label: String,
    pub start_iso: String,
    pub end_iso: String,
    #[serde(flatten)]
    pub counts: MetricsCountSummary,
}

#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct UniversalRunsSummary {
    pub ledger_available: bool,
    #[serde(flatten)]
    pub counts: LedgerRunCounts,
}

#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct UniversalSourcesSummary {
    pub github: String,
    pub ledger: String,
    pub warnings: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct UniversalWindowMeta {
    pub label: String,
    pub timezone: String,
    pub day_start: String,
    pub since_iso: String,
    pub until_iso: String,
    pub since_local: String,
    pub until_local: String,
}

#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct UniversalMetricsReport {
    pub schema: String,
    pub generated_at: String,
    pub repos: Vec<String>,
    pub window: UniversalWindowMeta,
    pub open_issues: Option<u64>,
    pub totals: MetricsCountSummary,
    pub by_repo: Vec<UniversalRepoSummary>,
    pub daily: Vec<UniversalDailyRow>,
    pub runs: UniversalRunsSummary,
    pub prs: Vec<UniversalPrRow>,
    pub sources: UniversalSourcesSummary,
}

pub fn detect_autopilot_pr_signals(
    pr: &UniversalPrInput,
    ledger_pr_numbers: &HashSet<u64>,
    autopilot_label: &str,
) -> Vec<String> {
    let mut signals = Vec::new();
    if pr.number > 0 && ledger_pr_numbers.contains(&pr.number) {
        signals.push("ledger".to_string());
    }
    if ap_branch_re().is_match(&pr.head_ref) {
        signals.push("branch".to_string());
    }
    if ap_break_it_re().is_match(&pr.body) && ap_review_re().is_match(&pr.body) {
        signals.push("body".to_string());
    }
    let lbl = if autopilot_label.trim().is_empty() {
        "pdd:autopilot"
    } else {
        autopilot_label.trim()
    };
    if pr.labels.iter().any(|l| l.eq_ignore_ascii_case(lbl)) {
        signals.push("label".to_string());
    }
    signals
}

fn build_revert_sets(
    commit_messages: &[String],
    ledger_entries: &[Value],
) -> (Vec<String>, HashSet<u64>) {
    let mut shas: HashSet<String> = HashSet::new();
    let mut prs: HashSet<u64> = HashSet::new();
    for msg in commit_messages {
        if msg.is_empty() {
            continue;
        }
        for cap in git_revert_re().captures_iter(msg) {
            shas.insert(cap[1].to_ascii_lowercase());
        }
        let first_line = msg.lines().next().unwrap_or("").trim();
        if let Some(cap) = gh_revert_re().captures(first_line) {
            let num_str = cap.get(1).or(cap.get(2)).or(cap.get(3)).map(|m| m.as_str());
            if let Some(n) = num_str
                .and_then(|s| s.parse::<u64>().ok())
                .filter(|&n| n > 0)
            {
                prs.insert(n);
            }
        }
    }
    for e in ledger_entries {
        if e.get("event").and_then(Value::as_str) != Some("investigate")
            || e.get("tripped").and_then(Value::as_bool) != Some(true)
        {
            continue;
        }
        let Some(ev) = e.get("evidence").and_then(Value::as_object) else {
            continue;
        };
        for k in ["revertedPrNumber", "prNumber"] {
            if let Some(n) = ev.get(k).and_then(Value::as_u64).filter(|&n| n > 0) {
                prs.insert(n);
            }
        }
        for k in ["revertedSha", "headSha"] {
            if let Some(s) = norm_sha(ev.get(k).and_then(Value::as_str)) {
                shas.insert(s);
            }
        }
    }
    (shas.into_iter().collect(), prs)
}

pub fn classify_ledger_run(e: &Value) -> Option<&'static str> {
    if e.get("event").and_then(Value::as_str) != Some("tick") {
        return None;
    }
    let raw = match e.get("status").and_then(Value::as_str) {
        Some(s) if !s.trim().is_empty() => s,
        _ => e.get("outcome").and_then(Value::as_str).unwrap_or(""),
    };
    let st = raw.trim().to_ascii_lowercase();
    if matches!(st.as_str(), "idle" | "skipped") {
        return None;
    }
    if e.get("prNumber")
        .and_then(Value::as_u64)
        .is_some_and(|n| n > 0)
        && e.get("stage").and_then(Value::as_str) != Some("land")
    {
        return Some("prOpened");
    }
    match st.as_str() {
        "out-of-scope" | "out_of_scope" => Some("outOfScope"),
        "already-fixed" => Some("alreadyFixed"),
        "needs-person" => Some("needsPerson"),
        "review-before-exec-hold" => Some("verifyHold"),
        "repair-exhausted" => Some("repairExhausted"),
        "failed" | "land-failed" | "land-verify-failed" => Some("failed"),
        _ => Some("other"),
    }
}

fn web_pr_url(raw_url: Option<&str>, repo: &str, number: u64) -> String {
    if let Some(cand) = raw_url {
        if let Some(rest) = cand.strip_prefix("https://github.com/") {
            if !rest.is_empty() && !has_ctrl(cand) {
                return cand.to_string();
            }
        }
    }
    format!("https://github.com/{repo}/pull/{number}")
}

fn parse_entry_ms(v: Option<&Value>) -> Option<i64> {
    let val = v?;
    if let Some(n) = val.as_i64() {
        return (n.abs() <= MAX_DATE_MS).then_some(n);
    }
    val.as_str()
        .and_then(parse_timestamp_ms)
        .filter(|ms| ms.abs() <= MAX_DATE_MS)
}

pub fn calculate_universal_metrics_report(
    repos: &[UniversalRepoInput],
    window_spec: &UniversalWindowSpec,
    now_ms: i64,
) -> UniversalMetricsReport {
    let in_win = |ms: i64| -> bool {
        ms >= window_spec.since_ms
            && if window_spec.inclusive_end {
                ms <= window_spec.until_ms
            } else {
                ms < window_spec.until_ms
            }
    };
    let ds = parse_day_start(&window_spec.day_start).unwrap_or(DayStart {
        hour: 0,
        minute: 0,
        text: "00:00".to_string(),
    });

    let mut totals = RawCounts::default();
    let mut runs = LedgerRunCounts::default();
    let mut by_repo = Vec::new();
    let mut prs = Vec::new();
    let mut warnings = Vec::new();
    let mut daily_counts: HashMap<String, RawCounts> = window_spec
        .buckets
        .iter()
        .map(|b| (b.iso_date.clone(), RawCounts::default()))
        .collect();

    let mut open_issues_total = 0u64;
    let mut open_issues_known = false;
    let mut any_ledger = false;
    let mut gh_live = 0usize;
    let mut gh_offline = 0usize;

    for r in repos {
        let mut rc = RawCounts::default();
        let mut rr = LedgerRunCounts::default();
        let mut ledger_prs: HashSet<u64> = HashSet::new();
        for e in &r.ledger_entries {
            if e.get("event").and_then(Value::as_str) == Some("tick") {
                if let Some(n) = e.get("prNumber").and_then(Value::as_u64).filter(|&n| n > 0) {
                    ledger_prs.insert(n);
                }
            }
            if let Some(at_ms) = parse_entry_ms(e.get("at")) {
                if in_win(at_ms) {
                    if let Some(bucket) = classify_ledger_run(e) {
                        rr.bump(bucket);
                        runs.bump(bucket);
                    }
                }
            }
        }
        if r.ledger_available {
            any_ledger = true;
        }
        if r.github_status == "live" {
            gh_live += 1;
        } else if r.github_status == "offline" {
            gh_offline += 1;
        }
        if let Some(ref w) = r.warning {
            warnings.push(format!("{}: {w}", r.repo));
        }
        if let Some(oi) = r.open_issues {
            open_issues_total += oi;
            open_issues_known = true;
        }

        let (reverted_shas, reverted_prs) =
            build_revert_sets(&r.commit_messages, &r.ledger_entries);
        let mut seen = HashSet::new();
        for raw in &r.prs {
            if raw.number == 0 || !seen.insert(raw.number) {
                continue;
            }
            let signals = detect_autopilot_pr_signals(raw, &ledger_prs, &r.autopilot_label);
            if signals.is_empty() {
                continue;
            }
            let created_ms = raw.created_at.as_deref().and_then(parse_timestamp_ms);
            let merged_ms = raw.merged_at.as_deref().and_then(parse_timestamp_ms);
            let closed_ms = raw.closed_at.as_deref().and_then(parse_timestamp_ms);
            let state = if merged_ms.is_some() || raw.state.eq_ignore_ascii_case("MERGED") {
                "merged"
            } else if raw.state.eq_ignore_ascii_case("open") {
                "open"
            } else {
                "closed"
            };
            if state == "merged" {
                if let Some(mms) = merged_ms.filter(|&m| in_win(m)) {
                    rc.merged_in_window += 1;
                    totals.merged_in_window += 1;
                    if let Ok(bd) = bucket_day_for_ms(mms, &window_spec.timezone, &ds) {
                        if let Some(d_row) = daily_counts.get_mut(&bd.iso_date) {
                            d_row.merged_in_window += 1;
                        }
                    }
                }
            }
            let Some(cms) = created_ms.filter(|&c| in_win(c)) else {
                continue;
            };
            let merge_sha = norm_sha(raw.merge_commit_sha.as_deref());
            let reverted = state == "merged"
                && (reverted_prs.contains(&raw.number)
                    || merge_sha
                        .as_deref()
                        .is_some_and(|ms| reverted_shas.iter().any(|rs| same_sha_prefix(rs, ms))));
            let day = bucket_day_for_ms(cms, &window_spec.timezone, &ds)
                .map(|b| b.iso_date)
                .unwrap_or_default();

            let bump_acc = |acc: &mut RawCounts| {
                acc.opened += 1;
                match state {
                    "merged" => acc.merged += 1,
                    "open" => acc.open += 1,
                    _ => acc.closed_unmerged += 1,
                }
                if reverted {
                    acc.reverted += 1;
                }
            };
            bump_acc(&mut rc);
            bump_acc(&mut totals);
            if let Some(d_row) = daily_counts.get_mut(&day) {
                bump_acc(d_row);
            }
            let title: String = raw.title.split_whitespace().collect::<Vec<_>>().join(" ");
            prs.push(UniversalPrRow {
                repo: r.repo.clone(),
                number: raw.number,
                title,
                state: state.to_string(),
                reverted,
                url: web_pr_url(raw.url.as_deref(), &r.repo, raw.number),
                head_ref: raw.head_ref.clone(),
                created_at: utc_ms_to_iso(cms),
                merged_at: merged_ms.map(utc_ms_to_iso),
                closed_at: closed_ms.map(utc_ms_to_iso),
                day,
                detected_by: signals,
            });
        }

        rr.finalize();
        by_repo.push(UniversalRepoSummary {
            repo: r.repo.clone(),
            open_issues: r.open_issues,
            ledger_available: r.ledger_available,
            github_status: if r.github_status.is_empty() {
                "live".to_string()
            } else {
                r.github_status.clone()
            },
            counts: rc.finalize(),
            runs: rr,
        });
    }

    runs.finalize();

    prs.sort_by(|a, b| {
        b.created_at
            .cmp(&a.created_at)
            .then_with(|| b.number.cmp(&a.number))
    });
    let daily: Vec<UniversalDailyRow> = window_spec
        .buckets
        .iter()
        .rev()
        .map(|b| {
            let c = daily_counts.remove(&b.iso_date).unwrap_or_default();
            UniversalDailyRow {
                iso_date: b.iso_date.clone(),
                label: b.label.clone(),
                start_iso: b.start_iso.clone(),
                end_iso: b.end_iso.clone(),
                counts: c.finalize(),
            }
        })
        .collect();

    let github_summary = if !repos.is_empty() && gh_live == repos.len() {
        "live"
    } else if !repos.is_empty() && gh_offline == repos.len() {
        "offline"
    } else if gh_live > 0 {
        "partial"
    } else {
        "unavailable"
    };

    UniversalMetricsReport {
        schema: METRICS_SCHEMA.to_string(),
        generated_at: utc_ms_to_iso(now_ms),
        repos: repos.iter().map(|r| r.repo.clone()).collect(),
        window: UniversalWindowMeta {
            label: window_spec.label.clone(),
            timezone: window_spec.timezone.clone(),
            day_start: window_spec.day_start.clone(),
            since_iso: window_spec.since_iso.clone(),
            until_iso: window_spec.until_iso.clone(),
            since_local: window_spec.since_local.clone(),
            until_local: window_spec.until_local.clone(),
        },
        open_issues: open_issues_known.then_some(open_issues_total),
        totals: totals.finalize(),
        by_repo,
        daily,
        runs: UniversalRunsSummary {
            ledger_available: any_ledger,
            counts: runs,
        },
        prs,
        sources: UniversalSourcesSummary {
            github: github_summary.to_string(),
            ledger: if any_ledger { "present" } else { "absent" }.to_string(),
            warnings,
        },
    }
}

fn fmt_pct(pct: Option<f64>, num: u64, den: u64) -> String {
    match pct {
        None => format!("n/a ({num}/{den})"),
        Some(v) => format!("{v:.1}% ({num}/{den})"),
    }
}

fn shown_days_of(report: &UniversalMetricsReport) -> Vec<&UniversalDailyRow> {
    let active: Vec<&UniversalDailyRow> = report
        .daily
        .iter()
        .filter(|d| d.counts.opened > 0)
        .collect();
    if !active.is_empty() {
        active
    } else {
        report.daily.iter().take(7).collect()
    }
}

fn text_header(label: &str, w: usize) -> String {
    format!(
        "{label:<w$}  {:>6}  {:>6}  {:>4}  {:>6}  {:>8}  {:>15}  {:>14}",
        "Opened", "Merged", "Open", "Closed", "Reverted", "Merged/Decided", "Merged/Opened"
    )
}

fn text_row(name: &str, w: usize, r: &MetricsCountSummary) -> String {
    format!(
        "{name:<w$}  {:>6}  {:>6}  {:>4}  {:>6}  {:>8}  {:>15}  {:>14}",
        r.opened,
        r.merged,
        r.open,
        r.closed_unmerged,
        r.reverted,
        fmt_pct(r.merge_rate_decided_pct, r.merged, r.decided),
        fmt_pct(r.merge_rate_opened_pct, r.merged, r.opened),
    )
}

pub fn format_universal_metrics_text(report: &UniversalMetricsReport) -> String {
    let t = &report.totals;
    let open_suffix = report
        .open_issues
        .map(|n| format!(" · Open issues: {n}"))
        .unwrap_or_default();
    let mut lines = vec![
        format!("PDD Autopilot Metrics · {}", report.repos.join(", ")),
        format!(
            "Window: {} · {} -> {} {} (day start {}){open_suffix}",
            report.window.label,
            report.window.since_local,
            report.window.until_local,
            report.window.timezone,
            report.window.day_start
        ),
        String::new(),
        "Summary".to_string(),
        format!(
            "  Autopilot PRs opened:  {} ({} merged · {} open · {} closed unmerged · {} reverted)",
            t.opened, t.merged, t.open, t.closed_unmerged, t.reverted
        ),
        format!(
            "  Merge rate (decided):  {}",
            fmt_pct(t.merge_rate_decided_pct, t.merged, t.decided)
        ),
        format!(
            "  Merge rate (opened):   {}",
            fmt_pct(t.merge_rate_opened_pct, t.merged, t.opened)
        ),
        format!(
            "  Reverted / regressed:  {} of merged",
            fmt_pct(t.regression_rate_pct, t.reverted, t.merged)
        ),
        format!(
            "  Merged in window:      {} Autopilot PR{}",
            t.merged_in_window,
            if t.merged_in_window == 1 { "" } else { "s" }
        ),
    ];
    if report.by_repo.len() > 1 {
        let rw = report
            .by_repo
            .iter()
            .map(|r| r.repo.len())
            .max()
            .unwrap_or(12)
            .max(12);
        lines.push(String::new());
        lines.push("By Repository".to_string());
        lines.push(text_header("Repo", rw));
        for r in &report.by_repo {
            lines.push(text_row(&r.repo, rw, &r.counts));
        }
    }
    let days = shown_days_of(report);
    if !days.is_empty() {
        lines.push(String::new());
        lines.push(format!(
            "Daily ({}-{} {})",
            report.window.day_start, report.window.day_start, report.window.timezone
        ));
        lines.push(text_header("Day", 11));
        for d in days {
            lines.push(text_row(&d.label, 11, &d.counts));
        }
    }
    if report.runs.ledger_available {
        let r = &report.runs.counts;
        let other_part = if r.other > 0 {
            format!(" · other={}", r.other)
        } else {
            String::new()
        };
        lines.push(String::new());
        lines.push(format!(
            "Run Outcomes (local ledger · {} run{} · {} eligible)",
            r.total,
            if r.total == 1 { "" } else { "s" },
            r.eligible
        ));
        lines.push(format!(
            "  pr-opened={} · already-fixed={} · needs-person={} · verify-hold={} · repair-exhausted={} · failed={} · out-of-scope={}{other_part}",
            r.pr_opened,
            r.already_fixed,
            r.needs_person,
            r.verify_hold,
            r.repair_exhausted,
            r.failed,
            r.out_of_scope
        ));
        lines.push(format!(
            "  PR rate (eligible):    {}",
            fmt_pct(r.pr_rate_eligible_pct, r.pr_opened, r.eligible)
        ));
    }
    if !report.prs.is_empty() {
        lines.push(String::new());
        lines.push(format!("Autopilot PRs ({})", report.prs.len()));
        for p in &report.prs {
            let ref_txt = if report.repos.len() > 1 {
                format!("{}#{}", p.repo, p.number)
            } else {
                format!("#{}", p.number)
            };
            let title = if p.title.chars().count() > 68 {
                let head: String = p.title.chars().take(65).collect();
                format!("{head}...")
            } else {
                p.title.clone()
            };
            let badge = format!("[{}]", if p.reverted { "reverted" } else { &p.state });
            lines.push(format!("  {ref_txt}  {badge:<10}  {title}  {}", p.url));
        }
    } else {
        lines.push(String::new());
        lines.push("Autopilot PRs: none opened in this window.".to_string());
    }
    let ledger_desc = if report.sources.ledger == "present" {
        "present"
    } else {
        "not present on this machine"
    };
    lines.push(String::new());
    lines.push(format!(
        "Sources: GitHub API ({}) · Local ledger ({ledger_desc})",
        report.sources.github
    ));
    for w in &report.sources.warnings {
        lines.push(format!("Note: {w}"));
    }
    lines.join("\n")
}

pub fn format_universal_metrics_markdown(report: &UniversalMetricsReport) -> String {
    let t = &report.totals;
    let open_suffix = report
        .open_issues
        .map(|n| format!(" · Open issues: {n}"))
        .unwrap_or_default();
    let md_row = |label: &str, r: &MetricsCountSummary, bold: bool| -> String {
        let wrap = |v: String| if bold { format!("**{v}**") } else { v };
        format!(
            "| {} | {} | {} | {} | {} | {} | {} | {} |",
            wrap(label.to_string()),
            wrap(r.opened.to_string()),
            wrap(r.merged.to_string()),
            wrap(r.open.to_string()),
            wrap(r.closed_unmerged.to_string()),
            wrap(r.reverted.to_string()),
            wrap(fmt_pct(r.merge_rate_decided_pct, r.merged, r.decided)),
            wrap(fmt_pct(r.merge_rate_opened_pct, r.merged, r.opened)),
        )
    };
    let repos_md: Vec<String> = report.repos.iter().map(|r| format!("`{r}`")).collect();
    let mut lines = vec![
        format!(
            "**PDD Autopilot Metrics** · {} · {} (`{}-{}` `{}`){open_suffix}",
            repos_md.join(", "),
            report.window.label,
            report.window.day_start,
            report.window.day_start,
            report.window.timezone
        ),
        String::new(),
        "| Day | Opened | Merged | Open | Closed | Reverted | Merged / Decided | Merged / Opened |"
            .to_string(),
        "|---|---:|---:|---:|---:|---:|---:|---:|".to_string(),
    ];
    for d in shown_days_of(report) {
        lines.push(md_row(&d.label, &d.counts, false));
    }
    lines.push(md_row("Total", t, true));
    if report.by_repo.len() > 1 {
        lines.push(String::new());
        lines.push(
            "| Repository | Opened | Merged | Open | Closed | Reverted | Merged / Decided | Merged / Opened |"
                .to_string(),
        );
        lines.push("|---|---:|---:|---:|---:|---:|---:|---:|".to_string());
        for r in &report.by_repo {
            lines.push(md_row(&format!("`{}`", r.repo), &r.counts, false));
        }
    }
    if report.runs.ledger_available {
        let r = &report.runs.counts;
        let other_part = if r.other > 0 {
            format!(" · {} other", r.other)
        } else {
            String::new()
        };
        lines.push(String::new());
        lines.push(format!(
            "**Runs ({}, {} eligible · PR rate {}):** {} pr-opened · {} already-fixed · {} needs-person · {} verify-hold · {} repair-exhausted · {} failed · {} out-of-scope{other_part}",
            r.total,
            r.eligible,
            fmt_pct(r.pr_rate_eligible_pct, r.pr_opened, r.eligible),
            r.pr_opened,
            r.already_fixed,
            r.needs_person,
            r.verify_hold,
            r.repair_exhausted,
            r.failed,
            r.out_of_scope
        ));
    }
    if !report.prs.is_empty() {
        lines.push(String::new());
        lines.push(format!("**Autopilot PRs ({}):**", report.prs.len()));
        for p in &report.prs {
            let ref_txt = if report.repos.len() > 1 {
                format!("{}#{}", p.repo, p.number)
            } else {
                format!("#{}", p.number)
            };
            let st = if p.reverted { "reverted" } else { &p.state };
            lines.push(format!("- {ref_txt} (`{st}`) — {} ({})", p.title, p.url));
        }
    } else {
        lines.push(String::new());
        lines.push("No Autopilot PRs opened in this window.".to_string());
    }
    lines.join("\n")
}

#[derive(Debug, Clone, Default)]
pub struct ParsedUniversalMetricsArgs {
    pub repos: Vec<String>,
    pub tz: Option<String>,
    pub day_start: Option<String>,
    pub window: Option<String>,
    pub since: Option<String>,
    pub until: Option<String>,
    pub json_mode: bool,
    pub markdown_mode: bool,
    pub offline: bool,
}

pub fn has_universal_metrics_flags(argv: &[String]) -> bool {
    argv.iter().any(|a| {
        matches!(
            a.as_str(),
            "--tz"
                | "--day-start"
                | "--window"
                | "--since"
                | "--until"
                | "--markdown"
                | "--offline"
        )
    })
}

pub fn parse_universal_metrics_argv(
    argv: &[String],
) -> Result<ParsedUniversalMetricsArgs, MetricsInputError> {
    let mut out = ParsedUniversalMetricsArgs::default();
    let mut seen_repo_keys = HashSet::new();
    let mut i = 0usize;
    while i < argv.len() {
        let tok = &argv[i];
        i += 1;
        match tok.as_str() {
            "--json" => out.json_mode = true,
            "--markdown" => out.markdown_mode = true,
            "--offline" => out.offline = true,
            "--tz" | "--timezone" => {
                let val = argv
                    .get(i)
                    .map(|s| s.trim())
                    .filter(|s| !s.is_empty())
                    .ok_or_else(|| {
                        MetricsInputError::new(
                            "missing_value",
                            format!("Option \"{tok}\" requires a value."),
                        )
                    })?;
                i += 1;
                out.tz = Some(val.to_string());
            }
            "--day-start" => {
                let val = argv
                    .get(i)
                    .map(|s| s.trim())
                    .filter(|s| !s.is_empty())
                    .ok_or_else(|| {
                        MetricsInputError::new(
                            "missing_value",
                            "Option \"--day-start\" requires a value.",
                        )
                    })?;
                i += 1;
                out.day_start = Some(val.to_string());
            }
            "--window" => {
                let val = argv
                    .get(i)
                    .map(|s| s.trim())
                    .filter(|s| !s.is_empty())
                    .ok_or_else(|| {
                        MetricsInputError::new(
                            "missing_value",
                            "Option \"--window\" requires a value.",
                        )
                    })?;
                i += 1;
                out.window = Some(val.to_string());
            }
            "--since" => {
                let val = argv
                    .get(i)
                    .map(|s| s.trim())
                    .filter(|s| !s.is_empty())
                    .ok_or_else(|| {
                        MetricsInputError::new(
                            "missing_value",
                            "Option \"--since\" requires a value.",
                        )
                    })?;
                i += 1;
                out.since = Some(val.to_string());
            }
            "--until" => {
                let val = argv
                    .get(i)
                    .map(|s| s.trim())
                    .filter(|s| !s.is_empty())
                    .ok_or_else(|| {
                        MetricsInputError::new(
                            "missing_value",
                            "Option \"--until\" requires a value.",
                        )
                    })?;
                i += 1;
                out.until = Some(val.to_string());
            }
            "--repo" => {
                let val = argv
                    .get(i)
                    .map(|s| s.trim())
                    .filter(|s| !s.is_empty())
                    .ok_or_else(|| {
                        MetricsInputError::new(
                            "missing_value",
                            "Option \"--repo\" requires a value.",
                        )
                    })?;
                i += 1;
                for part in val.split(',') {
                    let trimmed = part.trim();
                    if trimmed.is_empty() {
                        continue;
                    }
                    let valid = validate_repo_name(trimmed)
                        .map_err(|e| MetricsInputError::new("invalid_repo", e))?;
                    let key = valid.to_ascii_lowercase();
                    if seen_repo_keys.insert(key) {
                        out.repos.push(valid);
                    }
                }
            }
            other => {
                return Err(MetricsInputError::new(
                    "unknown_option",
                    format!("Unknown metrics option \"{other}\"."),
                ));
            }
        }
    }
    if out.json_mode && out.markdown_mode {
        return Err(MetricsInputError::new(
            "conflicting_format",
            "Choose either --json or --markdown, not both.",
        ));
    }
    Ok(out)
}

fn short_hash_12(input: &str) -> String {
    let mut hasher = Sha256::new();
    hasher.update(input.as_bytes());
    let hex_str = hex::encode(hasher.finalize());
    hex_str.chars().take(12).collect()
}

fn resolve_autopilot_state_root(
    state_root_override: Option<&Path>,
    env: &BTreeMap<String, String>,
) -> PathBuf {
    if let Some(p) = state_root_override {
        return p.to_path_buf();
    }
    if let Some(v) = env
        .get("PDD_AUTOPILOT_STATE_DIR")
        .filter(|s| !s.trim().is_empty())
    {
        return PathBuf::from(v.trim());
    }
    if let Some(v) = env.get("PDD_STATE_DIR").filter(|s| !s.trim().is_empty()) {
        return PathBuf::from(v.trim()).join("autopilot");
    }
    let home = env
        .get("HOME")
        .filter(|s| !s.trim().is_empty())
        .map(PathBuf::from)
        .or_else(dirs::home_dir)
        .unwrap_or_else(|| PathBuf::from("/tmp"));
    home.join(".pdd").join("autopilot")
}

fn read_local_repo_ledger(state_root: &Path, repo: &str) -> (bool, Vec<Value>) {
    let file = state_root.join("ledger").join(format!(
        "{}.jsonl",
        short_hash_12(&repo.to_ascii_lowercase())
    ));
    let Ok(meta) = fs::symlink_metadata(&file) else {
        return (false, Vec::new());
    };
    if !meta.file_type().is_file() || meta.file_type().is_symlink() {
        return (false, Vec::new());
    }
    let Ok(raw) = fs::read_to_string(&file) else {
        return (false, Vec::new());
    };
    let mut entries = Vec::new();
    for line in raw.lines() {
        let t = line.trim();
        if t.is_empty() {
            continue;
        }
        if let Ok(v) = serde_json::from_str::<Value>(t) {
            entries.push(v);
        }
    }
    if entries.len() > 5000 {
        let drop_n = entries.len() - 5000;
        entries.drain(..drop_n);
    }
    (true, entries)
}

fn synthesize_prs_from_ledger(repo: &str, entries: &[Value]) -> Vec<UniversalPrInput> {
    let mut by_pr: BTreeMap<u64, UniversalPrInput> = BTreeMap::new();
    for e in entries {
        if e.get("event").and_then(Value::as_str) != Some("tick") {
            continue;
        }
        let Some(pr_num) = e.get("prNumber").and_then(Value::as_u64).filter(|&n| n > 0) else {
            continue;
        };
        let merge_action = e.get("mergeAction").and_then(Value::as_str).unwrap_or("");
        let merged = e.get("executed").and_then(Value::as_bool) == Some(true)
            && matches!(merge_action, "merge-squash" | "merge-commit");
        let issue = e.get("issue").and_then(Value::as_u64);
        let at = e.get("at").and_then(Value::as_str).map(String::from);
        let prev = by_pr.get(&pr_num);
        let created_at = prev
            .and_then(|p| p.created_at.clone())
            .or_else(|| at.clone());
        let merged_at = if merged {
            at.clone()
        } else {
            prev.and_then(|p| p.merged_at.clone())
        };
        let title = match issue {
            Some(n) => format!("Autopilot PR #{pr_num} (issue #{n})"),
            None => format!("Autopilot PR #{pr_num}"),
        };
        let head_ref = issue.map(|n| format!("pdd/issue-{n}")).unwrap_or_default();
        let merge_sha = e
            .get("mergeSha")
            .or_else(|| e.get("headSha"))
            .and_then(Value::as_str)
            .map(String::from);
        by_pr.insert(
            pr_num,
            UniversalPrInput {
                number: pr_num,
                title,
                state: if merged { "MERGED" } else { "OPEN" }.to_string(),
                head_ref,
                created_at,
                merged_at,
                closed_at: if merged { at } else { None },
                url: Some(format!("https://github.com/{repo}/pull/{pr_num}")),
                body: String::new(),
                merge_commit_sha: merge_sha,
                labels: Vec::new(),
            },
        );
    }
    by_pr.into_values().collect()
}

fn pr_from_value(v: &Value) -> Option<UniversalPrInput> {
    let obj = v.as_object()?;
    let number = obj.get("number")?.as_u64().filter(|&n| n > 0)?;
    let labels: Vec<String> = if let Some(nodes) = obj
        .get("labels")
        .and_then(|l| l.get("nodes"))
        .and_then(Value::as_array)
    {
        nodes
            .iter()
            .filter_map(|n| n.get("name").and_then(Value::as_str).map(String::from))
            .collect()
    } else if let Some(arr) = obj.get("labels").and_then(Value::as_array) {
        arr.iter()
            .filter_map(|n| {
                n.as_str()
                    .or_else(|| n.get("name").and_then(Value::as_str))
                    .map(String::from)
            })
            .collect()
    } else {
        Vec::new()
    };
    Some(UniversalPrInput {
        number,
        title: obj
            .get("title")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string(),
        state: obj
            .get("state")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string(),
        head_ref: obj
            .get("headRefName")
            .or_else(|| obj.get("headRef"))
            .or_else(|| obj.get("head").and_then(|h| h.get("ref")))
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string(),
        created_at: obj
            .get("createdAt")
            .or_else(|| obj.get("created_at"))
            .and_then(Value::as_str)
            .map(String::from),
        merged_at: obj
            .get("mergedAt")
            .or_else(|| obj.get("merged_at"))
            .and_then(Value::as_str)
            .map(String::from),
        closed_at: obj
            .get("closedAt")
            .or_else(|| obj.get("closed_at"))
            .and_then(Value::as_str)
            .map(String::from),
        url: obj
            .get("html_url")
            .or_else(|| obj.get("url"))
            .and_then(Value::as_str)
            .map(String::from),
        body: obj
            .get("body")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string(),
        merge_commit_sha: obj
            .get("mergeCommitSha")
            .or_else(|| obj.get("merge_commit_sha"))
            .or_else(|| obj.get("mergeCommit").and_then(|m| m.get("oid")))
            .and_then(Value::as_str)
            .map(String::from),
        labels,
    })
}

fn gh_api_json(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    args: &[String],
) -> Result<Value, String> {
    let mut run_env = env.clone();
    run_env
        .entry("GH_PROMPT_DISABLED".to_string())
        .or_insert_with(|| "1".to_string());
    let res = run_direct_command("gh", args, cwd, &run_env, 30_000);
    if res.timed_out() {
        return Err("gh api timed out".to_string());
    }
    if let Some(err) = res.spawn_error() {
        return Err(err.to_string());
    }
    if let Some(parsed) = github_reply(res.stdout()) {
        if !(200..300).contains(&parsed.status) {
            return Err(format!("HTTP {}", parsed.status));
        }
        return serde_json::from_str::<Value>(&parsed.body).map_err(|e| e.to_string());
    }
    if res.exit_code() != Some(0) {
        let msg = res.stderr().trim();
        return Err(if msg.is_empty() {
            format!("gh exited {:?}", res.exit_code())
        } else {
            msg.to_string()
        });
    }
    serde_json::from_str::<Value>(res.stdout()).map_err(|e| e.to_string())
}

struct RepoGithubData {
    prs: Vec<UniversalPrInput>,
    commits: Vec<String>,
    open_issues: Option<u64>,
}

fn fetch_repo_github_data(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    repo: &str,
    since_ms: i64,
    since_iso: &str,
) -> Result<RepoGithubData, String> {
    let Some((owner, name)) = repo.split_once('/') else {
        return Err(format!("Invalid repo {repo}"));
    };
    let mut prs: Option<Vec<UniversalPrInput>> = None;
    let mut open_issues: Option<u64> = None;

    // 1. Try GraphQL first
    let mut gql_prs = Vec::new();
    let mut cursor: Option<String> = None;
    let mut gql_ok = true;
    for page in 1..=MAX_PR_PAGES {
        let mut args = vec![
            "api".to_string(),
            "graphql".to_string(),
            "-f".to_string(),
            format!("query={REPO_PRS_QUERY}"),
            "-f".to_string(),
            format!("owner={owner}"),
            "-f".to_string(),
            format!("repo={name}"),
        ];
        if let Some(ref c) = cursor {
            args.push("-f".to_string());
            args.push(format!("cursor={c}"));
        }
        let Ok(val) = gh_api_json(cwd, env, &args) else {
            gql_ok = false;
            break;
        };
        let Some(repo_node) = val.pointer("/data/repository") else {
            gql_ok = false;
            break;
        };
        let Some(nodes) = repo_node
            .pointer("/pullRequests/nodes")
            .and_then(Value::as_array)
        else {
            gql_ok = false;
            break;
        };
        if page == 1 {
            open_issues = repo_node
                .pointer("/issues/totalCount")
                .and_then(Value::as_u64);
        }
        let last_updated = nodes
            .last()
            .and_then(|n| n.get("updatedAt").and_then(Value::as_str))
            .and_then(parse_timestamp_ms);
        for n in nodes {
            if let Some(pr) = pr_from_value(n) {
                gql_prs.push(pr);
            }
        }
        let has_next = repo_node
            .pointer("/pullRequests/pageInfo/hasNextPage")
            .and_then(Value::as_bool)
            .unwrap_or(false);
        let end_cursor = repo_node
            .pointer("/pullRequests/pageInfo/endCursor")
            .and_then(Value::as_str)
            .map(String::from);
        if !has_next || end_cursor.is_none() || last_updated.is_some_and(|u| u < since_ms) {
            break;
        }
        cursor = end_cursor;
    }
    if gql_ok {
        prs = Some(gql_prs);
    }

    // 2. Fallback to REST pulls
    let prs = match prs {
        Some(list) => list,
        None => {
            let mut rest_prs = Vec::new();
            for page in 1..=MAX_PR_PAGES {
                let endpoint = format!(
                    "repos/{owner}/{name}/pulls?state=all&sort=updated&direction=desc&per_page=100&page={page}"
                );
                let val = gh_api_json(cwd, env, &["api".to_string(), endpoint])?;
                let Some(arr) = val.as_array() else {
                    return Err("Unexpected GitHub pulls response.".to_string());
                };
                let last_updated = arr
                    .last()
                    .and_then(|n| {
                        n.get("updated_at")
                            .or_else(|| n.get("updatedAt"))
                            .and_then(Value::as_str)
                    })
                    .and_then(parse_timestamp_ms);
                for n in arr {
                    if let Some(pr) = pr_from_value(n) {
                        rest_prs.push(pr);
                    }
                }
                if arr.len() < 100 || last_updated.is_some_and(|u| u < since_ms) {
                    break;
                }
            }
            rest_prs
        }
    };

    let mut commit_messages = Vec::new();
    let has_merged = prs
        .iter()
        .any(|p| p.merged_at.is_some() || p.state.eq_ignore_ascii_case("MERGED"));
    if has_merged {
        let encoded_since = since_iso.replace(':', "%3A");
        let endpoint = format!("repos/{owner}/{name}/commits?since={encoded_since}&per_page=100");
        if let Ok(Value::Array(arr)) = gh_api_json(cwd, env, &["api".to_string(), endpoint]) {
            for c in arr {
                if let Some(msg) = c
                    .get("message")
                    .or_else(|| c.pointer("/commit/message"))
                    .and_then(Value::as_str)
                {
                    commit_messages.push(msg.to_string());
                }
            }
        }
    }
    Ok(RepoGithubData {
        prs,
        commits: commit_messages,
        open_issues,
    })
}

#[derive(Debug, Clone)]
pub struct UniversalMetricsCommandResult {
    pub exit_code: i32,
    pub stdout: String,
    pub stderr: String,
    pub report: Option<UniversalMetricsReport>,
}

/// Run the universal 0.1.57 `pdd metrics` command (PR #3776).
pub fn run_universal_metrics(
    argv: &[String],
    cwd: &Path,
    state_root_override: Option<&Path>,
    env: &BTreeMap<String, String>,
    now_ms_override: Option<i64>,
) -> UniversalMetricsCommandResult {
    let parsed = match parse_universal_metrics_argv(argv) {
        Ok(p) => p,
        Err(err) => {
            return UniversalMetricsCommandResult {
                exit_code: err.exit_code,
                stdout: String::new(),
                stderr: format!("{}\n", err.message),
                report: None,
            };
        }
    };

    let mut repos = parsed.repos;
    if repos.is_empty() {
        let origin = git_exec(cwd, &["remote", "get-url", "origin"]);
        if origin.ok() {
            if let Some(slug) = github_origin_repository(origin.stdout_utf8().trim()) {
                repos.push(slug);
            }
        }
    }
    if repos.is_empty() {
        return UniversalMetricsCommandResult {
            exit_code: 2,
            stdout: String::new(),
            stderr: "No GitHub repository detected. Run inside a Git checkout or pass --repo OWNER/REPO.\n".to_string(),
            report: None,
        };
    }

    let now_ms = now_ms_override.unwrap_or_else(now_utc_ms);
    let tz = parsed
        .tz
        .as_deref()
        .or_else(|| {
            env.get("TZ")
                .map(String::as_str)
                .filter(|s| !s.trim().is_empty())
        })
        .unwrap_or("UTC");
    let day_start = parsed.day_start.as_deref().unwrap_or("00:00");
    let has_bounds = parsed.since.is_some() || parsed.until.is_some();
    let window_opt = match parsed.window.as_deref() {
        Some(w) => Some(w),
        None if !has_bounds => Some("7d"),
        None => None,
    };

    let window_spec = match resolve_time_window(&TimeWindowRequest {
        now_ms,
        tz,
        day_start,
        window: window_opt,
        since: parsed.since.as_deref(),
        until: parsed.until.as_deref(),
    }) {
        Ok(w) => w,
        Err(err) => {
            return UniversalMetricsCommandResult {
                exit_code: err.exit_code,
                stdout: String::new(),
                stderr: format!("{}\n", err.message),
                report: None,
            };
        }
    };

    let state_root = resolve_autopilot_state_root(state_root_override, env);
    let mut repo_inputs = Vec::new();
    let mut live_success = 0usize;
    let mut any_ledger = false;
    let mut first_gh_err: Option<String> = None;

    for repo in &repos {
        let (ledger_available, entries) = read_local_repo_ledger(&state_root, repo);
        if ledger_available {
            any_ledger = true;
        }
        if parsed.offline {
            repo_inputs.push(UniversalRepoInput {
                repo: repo.clone(),
                autopilot_label: "pdd:autopilot".to_string(),
                ledger_available,
                prs: synthesize_prs_from_ledger(repo, &entries),
                ledger_entries: entries,
                github_status: "offline".to_string(),
                warning: None,
                commit_messages: Vec::new(),
                open_issues: None,
            });
            continue;
        }
        match fetch_repo_github_data(cwd, env, repo, window_spec.since_ms, &window_spec.since_iso) {
            Ok(RepoGithubData {
                prs,
                commits,
                open_issues,
            }) => {
                live_success += 1;
                repo_inputs.push(UniversalRepoInput {
                    repo: repo.clone(),
                    autopilot_label: "pdd:autopilot".to_string(),
                    ledger_available,
                    ledger_entries: entries,
                    github_status: "live".to_string(),
                    warning: None,
                    prs,
                    commit_messages: commits,
                    open_issues,
                });
            }
            Err(err) => {
                let compact: String = err
                    .split_whitespace()
                    .collect::<Vec<_>>()
                    .join(" ")
                    .chars()
                    .take(180)
                    .collect();
                if first_gh_err.is_none() {
                    first_gh_err = Some(compact.clone());
                }
                let fallback_prs = if ledger_available {
                    synthesize_prs_from_ledger(repo, &entries)
                } else {
                    Vec::new()
                };
                repo_inputs.push(UniversalRepoInput {
                    repo: repo.clone(),
                    autopilot_label: "pdd:autopilot".to_string(),
                    ledger_available,
                    ledger_entries: entries,
                    github_status: "unavailable".to_string(),
                    warning: Some(format!("GitHub API unavailable ({compact})")),
                    prs: fallback_prs,
                    commit_messages: Vec::new(),
                    open_issues: None,
                });
            }
        }
    }

    if !parsed.offline && live_success == 0 && !any_ledger {
        let detail = first_gh_err.map(|e| format!(" ({e})")).unwrap_or_default();
        return UniversalMetricsCommandResult {
            exit_code: 1,
            stdout: String::new(),
            stderr: format!(
                "Could not load metrics from GitHub{detail} and no local Autopilot ledger was found. Sign in with \"gh auth login\" or pass --offline.\n"
            ),
            report: None,
        };
    }

    let report = calculate_universal_metrics_report(&repo_inputs, &window_spec, now_ms);
    let body = if parsed.json_mode {
        serde_json::to_string_pretty(&report).unwrap_or_else(|_| json!({}).to_string())
    } else if parsed.markdown_mode {
        format_universal_metrics_markdown(&report)
    } else {
        format_universal_metrics_text(&report)
    };
    UniversalMetricsCommandResult {
        exit_code: 0,
        stdout: format!("{body}\n"),
        stderr: String::new(),
        report: Some(report),
    }
}

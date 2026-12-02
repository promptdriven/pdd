//! Autopilot metrics calculation model, recording toggle config, text tables,
//! and standalone HTML report renderer (`src/metrics-model.mjs`).

use crate::core::funnel::{
    build_funnel_summary, compute_stage_funnel, evaluate_mature_cohort, fmt_pct,
    resolve_standup_window, DEFAULT_STANDUP_HOUR, DEFAULT_STANDUP_TIMEZONE,
};
use crate::core::tz::{
    format_short_date, format_short_month, local_anchor_utc_ms, local_date_parts,
    next_calendar_date, parse_calendar_date, parse_timestamp_ms, shift_calendar_days,
    utc_ms_to_iso, validate_timezone, DAY_MS,
};
use crate::incidents::investigator::{format_investigation_markdown, investigate_incidents};
use crate::incidents::regressions::{
    normalize_flake_entry, summarize_recurring_flakes, FlakeEntry, FLAKE_REPEAT_THRESHOLD,
    FLAKE_WINDOW_DAYS,
};
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

pub const SKILLS: &[&str] = &["small-change", "bug", "feature"];
pub const GATES: &[&str] = &["runtime", "vectors", "formal", "suite", "review", "ci"];
pub const ALL_GATES: &[&str] = &[
    "runtime", "vectors", "formal", "suite", "review", "ci", "e2e",
];
pub const PROMPT_CHECKS: &[&str] = &["runtime", "vectors", "formal"];

pub fn validate_repo_name(repo: &str) -> Result<String, String> {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| Regex::new(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$").expect("re"));
    let trimmed = repo.trim();
    if !re.is_match(trimmed) {
        return Err(format!(
            "Invalid repository \"{repo}\". Expected OWNER/REPO."
        ));
    }
    let mut parts = trimmed.split('/');
    let owner = parts.next().unwrap_or("");
    let name = parts.next().unwrap_or("");
    if matches!(owner, "." | "..") || matches!(name, "." | "..") {
        return Err(format!(
            "Invalid repository \"{repo}\". Expected OWNER/REPO."
        ));
    }
    Ok(trimmed.to_string())
}

pub fn normalize_skill(
    raw: Option<&str>,
    paths_only_d: bool,
    prompt_changed: Option<bool>,
    title: Option<&str>,
) -> &'static str {
    static BUG_RE: OnceLock<Regex> = OnceLock::new();
    if let Some(s) = raw {
        let clean = s.trim().to_ascii_lowercase();
        let stripped = clean.strip_prefix("pdd-").unwrap_or(&clean);
        match stripped {
            "small-change" => return "small-change",
            "bug" => return "bug",
            "feature" => return "feature",
            _ => {}
        }
    }
    if paths_only_d {
        return "small-change";
    }
    if let Some(t) = title {
        let re = BUG_RE.get_or_init(|| {
            Regex::new(r"(?i)\b(?:fix|bug|regression|broken|crash|error|fail(?:ed|ing|s)?)\b")
                .expect("re")
        });
        if re.is_match(t) {
            return "bug";
        }
    }
    if prompt_changed == Some(false) {
        return "bug";
    }
    "feature"
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct PausedInterval {
    pub repo: Option<String>,
    pub from: String,
    pub to: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct MetricsTargets {
    pub conv_min_pct: f64,
    pub max_regression_pct: f64,
    pub label: Option<String>,
}

impl Default for MetricsTargets {
    fn default() -> Self {
        Self {
            conv_min_pct: 90.0,
            max_regression_pct: 0.0,
            label: None,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct MetricsConfig {
    pub enabled: bool,
    pub repos: BTreeMap<String, bool>,
    pub paused_since: Option<String>,
    pub repo_paused_since: BTreeMap<String, String>,
    pub paused_intervals: Vec<PausedInterval>,
    pub targets: MetricsTargets,
    pub updated_at: Option<String>,
}

impl Default for MetricsConfig {
    fn default() -> Self {
        Self {
            enabled: true,
            repos: BTreeMap::new(),
            paused_since: None,
            repo_paused_since: BTreeMap::new(),
            paused_intervals: Vec::new(),
            targets: MetricsTargets::default(),
            updated_at: None,
        }
    }
}

pub fn normalize_metrics_config(raw: Option<&Value>) -> MetricsConfig {
    let Some(obj) = raw.and_then(Value::as_object) else {
        return MetricsConfig::default();
    };
    let enabled = obj.get("enabled").and_then(Value::as_bool).unwrap_or(true);
    let mut repos = BTreeMap::new();
    if let Some(rmap) = obj.get("repos").and_then(Value::as_object) {
        for (k, v) in rmap {
            if validate_repo_name(k).is_ok() {
                if let Some(b) = v.as_bool() {
                    repos.insert(k.trim().to_ascii_lowercase(), b);
                }
            }
        }
    }
    let mut repo_paused_since = BTreeMap::new();
    if let Some(pmap) = obj.get("repoPausedSince").and_then(Value::as_object) {
        for (k, v) in pmap {
            if validate_repo_name(k).is_ok() {
                if let Some(ms) = v.as_str().and_then(parse_timestamp_ms) {
                    repo_paused_since.insert(k.trim().to_ascii_lowercase(), utc_ms_to_iso(ms));
                }
            }
        }
    }
    let mut paused_intervals = Vec::new();
    if let Some(arr) = obj.get("pausedIntervals").and_then(Value::as_array) {
        for item in arr {
            let Some(from_ms) = item
                .get("from")
                .and_then(Value::as_str)
                .and_then(parse_timestamp_ms)
            else {
                continue;
            };
            let to_iso = item
                .get("to")
                .and_then(Value::as_str)
                .and_then(parse_timestamp_ms)
                .map(utc_ms_to_iso);
            let repo = item
                .get("repo")
                .and_then(Value::as_str)
                .filter(|r| validate_repo_name(r).is_ok())
                .map(|r| r.trim().to_ascii_lowercase());
            paused_intervals.push(PausedInterval {
                repo,
                from: utc_ms_to_iso(from_ms),
                to: to_iso,
            });
        }
    }
    let paused_since = obj
        .get("pausedSince")
        .and_then(Value::as_str)
        .and_then(parse_timestamp_ms)
        .map(utc_ms_to_iso);
    let updated_at = obj
        .get("updatedAt")
        .and_then(Value::as_str)
        .and_then(parse_timestamp_ms)
        .map(utc_ms_to_iso);
    let targets = if let Some(t) = obj.get("targets").and_then(Value::as_object) {
        MetricsTargets {
            conv_min_pct: t
                .get("convMinPct")
                .and_then(Value::as_f64)
                .filter(|v| v.is_finite() && (0.0..=100.0).contains(v))
                .unwrap_or(90.0),
            max_regression_pct: t
                .get("maxRegressionPct")
                .and_then(Value::as_f64)
                .filter(|v| v.is_finite() && (0.0..=100.0).contains(v))
                .unwrap_or(0.0),
            label: t
                .get("label")
                .and_then(Value::as_str)
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .map(String::from),
        }
    } else {
        MetricsTargets::default()
    };
    MetricsConfig {
        enabled,
        repos,
        paused_since,
        repo_paused_since,
        paused_intervals,
        targets,
        updated_at,
    }
}

pub fn is_metrics_enabled(config: &MetricsConfig, repo: Option<&str>) -> bool {
    if let Some(r) = repo.map(str::trim).filter(|s| !s.is_empty()) {
        if let Some(&b) = config.repos.get(&r.to_ascii_lowercase()) {
            return b;
        }
    }
    config.enabled
}

pub fn apply_metrics_toggle(
    config: &MetricsConfig,
    action: &str,
    repo: Option<&str>,
    at_ms: i64,
) -> Result<MetricsConfig, String> {
    let act = action.trim().to_ascii_lowercase();
    if act != "on" && act != "off" {
        return Err(format!(
            "Invalid metrics toggle action \"{action}\". Expected \"on\" or \"off\"."
        ));
    }
    let at_iso = utc_ms_to_iso(at_ms);
    let mut next = config.clone();
    next.updated_at = Some(at_iso.clone());

    if let Some(r_raw) = repo.filter(|s| !s.trim().is_empty()) {
        let valid = validate_repo_name(r_raw)?;
        let low = valid.to_ascii_lowercase();
        if act == "off" {
            next.repos.insert(low.clone(), false);
            next.repo_paused_since
                .entry(low.clone())
                .or_insert_with(|| at_iso.clone());
            if !next
                .paused_intervals
                .iter()
                .any(|i| i.repo.as_deref() == Some(low.as_str()) && i.to.is_none())
            {
                next.paused_intervals.push(PausedInterval {
                    repo: Some(low),
                    from: at_iso,
                    to: None,
                });
            }
        } else {
            if next.enabled {
                next.repos.remove(&low);
            } else {
                next.repos.insert(low.clone(), true);
            }
            next.repo_paused_since.remove(&low);
            for iv in &mut next.paused_intervals {
                if iv.repo.as_deref() == Some(low.as_str()) && iv.to.is_none() {
                    iv.to = Some(at_iso.clone());
                }
            }
        }
        return Ok(next);
    }

    if act == "off" {
        next.enabled = false;
        if next.paused_since.is_none() {
            next.paused_since = Some(at_iso.clone());
        }
        if !next
            .paused_intervals
            .iter()
            .any(|i| i.repo.is_none() && i.to.is_none())
        {
            next.paused_intervals.push(PausedInterval {
                repo: None,
                from: at_iso,
                to: None,
            });
        }
    } else {
        next.enabled = true;
        next.paused_since = None;
        for iv in &mut next.paused_intervals {
            if iv.repo.is_none() && iv.to.is_none() {
                iv.to = Some(at_iso.clone());
            }
        }
    }
    Ok(next)
}

fn is_timestamp_paused(ms: i64, repo_low: &str, cfg: &MetricsConfig) -> bool {
    for iv in &cfg.paused_intervals {
        if let Some(ref r) = iv.repo {
            if r != repo_low {
                continue;
            }
        }
        if let Some(from_ms) = parse_timestamp_ms(&iv.from) {
            let to_ms = iv
                .to
                .as_deref()
                .and_then(parse_timestamp_ms)
                .unwrap_or(i64::MAX);
            if ms >= from_ms && ms < to_ms {
                return true;
            }
        }
    }
    if !cfg.enabled {
        if let Some(from_ms) = cfg.paused_since.as_deref().and_then(parse_timestamp_ms) {
            if ms >= from_ms {
                return true;
            }
        }
    }
    if cfg.repos.get(repo_low) == Some(&false) {
        if let Some(from_ms) = cfg
            .repo_paused_since
            .get(repo_low)
            .and_then(|s| parse_timestamp_ms(s))
        {
            if ms >= from_ms {
                return true;
            }
        }
    }
    false
}

fn normalize_gate_state(gate: &str, raw: Option<&str>) -> &'static str {
    let v = raw.unwrap_or("").trim().to_ascii_lowercase();
    if v.is_empty() {
        return "na";
    }
    match gate {
        "runtime" | "vectors" => match v.as_str() {
            "pass" => "pass",
            "fail" => "fail",
            _ => "na",
        },
        "formal" => match v.as_str() {
            "proved" | "bounded" | "proved_solver_code" | "pass" => "pass",
            "failed" | "fail" => "fail",
            _ => "na",
        },
        "suite" => match v.as_str() {
            "pass" => "pass",
            "fail" | "broken" | "hung" => "fail",
            "running" => "running",
            _ => "na",
        },
        "review" => match v.as_str() {
            "pass" => "pass",
            "fail" => "fail",
            "running" => "running",
            _ => "na",
        },
        "ci" => match v.as_str() {
            "green" | "pass" => "pass",
            "red" | "fail" => "fail",
            "pending" | "running" => "running",
            _ => "na",
        },
        "e2e" => match v.as_str() {
            "green" | "pass" => "pass",
            "red" | "fail" | "broken" | "hung" => "fail",
            "pending" | "running" => "running",
            _ => "na",
        },
        _ => "na",
    }
}

fn format_ratio(num: usize, den: usize) -> (Option<f64>, String) {
    if den == 0 {
        return (None, "0 (n/a)".to_string());
    }
    let pct = ((num as f64 / den as f64) * 1000.0).round() / 10.0;
    (Some(pct), format!("{num} ({pct:.1}%)"))
}

fn compute_median_minutes(mut vals: Vec<f64>) -> (Option<i64>, String) {
    vals.retain(|v| v.is_finite() && *v > 0.0);
    if vals.is_empty() {
        return (None, "n/a".to_string());
    }
    vals.sort_by(|a, b| a.total_cmp(b));
    let mid = vals.len() / 2;
    let raw = if vals.len() % 2 == 1 {
        vals[mid]
    } else {
        (vals[mid - 1] + vals[mid]) / 2.0
    };
    let rounded = (raw.round() as i64).max(1);
    (Some(rounded), format!("{rounded}m"))
}

fn format_repo_names_label(repos: &[String]) -> String {
    if repos.is_empty() {
        return "0 repos".to_string();
    }
    let mut short_counts: BTreeMap<String, usize> = BTreeMap::new();
    for r in repos {
        if let Some(short) = r.split('/').nth(1) {
            *short_counts.entry(short.to_ascii_lowercase()).or_insert(0) += 1;
        }
    }
    repos
        .iter()
        .map(|r| {
            let short = r.split('/').nth(1).unwrap_or(r);
            if short_counts.get(&short.to_ascii_lowercase()) == Some(&1) {
                short.to_string()
            } else {
                r.clone()
            }
        })
        .collect::<Vec<_>>()
        .join(" + ")
}

#[derive(Debug, Clone, Default)]
pub struct MetricsCalculationInput {
    pub view: String,
    pub standup: bool,
    pub by_repo: bool,
    pub timezone: Option<String>,
    pub date: Option<String>,
    pub repo_filter: Option<String>,
    pub now_ms: i64,
    pub recording: MetricsConfig,
    pub repos: Vec<String>,
    pub runs: Vec<Value>,
    pub open_issues: Option<BTreeMap<String, Option<usize>>>,
    pub open_issue_numbers: BTreeMap<String, BTreeSet<u64>>,
    pub closed_issues: Vec<(String, u64, i64)>,
    pub pr_states: Vec<Value>,
    pub regressions: Vec<Value>,
    pub regressions_complete: bool,
    pub flake_entries: Vec<FlakeEntry>,
    pub reopened_events: Vec<Value>,
    pub investigation: Option<Value>,
}

#[derive(Debug, Clone)]
struct NormRun {
    repo_lower: String,
    repo: String,
    issues: Vec<u64>,
    skill: &'static str,
    start_ms: i64,
    at_ms: i64,
    merged_at_ms: Option<i64>,
    raw_status: String,
    status: String,
    merged: bool,
    mwm_flag: bool,
    pr: Option<u64>,
    pr_created: bool,
    pr_state_code: Option<String>,
    gates: BTreeMap<String, &'static str>,
    prompt_changed: bool,
    reopened: bool,
    reverted: bool,
    regression_issues: Vec<u64>,
    duration_minutes: Option<f64>,
}

fn run_rank(r: &NormRun) -> u8 {
    if r.merged {
        6
    } else if r.status == "would-merge" {
        4
    } else if r.status == "running" {
        3
    } else if r.status == "needs-person" {
        2
    } else {
        1
    }
}

#[derive(Debug, Clone)]
struct WinDef {
    key: String,
    label: String,
    start_ms: i64,
    end_ms: i64,
}

#[derive(Debug, Clone)]
struct WindowIssue {
    run: NormRun,
    issue: u64,
    has_reopened: bool,
    has_reverted: bool,
    regression_issues: Vec<u64>,
    has_regression: bool,
    reopened_at: Option<String>,
    reverted_at: Option<String>,
    regression_issue_at: Option<String>,
    detected_at: Option<String>,
    regression_signals: Vec<Value>,
}

#[derive(Debug, Clone, Default)]
struct RegInfo {
    reopened: bool,
    reverted: bool,
    regression_issues: BTreeSet<u64>,
    reopened_at: Option<String>,
    reverted_at: Option<String>,
    regression_issue_at: Option<String>,
    detected_at: Option<String>,
    signals: Vec<Value>,
}

fn earliest_iso(a: Option<&str>, b: Option<&str>) -> Option<String> {
    let a_ms = a.and_then(parse_timestamp_ms);
    let b_ms = b.and_then(parse_timestamp_ms);
    match (a_ms, b_ms) {
        (None, None) => None,
        (Some(x), None) | (None, Some(x)) => Some(utc_ms_to_iso(x)),
        (Some(x), Some(y)) => Some(utc_ms_to_iso(x.min(y))),
    }
}

fn merge_reg_entry(slot: &mut RegInfo, entry: &Value, ro: bool, rv: bool, ri: &[u64]) {
    slot.reopened |= ro;
    slot.reverted |= rv;
    slot.regression_issues.extend(ri.iter().copied());
    slot.reopened_at = earliest_iso(
        slot.reopened_at.as_deref(),
        entry.get("reopenedAt").and_then(Value::as_str),
    );
    slot.reverted_at = earliest_iso(
        slot.reverted_at.as_deref(),
        entry.get("revertedAt").and_then(Value::as_str),
    );
    slot.regression_issue_at = earliest_iso(
        slot.regression_issue_at.as_deref(),
        entry.get("regressionIssueAt").and_then(Value::as_str),
    );
    slot.detected_at = earliest_iso(
        slot.detected_at.as_deref(),
        entry.get("detectedAt").and_then(Value::as_str),
    );
    if let Some(sigs) = entry.get("signals").and_then(Value::as_array) {
        for sig in sigs {
            let Some(kind) = sig.get("kind").and_then(Value::as_str) else {
                continue;
            };
            let at = earliest_iso(sig.get("at").and_then(Value::as_str), None);
            if kind == "reopened" {
                slot.reopened_at = earliest_iso(slot.reopened_at.as_deref(), at.as_deref());
            } else if kind == "revert" {
                slot.reverted_at = earliest_iso(slot.reverted_at.as_deref(), at.as_deref());
            } else if kind == "reference" {
                slot.regression_issue_at =
                    earliest_iso(slot.regression_issue_at.as_deref(), at.as_deref());
            }
            slot.detected_at = earliest_iso(slot.detected_at.as_deref(), at.as_deref());
            slot.signals.push(json!({
                "kind": kind,
                "level": sig.get("level").and_then(Value::as_str).unwrap_or("proven"),
                "at": at,
                "url": sig.get("url").and_then(Value::as_str),
            }));
        }
    }
    let any_ts = earliest_iso(
        slot.reopened_at.as_deref(),
        earliest_iso(
            slot.reverted_at.as_deref(),
            slot.regression_issue_at.as_deref(),
        )
        .as_deref(),
    );
    slot.detected_at = earliest_iso(slot.detected_at.as_deref(), any_ts.as_deref());
}

/// Pure read-only standup/report investigation summary across all 4 Ladder-of-Fixes buckets.
pub fn build_standup_investigation_summary(
    incidents: &[Value],
    repo: Option<&str>,
    date: Option<&str>,
    timezone: Option<&str>,
    now_ms: i64,
    known_fps: &BTreeSet<String>,
    secrets: &[String],
) -> (Value, String) {
    let report = investigate_incidents(
        incidents,
        repo,
        date,
        Some(timezone.unwrap_or(DEFAULT_STANDUP_TIMEZONE)),
        now_ms,
        known_fps,
        secrets,
    );
    let md = format_investigation_markdown(&report, secrets);
    (report, md)
}

/// Calculate full Autopilot metrics report JSON (`pdd.autopilot.metrics.v1`).
pub fn calculate_autopilot_metrics(input: &MetricsCalculationInput) -> Result<Value, String> {
    let view = if input.view.trim().is_empty() {
        "overview".to_string()
    } else {
        input.view.trim().to_ascii_lowercase()
    };
    if !matches!(view.as_str(), "overview" | "stages" | "skills" | "full") {
        return Err(format!("Invalid metrics view \"{}\".", input.view));
    }
    let default_tz = if input.standup {
        DEFAULT_STANDUP_TIMEZONE
    } else {
        "UTC"
    };
    let timezone = validate_timezone(Some(input.timezone.as_deref().unwrap_or(default_tz)))?;
    let parsed_date = match input.date.as_deref().filter(|s| !s.trim().is_empty()) {
        Some(d) => Some(parse_calendar_date(d)?),
        None => None,
    };
    let repo_filter_canon = match input
        .repo_filter
        .as_deref()
        .filter(|s| !s.trim().is_empty())
    {
        Some(r) => Some(validate_repo_name(r)?),
        None => None,
    };
    let repo_filter_low = repo_filter_canon.as_deref().map(str::to_ascii_lowercase);

    let mut excluded_repos = BTreeSet::new();
    if repo_filter_low.is_none() {
        for (k, &en) in &input.recording.repos {
            if !en {
                excluded_repos.insert(k.clone());
            }
        }
    }

    let mut canonical_repos: BTreeMap<String, String> = BTreeMap::new();
    let remember_repo = |raw: &str, map: &mut BTreeMap<String, String>| -> Option<String> {
        let valid = validate_repo_name(raw).ok()?;
        let low = valid.to_ascii_lowercase();
        if excluded_repos.contains(&low) {
            return None;
        }
        if let Some(ref flt) = repo_filter_low {
            if &low != flt {
                return None;
            }
        }
        map.entry(low.clone()).or_insert(valid);
        Some(low)
    };
    for r in &input.repos {
        let _ = remember_repo(r, &mut canonical_repos);
    }

    // Index PR states & regressions
    type PrStateEntry = (Option<bool>, Option<i64>, Option<String>);
    let mut pr_state_map: BTreeMap<String, PrStateEntry> = BTreeMap::new();
    for entry in &input.pr_states {
        let Some(r) = entry.get("repo").and_then(Value::as_str) else {
            continue;
        };
        let Some(pr) = entry.get("pr").and_then(Value::as_u64).filter(|&n| n > 0) else {
            continue;
        };
        let low = r.trim().to_ascii_lowercase();
        if excluded_repos.contains(&low) {
            continue;
        }
        let merged = entry.get("merged").and_then(Value::as_bool);
        let merged_at = entry
            .get("mergedAt")
            .and_then(Value::as_str)
            .and_then(parse_timestamp_ms);
        let state = entry
            .get("state")
            .and_then(Value::as_str)
            .map(|s| s.trim().to_ascii_uppercase());
        pr_state_map.insert(format!("{low}#{pr}"), (merged, merged_at, state));
    }

    let mut reg_by_pr: BTreeMap<String, RegInfo> = BTreeMap::new();
    let mut reg_by_issue: BTreeMap<String, RegInfo> = BTreeMap::new();
    for entry in &input.regressions {
        let Some(r) = entry.get("repo").and_then(Value::as_str) else {
            continue;
        };
        let low = r.trim().to_ascii_lowercase();
        if excluded_repos.contains(&low) {
            continue;
        }
        let ro = entry.get("reopened").and_then(Value::as_bool) == Some(true);
        let rv = entry.get("reverted").and_then(Value::as_bool) == Some(true);
        let ri: Vec<u64> = entry
            .get("regressionIssues")
            .and_then(Value::as_array)
            .map(|a| {
                a.iter()
                    .filter_map(Value::as_u64)
                    .filter(|&n| n > 0)
                    .collect()
            })
            .unwrap_or_default();
        if let Some(pr) = entry.get("pr").and_then(Value::as_u64).filter(|&n| n > 0) {
            let e = reg_by_pr.entry(format!("{low}#{pr}")).or_default();
            merge_reg_entry(e, entry, ro, rv, &ri);
        }
        let mut reg_issue_targets = BTreeSet::new();
        if let Some(iss) = entry
            .get("issue")
            .and_then(Value::as_u64)
            .filter(|&n| n > 0)
        {
            reg_issue_targets.insert(iss);
        }
        if let Some(arr) = entry.get("issues").and_then(Value::as_array) {
            for v in arr {
                if let Some(iss) = v.as_u64().filter(|&n| n > 0) {
                    reg_issue_targets.insert(iss);
                }
            }
        }
        for iss in reg_issue_targets {
            let e = reg_by_issue.entry(format!("{low}#{iss}")).or_default();
            merge_reg_entry(e, entry, ro, rv, &ri);
        }
    }

    // Normalize runs
    let mut norm_runs = Vec::new();
    for raw in &input.runs {
        let Some(repo_raw) = raw.get("repo").and_then(Value::as_str) else {
            continue;
        };
        let Some(repo_low) = remember_repo(repo_raw, &mut canonical_repos) else {
            continue;
        };
        let mut issues: Vec<u64> = raw
            .get("issues")
            .and_then(Value::as_array)
            .map(|a| {
                a.iter()
                    .filter_map(Value::as_u64)
                    .filter(|&n| n > 0)
                    .collect()
            })
            .unwrap_or_default();
        if issues.is_empty() {
            if let Some(i) = raw.get("issue").and_then(Value::as_u64).filter(|&n| n > 0) {
                issues.push(i);
            }
        }
        if issues.is_empty() {
            continue;
        }
        let parse_v = |k: &str| {
            raw.get(k).and_then(|v| {
                v.as_i64()
                    .or_else(|| v.as_str().and_then(parse_timestamp_ms))
            })
        };
        let Some(at_ms) = parse_v("at")
            .or_else(|| parse_v("endedAt"))
            .or_else(|| parse_v("updatedAt"))
            .or_else(|| parse_v("startedAt"))
        else {
            continue;
        };
        let start_ms = parse_v("startedAt").unwrap_or(at_ms);
        let raw_st_str = raw
            .get("status")
            .or_else(|| raw.get("outcome"))
            .and_then(Value::as_str)
            .unwrap_or("ended")
            .trim()
            .to_ascii_lowercase();
        let raw_status = match raw_st_str.as_str() {
            "merged" | "would-merge" | "running" | "needs-person" | "ended" | "failed"
            | "released" | "stopped" | "abandoned" => raw_st_str,
            _ => "ended".to_string(),
        };
        if is_timestamp_paused(start_ms, &repo_low, &input.recording)
            || (raw_status != "running" && is_timestamp_paused(at_ms, &repo_low, &input.recording))
        {
            continue;
        }

        let pr_num = raw.get("pr").and_then(Value::as_u64).filter(|&n| n > 0);
        let pr_state = pr_num.and_then(|p| pr_state_map.get(&format!("{repo_low}#{p}")));
        let run_merged_at = parse_v("mergedAt");
        let (merged, mwm_flag, status, merged_at_ms, pr_state_code) =
            if let Some((ps_merged, ps_merged_at, ps_state)) = pr_state {
                let not_future = ps_merged_at.is_none_or(|t| t <= input.now_ms);
                let rec_merged = not_future
                    && (*ps_merged == Some(true)
                        || ps_state.as_deref() == Some("MERGED")
                        || ps_merged_at.is_some());
                if rec_merged {
                    (
                        true,
                        true,
                        "merged".to_string(),
                        ps_merged_at.or(run_merged_at).or(Some(at_ms)),
                        ps_state.clone(),
                    )
                } else {
                    (false, false, raw_status.clone(), None, ps_state.clone())
                }
            } else {
                let m = raw_status == "merged"
                    || raw.get("prMerged").and_then(Value::as_bool) == Some(true)
                    || run_merged_at.is_some_and(|t| t <= input.now_ms);
                let mwm = m || raw_status == "would-merge";
                let st = if m {
                    "merged".to_string()
                } else {
                    raw_status.clone()
                };
                let ma = if m {
                    run_merged_at.or(Some(at_ms))
                } else {
                    None
                };
                (m, mwm, st, ma, None)
            };

        let pr_created = pr_num.is_some()
            || raw.get("prCreated").and_then(Value::as_bool) == Some(true)
            || merged
            || raw_status == "would-merge";
        let mut gates = BTreeMap::new();
        for &g in ALL_GATES {
            let mut st = normalize_gate_state(
                g,
                raw.get("gates")
                    .and_then(|o| o.get(g))
                    .and_then(Value::as_str),
            );
            if (merged || raw_status == "would-merge")
                && st == "na"
                && matches!(g, "suite" | "review")
            {
                st = "pass";
            }
            gates.insert(g.to_string(), st);
        }
        let skill = normalize_skill(
            raw.get("skill").and_then(Value::as_str),
            raw.get("pathsOnlyD").and_then(Value::as_bool) == Some(true),
            raw.get("promptChanged").and_then(Value::as_bool),
            raw.get("title").and_then(Value::as_str),
        );
        let duration_minutes = raw
            .get("durationMinutes")
            .and_then(Value::as_f64)
            .filter(|v| v.is_finite() && *v > 0.0);
        let regression_issues = raw
            .get("regressionIssues")
            .and_then(Value::as_array)
            .map(|a| {
                a.iter()
                    .filter_map(Value::as_u64)
                    .filter(|&n| n > 0)
                    .collect()
            })
            .unwrap_or_default();

        norm_runs.push(NormRun {
            repo: canonical_repos
                .get(&repo_low)
                .cloned()
                .unwrap_or_else(|| repo_raw.to_string()),
            repo_lower: repo_low,
            issues,
            skill,
            start_ms,
            at_ms,
            merged_at_ms,
            raw_status,
            status,
            merged,
            mwm_flag,
            pr: pr_num,
            pr_created,
            pr_state_code,
            gates,
            prompt_changed: raw.get("promptChanged").and_then(Value::as_bool) == Some(true),
            reopened: raw.get("reopened").and_then(Value::as_bool) == Some(true),
            reverted: raw.get("reverted").and_then(Value::as_bool) == Some(true),
            regression_issues,
            duration_minutes,
        });
    }

    if let (Some(ref canon), Some(ref low)) = (&repo_filter_canon, &repo_filter_low) {
        canonical_repos
            .entry(low.clone())
            .or_insert_with(|| canon.clone());
    }
    let sorted_lowers: Vec<String> = canonical_repos.keys().cloned().collect();
    let repos_list: Vec<String> = sorted_lowers
        .iter()
        .filter_map(|k| canonical_repos.get(k).cloned())
        .collect();
    let repo_names_label = format_repo_names_label(&repos_list);
    let scope_label = match &repo_filter_canon {
        Some(r) => r.clone(),
        None if input.by_repo => format!("Per Repo · {repo_names_label}"),
        None => repo_names_label,
    };

    // Build windows
    let (window_defs, target_ref_ms) = if let Some((ref text, y, m, d)) = parsed_date {
        if input.standup {
            let win = resolve_standup_window(
                input.now_ms,
                Some(text),
                Some(&timezone),
                DEFAULT_STANDUP_HOUR,
            )?;
            let end_ms = win.end_ms();
            (
                vec![WinDef {
                    key: win.key().to_string(),
                    label: win.label().to_string(),
                    start_ms: win.start_ms(),
                    end_ms,
                }],
                end_ms,
            )
        } else {
            let start_ms = local_anchor_utc_ms(y, m, d, 0, &timezone)?;
            let (ny, nm, nd) = next_calendar_date(y, m, d);
            let end_ms = local_anchor_utc_ms(ny, nm, nd, 0, &timezone)? - 1;
            (
                vec![WinDef {
                    key: "date".to_string(),
                    label: text.clone(),
                    start_ms,
                    end_ms,
                }],
                start_ms + 12 * 3_600_000,
            )
        }
    } else {
        let now_local = local_date_parts(input.now_ms, &timezone)?;
        let (my, mm, md) = shift_calendar_days(
            now_local.year,
            now_local.month,
            now_local.day,
            -(now_local.weekday as i64),
        );
        let week_start = local_anchor_utc_ms(my, mm, md, 0, &timezone)?;
        let first = if input.standup {
            let win =
                resolve_standup_window(input.now_ms, None, Some(&timezone), DEFAULT_STANDUP_HOUR)?;
            WinDef {
                key: win.key().to_string(),
                label: win.label().to_string(),
                start_ms: win.start_ms(),
                end_ms: win.end_ms(),
            }
        } else {
            WinDef {
                key: "last24h".to_string(),
                label: "Last 24h".to_string(),
                start_ms: input.now_ms - DAY_MS,
                end_ms: input.now_ms,
            }
        };
        (
            vec![
                first,
                WinDef {
                    key: "week".to_string(),
                    label: "Week (Mon-Sun)".to_string(),
                    start_ms: week_start,
                    end_ms: input.now_ms,
                },
            ],
            input.now_ms,
        )
    };

    struct ResolvedReg {
        reopened: bool,
        reverted: bool,
        regression_issues: Vec<u64>,
        has_regression: bool,
        reopened_at: Option<String>,
        reverted_at: Option<String>,
        regression_issue_at: Option<String>,
        detected_at: Option<String>,
        signals: Vec<Value>,
    }

    let resolve_reg = |run: &NormRun, issue: u64| -> ResolvedReg {
        let pr_r = run
            .pr
            .and_then(|p| reg_by_pr.get(&format!("{}#{p}", run.repo_lower)));
        let iss_r = reg_by_issue.get(&format!("{}#{issue}", run.repo_lower));
        let ro =
            run.reopened || pr_r.is_some_and(|x| x.reopened) || iss_r.is_some_and(|x| x.reopened);
        let rv =
            run.reverted || pr_r.is_some_and(|x| x.reverted) || iss_r.is_some_and(|x| x.reverted);
        let mut set: BTreeSet<u64> = run.regression_issues.iter().copied().collect();
        if let Some(x) = pr_r {
            set.extend(&x.regression_issues);
        }
        if let Some(x) = iss_r {
            set.extend(&x.regression_issues);
        }
        let nums: Vec<u64> = set.into_iter().collect();
        let has = ro || rv || !nums.is_empty();
        let ro_at = earliest_iso(
            pr_r.and_then(|x| x.reopened_at.as_deref()),
            iss_r.and_then(|x| x.reopened_at.as_deref()),
        );
        let rv_at = earliest_iso(
            pr_r.and_then(|x| x.reverted_at.as_deref()),
            iss_r.and_then(|x| x.reverted_at.as_deref()),
        );
        let ri_at = earliest_iso(
            pr_r.and_then(|x| x.regression_issue_at.as_deref()),
            iss_r.and_then(|x| x.regression_issue_at.as_deref()),
        );
        let raw_det = earliest_iso(
            pr_r.and_then(|x| x.detected_at.as_deref()),
            iss_r.and_then(|x| x.detected_at.as_deref()),
        );
        let det_at = earliest_iso(
            raw_det.as_deref(),
            earliest_iso(
                ro_at.as_deref(),
                earliest_iso(rv_at.as_deref(), ri_at.as_deref()).as_deref(),
            )
            .as_deref(),
        );
        let mut seen_sigs = BTreeSet::new();
        let mut sigs = Vec::new();
        for src in [pr_r, iss_r].into_iter().flatten() {
            for sig in &src.signals {
                let k = format!(
                    "{}|{}|{}|{}",
                    sig.get("kind").and_then(Value::as_str).unwrap_or(""),
                    sig.get("level").and_then(Value::as_str).unwrap_or(""),
                    sig.get("at").and_then(Value::as_str).unwrap_or(""),
                    sig.get("url").and_then(Value::as_str).unwrap_or(""),
                );
                if seen_sigs.insert(k) {
                    sigs.push(sig.clone());
                }
            }
        }
        ResolvedReg {
            reopened: ro,
            reverted: rv,
            regression_issues: nums,
            has_regression: has,
            reopened_at: ro_at,
            reverted_at: rv_at,
            regression_issue_at: ri_at,
            detected_at: det_at,
            signals: sigs,
        }
    };

    let select_window = |w: &WinDef| -> Vec<WindowIssue> {
        let mut by_issue: BTreeMap<String, WindowIssue> = BTreeMap::new();
        for run in &norm_runs {
            let in_range = (run.at_ms >= w.start_ms && run.at_ms <= w.end_ms)
                || run
                    .merged_at_ms
                    .is_some_and(|m| m >= w.start_ms && m <= w.end_ms)
                || (run.status == "running"
                    && input.now_ms >= w.start_ms
                    && input.now_ms <= w.end_ms
                    && run.start_ms <= w.end_ms);
            if !in_range {
                continue;
            }
            let merged_after = run.merged && run.merged_at_ms.is_some_and(|m| m > w.end_ms);
            let mut eff = run.clone();
            if merged_after {
                eff.merged = false;
                eff.mwm_flag = false;
                eff.status = if eff.raw_status == "merged" {
                    "ended".to_string()
                } else {
                    eff.raw_status.clone()
                };
            }
            for &iss in &eff.issues {
                let key = format!("{}#{iss}", eff.repo_lower);
                let replace = match by_issue.get(&key) {
                    None => true,
                    Some(prev) => {
                        run_rank(&eff) > run_rank(&prev.run)
                            || (run_rank(&eff) == run_rank(&prev.run)
                                && eff.at_ms >= prev.run.at_ms)
                    }
                };
                if replace {
                    let resolved = resolve_reg(&eff, iss);
                    by_issue.insert(
                        key,
                        WindowIssue {
                            run: eff.clone(),
                            issue: iss,
                            has_reopened: resolved.reopened,
                            has_reverted: resolved.reverted,
                            regression_issues: resolved.regression_issues,
                            has_regression: resolved.has_regression,
                            reopened_at: resolved.reopened_at,
                            reverted_at: resolved.reverted_at,
                            regression_issue_at: resolved.regression_issue_at,
                            detected_at: resolved.detected_at,
                            regression_signals: resolved.signals,
                        },
                    );
                }
            }
        }
        by_issue.into_values().collect()
    };

    let resolve_open = |repo_lows: &[String]| -> (Option<usize>, String) {
        let has_data = input.open_issues.is_some() || !input.open_issue_numbers.is_empty();
        if !has_data {
            return (None, "?".to_string());
        }
        if repo_lows.is_empty() {
            return (Some(0), "0".to_string());
        }
        let mut sum = 0usize;
        for low in repo_lows {
            if let Some(Some(c)) = input.open_issues.as_ref().and_then(|m| m.get(low)) {
                sum += *c;
            } else if let Some(set) = input.open_issue_numbers.get(low) {
                sum += set.len();
            } else {
                return (None, "?".to_string());
            }
        }
        (Some(sum), sum.to_string())
    };

    let resolve_pool =
        |repo_lows: &[String], w: &WinDef, items: &[WindowIssue]| -> (Option<usize>, String) {
            let has_data = input.open_issues.is_some() || !input.open_issue_numbers.is_empty();
            if !has_data {
                return (None, "?".to_string());
            }
            if repo_lows.is_empty() {
                return (Some(0), "0".to_string());
            }
            let mut total = 0usize;
            for low in repo_lows {
                let taken_set: BTreeSet<u64> = items
                    .iter()
                    .filter(|i| &i.run.repo_lower == low)
                    .map(|i| i.issue)
                    .collect();
                let closed_set: BTreeSet<u64> = input
                    .closed_issues
                    .iter()
                    .filter(|(r, _, ts)| r == low && *ts >= w.start_ms && *ts <= w.end_ms)
                    .map(|(_, iss, _)| *iss)
                    .collect();
                let open_cnt = input
                    .open_issues
                    .as_ref()
                    .and_then(|m| m.get(low))
                    .and_then(|opt| *opt);
                let open_set = input.open_issue_numbers.get(low);
                if open_cnt.is_none() && open_set.is_none() {
                    return (None, "?".to_string());
                }
                if let Some(os) = open_set {
                    let eff_open = open_cnt.unwrap_or(os.len());
                    let unlisted = eff_open.saturating_sub(os.len());
                    let mut union = os.clone();
                    union.extend(&closed_set);
                    union.extend(&taken_set);
                    total += taken_set.len().max(union.len() + unlisted);
                } else {
                    let merged_set: BTreeSet<u64> = items
                        .iter()
                        .filter(|i| &i.run.repo_lower == low && i.run.merged)
                        .map(|i| i.issue)
                        .collect();
                    let mut cm = closed_set;
                    cm.extend(merged_set);
                    total += taken_set.len().max(open_cnt.unwrap_or(0) + cm.len());
                }
            }
            (Some(total), total.to_string())
        };

    let summarize_overview =
        |key: &str, label: &str, w: &WinDef, items: &[WindowIssue], rlows: &[String]| -> Value {
            let (open, open_disp) = resolve_open(rlows);
            let (pool, pool_disp) = resolve_pool(rlows, w, items);
            let taken = items.len();
            let pr_created = items.iter().filter(|i| i.run.pr_created).count();
            let merged_items: Vec<&WindowIssue> = items.iter().filter(|i| i.run.merged).collect();
            let merged = merged_items.len();
            let (conv_pct, merged_disp) = format_ratio(merged, taken);
            let mwm = items.iter().filter(|i| i.run.mwm_flag).count();
            let (_, mwm_disp) = format_ratio(mwm, taken);
            let regs = merged_items.iter().filter(|i| i.has_regression).count();
            let (mut reg_pct, mut reg_disp) = format_ratio(regs, merged);
            if !input.regressions_complete && merged > 0 {
                if regs == 0 {
                    reg_pct = None;
                    reg_disp = "?".to_string();
                } else {
                    reg_disp = format!("{regs}+ ({:.1}%+)", reg_pct.unwrap_or(0.0));
                }
            }
            let funnel = build_funnel_summary(
                pool,
                &pool_disp,
                taken,
                pr_created,
                merged,
                regs,
                input.regressions_complete,
            );
            json!({
                "key": key,
                "label": label,
                "startAt": utc_ms_to_iso(w.start_ms),
                "endAt": utc_ms_to_iso(w.end_ms),
                "pool": pool,
                "poolDisplay": pool_disp,
                "open": open,
                "openDisplay": open_disp,
                "taken": taken,
                "prCreated": pr_created,
                "merged": merged,
                "convPct": conv_pct,
                "mergedDisplay": merged_disp,
                "mwm": mwm,
                "mwmDisplay": mwm_disp,
                "regressions": regs,
                "regressionsPct": reg_pct,
                "regressionsDisplay": reg_disp,
                "funnel": funnel,
            })
        };

    let mut win_items_map: BTreeMap<String, Vec<WindowIssue>> = BTreeMap::new();
    for w in &window_defs {
        win_items_map.insert(w.key.clone(), select_window(w));
    }
    let (open_now, open_now_disp) = resolve_open(&sorted_lowers);
    let overview_windows: Vec<Value> = window_defs
        .iter()
        .map(|w| {
            let items = win_items_map.get(&w.key).map(Vec::as_slice).unwrap_or(&[]);
            summarize_overview(&w.key, &w.label, w, items, &sorted_lowers)
        })
        .collect();

    let month = format_short_month(target_ref_ms, &timezone);
    let t_label = format!(
        "Target ({})",
        input.recording.targets.label.as_deref().unwrap_or(&month)
    );
    let conv_min = input.recording.targets.conv_min_pct;
    let conv_disp = if (conv_min - conv_min.round()).abs() < 1e-9 {
        format!(">={}%", conv_min as i64)
    } else {
        format!(">={conv_min:.1}%")
    };
    let target_row = json!({
        "label": t_label,
        "month": month,
        "convMinPct": conv_min,
        "maxRegressionPct": input.recording.targets.max_regression_pct,
        "convDisplay": conv_disp,
        "regressionDisplay": format!("{:.1}%", input.recording.targets.max_regression_pct),
    });

    let per_repo_defs: Vec<&WinDef> = if parsed_date.is_some() {
        window_defs.iter().collect()
    } else {
        vec![&window_defs[1], &window_defs[0]]
    };
    let per_repo_windows: Vec<Value> = per_repo_defs
        .iter()
        .map(|w| {
            let items = win_items_map.get(&w.key).map(Vec::as_slice).unwrap_or(&[]);
            let rows: Vec<Value> = sorted_lowers
                .iter()
                .map(|low| {
                    let sub: Vec<WindowIssue> = items
                        .iter()
                        .filter(|i| &i.run.repo_lower == low)
                        .cloned()
                        .collect();
                    let label = canonical_repos.get(low).map(String::as_str).unwrap_or(low);
                    summarize_overview(low, label, w, &sub, std::slice::from_ref(low))
                })
                .collect();
            let total = summarize_overview("total", "Total", w, items, &sorted_lowers);
            json!({ "key": w.key, "label": w.label, "rows": rows, "total": total })
        })
        .collect();

    let primary_idx = if parsed_date.is_some() { 0 } else { 1 };
    let primary_win = &window_defs[primary_idx];
    let primary_overview = &overview_windows[primary_idx];
    let primary_items = win_items_map
        .get(&primary_win.key)
        .map(Vec::as_slice)
        .unwrap_or(&[]);

    // 7-day mature vs immature cohort
    let mut cohort_merges: BTreeMap<String, (i64, Value)> = BTreeMap::new();
    for run in &norm_runs {
        let (true, Some(m_at)) = (run.merged, run.merged_at_ms) else {
            continue;
        };
        for &iss in &run.issues {
            let resolved = resolve_reg(run, iss);
            let key = match run.pr {
                Some(p) => format!("{}#pr:{p}", run.repo_lower),
                None => format!("{}#issue:{iss}", run.repo_lower),
            };
            let replace = cohort_merges.get(&key).is_none_or(|prev| m_at >= prev.0);
            if replace {
                cohort_merges.insert(
                    key.clone(),
                    (
                        m_at,
                        json!({
                            "id": key,
                            "repo": run.repo,
                            "issue": iss,
                            "pr": run.pr,
                            "mergedAt": utc_ms_to_iso(m_at),
                            "reopened": resolved.reopened,
                            "reopenedAt": resolved.reopened_at,
                            "reverted": resolved.reverted,
                            "revertedAt": resolved.reverted_at,
                            "regressionIssues": resolved.regression_issues,
                        }),
                    ),
                );
            }
        }
    }
    let cohort_vals: Vec<Value> = cohort_merges.into_values().map(|(_, v)| v).collect();
    let cohort_ref = if parsed_date.is_some() {
        window_defs[0].end_ms
    } else {
        input.now_ms
    };
    let mut cohort = evaluate_mature_cohort(
        &cohort_vals,
        cohort_ref,
        None,
        &input.reopened_events,
        &[],
        &[],
    );
    let mdays = cohort["maturityDays"].as_f64().unwrap_or(7.0) as i64;
    let m_tot = cohort["mature"]["total"].as_u64().unwrap_or(0);
    let m_ro = cohort["mature"]["reopened"].as_u64().unwrap_or(0);
    let m_reg = cohort["mature"]["regressed"].as_u64().unwrap_or(0);
    let m_pct = fmt_pct(cohort["mature"]["regressionPct"].as_f64());
    let im_tot = cohort["immature"]["total"].as_u64().unwrap_or(0);
    let im_ro = cohort["immature"]["reopened"].as_u64().unwrap_or(0);
    let im_reg = cohort["immature"]["regressed"].as_u64().unwrap_or(0);
    let im_pct = fmt_pct(cohort["immature"]["earlyRegressionPct"].as_f64());
    let cohort_summary = format!(
        "{mdays}d Cohort: Mature (>={mdays}d) {m_tot} merged ({m_ro} reopened, {m_reg} regressed / {m_pct}) · Immature (<{mdays}d) {im_tot} merged ({im_ro} reopened, {im_reg} regressed / {im_pct})"
    );
    cohort["summary"] = json!(cohort_summary);

    // Stages summary (full parity with src/metrics-model.mjs summarizeStages)
    let mut gates_obj = serde_json::Map::new();
    for &g in GATES {
        let mut passed = 0usize;
        let mut applicable = 0usize;
        for i in primary_items {
            match i.run.gates.get(g).copied() {
                Some("pass") => {
                    passed += 1;
                    applicable += 1;
                }
                Some("fail") => {
                    applicable += 1;
                }
                _ => {}
            }
        }
        let display = if applicable == 0 {
            "-".to_string()
        } else {
            format!("{passed}/{applicable}")
        };
        gates_obj.insert(
            g.to_string(),
            json!({ "passed": passed, "applicable": applicable, "display": display }),
        );
    }

    let taken = primary_items.len();
    let pr_items: Vec<&WindowIssue> = primary_items.iter().filter(|i| i.run.pr_created).collect();
    let pr_cnt = pr_items.len();
    let merged_items: Vec<&WindowIssue> = primary_items.iter().filter(|i| i.run.merged).collect();
    let merged_cnt = merged_items.len();
    let mwm_items: Vec<&WindowIssue> = primary_items.iter().filter(|i| i.run.mwm_flag).collect();
    let mwm_cnt = mwm_items.len();
    let reopen_cnt = mwm_items.iter().filter(|i| i.has_regression).count();
    let reg_cnt = merged_items.iter().filter(|i| i.has_regression).count();
    let reg_ro = merged_items.iter().filter(|i| i.has_reopened).count();
    let reg_rv = merged_items.iter().filter(|i| i.has_reverted).count();
    let mut reg_iss_set = BTreeSet::new();
    for mi in &merged_items {
        reg_iss_set.extend(&mi.regression_issues);
    }
    let reg_iss_list: Vec<u64> = reg_iss_set.into_iter().collect();
    let reg_iss_disp = if reg_iss_list.is_empty() {
        String::new()
    } else {
        format!(
            " ({})",
            reg_iss_list
                .iter()
                .map(|n| format!("#{n}"))
                .collect::<Vec<_>>()
                .join(", ")
        )
    };
    let reg_suffix = if input.regressions_complete {
        ""
    } else {
        " (scan incomplete)"
    };
    let reg_events: Vec<Value> = merged_items
        .iter()
        .filter(|i| i.has_regression)
        .map(|i| {
            json!({
                "repo": i.run.repo,
                "pr": i.run.pr,
                "issue": i.issue,
                "reopened": i.has_reopened,
                "reverted": i.has_reverted,
                "regressionIssues": i.regression_issues,
                "reopenedAt": i.reopened_at,
                "revertedAt": i.reverted_at,
                "regressionIssueAt": i.regression_issue_at,
                "detectedAt": i.detected_at,
                "signals": i.regression_signals,
            })
        })
        .collect();
    let reg_summary = format!(
        "Regressions ({reg_cnt}): {reg_ro} reopened · {reg_rv} reverted · {} {}{reg_iss_disp}{reg_suffix}",
        reg_iss_list.len(),
        if reg_iss_list.len() == 1 {
            "regression issue"
        } else {
            "regression issues"
        }
    );

    let before_pr_val = {
        let mut r = 0usize;
        let mut np = 0usize;
        let mut st = 0usize;
        for i in primary_items.iter().filter(|i| !i.run.pr_created) {
            match i.run.status.as_str() {
                "running" => r += 1,
                "needs-person" => np += 1,
                _ => st += 1,
            }
        }
        let tot = r + np + st;
        let mut breakdown = Vec::new();
        let mut parts = Vec::new();
        for (reason, cnt) in [("running", r), ("needs-person", np), ("stopped", st)] {
            if cnt > 0 {
                breakdown.push(json!({ "reason": reason, "count": cnt }));
                parts.push(format!("{cnt} {reason}"));
            }
        }
        let summary = if tot == 0 {
            "Before PR (0): none".to_string()
        } else {
            format!("Before PR ({tot}): {}", parts.join(" · "))
        };
        json!({ "total": tot, "breakdown": breakdown, "summary": summary })
    };

    let unmerged_val = {
        let order = [
            "failed runtime",
            "failed vectors",
            "failed formal",
            "failed suite",
            "failed review",
            "failed ci",
            "failed e2e",
            "needs-person",
            "open/draft",
            "closed unmerged",
        ];
        let mut cnts: BTreeMap<&str, usize> = BTreeMap::new();
        let mut tot = 0usize;
        for i in primary_items
            .iter()
            .filter(|i| i.run.pr_created && !i.run.merged)
        {
            tot += 1;
            if let Some(&fg) = ALL_GATES
                .iter()
                .find(|&&g| i.run.gates.get(g).copied() == Some("fail"))
            {
                let key = match fg {
                    "runtime" => "failed runtime",
                    "vectors" => "failed vectors",
                    "formal" => "failed formal",
                    "suite" => "failed suite",
                    "review" => "failed review",
                    "ci" => "failed ci",
                    _ => "failed e2e",
                };
                *cnts.entry(key).or_insert(0) += 1;
            } else if i.run.status == "needs-person" {
                *cnts.entry("needs-person").or_insert(0) += 1;
            } else if i.run.pr_state_code.as_deref() == Some("CLOSED") {
                *cnts.entry("closed unmerged").or_insert(0) += 1;
            } else {
                *cnts.entry("open/draft").or_insert(0) += 1;
            }
        }
        let mut breakdown = Vec::new();
        let mut parts = Vec::new();
        for reason in order {
            let c = cnts.get(reason).copied().unwrap_or(0);
            if c > 0 {
                breakdown.push(json!({ "reason": reason, "count": c }));
                parts.push(format!("{c} {reason}"));
            }
        }
        let summary = if tot == 0 {
            "Unmerged PRs (0): none".to_string()
        } else {
            format!("Unmerged PRs ({tot}): {}", parts.join(" · "))
        };
        json!({ "total": tot, "breakdown": breakdown, "summary": summary })
    };

    let pr_gates_val = {
        let cell = |g: &str| {
            let passed = pr_items
                .iter()
                .filter(|i| i.run.gates.get(g).copied() == Some("pass"))
                .count();
            let display = if pr_cnt == 0 {
                "-".to_string()
            } else {
                format!("{passed}/{pr_cnt}")
            };
            (
                passed,
                json!({ "passed": passed, "total": pr_cnt, "display": display }),
            )
        };
        let (sp, suite_v) = cell("suite");
        let (rp, review_v) = cell("review");
        let (cp, ci_v) = cell("ci");
        let e2e_present = pr_items
            .iter()
            .any(|i| i.run.gates.get("e2e").copied() != Some("na"));
        let (ep, mut e2e_v) = cell("e2e");
        e2e_v["present"] = json!(e2e_present);
        let summary = if pr_cnt == 0 {
            "PR Gates (of 0 PRs): none".to_string()
        } else {
            let e2e_part = if e2e_present {
                format!(" · E2E {ep}/{pr_cnt}")
            } else {
                String::new()
            };
            format!(
                "PR Gates (of {pr_cnt} {}): Suite {sp}/{pr_cnt} · Review {rp}/{pr_cnt} · CI {cp}/{pr_cnt}{e2e_part}",
                if pr_cnt == 1 { "PR" } else { "PRs" },
            )
        };
        json!({
            "totalPrs": pr_cnt,
            "suite": suite_v,
            "review": review_v,
            "ci": ci_v,
            "e2e": e2e_v,
            "summary": summary,
        })
    };

    let prompt_checks_val = {
        let p_items: Vec<&&WindowIssue> = pr_items
            .iter()
            .filter(|i| {
                i.run.prompt_changed
                    || PROMPT_CHECKS
                        .iter()
                        .any(|&g| matches!(i.run.gates.get(g).copied(), Some("pass" | "fail")))
            })
            .collect();
        let pc_cell = |g: &str| {
            let p = p_items
                .iter()
                .filter(|i| i.run.gates.get(g).copied() == Some("pass"))
                .count();
            let t = p_items
                .iter()
                .filter(|i| matches!(i.run.gates.get(g).copied(), Some("pass" | "fail")))
                .count();
            let disp = if t == 0 {
                "-".to_string()
            } else {
                format!("{p}/{t}")
            };
            (
                disp.clone(),
                json!({ "passed": p, "total": t, "display": disp }),
            )
        };
        let (rd, rv) = pc_cell("runtime");
        let (vd, vv) = pc_cell("vectors");
        let (fd, fv) = pc_cell("formal");
        let summary = if p_items.is_empty() {
            "Prompt Checks (of 0 prompt PRs): none".to_string()
        } else {
            format!(
                "Prompt Checks (of {} {}): Runtime {rd} · Vectors {vd} · Formal {fd}",
                p_items.len(),
                if p_items.len() == 1 {
                    "prompt PR"
                } else {
                    "prompt PRs"
                },
            )
        };
        json!({
            "promptPrs": p_items.len(),
            "runtime": rv,
            "vectors": vv,
            "formal": fv,
            "summary": summary,
        })
    };

    let (non_merged_val, non_merged_summary) = {
        let bucket_order = [
            "running",
            "needs-person",
            "failed runtime",
            "failed vectors",
            "failed formal",
            "failed suite",
            "failed review",
            "failed ci",
            "ended",
        ];
        let mut cnts: BTreeMap<&str, usize> = BTreeMap::new();
        let mut tot = 0usize;
        for i in primary_items.iter().filter(|i| !i.run.mwm_flag) {
            tot += 1;
            if i.run.status == "running" {
                *cnts.entry("running").or_insert(0) += 1;
            } else if i.run.status == "needs-person" {
                *cnts.entry("needs-person").or_insert(0) += 1;
            } else if let Some(&fg) = GATES
                .iter()
                .find(|&&g| i.run.gates.get(g).copied() == Some("fail"))
            {
                let key = match fg {
                    "runtime" => "failed runtime",
                    "vectors" => "failed vectors",
                    "formal" => "failed formal",
                    "suite" => "failed suite",
                    "review" => "failed review",
                    _ => "failed ci",
                };
                *cnts.entry(key).or_insert(0) += 1;
            } else {
                *cnts.entry("ended").or_insert(0) += 1;
            }
        }
        let mut breakdown = Vec::new();
        let mut parts = Vec::new();
        for reason in bucket_order {
            let c = cnts.get(reason).copied().unwrap_or(0);
            if c > 0 {
                breakdown.push(json!({ "reason": reason, "count": c }));
                parts.push(format!("{c} {reason}"));
            }
        }
        let summary = if tot == 0 {
            "Non-merged (0): none".to_string()
        } else {
            format!("Non-merged ({tot}): {}", parts.join(" · "))
        };
        (json!({ "total": tot, "breakdown": breakdown }), summary)
    };

    let sf_records: Vec<Value> = primary_items
        .iter()
        .map(|i| {
            json!({
                "repo": i.run.repo,
                "issue": i.issue,
                "status": i.run.status,
                "merged": i.run.merged,
                "pr": i.run.pr,
                "prCreated": i.run.pr_created,
                "wouldMerge": i.run.status == "would-merge" && !i.run.merged,
                "regressed": i.has_regression,
                "reopened": i.has_reopened,
                "reverted": i.has_reverted,
                "gates": i.run.gates,
                "at": i.run.at_ms,
                "mergedAt": i.run.merged_at_ms,
            })
        })
        .collect();
    let stage_funnel = compute_stage_funnel(&sf_records, GATES);
    let sf_line = format!(
        "Stage funnel: {} considered -> {} eligible ({}) -> {} claimed ({}) -> {} PRs ({}) -> {} merged ({} of PRs, {} of claimed)",
        stage_funnel["counts"]["considered"],
        stage_funnel["counts"]["eligible"],
        fmt_pct(stage_funnel["rates"]["eligiblePct"].as_f64()),
        stage_funnel["counts"]["claimed"],
        fmt_pct(stage_funnel["rates"]["takenPct"].as_f64()),
        stage_funnel["counts"]["pr"],
        fmt_pct(stage_funnel["rates"]["prPct"].as_f64()),
        stage_funnel["counts"]["merged"],
        fmt_pct(stage_funnel["rates"]["mergedPct"].as_f64()),
        fmt_pct(stage_funnel["rates"]["mergedOfClaimedPct"].as_f64()),
    );

    // Skills summary
    let skill_bucket = |label: &str, list: &[&WindowIssue]| {
        let t = list.len();
        let p = list.iter().filter(|i| i.run.pr_created).count();
        let m = list.iter().filter(|i| i.run.merged).count();
        let (conv_pct, merged_disp) = format_ratio(m, t);
        let mwm = list.iter().filter(|i| i.run.mwm_flag).count();
        let (_, mwm_disp) = format_ratio(mwm, t);
        let durs: Vec<f64> = list
            .iter()
            .filter(|i| i.run.merged || i.run.mwm_flag)
            .filter_map(|i| i.run.duration_minutes)
            .collect();
        let (med_min, med_disp) = compute_median_minutes(durs);
        json!({
            "skill": label,
            "taken": t,
            "prCreated": p,
            "merged": m,
            "convPct": conv_pct,
            "mergedDisplay": merged_disp,
            "mwm": mwm,
            "mwmDisplay": mwm_disp,
            "medianMinutes": med_min,
            "medianDisplay": med_disp,
        })
    };
    let skill_rows: Vec<Value> = SKILLS
        .iter()
        .map(|&sk| {
            let sub: Vec<&WindowIssue> =
                primary_items.iter().filter(|i| i.run.skill == sk).collect();
            skill_bucket(sk, &sub)
        })
        .collect();
    let all_refs: Vec<&WindowIssue> = primary_items.iter().collect();
    let skill_total = skill_bucket("Total", &all_refs);

    // Flakes summary
    let filtered_flakes: Vec<FlakeEntry> = input
        .flake_entries
        .iter()
        .filter(|e| {
            let rlow = e.repo.as_deref().map(str::to_ascii_lowercase);
            if let Some(ref rl) = rlow {
                if excluded_repos.contains(rl) {
                    return false;
                }
            }
            if let Some(ref flt) = repo_filter_low {
                return rlow.as_deref() == Some(flt.as_str());
            }
            true
        })
        .cloned()
        .collect();
    let recurring_flakes = summarize_recurring_flakes(
        &filtered_flakes,
        cohort_ref,
        FLAKE_WINDOW_DAYS,
        FLAKE_REPEAT_THRESHOLD,
        repo_filter_low.as_deref(),
    );

    let effective_enabled = match repo_filter_low.as_deref() {
        Some(r) => is_metrics_enabled(&input.recording, Some(r)),
        None => input.recording.enabled,
    };

    let stages_obj = json!({
        "window": { "key": primary_win.key, "label": primary_win.label },
        "taken": taken,
        "pr": pr_cnt,
        "merged": merged_cnt,
        "mwm": mwm_cnt,
        "funnel": primary_overview.get("funnel").cloned().unwrap_or(Value::Null),
        "stageFunnel": stage_funnel,
        "stageFunnelLine": sf_line,
        "beforePr": before_pr_val,
        "unmergedPrs": unmerged_val,
        "prGates": pr_gates_val,
        "promptChecks": prompt_checks_val,
        "gates": gates_obj,
        "reopen": reopen_cnt,
        "nonMerged": non_merged_val,
        "nonMergedSummary": non_merged_summary,
        "regressions": {
            "total": reg_cnt,
            "reopened": reg_ro,
            "reverted": reg_rv,
            "regressionIssueCount": reg_iss_list.len(),
            "regressionIssues": reg_iss_list,
            "complete": input.regressions_complete,
            "events": reg_events,
            "summary": reg_summary,
        },
        "cohort": cohort,
    });

    let mut report = json!({
        "schema": "pdd.autopilot.metrics.v1",
        "generatedAt": utc_ms_to_iso(input.now_ms),
        "displayDate": format_short_date(input.now_ms, &timezone),
        "timezone": timezone,
        "standup": input.standup,
        "date": parsed_date.as_ref().map(|d| d.0.as_str()),
        "view": view,
        "byRepo": input.by_repo,
        "repoFilter": repo_filter_canon,
        "scopeLabel": scope_label,
        "openNow": open_now,
        "openNowDisplay": open_now_disp,
        "regressionsComplete": input.regressions_complete,
        "recording": {
            "enabled": effective_enabled,
            "globalEnabled": input.recording.enabled,
            "repoOverrides": input.recording.repos,
            "targets": input.recording.targets,
        },
        "repos": repos_list,
        "overview": {
            "windows": overview_windows,
            "target": target_row,
            "perRepoWindows": per_repo_windows,
        },
        "stages": stages_obj,
        "cohort": cohort,
        "skills": {
            "window": { "key": primary_win.key, "label": primary_win.label },
            "rows": skill_rows,
            "total": skill_total,
        },
        "recurringFlakes": recurring_flakes,
    });
    if let Some(ref inv) = input.investigation {
        report["investigation"] = inv.clone();
    }
    Ok(report)
}

pub fn parse_flake_values(raw_entries: &[Value], now_ms: i64) -> Vec<FlakeEntry> {
    raw_entries
        .iter()
        .filter_map(|v| normalize_flake_entry(v, now_ms, true))
        .collect()
}

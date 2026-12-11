// Prompt: prompts/cli/metrics-model.prompt.md

//! Pure multi-window metrics calculation, historical issue Pool, PR cohort,
//! regression detection (git revert + investigate + reopened closing issue),
//! and local ledger run outcomes (`pdd.metrics.v1`).

use super::window::{
    bucket_day_for_ms, has_ctrl, parse_day_start, parse_scope, week_start_for_bucket_day,
    DailyBucketSpec, DayStart, UniversalWindowSpec, MAX_DATE_MS,
};
use crate::core::tz::{parse_timestamp_ms, utc_ms_to_iso};
use regex::Regex;
use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::OnceLock;

pub const METRICS_SCHEMA: &str = "pdd.metrics.v1";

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

#[derive(Debug, Clone, Default)]
pub struct UniversalIssueInput {
    pub number: u64,
    pub state: String,
    pub created_at: Option<String>,
    pub closed_at: Option<String>,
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
    pub closing_issue_reopened_at: Vec<String>,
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
    pub issues: Option<Vec<UniversalIssueInput>>,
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
    pub pool: Option<u64>,
    pub taken: u64,
    pub opened: u64,
    pub merged: u64,
    pub open: u64,
    pub in_review: u64,
    pub closed_unmerged: u64,
    pub decided: u64,
    pub reverted: u64,
    pub regressions: u64,
    pub clean_merged: u64,
    pub merged_in_window: u64,
    pub out_of_scope: u64,
    pub taken_pct_of_pool: Option<f64>,
    pub pr_rate_taken_pct: Option<f64>,
    pub merge_rate_taken_pct: Option<f64>,
    pub merge_rate_decided_pct: Option<f64>,
    pub merge_rate_opened_pct: Option<f64>,
    pub regression_rate_pct: Option<f64>,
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

    fn finalize(&self) -> Self {
        let eligible = self.total.saturating_sub(self.out_of_scope);
        Self {
            total: self.total,
            eligible,
            pr_opened: self.pr_opened,
            already_fixed: self.already_fixed,
            needs_person: self.needs_person,
            verify_hold: self.verify_hold,
            repair_exhausted: self.repair_exhausted,
            failed: self.failed,
            out_of_scope: self.out_of_scope,
            other: self.other,
            pr_rate_eligible_pct: (eligible > 0)
                .then(|| round1((self.pr_opened as f64 / eligible as f64) * 100.0)),
        }
    }
}

impl RawCounts {
    fn finalize(&self, runs: &LedgerRunCounts, pool: Option<u64>) -> MetricsCountSummary {
        let decided = self.merged + self.closed_unmerged;
        let eligible = runs.total.saturating_sub(runs.out_of_scope);
        let non_pr_eligible = eligible.saturating_sub(runs.pr_opened);
        let taken = self.opened.max(runs.pr_opened) + non_pr_eligible;
        MetricsCountSummary {
            pool,
            taken,
            opened: self.opened,
            merged: self.merged,
            open: self.open,
            in_review: self.open,
            closed_unmerged: self.closed_unmerged,
            decided,
            reverted: self.reverted,
            regressions: self.reverted,
            clean_merged: self.merged.saturating_sub(self.reverted),
            merged_in_window: self.merged_in_window,
            out_of_scope: runs.out_of_scope,
            taken_pct_of_pool: pool
                .filter(|&p| p > 0)
                .map(|p| round1((taken as f64 / p as f64) * 100.0)),
            pr_rate_taken_pct: (taken > 0)
                .then(|| round1((self.opened as f64 / taken as f64) * 100.0)),
            merge_rate_taken_pct: (taken > 0)
                .then(|| round1((self.merged as f64 / taken as f64) * 100.0)),
            merge_rate_decided_pct: (decided > 0)
                .then(|| round1((self.merged as f64 / decided as f64) * 100.0)),
            merge_rate_opened_pct: (self.opened > 0)
                .then(|| round1((self.merged as f64 / self.opened as f64) * 100.0)),
            regression_rate_pct: (self.merged > 0)
                .then(|| round1((self.reverted as f64 / self.merged as f64) * 100.0)),
        }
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
    pub end_iso_date: String,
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
    pub group_by: String,
    pub timezone: String,
    pub timezone_label: String,
    pub day_start: String,
    pub day_boundary_label: String,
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
    pub scope: String,
    pub window: UniversalWindowMeta,
    pub open_issues: Option<u64>,
    pub totals: MetricsCountSummary,
    pub by_repo: Vec<UniversalRepoSummary>,
    pub windows: Vec<UniversalDailyRow>,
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
    let raw = e
        .get("status")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .or_else(|| e.get("outcome").and_then(Value::as_str).map(str::trim))
        .unwrap_or("");
    let st = raw.to_ascii_lowercase();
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

#[derive(Debug, Clone)]
struct NormIssue {
    created_ms: i64,
    closed_ms: Option<i64>,
    is_open: bool,
}

fn normalize_issues(raw: Option<&[UniversalIssueInput]>) -> Option<Vec<NormIssue>> {
    let list = raw?;
    let mut by_num: BTreeMap<u64, NormIssue> = BTreeMap::new();
    for iss in list {
        if iss.number == 0 {
            continue;
        }
        let Some(created_ms) = iss.created_at.as_deref().and_then(parse_timestamp_ms) else {
            continue;
        };
        let closed_ms = iss.closed_at.as_deref().and_then(parse_timestamp_ms);
        let is_open = iss.state.eq_ignore_ascii_case("OPEN");
        by_num.insert(
            iss.number,
            NormIssue {
                created_ms,
                closed_ms,
                is_open,
            },
        );
    }
    Some(by_num.into_values().collect())
}

fn count_issues_in_interval(issues: &[NormIssue], start_ms: i64, end_ms: i64) -> u64 {
    let eff_end = end_ms.max(start_ms + 1);
    issues
        .iter()
        .filter(|iss| {
            iss.created_ms < eff_end && (iss.is_open || iss.closed_ms.is_none_or(|c| c >= start_ms))
        })
        .count() as u64
}

#[derive(Default)]
struct BucketAcc {
    counts: RawCounts,
    runs: LedgerRunCounts,
    pool: u64,
    pool_known: bool,
}

fn bucket_interval(b: &DailyBucketSpec, win: &UniversalWindowSpec) -> (i64, i64) {
    let start_ms = b.start_ms.max(win.since_ms);
    let raw_end = b.end_ms.min(win.until_ms);
    let end_ms = if win.inclusive_end && raw_end == win.until_ms {
        raw_end + 1
    } else {
        raw_end
    };
    (start_ms, end_ms)
}

pub fn calculate_universal_metrics_report(
    repos: &[UniversalRepoInput],
    window_spec: &UniversalWindowSpec,
    now_ms: i64,
) -> UniversalMetricsReport {
    calculate_universal_metrics_report_with_scope(repos, window_spec, now_ms, "autopilot")
}

pub fn calculate_universal_metrics_report_with_scope(
    repos: &[UniversalRepoInput],
    window_spec: &UniversalWindowSpec,
    now_ms: i64,
    scope: &str,
) -> UniversalMetricsReport {
    let norm_scope = parse_scope(scope).unwrap_or_else(|_| "autopilot".to_string());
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
    let total_end_ms = if window_spec.inclusive_end {
        window_spec.until_ms + 1
    } else {
        window_spec.until_ms
    };

    let mut totals = RawCounts::default();
    let mut runs = LedgerRunCounts::default();
    let mut by_repo = Vec::new();
    let mut prs = Vec::new();
    let mut warnings = Vec::new();
    let mut daily_acc: HashMap<String, BucketAcc> = window_spec
        .buckets
        .iter()
        .map(|b| (b.iso_date.clone(), BucketAcc::default()))
        .collect();
    let use_weeks = window_spec.group_by == "week" && !window_spec.week_buckets.is_empty();
    let mut week_acc: HashMap<String, BucketAcc> = if use_weeks {
        window_spec
            .week_buckets
            .iter()
            .map(|b| (b.iso_date.clone(), BucketAcc::default()))
            .collect()
    } else {
        HashMap::new()
    };

    let mut open_issues_total = 0u64;
    let mut open_issues_known = false;
    let mut total_pool = 0u64;
    let mut total_pool_known = false;
    let mut any_ledger = false;
    let mut gh_live = 0usize;
    let mut gh_offline = 0usize;

    for r in repos {
        let mut rc = RawCounts::default();
        let mut rr = LedgerRunCounts::default();
        let mut ledger_prs: HashSet<u64> = HashSet::new();

        let norm_issues = normalize_issues(r.issues.as_deref());
        let repo_pool = norm_issues
            .as_deref()
            .map(|iss| count_issues_in_interval(iss, window_spec.since_ms, total_end_ms));
        if let (Some(iss), Some(rp)) = (norm_issues.as_deref(), repo_pool) {
            total_pool += rp;
            total_pool_known = true;
            for b in &window_spec.buckets {
                let (bs, be) = bucket_interval(b, window_spec);
                if let Some(acc) = daily_acc.get_mut(&b.iso_date) {
                    acc.pool += count_issues_in_interval(iss, bs, be);
                    acc.pool_known = true;
                }
            }
            if use_weeks {
                for b in &window_spec.week_buckets {
                    let (bs, be) = bucket_interval(b, window_spec);
                    if let Some(acc) = week_acc.get_mut(&b.iso_date) {
                        acc.pool += count_issues_in_interval(iss, bs, be);
                        acc.pool_known = true;
                    }
                }
            }
        }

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
                        if let Ok(bday) = bucket_day_for_ms(at_ms, &window_spec.timezone, &ds) {
                            if let Some(d_row) = daily_acc.get_mut(&bday.iso_date) {
                                d_row.runs.bump(bucket);
                            }
                            if use_weeks {
                                let wday = week_start_for_bucket_day(&bday);
                                if let Some(w_row) = week_acc.get_mut(&wday.iso_date) {
                                    w_row.runs.bump(bucket);
                                }
                            }
                        }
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
            if norm_scope == "autopilot" && signals.is_empty() {
                continue;
            }
            let detected_by = if signals.is_empty() {
                vec!["all".to_string()]
            } else {
                signals
            };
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
                        if let Some(d_row) = daily_acc.get_mut(&bd.iso_date) {
                            d_row.counts.merged_in_window += 1;
                        }
                        if use_weeks {
                            let wd = week_start_for_bucket_day(&bd);
                            if let Some(w_row) = week_acc.get_mut(&wd.iso_date) {
                                w_row.counts.merged_in_window += 1;
                            }
                        }
                    }
                }
            }
            let Some(cms) = created_ms.filter(|&c| in_win(c)) else {
                continue;
            };
            let merge_sha = norm_sha(raw.merge_commit_sha.as_deref());
            let by_revert = state == "merged"
                && (reverted_prs.contains(&raw.number)
                    || merge_sha
                        .as_deref()
                        .is_some_and(|ms| reverted_shas.iter().any(|rs| same_sha_prefix(rs, ms))));
            let by_reopen = state == "merged"
                && merged_ms.is_some_and(|mms| {
                    raw.closing_issue_reopened_at
                        .iter()
                        .filter_map(|s| parse_timestamp_ms(s))
                        .any(|rts| rts > mms)
                });
            let reverted = by_revert || by_reopen;
            let bday = bucket_day_for_ms(cms, &window_spec.timezone, &ds).ok();
            let day = bday
                .as_ref()
                .map(|b| b.iso_date.clone())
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
            if let Some(d_row) = daily_acc.get_mut(&day) {
                bump_acc(&mut d_row.counts);
            }
            if use_weeks {
                if let Some(ref bd) = bday {
                    let wd = week_start_for_bucket_day(bd);
                    if let Some(w_row) = week_acc.get_mut(&wd.iso_date) {
                        bump_acc(&mut w_row.counts);
                    }
                }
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
                detected_by,
            });
        }

        by_repo.push(UniversalRepoSummary {
            repo: r.repo.clone(),
            open_issues: r.open_issues,
            ledger_available: r.ledger_available,
            github_status: if r.github_status.is_empty() {
                "live".to_string()
            } else {
                r.github_status.clone()
            },
            counts: rc.finalize(&rr, repo_pool),
            runs: rr.finalize(),
        });
    }

    prs.sort_by(|a, b| {
        b.created_at
            .cmp(&a.created_at)
            .then_with(|| b.number.cmp(&a.number))
    });
    let daily: Vec<UniversalDailyRow> = window_spec
        .buckets
        .iter()
        .map(|b| {
            let acc = daily_acc.remove(&b.iso_date).unwrap_or_default();
            let pool = acc.pool_known.then_some(acc.pool);
            UniversalDailyRow {
                iso_date: b.iso_date.clone(),
                end_iso_date: b.end_iso_date.clone(),
                label: b.label.clone(),
                start_iso: b.start_iso.clone(),
                end_iso: b.end_iso.clone(),
                counts: acc.counts.finalize(&acc.runs, pool),
            }
        })
        .collect();
    let windows: Vec<UniversalDailyRow> = if use_weeks {
        window_spec
            .week_buckets
            .iter()
            .map(|b| {
                let acc = week_acc.remove(&b.iso_date).unwrap_or_default();
                let pool = acc.pool_known.then_some(acc.pool);
                UniversalDailyRow {
                    iso_date: b.iso_date.clone(),
                    end_iso_date: b.end_iso_date.clone(),
                    label: b.label.clone(),
                    start_iso: b.start_iso.clone(),
                    end_iso: b.end_iso.clone(),
                    counts: acc.counts.finalize(&acc.runs, pool),
                }
            })
            .collect()
    } else {
        daily.clone()
    };

    let github_summary = if !repos.is_empty() && gh_live == repos.len() {
        "live"
    } else if !repos.is_empty() && gh_offline == repos.len() {
        "offline"
    } else if gh_live > 0 {
        "partial"
    } else {
        "unavailable"
    };
    let final_runs = runs.finalize();

    UniversalMetricsReport {
        schema: METRICS_SCHEMA.to_string(),
        generated_at: utc_ms_to_iso(now_ms),
        repos: repos.iter().map(|r| r.repo.clone()).collect(),
        scope: norm_scope,
        window: UniversalWindowMeta {
            label: window_spec.label.clone(),
            group_by: window_spec.group_by.clone(),
            timezone: window_spec.timezone.clone(),
            timezone_label: window_spec.timezone_label.clone(),
            day_start: window_spec.day_start.clone(),
            day_boundary_label: window_spec.day_boundary_label.clone(),
            since_iso: window_spec.since_iso.clone(),
            until_iso: window_spec.until_iso.clone(),
            since_local: window_spec.since_local.clone(),
            until_local: window_spec.until_local.clone(),
        },
        open_issues: open_issues_known.then_some(open_issues_total),
        totals: totals.finalize(&runs, total_pool_known.then_some(total_pool)),
        by_repo,
        windows,
        daily,
        runs: UniversalRunsSummary {
            ledger_available: any_ledger,
            counts: final_runs,
        },
        prs,
        sources: UniversalSourcesSummary {
            github: github_summary.to_string(),
            ledger: if any_ledger { "present" } else { "absent" }.to_string(),
            warnings,
        },
    }
}

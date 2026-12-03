//! Post-merge regression scanner, circuit-breaker selector, CI shard flake rerun evaluator,
//! and bounded cross-job flake ledger (`src/autopilot-regressions.mjs`).

use crate::core::tz::{parse_timestamp_ms, utc_ms_to_iso};
use pdd_infra::redact::redact_secrets;
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;
mod scan;
pub use scan::*;

pub const FLAKE_LEDGER_MAX_ENTRIES: usize = 500;
pub const FLAKE_REPEAT_THRESHOLD: usize = 3;
pub const FLAKE_WINDOW_DAYS: i64 = 7;
const FLAKE_DAY_MS: i64 = 86_400_000;
const BLAME_PHRASES: &[&str] = &[
    "Regressed by",
    "Regression from",
    "Regression in",
    "Broken by",
    "Caused by",
    "Introduced by",
];
const CHECK_STATES: &[&str] = &[
    "queued",
    "in_progress",
    "completed",
    "waiting",
    "requested",
    "pending",
];
const CONCLUSIONS: &[&str] = &[
    "success",
    "failure",
    "neutral",
    "cancelled",
    "skipped",
    "timed_out",
    "action_required",
    "startup_failure",
    "stale",
];
const RED_STATES: &[&str] = &[
    "failure",
    "error",
    "timed_out",
    "cancelled",
    "action_required",
    "startup_failure",
    "stale",
];

fn safe_text(raw: &str, max: usize) -> String {
    let red = redact_secrets(raw, &[]);
    let mut out = String::with_capacity(red.len().min(max));
    let mut prev_ws = false;
    let mut chars = 0usize;
    for ch in red.chars() {
        let code = ch as u32;
        if ch.is_control() || (0x7f..=0x9f).contains(&code) || ch.is_whitespace() {
            if !prev_ws && !out.is_empty() {
                if chars >= max {
                    break;
                }
                out.push(' ');
                chars += 1;
                prev_ws = true;
            }
        } else {
            if chars >= max {
                break;
            }
            out.push(ch);
            chars += 1;
            prev_ws = false;
        }
    }
    out.trim().to_string()
}

fn is_valid_repo(s: &str) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$").expect("re"))
        .is_match(s.trim())
}

fn is_sha40(s: &str) -> bool {
    s.len() == 40 && s.bytes().all(|b| b.is_ascii_hexdigit())
}

fn safe_https_link(val: Option<&Value>) -> Option<String> {
    let s = val?.as_str()?;
    if s.starts_with("https://") {
        Some(safe_text(s, 500))
    } else {
        None
    }
}

fn parse_iso(val: Option<&Value>) -> Option<String> {
    let s = val?.as_str()?;
    parse_timestamp_ms(s).map(utc_ms_to_iso)
}

fn encode_uri_component(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for b in s.as_bytes() {
        if b.is_ascii_alphanumeric()
            || matches!(
                b,
                b'-' | b'_' | b'.' | b'!' | b'~' | b'*' | b'\'' | b'(' | b')'
            )
        {
            out.push(*b as char);
        } else {
            out.push_str(&format!("%{:02X}", b));
        }
    }
    out
}

fn has_machine_marker(val: Option<&Value>) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    let Some(s) = val.and_then(Value::as_str) else {
        return false;
    };
    RE.get_or_init(|| Regex::new(r"(?s)<!--\s*pdd:.*?-->").expect("re"))
        .is_match(s)
}

/// Parse GitHub `gh api --include` response into `(status, link_header, body)`.
pub fn parse_gh_include_reply(raw: &str) -> Option<(u16, Option<String>, String)> {
    let reply = parse_gh_reply_full(raw)?;
    Some((reply.status, reply.link, reply.body))
}

struct GhReply {
    status: u16,
    link: Option<String>,
    rate_remaining: Option<i64>,
    has_retry_after: bool,
    body: String,
}

fn parse_gh_reply_full(raw: &str) -> Option<GhReply> {
    let (head, body) = raw
        .split_once("\r\n\r\n")
        .or_else(|| raw.split_once("\n\n"))?;
    let status = head
        .lines()
        .next()?
        .split_whitespace()
        .nth(1)?
        .parse::<u16>()
        .ok()?;
    let mut link = None;
    let mut rate_remaining = None;
    let mut has_retry_after = false;
    for line in head.lines().skip(1) {
        let Some((k, v)) = line.split_once(':') else {
            continue;
        };
        let key = k.trim();
        let val = v.trim();
        if key.eq_ignore_ascii_case("link") {
            link = Some(val.to_string());
        } else if key.eq_ignore_ascii_case("x-ratelimit-remaining") {
            rate_remaining = val.parse::<i64>().ok();
        } else if key.eq_ignore_ascii_case("retry-after") {
            has_retry_after = true;
        }
    }
    Some(GhReply {
        status,
        link,
        rate_remaining,
        has_retry_after,
        body: body.to_string(),
    })
}

fn extract_next_link(link_hdr: Option<&str>) -> Option<String> {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| Regex::new(r#"<([^>]+)>;\s*rel="next""#).expect("re"));
    re.captures(link_hdr?)
        .and_then(|c| c.get(1))
        .map(|m| m.as_str().to_string())
}

fn resolve_next_page(next_url: &str, prefix: &str, endpoint: &str) -> Result<String, String> {
    static NUM_REPO_RE: OnceLock<Regex> = OnceLock::new();
    let reject = || "GitHub pagination points outside this repository.".to_string();
    let trimmed = next_url.trim();
    if trimmed != next_url
        || trimmed.contains('#')
        || trimmed.contains('\\')
        || trimmed.chars().any(|c| c.is_control() || c.is_whitespace())
    {
        return Err(reject());
    }
    let rest = trimmed
        .strip_prefix("https://api.github.com")
        .ok_or_else(reject)?;
    if !rest.starts_with('/') {
        return Err(reject());
    }
    let (path, search) = match rest.split_once('?') {
        Some((p, q)) => (p, format!("?{q}")),
        None => (rest, String::new()),
    };
    let path_low = path.to_ascii_lowercase();
    if path.split('/').any(|seg| seg == "." || seg == "..")
        || path_low.contains("%2e")
        || path_low.contains("%2f")
        || path_low.contains("%5c")
    {
        return Err(reject());
    }
    let prefix_slash = format!("/{}", prefix.to_ascii_lowercase());
    if path_low.starts_with(&prefix_slash) {
        let tail = &path[prefix.len() + 1..];
        return Ok(format!("{prefix}{tail}{search}"));
    }
    let endpoint_path = endpoint.split('?').next().unwrap_or("");
    let num_re =
        NUM_REPO_RE.get_or_init(|| Regex::new(r"^/repositories/[1-9]\d*/(.+)$").expect("re"));
    if let Some(cap) = num_re.captures(path) {
        if cap.get(1).map(|m| m.as_str()) == Some(endpoint_path) {
            return Ok(format!("{prefix}{endpoint_path}{search}"));
        }
    }
    Err(reject())
}

struct GitHubRef {
    repo_lower: String,
    number: u64,
}

fn extract_references(text: &str, repo: &str) -> Vec<GitHubRef> {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| {
        Regex::new(
            r"(?i)https://github\.com/([\w.-]+/[\w.-]+)/(pull|issues)/(\d+)\b|\b([\w.-]+/[\w.-]+)#(\d+)\b|#(\d+)\b",
        )
        .expect("re")
    });
    let repo_low = repo.to_ascii_lowercase();
    let mut out = Vec::new();
    for cap in re.captures_iter(text) {
        if let (Some(r), Some(num)) = (cap.get(1), cap.get(3)) {
            if let Ok(n) = num.as_str().parse::<u64>() {
                if n > 0 {
                    out.push(GitHubRef {
                        repo_lower: r.as_str().to_ascii_lowercase(),
                        number: n,
                    });
                }
            }
        } else if let (Some(r), Some(num)) = (cap.get(4), cap.get(5)) {
            if let Ok(n) = num.as_str().parse::<u64>() {
                if n > 0 {
                    out.push(GitHubRef {
                        repo_lower: r.as_str().to_ascii_lowercase(),
                        number: n,
                    });
                }
            }
        } else if let Some(num) = cap.get(6) {
            let start = cap.get(0).map(|m| m.start()).unwrap_or(0);
            let blocked_prefix = text[..start]
                .chars()
                .next_back()
                .is_some_and(|ch| ch.is_alphanumeric() || matches!(ch, '_' | '/' | '#'));
            if !blocked_prefix {
                if let Ok(n) = num.as_str().parse::<u64>() {
                    if n > 0 {
                        out.push(GitHubRef {
                            repo_lower: repo_low.clone(),
                            number: n,
                        });
                    }
                }
            }
        }
    }
    out
}

fn exact_targets(text: &str, phrase: &str, repo: &str) -> Vec<u64> {
    let pat = format!(
        r"(?i)\b{}\s*:?\s*(?:PR\s+)?(?:https://github\.com/([\w.-]+/[\w.-]+)/pull/(\d+)\b|([\w.-]+/[\w.-]+)#(\d+)\b|#(\d+)\b)",
        regex::escape(phrase)
    );
    let Ok(re) = Regex::new(&pat) else {
        return Vec::new();
    };
    let repo_low = repo.to_ascii_lowercase();
    let mut nums = BTreeSet::new();
    for cap in re.captures_iter(text) {
        let target_repo = cap
            .get(1)
            .or_else(|| cap.get(3))
            .map(|m| m.as_str().to_ascii_lowercase())
            .unwrap_or_else(|| repo_low.clone());
        let num_str = cap
            .get(2)
            .or_else(|| cap.get(4))
            .or_else(|| cap.get(5))
            .map(|m| m.as_str());
        if target_repo == repo_low {
            if let Some(n) = num_str
                .and_then(|s| s.parse::<u64>().ok())
                .filter(|&n| n > 0)
            {
                nums.insert(n);
            }
        }
    }
    nums.into_iter().collect()
}

pub fn blames_merge_pr(text: &str, repo: &str, pr: u64) -> bool {
    BLAME_PHRASES
        .iter()
        .any(|p| exact_targets(text, p, repo).contains(&pr))
}

fn has_regression_label(issue: &Value) -> bool {
    let Some(labels) = issue.get("labels").and_then(Value::as_array) else {
        return false;
    };
    labels.iter().any(|lbl| {
        let name = lbl
            .as_str()
            .or_else(|| lbl.get("name").and_then(Value::as_str));
        name.is_some_and(|n| n.trim().eq_ignore_ascii_case("regression"))
    })
}

fn positive_u64(val: Option<&Value>) -> Option<u64> {
    val.and_then(Value::as_u64).filter(|&n| n > 0)
}

fn valid_check_row(row: &Value) -> bool {
    let Some(obj) = row.as_object() else {
        return false;
    };
    let has_id = positive_u64(obj.get("id")).is_some();
    let has_name = obj
        .get("name")
        .and_then(Value::as_str)
        .is_some_and(|s| !s.is_empty());
    let has_app = positive_u64(obj.get("app").and_then(|a| a.get("id"))).is_some();
    let status = obj.get("status").and_then(Value::as_str).unwrap_or("");
    let valid_status = CHECK_STATES.contains(&status);
    let valid_conclusion = match obj.get("conclusion") {
        None | Some(Value::Null) => status != "completed",
        Some(Value::String(c)) => CONCLUSIONS.contains(&c.as_str()),
        _ => false,
    };
    has_id && has_name && has_app && valid_status && valid_conclusion
}

fn valid_status_row(row: &Value) -> bool {
    let Some(obj) = row.as_object() else {
        return false;
    };
    let has_id = positive_u64(obj.get("id")).is_some();
    let has_ctx = obj
        .get("context")
        .and_then(Value::as_str)
        .is_some_and(|s| !s.is_empty());
    let state = obj.get("state").and_then(Value::as_str).unwrap_or("");
    has_id && has_ctx && matches!(state, "success" | "failure" | "pending" | "error")
}

fn valid_issue_row(row: &Value) -> bool {
    row.is_object()
        && positive_u64(row.get("number")).is_some()
        && row
            .get("created_at")
            .and_then(Value::as_str)
            .and_then(parse_timestamp_ms)
            .is_some()
}

fn valid_pull_row(row: &Value) -> bool {
    if !row.is_object() {
        return false;
    }
    let has_num = positive_u64(row.get("number")).is_some();
    let has_created = row
        .get("created_at")
        .and_then(Value::as_str)
        .and_then(parse_timestamp_ms)
        .is_some();
    let valid_merged = match row.get("merged_at") {
        None | Some(Value::Null) => true,
        Some(Value::String(s)) => parse_timestamp_ms(s).is_some(),
        _ => false,
    };
    has_num && has_created && valid_merged
}

fn valid_commit_row(row: &Value) -> bool {
    let has_sha = row.get("sha").and_then(Value::as_str).is_some_and(is_sha40);
    let has_msg = row
        .get("commit")
        .and_then(|c| c.get("message"))
        .and_then(Value::as_str)
        .is_some();
    let has_date = row
        .get("commit")
        .and_then(|c| c.get("committer"))
        .and_then(|cm| cm.get("date"))
        .and_then(Value::as_str)
        .and_then(parse_timestamp_ms)
        .is_some();
    has_sha && has_msg && has_date
}

fn valid_timeline_event(row: &Value) -> bool {
    let Some(ev) = row.get("event").and_then(Value::as_str) else {
        return false;
    };
    if matches!(ev, "reopened" | "cross-referenced")
        && row
            .get("created_at")
            .and_then(Value::as_str)
            .and_then(parse_timestamp_ms)
            .is_none()
    {
        return false;
    }
    if ev == "cross-referenced" {
        let Some(src) = row.get("source").and_then(|s| s.get("issue")) else {
            return false;
        };
        return valid_issue_row(src);
    }
    true
}

fn latest_obs_time(row: &Value) -> i64 {
    for k in ["completed_at", "started_at", "created_at"] {
        if let Some(ms) = row
            .get(k)
            .and_then(Value::as_str)
            .and_then(parse_timestamp_ms)
        {
            return ms;
        }
    }
    i64::MIN
}

fn latest_by_key<F>(rows: &[Value], key_fn: F) -> BTreeMap<String, Value>
where
    F: Fn(&Value) -> Option<String>,
{
    let mut result: BTreeMap<String, Value> = BTreeMap::new();
    for row in rows {
        let Some(id) = key_fn(row) else {
            continue;
        };
        let replace = match result.get(&id) {
            None => true,
            Some(prev) => {
                let t_cur = latest_obs_time(row);
                let t_prev = latest_obs_time(prev);
                t_cur > t_prev
                    || (t_cur == t_prev
                        && row.get("id").and_then(Value::as_u64).unwrap_or(0)
                            > prev.get("id").and_then(Value::as_u64).unwrap_or(0))
            }
        };
        if replace {
            result.insert(id, row.clone());
        }
    }
    result
}

fn is_descending_past_since(rows: &[Value], since_ms: i64) -> bool {
    if rows.is_empty() {
        return false;
    }
    let mut prev_ms: Option<i64> = None;
    for row in rows {
        let Some(ms) = row
            .get("updated_at")
            .and_then(Value::as_str)
            .and_then(parse_timestamp_ms)
        else {
            return false;
        };
        if let Some(p) = prev_ms {
            if ms > p {
                return false;
            }
        }
        prev_ms = Some(ms);
    }
    prev_ms.is_some_and(|last| last <= since_ms)
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct FlakeEntry {
    pub ts: String,
    pub repo: Option<String>,
    pub issue: Option<u64>,
    pub pr: Option<u64>,
    pub head: Option<String>,
    pub target: String,
    pub outcome: String,
    pub detail: Option<String>,
}

pub fn normalize_flake_entry(raw: &Value, now_ms: i64, require_ts: bool) -> Option<FlakeEntry> {
    if !raw.is_object() {
        return None;
    }
    let outcome = raw.get("outcome")?.as_str()?.trim();
    if !matches!(
        outcome,
        "flaked-then-passed" | "reproduced-red" | "base-test-red"
    ) {
        return None;
    }
    let target = safe_text(raw.get("target")?.as_str()?, 200);
    if target.is_empty() {
        return None;
    }
    let ts = match raw.get("ts") {
        None | Some(Value::Null) => {
            if require_ts {
                return None;
            }
            utc_ms_to_iso(now_ms)
        }
        Some(Value::Number(n)) => utc_ms_to_iso(n.as_i64()?),
        Some(Value::String(s)) => utc_ms_to_iso(parse_timestamp_ms(s)?),
        _ => return None,
    };
    let repo = raw
        .get("repo")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| is_valid_repo(s))
        .map(String::from);
    let issue = positive_u64(raw.get("issue"));
    let pr = positive_u64(raw.get("pr"));
    let head = raw
        .get("head")
        .and_then(Value::as_str)
        .map(|s| safe_text(s, 40))
        .filter(|s| !s.is_empty())
        .map(|s| {
            if (7..=40).contains(&s.len()) && s.bytes().all(|b| b.is_ascii_hexdigit()) {
                s.to_ascii_lowercase()
            } else {
                s
            }
        });
    let detail = raw
        .get("detail")
        .and_then(Value::as_str)
        .map(|s| safe_text(s, 300))
        .filter(|s| !s.is_empty());
    Some(FlakeEntry {
        ts,
        repo,
        issue,
        pr,
        head,
        target,
        outcome: outcome.to_string(),
        detail,
    })
}

pub fn parse_flake_ledger(raw: &str) -> Vec<FlakeEntry> {
    let mut entries = Vec::new();
    for line in raw.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if let Ok(val) = serde_json::from_str::<Value>(trimmed) {
            if let Some(entry) = normalize_flake_entry(&val, 0, true) {
                entries.push(entry);
            }
        }
    }
    entries
}

fn flake_dedupe_key(e: &FlakeEntry) -> String {
    let r = e.repo.as_deref().unwrap_or("").to_ascii_lowercase();
    let t = e.target.to_ascii_lowercase();
    if let Some(ref h) = e.head {
        format!("{r}\0{}\0{t}\0{}", h.to_ascii_lowercase(), e.outcome)
    } else {
        format!(
            "{r}\0\0{}\0{}\0{t}\0{}",
            e.issue.map(|n| n.to_string()).unwrap_or_default(),
            e.pr.map(|n| n.to_string()).unwrap_or_default(),
            e.outcome
        )
    }
}

pub fn append_bounded_flake_entries(
    existing_raw: &str,
    new_entries: &[Value],
    max_entries: usize,
    now_ms: i64,
) -> String {
    let cap = if max_entries == 0 {
        FLAKE_LEDGER_MAX_ENTRIES
    } else {
        max_entries
    };
    let mut combined = Vec::new();
    let mut seen = BTreeSet::new();
    for item in parse_flake_ledger(existing_raw) {
        let k = flake_dedupe_key(&item);
        if seen.insert(k) {
            combined.push(item);
        }
    }
    for raw in new_entries {
        if let Some(item) = normalize_flake_entry(raw, now_ms, false) {
            let k = flake_dedupe_key(&item);
            if seen.insert(k) {
                combined.push(item);
            }
        }
    }
    let start = combined.len().saturating_sub(cap);
    let slice = &combined[start..];
    if slice.is_empty() {
        return String::new();
    }
    let mut out = String::new();
    for item in slice {
        if let Ok(line) = serde_json::to_string(item) {
            out.push_str(&line);
            out.push('\n');
        }
    }
    out
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct RecurringFlakeItem {
    pub repo: Option<String>,
    pub target: String,
    pub count: usize,
    pub outcomes: BTreeMap<String, usize>,
    pub last_seen: String,
    pub issues: Vec<u64>,
    pub prs: Vec<u64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct RecurringFlakesSummary {
    pub total_entries: usize,
    pub window_days: i64,
    pub threshold: usize,
    pub recurring: Vec<RecurringFlakeItem>,
}

pub fn summarize_recurring_flakes(
    entries: &[FlakeEntry],
    now_ms: i64,
    window_days: i64,
    threshold: usize,
    repo_filter: Option<&str>,
) -> RecurringFlakesSummary {
    let days = if window_days > 0 {
        window_days
    } else {
        FLAKE_WINDOW_DAYS
    };
    let min_cnt = if threshold > 0 {
        threshold
    } else {
        FLAKE_REPEAT_THRESHOLD
    };
    let cutoff = now_ms - days * FLAKE_DAY_MS;
    let rf_low = repo_filter
        .map(|s| s.trim().to_ascii_lowercase())
        .filter(|s| !s.is_empty());

    struct Bucket {
        repo: Option<String>,
        target: String,
        count: usize,
        outcomes: BTreeMap<String, usize>,
        last_seen_ms: i64,
        last_seen: String,
        issues: BTreeSet<u64>,
        prs: BTreeSet<u64>,
    }

    let mut total_entries = 0usize;
    let mut groups: BTreeMap<String, Bucket> = BTreeMap::new();
    for e in entries {
        let Some(ts_ms) = parse_timestamp_ms(&e.ts) else {
            continue;
        };
        if ts_ms < cutoff || ts_ms > now_ms {
            continue;
        }
        let repo_low = e.repo.as_deref().unwrap_or("").to_ascii_lowercase();
        if let Some(ref flt) = rf_low {
            if &repo_low != flt {
                continue;
            }
        }
        total_entries += 1;
        let gkey = format!("{repo_low}\0{}", e.target.to_ascii_lowercase());
        let b = groups.entry(gkey).or_insert_with(|| {
            let mut outcomes = BTreeMap::new();
            outcomes.insert("flaked-then-passed".to_string(), 0);
            outcomes.insert("reproduced-red".to_string(), 0);
            outcomes.insert("base-test-red".to_string(), 0);
            Bucket {
                repo: e.repo.clone(),
                target: e.target.clone(),
                count: 0,
                outcomes,
                last_seen_ms: ts_ms,
                last_seen: e.ts.clone(),
                issues: BTreeSet::new(),
                prs: BTreeSet::new(),
            }
        });
        b.count += 1;
        *b.outcomes.entry(e.outcome.clone()).or_insert(0) += 1;
        if ts_ms >= b.last_seen_ms {
            b.last_seen_ms = ts_ms;
            b.last_seen = e.ts.clone();
        }
        if let Some(i) = e.issue {
            b.issues.insert(i);
        }
        if let Some(p) = e.pr {
            b.prs.insert(p);
        }
    }

    let mut recurring: Vec<RecurringFlakeItem> = groups
        .into_values()
        .filter(|b| b.count >= min_cnt)
        .map(|b| RecurringFlakeItem {
            repo: b.repo,
            target: b.target,
            count: b.count,
            outcomes: b.outcomes,
            last_seen: b.last_seen,
            issues: b.issues.into_iter().collect(),
            prs: b.prs.into_iter().collect(),
        })
        .collect();
    recurring.sort_by(|a, b| {
        b.count
            .cmp(&a.count)
            .then_with(|| a.target.cmp(&b.target))
            .then_with(|| a.repo.cmp(&b.repo))
    });

    RecurringFlakesSummary {
        total_entries,
        window_days: days,
        threshold: min_cnt,
        recurring,
    }
}

pub fn format_recurring_flakes_line(
    summary: &RecurringFlakesSummary,
    include_repo: bool,
    max_targets: usize,
) -> Option<String> {
    if summary.recurring.is_empty() {
        return None;
    }
    let limit = if max_targets == 0 { 5 } else { max_targets };
    let shown: Vec<String> = summary
        .recurring
        .iter()
        .take(limit)
        .map(|item| {
            let mut parts = Vec::new();
            for key in ["flaked-then-passed", "reproduced-red", "base-test-red"] {
                let c = item.outcomes.get(key).copied().unwrap_or(0);
                if c > 0 {
                    parts.push(format!("{c} {key}"));
                }
            }
            let label = match (include_repo, item.repo.as_deref()) {
                (true, Some(r)) => format!("{r}:{}", item.target),
                _ => item.target.clone(),
            };
            if parts.is_empty() {
                format!("{label} ({}x)", item.count)
            } else {
                format!("{label} ({}x: {})", item.count, parts.join(", "))
            }
        })
        .collect();
    let extra = if summary.recurring.len() > limit {
        format!("; +{} more", summary.recurring.len() - limit)
    } else {
        String::new()
    };
    Some(format!(
        "Recurring flakes ({}d, >={}): {}{extra}",
        summary.window_days,
        summary.threshold,
        shown.join("; ")
    ))
}

fn parse_shard_family(name: &str) -> Option<String> {
    static NON_SHARD_RE: OnceLock<Regex> = OnceLock::new();
    static FAMILY_NAMED_RE: OnceLock<Regex> = OnceLock::new();
    static IDX_RE: OnceLock<Regex> = OnceLock::new();
    static SUFFIX_RE: OnceLock<Regex> = OnceLock::new();
    let non_shard = NON_SHARD_RE.get_or_init(|| {
        Regex::new(r"(?i)\b(?:lint|typecheck|build|install|setup|format|audit)\b").expect("re")
    });
    let family_named_re =
        FAMILY_NAMED_RE.get_or_init(|| Regex::new(r"\b(?:shard|shards|matrix)\b").expect("re"));
    let idx_re = IDX_RE.get_or_init(|| {
        Regex::new(r"(?i)\b(?:shard|part|slice|chunk)[-_\s]{0,4}\d+\b|\b\d+\s{0,4}/\s{0,4}\d+\b")
            .expect("re")
    });
    let suffix_re = SUFFIX_RE.get_or_init(|| {
        Regex::new(r"(?i)[-_\s/]{1,8}(?:shard|matrix)[-_\s]{0,8}\d+(?:[-_\s]{0,8}of[-_\s]{0,8}\d+|\s{0,4}/\s{0,4}\d+)?$").expect("re")
    });

    let trimmed = name.trim();
    if trimmed.is_empty() || trimmed.len() > 300 {
        return None;
    }
    if trimmed.ends_with(')') || trimmed.ends_with(']') {
        let open = if trimmed.ends_with(')') { '(' } else { '[' };
        if let Some(pos) = trimmed.rfind(open) {
            if pos > 0 {
                let inner = &trimmed[pos + 1..trimmed.len() - 1];
                if !inner.contains(['(', ')', '[', ']']) {
                    let family = trimmed[..pos].trim().to_ascii_lowercase();
                    let member = inner.trim().to_ascii_lowercase();
                    if family.is_empty() || member.is_empty() {
                        return None;
                    }
                    let named = family_named_re.is_match(&family);
                    if !named && non_shard.is_match(&format!("{family} {member}")) {
                        return None;
                    }
                    let indexed = idx_re.is_match(&member)
                        || member.split(',').any(|p| {
                            !p.trim().is_empty() && p.trim().bytes().all(|b| b.is_ascii_digit())
                        });
                    if named || indexed {
                        return Some(family);
                    }
                }
            }
        }
    }
    if let Some(m) = suffix_re.find(trimmed) {
        if m.start() > 0 {
            let prefix = trimmed[..m.start()].trim();
            if !prefix.is_empty() && !non_shard.is_match(prefix) {
                return Some(format!("{}:shard", prefix.to_ascii_lowercase()));
            }
        }
    }
    None
}

fn extract_check_run_id(row: &Value) -> Option<u64> {
    static RE: OnceLock<Regex> = OnceLock::new();
    if let Some(id) = positive_u64(row.get("run_id").or_else(|| row.get("runId"))) {
        return Some(id);
    }
    let url = row
        .get("details_url")
        .or_else(|| row.get("detailsUrl"))
        .or_else(|| row.get("html_url"))
        .or_else(|| row.get("htmlUrl"))
        .and_then(Value::as_str)
        .unwrap_or("");
    let re = RE.get_or_init(|| Regex::new(r"/actions/runs/(\d+)").expect("re"));
    re.captures(url)
        .and_then(|c| c.get(1))
        .and_then(|m| m.as_str().parse::<u64>().ok())
        .filter(|&n| n > 0)
}

/// Evaluate whether 1–2 isolated CI shard failures with >=3 passing siblings qualify for an
/// automatic one-time flake rerun on `head_sha`.
pub fn evaluate_shard_flake_rerun(
    check_runs: &[Value],
    statuses: &[Value],
    head_sha: &str,
    flake_rerun_head: Option<&str>,
) -> Value {
    if head_sha.is_empty() || flake_rerun_head == Some(head_sha) || check_runs.is_empty() {
        return json!({ "action": "none" });
    }
    for st in statuses {
        if !st.is_object() {
            continue;
        }
        let s = st
            .get("state")
            .and_then(Value::as_str)
            .unwrap_or("")
            .trim()
            .to_ascii_lowercase();
        if !matches!(s.as_str(), "pending" | "success") {
            return json!({ "action": "none" });
        }
    }
    let is_pending = |r: &Value| {
        matches!(
            r.get("status")
                .and_then(Value::as_str)
                .unwrap_or("")
                .trim()
                .to_ascii_lowercase()
                .as_str(),
            "queued" | "in_progress" | "waiting" | "requested" | "pending"
        )
    };
    let good_conc = |r: &Value| {
        matches!(
            r.get("conclusion")
                .and_then(Value::as_str)
                .unwrap_or("")
                .trim()
                .to_ascii_lowercase()
                .as_str(),
            "success" | "neutral" | "skipped"
        )
    };
    let is_completed = |r: &Value| {
        r.get("status")
            .and_then(Value::as_str)
            .is_some_and(|s| s.trim().eq_ignore_ascii_case("completed"))
            || (!is_pending(r)
                && r.get("conclusion")
                    .and_then(Value::as_str)
                    .is_some_and(|s| !s.trim().is_empty()))
    };

    let valid: Vec<&Value> = check_runs
        .iter()
        .filter(|r| {
            r.is_object()
                && r.get("name")
                    .and_then(Value::as_str)
                    .is_some_and(|n| !n.trim().is_empty())
        })
        .collect();
    let completed: Vec<&Value> = valid.iter().copied().filter(|r| is_completed(r)).collect();
    let pending: Vec<&Value> = valid.iter().copied().filter(|r| is_pending(r)).collect();
    let failed: Vec<&Value> = completed
        .iter()
        .copied()
        .filter(|r| !good_conc(r))
        .collect();
    if failed.is_empty() || failed.len() > 2 {
        return json!({ "action": "none" });
    }

    let mut groups: BTreeMap<String, Vec<&Value>> = BTreeMap::new();
    for r in &valid {
        let name = r.get("name").and_then(Value::as_str).unwrap_or("");
        if let Some(fam) = parse_shard_family(name) {
            groups.entry(fam).or_default().push(*r);
        }
    }
    let mut failed_families = BTreeSet::new();
    for r in &failed {
        let name = r.get("name").and_then(Value::as_str).unwrap_or("");
        let Some(fam) = parse_shard_family(name) else {
            return json!({ "action": "none" });
        };
        failed_families.insert(fam);
    }

    let failed_run_ids: BTreeSet<u64> = failed
        .iter()
        .filter_map(|r| extract_check_run_id(r))
        .collect();
    let same_workflow_pending = pending
        .iter()
        .any(|r| extract_check_run_id(r).is_some_and(|id| failed_run_ids.contains(&id)));

    let mut needs_wait = same_workflow_pending;
    for fam in &failed_families {
        let members = groups.get(fam).map(Vec::as_slice).unwrap_or(&[]);
        let gf = members
            .iter()
            .filter(|r| is_completed(r) && !good_conc(r))
            .count();
        let gs = members
            .iter()
            .filter(|r| {
                is_completed(r)
                    && r.get("conclusion")
                        .and_then(Value::as_str)
                        .is_some_and(|c| c.trim().eq_ignore_ascii_case("success"))
            })
            .count();
        let gp = members.iter().filter(|r| is_pending(r)).count();
        if gf > 2 || gs + gp < 3 {
            return json!({ "action": "none" });
        }
        if gp > 0 || gs < 3 {
            needs_wait = true;
        }
    }
    if completed.len() + pending.len() < 4 {
        return json!({ "action": "none" });
    }
    if needs_wait || completed.len() < 4 {
        return if !pending.is_empty() {
            json!({ "action": "wait-siblings" })
        } else {
            json!({ "action": "none" })
        };
    }

    let mut shards = Vec::new();
    let mut check_ids = BTreeSet::new();
    let mut failed_names = Vec::new();
    let mut seen_names = BTreeSet::new();
    let mut stale_tokens = Vec::new();
    for r in &failed {
        let name = r.get("name").and_then(Value::as_str).unwrap_or("");
        let run_id = extract_check_run_id(r);
        let check_id = positive_u64(r.get("id"));
        if let Some(cid) = check_id {
            check_ids.insert(cid);
        }
        if seen_names.insert(name.to_string()) {
            failed_names.push(name.to_string());
        }
        let id_str = check_id.map(|n| n.to_string()).unwrap_or_default();
        let conc = r.get("conclusion").and_then(Value::as_str).unwrap_or("");
        let ts = r
            .get("completed_at")
            .or_else(|| r.get("completedAt"))
            .or_else(|| r.get("started_at"))
            .or_else(|| r.get("startedAt"))
            .and_then(Value::as_str)
            .unwrap_or("");
        let token = format!("r:{id_str}:{name}:{conc}:{ts}");
        stale_tokens.push(token.clone());
        shards.push(json!({
            "runId": run_id,
            "checkId": check_id,
            "name": name,
            "staleToken": token,
        }));
    }
    json!({
        "action": "rerun",
        "runIds": failed_run_ids.into_iter().collect::<Vec<_>>(),
        "checkIds": check_ids.into_iter().collect::<Vec<_>>(),
        "failedNames": failed_names,
        "staleTokens": stale_tokens,
        "shards": shards,
    })
}

fn is_cb_revert(item: &Value) -> bool {
    let kind = item.get("kind").and_then(Value::as_str).unwrap_or("");
    let code = item.get("code").and_then(Value::as_str).unwrap_or("");
    positive_u64(item.get("pr")).is_some()
        && (matches!(kind, "revert" | "reverted") || code == "post-merge-revert")
}

fn is_cb_ci(item: &Value) -> bool {
    let kind = item.get("kind").and_then(Value::as_str).unwrap_or("");
    let code = item.get("code").and_then(Value::as_str).unwrap_or("");
    positive_u64(item.get("pr")).is_some()
        && (matches!(kind, "ci" | "ci_broken") || code == "post-merge-ci")
}

fn is_cb_reopen(item: &Value) -> bool {
    let kind = item.get("kind").and_then(Value::as_str).unwrap_or("");
    let code = item.get("code").and_then(Value::as_str).unwrap_or("");
    positive_u64(item.get("pr")).is_some()
        && (matches!(kind, "reopened" | "reopen") || code == "post-merge-reopen")
}

/// Circuit breaker selector: triggers immediately on a proven revert or post-merge CI failure,
/// or on a cluster of >= `threshold` (default 2) distinct reopened issues within `window_ms` (default 24h).
pub fn select_circuit_breaker_regression(
    newly_detected: &[Value],
    saved_merges: Option<&Value>,
    now_ms: i64,
    cleared_after_ms: Option<i64>,
    reopen_threshold: usize,
    window_ms: i64,
) -> Option<Value> {
    let thresh = if reopen_threshold == 0 {
        2
    } else {
        reopen_threshold
    };
    let win_ms = if window_ms <= 0 {
        FLAKE_DAY_MS
    } else {
        window_ms
    };
    let tripped_at = utc_ms_to_iso(now_ms);

    // Collect incoming items plus proven signals when `saved_merges` is a `regression_scan().merges` array.
    let mut incoming: Vec<Value> = newly_detected.to_vec();
    if let Some(merges_arr) = saved_merges.and_then(Value::as_array) {
        for entry in merges_arr {
            let Some(pr) = positive_u64(entry.get("pr")) else {
                continue;
            };
            let issue = positive_u64(entry.get("issue"));
            let merged_at = entry.get("mergedAt").cloned().unwrap_or(Value::Null);
            let Some(sigs) = entry.get("signals").and_then(Value::as_array) else {
                continue;
            };
            for sig in sigs {
                if sig.get("level").and_then(Value::as_str) != Some("proven") {
                    continue;
                }
                let kind = sig.get("kind").and_then(Value::as_str).unwrap_or("");
                let code = match kind {
                    "revert" => "post-merge-revert",
                    "ci" => "post-merge-ci",
                    "reopened" => "post-merge-reopen",
                    _ => continue,
                };
                incoming.push(json!({
                    "pr": pr,
                    "issue": positive_u64(sig.get("issue")).or(issue),
                    "mergedAt": merged_at,
                    "kind": kind,
                    "code": code,
                    "at": sig.get("at").cloned().unwrap_or(Value::Null),
                    "url": sig.get("url").cloned().unwrap_or(Value::Null),
                    "detail": sig.get("detail").cloned().unwrap_or(Value::Null),
                }));
            }
        }
    }

    // 1. Immediate trip on proven revert or post-merge CI regression (revert > CI priority).
    let eligible: Vec<&Value> = incoming
        .iter()
        .filter(|item| {
            if !item.is_object() || positive_u64(item.get("pr")).is_none() {
                return false;
            }
            let at_ms = item
                .get("at")
                .and_then(Value::as_str)
                .and_then(parse_timestamp_ms);
            let merged_ms = item
                .get("mergedAt")
                .and_then(Value::as_str)
                .and_then(parse_timestamp_ms);
            if at_ms.is_some_and(|t| t > now_ms) {
                return false;
            }
            if let Some(c) = cleared_after_ms {
                if at_ms.is_some_and(|t| t <= c) {
                    return false;
                }
                if is_cb_ci(item) && merged_ms.is_some_and(|m| m <= c) {
                    return false;
                }
                if at_ms.is_none() && merged_ms.is_some_and(|m| m <= c) {
                    return false;
                }
            }
            true
        })
        .collect();

    if let Some(chosen) = eligible
        .iter()
        .copied()
        .find(|i| is_cb_revert(i))
        .or_else(|| eligible.iter().copied().find(|i| is_cb_ci(i)))
    {
        let revert = is_cb_revert(chosen);
        let kind = if revert { "reverted" } else { "ci_broken" };
        let code = if revert {
            "post-merge-revert"
        } else {
            "post-merge-ci"
        };
        let pr = positive_u64(chosen.get("pr")).unwrap_or(0);
        let issue = positive_u64(chosen.get("issue")).or_else(|| {
            chosen
                .get("issues")
                .and_then(Value::as_array)
                .and_then(|arr| arr.iter().find_map(|v| positive_u64(Some(v))))
        });
        let detail = chosen
            .get("detail")
            .and_then(Value::as_str)
            .map(|s| safe_text(s, 240))
            .filter(|s| !s.is_empty())
            .unwrap_or_else(|| {
                if revert {
                    "merged change was reverted on the default branch".to_string()
                } else {
                    "default-branch CI failed after merge".to_string()
                }
            });
        let issue_part = issue.map(|i| format!(" (issue #{i})")).unwrap_or_default();
        let verb = if revert {
            "reverted"
        } else {
            "broke default-branch CI"
        };
        let reason = safe_text(&format!("PR #{pr}{issue_part} {verb}: {detail}"), 300);
        return Some(json!({
            "active": true,
            "kind": kind,
            "code": code,
            "pr": pr,
            "issue": issue,
            "trippedAt": tripped_at,
            "url": safe_https_link(chosen.get("url")),
            "reason": reason,
        }));
    }

    // 2. Reopened cluster (>= threshold distinct issues within window_ms, strictly after cleared_after_ms).
    let win_start = now_ms - win_ms;
    let merges_obj = saved_merges.and_then(|v| {
        v.get("merges")
            .and_then(Value::as_object)
            .or_else(|| v.as_object())
    });
    let mut pr_known_issue: BTreeMap<u64, u64> = BTreeMap::new();
    if let Some(obj) = merges_obj {
        for entry in obj.values() {
            if let Some(pr) = positive_u64(entry.get("pr")) {
                let iss = positive_u64(entry.get("issue")).or_else(|| {
                    entry
                        .get("issues")
                        .and_then(Value::as_array)
                        .and_then(|arr| arr.iter().find_map(|v| positive_u64(Some(v))))
                });
                if let Some(i) = iss {
                    pr_known_issue.insert(pr, i);
                }
            }
        }
    }

    type ReopenedEntry = (u64, Option<u64>, i64, Option<String>, Option<String>);
    let mut by_key: BTreeMap<String, ReopenedEntry> = BTreeMap::new();
    let mut consider = |pr: u64,
                        issue: Option<u64>,
                        at_ms: Option<i64>,
                        merged_at_ms: Option<i64>,
                        url: Option<String>,
                        detail: Option<String>,
                        from_persisted: bool| {
        if from_persisted {
            let Some(t) = at_ms else { return };
            if t < win_start || t > now_ms {
                return;
            }
            if cleared_after_ms.is_some_and(|c| t <= c) {
                return;
            }
        } else if let Some(t) = at_ms {
            if t < win_start || t > now_ms {
                return;
            }
            if cleared_after_ms.is_some_and(|c| t <= c) {
                return;
            }
        } else if let Some(c) = cleared_after_ms {
            let Some(mt) = merged_at_ms else { return };
            if mt <= c || mt < win_start || mt > now_ms {
                return;
            }
        } else if let Some(mt) = merged_at_ms {
            if mt < win_start || mt > now_ms {
                return;
            }
        }
        let eff_issue = issue.or_else(|| pr_known_issue.get(&pr).copied());
        let key = match eff_issue {
            Some(i) => format!("issue:{i}"),
            None => format!("pr:{pr}"),
        };
        let eff_at = at_ms.or(merged_at_ms).unwrap_or(now_ms);
        let replace = by_key.get(&key).is_none_or(|prev| eff_at >= prev.2);
        if replace {
            by_key.insert(key, (pr, eff_issue, eff_at, url, detail));
        }
    };

    for item in &incoming {
        if is_cb_reopen(item) {
            if let Some(pr) = positive_u64(item.get("pr")) {
                let issue = positive_u64(item.get("issue")).or_else(|| {
                    item.get("issues")
                        .and_then(Value::as_array)
                        .and_then(|arr| arr.iter().find_map(|v| positive_u64(Some(v))))
                });
                let at_ms = item
                    .get("at")
                    .and_then(Value::as_str)
                    .and_then(parse_timestamp_ms);
                let merged_ms = item
                    .get("mergedAt")
                    .and_then(Value::as_str)
                    .and_then(parse_timestamp_ms);
                let detail = item
                    .get("detail")
                    .and_then(Value::as_str)
                    .map(|s| safe_text(s, 180))
                    .filter(|s| !s.is_empty());
                consider(
                    pr,
                    issue,
                    at_ms,
                    merged_ms,
                    safe_https_link(item.get("url")),
                    detail,
                    false,
                );
            }
        }
    }

    if let Some(obj) = merges_obj {
        for entry in obj.values() {
            let Some(pr) = positive_u64(entry.get("pr")) else {
                continue;
            };
            let Some(sigs) = entry.get("signals").and_then(Value::as_array) else {
                continue;
            };
            let merged_ms = entry
                .get("mergedAt")
                .and_then(Value::as_str)
                .and_then(parse_timestamp_ms);
            for sig in sigs {
                if sig.get("kind").and_then(Value::as_str) == Some("reopened")
                    && sig.get("level").and_then(Value::as_str) == Some("proven")
                {
                    let issue =
                        positive_u64(sig.get("issue")).or_else(|| positive_u64(entry.get("issue")));
                    let at_ms = sig
                        .get("at")
                        .and_then(Value::as_str)
                        .and_then(parse_timestamp_ms);
                    let detail = sig
                        .get("detail")
                        .and_then(Value::as_str)
                        .map(|s| safe_text(s, 180))
                        .filter(|s| !s.is_empty());
                    consider(
                        pr,
                        issue,
                        at_ms,
                        merged_ms,
                        safe_https_link(sig.get("url")),
                        detail,
                        true,
                    );
                }
            }
        }
    }

    if by_key.len() < thresh {
        return None;
    }
    let mut cluster: Vec<_> = by_key.into_values().collect();
    cluster.sort_by(|a, b| b.2.cmp(&a.2).then_with(|| b.0.cmp(&a.0)));
    let latest = &cluster[0];
    let issues: Vec<u64> = cluster
        .iter()
        .filter_map(|c| c.1)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let prs: Vec<u64> = cluster
        .iter()
        .map(|c| c.0)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let win_hours = ((win_ms as f64 / 3_600_000.0).round() as i64).max(1);
    let refs: Vec<String> = cluster
        .iter()
        .take(4)
        .map(|c| match c.1 {
            Some(i) => format!("#{i} (PR #{})", c.0),
            None => format!("PR #{}", c.0),
        })
        .collect();
    let extra = if cluster.len() > 4 {
        format!(" +{} more", cluster.len() - 4)
    } else {
        String::new()
    };
    let detail_tail = latest
        .4
        .as_deref()
        .map(|d| format!(": {d}"))
        .unwrap_or_default();
    let reason = safe_text(
        &format!(
            "{} merged issues reopened within {win_hours}h ({}{extra}){detail_tail}",
            cluster.len(),
            refs.join(", ")
        ),
        240,
    );
    Some(json!({
        "active": true,
        "kind": "reopened_cluster",
        "code": "post-merge-reopen",
        "pr": latest.0,
        "issue": latest.1,
        "issues": issues,
        "prs": prs,
        "count": cluster.len(),
        "windowHours": win_hours,
        "trippedAt": tripped_at,
        "url": latest.3,
        "reason": reason,
    }))
}

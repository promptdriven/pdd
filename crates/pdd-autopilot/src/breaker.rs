//! Post-merge health checks and fail-closed circuit breaker state matching
//! `src/autopilot/post-merge-breaker.mjs`.

use crate::redaction::{
    autopilot_state_root, redact_json_line, redact_outbound, FAIL_CLOSED_REDACTED,
};
use chrono::{DateTime, Utc};
use pdd_infra::fs_safe::{
    assert_safe_private_dir, is_path_at_or_inside, short_hash, write_atomic_private,
};
use pdd_infra::fs_safe::{open_options_mode, open_options_nofollow};
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::thread;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

const RED_CONCLUSIONS: &[&str] = &["failure", "timed_out", "startup_failure"];

fn hex_sha_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)^[0-9a-f]{7,40}$").expect("re"))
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

pub fn now_ms() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis() as i64)
        .unwrap_or(0)
}

pub fn iso_from_ms(ms: i64) -> String {
    DateTime::<Utc>::from_timestamp_millis(ms)
        .unwrap_or_else(Utc::now)
        .to_rfc3339_opts(chrono::SecondsFormat::Millis, true)
}

pub fn parse_ts_ms(v: &Value) -> Option<i64> {
    if let Some(n) = v.as_i64() {
        return Some(n);
    }
    if let Some(f) = v.as_f64() {
        if f.is_finite() {
            return Some(f as i64);
        }
    }
    if let Some(s) = v.as_str().map(str::trim).filter(|s| !s.is_empty()) {
        if let Ok(dt) = DateTime::parse_from_rfc3339(s) {
            return Some(dt.timestamp_millis());
        }
    }
    None
}

fn norm_hex_sha(v: Option<&Value>) -> Option<String> {
    let s = v?.as_str()?.trim();
    hex_sha_re().is_match(s).then(|| s.to_ascii_lowercase())
}

fn same_sha_prefix(a: &str, b: &str) -> bool {
    !a.is_empty() && !b.is_empty() && (a.starts_with(b) || b.starts_with(a))
}

fn matches_watched_sha(cand: Option<&str>, watched: &[String]) -> bool {
    cand.is_some_and(|c| watched.iter().any(|w| same_sha_prefix(c, w)))
}

fn has_ctrl(s: &str) -> bool {
    s.chars().any(|c| (c as u32) < 0x20 || (c as u32) == 0x7f)
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
#[serde(rename_all = "camelCase")]
pub struct PostMergeHealthResult {
    pub tripped: bool,
    pub trigger: Option<String>,
    pub evidence: Option<Value>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
#[serde(rename_all = "camelCase")]
pub struct BreakerState {
    pub active: bool,
    pub forced_mode: Option<String>,
    pub sticky_auto: bool,
    pub reason: Option<String>,
    pub evidence: Option<Value>,
    pub tripped_at: Option<String>,
    pub cleared_at: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub state_path: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lock_contended: Option<bool>,
}

impl BreakerState {
    pub fn inactive() -> Self {
        Self {
            active: false,
            forced_mode: None,
            sticky_auto: false,
            reason: None,
            evidence: None,
            tripped_at: None,
            cleared_at: None,
            state_path: None,
            lock_contended: None,
        }
    }

    fn corrupt(err_msg: &str) -> Self {
        let safe = redact_outbound(
            if err_msg.is_empty() {
                "corrupt"
            } else {
                err_msg
            },
            &[],
        );
        Self {
            active: true,
            forced_mode: Some("observe".to_string()),
            sticky_auto: false,
            reason: Some("corrupt-breaker-state".to_string()),
            evidence: Some(json!({ "error": safe })),
            tripped_at: None,
            cleared_at: None,
            state_path: None,
            lock_contended: None,
        }
    }
}

pub struct PostMergeHealthInput<'a> {
    pub watched_merges: &'a [Value],
    pub base_ci_runs: &'a [Value],
    pub recent_commits: &'a [Value],
    pub reopened_issues: &'a [Value],
    pub reopen_threshold: usize,
}

struct WatchedSet {
    shas: Vec<String>,
    prs: BTreeSet<u64>,
    issues: BTreeSet<u64>,
    has_issue_filter: bool,
    valid_merges: usize,
    earliest_merge_ms: Option<i64>,
}

fn collect_watched(watched_merges: &[Value]) -> WatchedSet {
    let mut shas = BTreeSet::new();
    let mut prs = BTreeSet::new();
    let mut issues = BTreeSet::new();
    let mut has_issue_filter = false;
    let mut valid_merges = 0usize;
    let mut earliest_merge_ms: Option<i64> = None;

    for m in watched_merges {
        let Some(obj) = m.as_object() else {
            continue;
        };
        valid_merges += 1;
        if let Some(sha) = norm_hex_sha(
            obj.get("mergeSha")
                .or_else(|| obj.get("mergeCommitSha"))
                .or_else(|| obj.get("merge_commit_sha"))
                .or_else(|| obj.get("sha")),
        ) {
            shas.insert(sha);
        }
        if let Some(pr) = obj
            .get("prNumber")
            .or_else(|| obj.get("pr"))
            .or_else(|| obj.get("number"))
            .and_then(Value::as_u64)
            .filter(|&n| n > 0)
        {
            prs.insert(pr);
        }
        for key in [
            "closedIssues",
            "closed_issues",
            "issues",
            "issueNumbers",
            "issue_numbers",
        ] {
            if let Some(arr) = obj.get(key).and_then(Value::as_array) {
                let mut added = 0usize;
                for item in arr {
                    if let Some(n) = item.as_u64().filter(|&n| n > 0) {
                        issues.insert(n);
                        added += 1;
                    }
                }
                if arr.is_empty() || added > 0 {
                    has_issue_filter = true;
                }
            }
        }
        for key in ["issueNumber", "issue"] {
            if let Some(n) = obj.get(key).and_then(Value::as_u64).filter(|&n| n > 0) {
                has_issue_filter = true;
                issues.insert(n);
            }
        }
        if let Some(ts) = obj
            .get("mergedAt")
            .or_else(|| obj.get("merged_at"))
            .or_else(|| obj.get("at"))
            .and_then(parse_ts_ms)
        {
            earliest_merge_ms = Some(match earliest_merge_ms {
                Some(prev) => prev.min(ts),
                None => ts,
            });
        }
    }
    WatchedSet {
        shas: shas.into_iter().collect(),
        prs,
        issues,
        has_issue_filter,
        valid_merges,
        earliest_merge_ms,
    }
}

struct CiPoint {
    idx: usize,
    color: &'static str,
    wf_display: String,
    ts: Option<i64>,
    seq: Option<i64>,
    head_sha: Option<String>,
    conclusion: String,
    run_id: Value,
    url: Value,
}

fn detect_base_ci_red(
    base_ci_runs: &[Value],
    watched_shas: &[String],
    earliest_merge_ms: Option<i64>,
) -> Option<Value> {
    let mut groups: BTreeMap<String, Vec<CiPoint>> = BTreeMap::new();
    for (idx, r) in base_ci_runs.iter().enumerate() {
        let Some(obj) = r.as_object() else {
            continue;
        };
        let status = obj
            .get("status")
            .and_then(Value::as_str)
            .map(|s| s.trim().to_ascii_lowercase())
            .unwrap_or_default();
        if !status.is_empty() && status != "completed" {
            continue;
        }
        let conc = obj
            .get("conclusion")
            .and_then(Value::as_str)
            .map(|s| s.trim().to_ascii_lowercase())
            .unwrap_or_default();
        let state = obj
            .get("state")
            .and_then(Value::as_str)
            .map(|s| s.trim().to_ascii_lowercase())
            .unwrap_or_default();
        let color = if conc == "success" || (conc.is_empty() && state == "success") {
            "green"
        } else if RED_CONCLUSIONS.contains(&conc.as_str())
            || (conc.is_empty() && (state == "failure" || state == "error"))
        {
            "red"
        } else {
            continue;
        };
        let wf_display = obj
            .get("name")
            .or_else(|| obj.get("workflowName"))
            .or_else(|| obj.get("workflow"))
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .unwrap_or("__default__")
            .to_string();
        let key = wf_display.to_ascii_lowercase();
        let ts = obj
            .get("createdAt")
            .or_else(|| obj.get("created_at"))
            .and_then(parse_ts_ms)
            .or_else(|| {
                obj.get("completedAt")
                    .or_else(|| obj.get("completed_at"))
                    .and_then(parse_ts_ms)
            });
        let seq = obj
            .get("runNumber")
            .or_else(|| obj.get("run_number"))
            .or_else(|| obj.get("id"))
            .and_then(Value::as_i64);
        let head_sha = norm_hex_sha(obj.get("headSha").or_else(|| obj.get("head_sha")));
        let conclusion = if !conc.is_empty() {
            conc
        } else if !state.is_empty() {
            state
        } else {
            color.to_string()
        };
        let run_id = obj
            .get("id")
            .or_else(|| obj.get("runId"))
            .or_else(|| obj.get("run_id"))
            .cloned()
            .unwrap_or(Value::Null);
        let url = obj
            .get("html_url")
            .or_else(|| obj.get("url"))
            .cloned()
            .unwrap_or(Value::Null);
        groups.entry(key).or_default().push(CiPoint {
            idx,
            color,
            wf_display,
            ts,
            seq,
            head_sha,
            conclusion,
            run_id,
            url,
        });
    }

    for mut runs in groups.into_values() {
        runs.sort_by(|a, b| match (a.ts, b.ts) {
            (Some(ta), Some(tb)) if ta != tb => ta.cmp(&tb),
            _ => match (a.seq, b.seq) {
                (Some(sa), Some(sb)) if sa != sb => sa.cmp(&sb),
                _ => a.idx.cmp(&b.idx),
            },
        });
        let Some(last) = runs.last() else {
            continue;
        };
        if last.color != "red" {
            continue;
        }
        let Some(last_green) = runs[..runs.len() - 1]
            .iter()
            .rposition(|p| p.color == "green")
        else {
            continue;
        };
        let first_red = &runs[last_green + 1];
        let after_earliest = earliest_merge_ms
            .zip(first_red.ts)
            .is_some_and(|(em, ft)| ft >= em);
        if first_red.color == "red"
            && (matches_watched_sha(first_red.head_sha.as_deref(), watched_shas) || after_earliest)
        {
            return Some(json!({
                "workflow": last.wf_display,
                "failingRunId": last.run_id,
                "headSha": last.head_sha,
                "previousGreenSha": runs[last_green].head_sha,
                "conclusion": last.conclusion,
                "url": last.url,
            }));
        }
    }
    None
}

fn detect_revert(
    recent_commits: &[Value],
    watched_shas: &[String],
    watched_prs: &BTreeSet<u64>,
) -> Option<Value> {
    for c in recent_commits {
        let Some(obj) = c.as_object() else {
            continue;
        };
        let commit_sha = norm_hex_sha(obj.get("sha"));
        let rev_sha = norm_hex_sha(obj.get("revertedSha").or_else(|| obj.get("reverted_sha")));
        if let Some(ref rs) = rev_sha {
            if commit_sha
                .as_deref()
                .is_none_or(|cs| !same_sha_prefix(rs, cs))
                && matches_watched_sha(Some(rs), watched_shas)
            {
                return Some(json!({
                    "commitSha": commit_sha,
                    "revertedSha": rs,
                    "revertedPrNumber": null,
                    "matchedBy": "structured-sha",
                }));
            }
        }
        if let Some(rev_pr) = obj
            .get("revertedPrNumber")
            .or_else(|| obj.get("reverted_pr_number"))
            .or_else(|| obj.get("revertedPr"))
            .and_then(Value::as_u64)
            .filter(|n| watched_prs.contains(n))
        {
            return Some(json!({
                "commitSha": commit_sha,
                "revertedSha": rev_sha,
                "revertedPrNumber": rev_pr,
                "matchedBy": "structured-pr",
            }));
        }
        let msg = obj.get("message").and_then(Value::as_str).or_else(|| {
            obj.get("commit")
                .and_then(Value::as_object)
                .and_then(|co| co.get("message"))
                .and_then(Value::as_str)
        });
        for text in [
            msg,
            obj.get("body").and_then(Value::as_str),
            obj.get("title").and_then(Value::as_str),
            obj.get("subject").and_then(Value::as_str),
        ]
        .into_iter()
        .flatten()
        {
            for caps in git_revert_re().captures_iter(text) {
                let cand = caps[1].to_ascii_lowercase();
                if commit_sha
                    .as_deref()
                    .is_none_or(|cs| !same_sha_prefix(&cand, cs))
                    && matches_watched_sha(Some(&cand), watched_shas)
                {
                    return Some(json!({
                        "commitSha": commit_sha,
                        "revertedSha": cand,
                        "revertedPrNumber": null,
                        "matchedBy": "git-revert-trailer",
                    }));
                }
            }
        }
        let first_line = msg.and_then(|m| m.lines().next());
        for hdr in [
            obj.get("title").and_then(Value::as_str),
            obj.get("subject").and_then(Value::as_str),
            first_line,
        ]
        .into_iter()
        .flatten()
        {
            if let Some(caps) = gh_revert_re().captures(hdr.trim()) {
                let pr_num = caps
                    .get(1)
                    .or_else(|| caps.get(2))
                    .or_else(|| caps.get(3))
                    .and_then(|m| m.as_str().parse::<u64>().ok());
                if let Some(n) = pr_num.filter(|n| watched_prs.contains(n)) {
                    return Some(json!({
                        "commitSha": commit_sha,
                        "revertedSha": null,
                        "revertedPrNumber": n,
                        "matchedBy": "github-revert-header",
                    }));
                }
            }
        }
    }
    None
}

pub fn check_post_merge_health(
    input: &PostMergeHealthInput<'_>,
) -> Result<PostMergeHealthResult, String> {
    if input.reopen_threshold == 0 {
        return Err("reopenThreshold must be a positive safe integer".to_string());
    }
    if input.watched_merges.is_empty() {
        return Ok(PostMergeHealthResult {
            tripped: false,
            trigger: None,
            evidence: None,
        });
    }
    let watched = collect_watched(input.watched_merges);
    if let Some(ci) =
        detect_base_ci_red(input.base_ci_runs, &watched.shas, watched.earliest_merge_ms)
    {
        return Ok(PostMergeHealthResult {
            tripped: true,
            trigger: Some("base-ci-red".to_string()),
            evidence: Some(ci),
        });
    }
    if let Some(rev) = detect_revert(input.recent_commits, &watched.shas, &watched.prs) {
        return Ok(PostMergeHealthResult {
            tripped: true,
            trigger: Some("revert-detected".to_string()),
            evidence: Some(rev),
        });
    }
    if watched.valid_merges > 0 && (!watched.has_issue_filter || !watched.issues.is_empty()) {
        let mut matched = BTreeSet::new();
        for item in input.reopened_issues {
            let num = if let Some(n) = item.as_u64().filter(|&n| n > 0) {
                Some(n)
            } else if let Some(obj) = item.as_object() {
                let open_ok = obj
                    .get("state")
                    .and_then(Value::as_str)
                    .is_none_or(|s| s.trim().eq_ignore_ascii_case("open"));
                if open_ok {
                    obj.get("number")
                        .or_else(|| obj.get("issueNumber"))
                        .and_then(Value::as_u64)
                        .filter(|&n| n > 0)
                } else {
                    None
                }
            } else {
                None
            };
            if let Some(n) = num {
                if !watched.has_issue_filter || watched.issues.contains(&n) {
                    matched.insert(n);
                }
            }
        }
        if matched.len() >= input.reopen_threshold {
            let issues: Vec<u64> = matched.into_iter().collect();
            return Ok(PostMergeHealthResult {
                tripped: true,
                trigger: Some("reopened-issues".to_string()),
                evidence: Some(json!({
                    "threshold": input.reopen_threshold,
                    "count": issues.len(),
                    "issues": issues,
                })),
            });
        }
    }
    Ok(PostMergeHealthResult {
        tripped: false,
        trigger: None,
        evidence: None,
    })
}

struct BreakerPaths {
    normalized_repo_key: String,
    breaker_dir: PathBuf,
    state_path: PathBuf,
    latch_path: PathBuf,
    lock_path: PathBuf,
}

fn resolve_breaker_paths(
    state_root: Option<&Path>,
    repo_key: &str,
    env: &BTreeMap<String, String>,
) -> Result<BreakerPaths, String> {
    if repo_key.trim().is_empty() || has_ctrl(repo_key) {
        return Err("repoKey must be a non-empty control-free string".to_string());
    }
    let normalized_repo_key = repo_key.trim().to_ascii_lowercase();
    let repo_hash = short_hash(&normalized_repo_key);
    let root = state_root
        .map(Path::to_path_buf)
        .unwrap_or_else(|| autopilot_state_root(env));
    let breaker_dir = root.join("breaker");
    let state_path = breaker_dir.join(format!("{repo_hash}.breaker.json"));
    let latch_path = breaker_dir.join(format!("{repo_hash}.breaker.json.trip"));
    let lock_path = breaker_dir.join(format!("{repo_hash}.lock"));
    Ok(BreakerPaths {
        normalized_repo_key,
        breaker_dir,
        state_path,
        latch_path,
        lock_path,
    })
}

fn assert_writable_target(paths: &BreakerPaths) -> Result<(), String> {
    assert_safe_private_dir(&paths.breaker_dir, false, None, "Autopilot breaker")?;
    if !is_path_at_or_inside(&paths.state_path, &paths.breaker_dir)
        || !is_path_at_or_inside(&paths.latch_path, &paths.breaker_dir)
    {
        return Err("Breaker path escaped state directory".to_string());
    }
    for p in [&paths.state_path, &paths.latch_path] {
        match fs::symlink_metadata(p) {
            Ok(st) if st.file_type().is_symlink() || !st.is_file() => {
                return Err(format!(
                    "Refusing non-regular breaker file: {}",
                    p.display()
                ));
            }
            Ok(_) => {}
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(format!("inspect {}: {e}", p.display())),
        }
    }
    Ok(())
}

struct LockGuard(PathBuf);

impl Drop for LockGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

fn try_acquire_lock(lock_path: &Path) -> Option<LockGuard> {
    for i in 0..5 {
        let mut lopts = OpenOptions::new();
        lopts.write(true).create_new(true);
        open_options_mode(&mut lopts, 0o600);
        open_options_nofollow(&mut lopts);
        match lopts.open(lock_path) {
            Ok(mut f) => {
                let _ = write!(f, "{}", std::process::id());
                return Some(LockGuard(lock_path.to_path_buf()));
            }
            Err(_) => {
                if i < 4 {
                    thread::sleep(Duration::from_millis(5));
                }
            }
        }
    }
    None
}

enum ParsedBreakerFile {
    Absent,
    Corrupt(String),
    Ok(BreakerState),
}

fn parse_validated_state(path: &Path) -> ParsedBreakerFile {
    let st = match fs::symlink_metadata(path) {
        Ok(s) => s,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return ParsedBreakerFile::Absent,
        Err(e) => return ParsedBreakerFile::Corrupt(e.to_string()),
    };
    if st.file_type().is_symlink() || !st.is_file() {
        return ParsedBreakerFile::Corrupt("symlink-or-non-regular-file".to_string());
    }
    let raw = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => return ParsedBreakerFile::Corrupt(e.to_string()),
    };
    let rec: Value = match serde_json::from_str(&raw) {
        Ok(v) => v,
        Err(e) => return ParsedBreakerFile::Corrupt(e.to_string()),
    };
    let Some(obj) = rec.as_object() else {
        return ParsedBreakerFile::Corrupt("invalid-schema-version".to_string());
    };
    if obj.get("v").and_then(Value::as_i64) != Some(1) {
        return ParsedBreakerFile::Corrupt("invalid-schema-version".to_string());
    }
    let Some(active) = obj.get("active").and_then(Value::as_bool) else {
        return ParsedBreakerFile::Corrupt("invalid-breaker-flags".to_string());
    };
    let forced_mode = match obj.get("forcedMode") {
        Some(Value::Null) | None => None,
        Some(Value::String(s)) if s == "observe" => Some(s.clone()),
        _ => return ParsedBreakerFile::Corrupt("invalid-breaker-flags".to_string()),
    };
    if obj.get("stickyAuto").and_then(Value::as_bool) != Some(false) {
        return ParsedBreakerFile::Corrupt("invalid-breaker-flags".to_string());
    }
    if let Some(m) = obj.get("mode") {
        if m.as_str() != Some("observe") {
            return ParsedBreakerFile::Corrupt("invalid-breaker-flags".to_string());
        }
    }
    let iso_ok = |v: Option<&Value>| match v {
        None | Some(Value::Null) => Ok(None),
        Some(Value::String(s)) if DateTime::parse_from_rfc3339(s).is_ok() => Ok(Some(s.clone())),
        _ => Err(()),
    };
    let Ok(tripped_at) = iso_ok(obj.get("trippedAt")) else {
        return ParsedBreakerFile::Corrupt("invalid-timestamps".to_string());
    };
    let Ok(cleared_at) = iso_ok(obj.get("clearedAt")) else {
        return ParsedBreakerFile::Corrupt("invalid-timestamps".to_string());
    };
    if active && (forced_mode.as_deref() != Some("observe") || tripped_at.is_none()) {
        return ParsedBreakerFile::Corrupt("invalid-timestamps".to_string());
    }
    let reason = match obj.get("reason") {
        None | Some(Value::Null) => None,
        Some(Value::String(s)) => Some(s.clone()),
        _ => return ParsedBreakerFile::Corrupt("invalid-fields".to_string()),
    };
    let evidence = match obj.get("evidence") {
        None | Some(Value::Null) => None,
        Some(v) if v.is_object() => Some(v.clone()),
        _ => return ParsedBreakerFile::Corrupt("invalid-fields".to_string()),
    };
    ParsedBreakerFile::Ok(BreakerState {
        active,
        forced_mode,
        sticky_auto: false,
        reason,
        evidence,
        tripped_at,
        cleared_at,
        state_path: None,
        lock_contended: None,
    })
}

fn parse_redacted_evidence(ev: Option<&Value>) -> Option<Value> {
    let val = ev?;
    let line = redact_json_line(val, &[]);
    match serde_json::from_str::<Value>(&line) {
        Ok(v) if v.is_object() => Some(v),
        Ok(v) => Some(json!({ "value": v })),
        Err(_) => Some(json!({ "error": FAIL_CLOSED_REDACTED })),
    }
}

pub fn trip_circuit_breaker(
    state_root: Option<&Path>,
    repo_key: &str,
    reason: Option<&str>,
    evidence: Option<&Value>,
    now_override_ms: Option<i64>,
    env: &BTreeMap<String, String>,
) -> Result<BreakerState, String> {
    let paths = resolve_breaker_paths(state_root, repo_key, env)?;
    assert_writable_target(&paths)?;
    let iso_now = iso_from_ms(now_override_ms.unwrap_or_else(now_ms));
    let raw_reason = reason
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or("post-merge-breaker-tripped");
    let safe_reason = {
        let r = redact_outbound(raw_reason, &[]);
        if r.is_empty() {
            FAIL_CLOSED_REDACTED.to_string()
        } else {
            r
        }
    };
    let safe_evidence = parse_redacted_evidence(evidence);
    let payload = json!({
        "v": 1,
        "repoKey": paths.normalized_repo_key,
        "active": true,
        "forcedMode": "observe",
        "stickyAuto": false,
        "reason": safe_reason,
        "evidence": safe_evidence,
        "trippedAt": iso_now,
        "clearedAt": null,
    });
    let serialized = format!(
        "{}\n",
        serde_json::to_string_pretty(&payload).unwrap_or_else(|_| "{}".to_string())
    );
    let lock = try_acquire_lock(&paths.lock_path);
    let lock_contended = lock.is_none();
    if lock.is_some() {
        write_atomic_private(&paths.state_path, serialized.as_bytes(), 0o700, 0o600)?;
        let _ = fs::remove_file(&paths.latch_path);
    } else {
        write_atomic_private(&paths.latch_path, serialized.as_bytes(), 0o700, 0o600)?;
        write_atomic_private(&paths.state_path, serialized.as_bytes(), 0o700, 0o600)?;
    }
    Ok(BreakerState {
        active: true,
        forced_mode: Some("observe".to_string()),
        sticky_auto: false,
        reason: Some(safe_reason),
        evidence: safe_evidence,
        tripped_at: Some(iso_now),
        cleared_at: None,
        state_path: Some(paths.state_path.to_string_lossy().into_owned()),
        lock_contended: Some(lock_contended),
    })
}

pub fn read_breaker_state(
    state_root: Option<&Path>,
    repo_key: &str,
    env: &BTreeMap<String, String>,
) -> Result<BreakerState, String> {
    let paths = resolve_breaker_paths(state_root, repo_key, env)?;
    let dir_stat = match fs::symlink_metadata(&paths.breaker_dir) {
        Ok(st) => st,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(BreakerState::inactive()),
        Err(e) => return Ok(BreakerState::corrupt(&e.to_string())),
    };
    if dir_stat.file_type().is_symlink() || !dir_stat.is_dir() {
        return Ok(BreakerState::corrupt("unsafe-breaker-dir"));
    }
    if !is_path_at_or_inside(&paths.state_path, &paths.breaker_dir)
        || !is_path_at_or_inside(&paths.latch_path, &paths.breaker_dir)
    {
        return Ok(BreakerState::corrupt("breaker-path-escape"));
    }
    let main = parse_validated_state(&paths.state_path);
    let latch = parse_validated_state(&paths.latch_path);
    if let ParsedBreakerFile::Corrupt(err) = main {
        return Ok(BreakerState::corrupt(&err));
    }
    if let ParsedBreakerFile::Corrupt(err) = latch {
        return Ok(BreakerState::corrupt(&err));
    }
    let iso_ms = |opt: Option<&str>| {
        opt.and_then(|s| DateTime::parse_from_rfc3339(s).ok())
            .map(|d| d.timestamp_millis())
    };
    match (main, latch) {
        (ParsedBreakerFile::Absent, ParsedBreakerFile::Absent) => Ok(BreakerState::inactive()),
        (ParsedBreakerFile::Absent, ParsedBreakerFile::Ok(l)) if l.active => Ok(l),
        (ParsedBreakerFile::Ok(m), ParsedBreakerFile::Ok(l)) if l.active => {
            let l_ms = iso_ms(l.tripped_at.as_deref()).unwrap_or(0);
            let latch_wins = if !m.active {
                m.cleared_at
                    .as_deref()
                    .and_then(|s| iso_ms(Some(s)))
                    .is_none_or(|c_ms| l_ms >= c_ms)
            } else {
                iso_ms(m.tripped_at.as_deref()).is_some_and(|m_ms| l_ms > m_ms)
            };
            Ok(if latch_wins { l } else { m })
        }
        (ParsedBreakerFile::Ok(m), _) => Ok(m),
        _ => Ok(BreakerState::inactive()),
    }
}

pub fn clear_breaker_state(
    state_root: Option<&Path>,
    repo_key: &str,
    now_override_ms: Option<i64>,
    env: &BTreeMap<String, String>,
) -> Result<BreakerState, String> {
    let paths = resolve_breaker_paths(state_root, repo_key, env)?;
    assert_writable_target(&paths)?;
    let clear_ms = now_override_ms.unwrap_or_else(now_ms);
    let iso_now = iso_from_ms(clear_ms);
    let payload = json!({
        "v": 1,
        "repoKey": paths.normalized_repo_key,
        "active": false,
        "forcedMode": "observe",
        "stickyAuto": false,
        "reason": null,
        "evidence": null,
        "trippedAt": null,
        "clearedAt": iso_now,
    });
    let serialized = format!(
        "{}\n",
        serde_json::to_string_pretty(&payload).unwrap_or_else(|_| "{}".to_string())
    );
    let _lock = try_acquire_lock(&paths.lock_path);
    write_atomic_private(&paths.state_path, serialized.as_bytes(), 0o700, 0o600)?;
    match parse_validated_state(&paths.latch_path) {
        ParsedBreakerFile::Corrupt(_) => {
            let _ = fs::remove_file(&paths.latch_path);
        }
        ParsedBreakerFile::Ok(l) => {
            let l_ms = l
                .tripped_at
                .as_deref()
                .and_then(|s| DateTime::parse_from_rfc3339(s).ok())
                .map(|d| d.timestamp_millis())
                .unwrap_or(0);
            if !l.active || l_ms <= clear_ms {
                let _ = fs::remove_file(&paths.latch_path);
            }
        }
        ParsedBreakerFile::Absent => {}
    }
    Ok(BreakerState {
        active: false,
        forced_mode: Some("observe".to_string()),
        sticky_auto: false,
        reason: None,
        evidence: None,
        tripped_at: None,
        cleared_at: Some(iso_now),
        state_path: Some(paths.state_path.to_string_lossy().into_owned()),
        lock_contended: None,
    })
}

pub fn make_breaker_json_summary(state: &BreakerState) -> Map<String, Value> {
    serde_json::to_value(state)
        .ok()
        .and_then(|v| v.as_object().cloned())
        .unwrap_or_default()
}

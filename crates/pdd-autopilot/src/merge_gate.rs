//! Protected-path matching, deterministic merge-gate evaluation, and merge execution
//! (enqueue merge queue, squash, merge commit, or single flake rerun) matching
//! `src/autopilot/merge-and-protected-gate.mjs`.

use crate::claims::{valid_repo, GhClient};
use crate::redaction::redact_outbound;
use crate::verify_gate::{
    is_sha40, match_glob_pattern, verify_receipt_matches_head, VerifyReceipt,
};
use crate::workflow::{WorkflowConfig, IMMUTABLE_PROTECTED_PATHS};
use pdd_infra::github::same_repo;
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::BTreeSet;
use std::sync::OnceLock;

const PENDING_STATES: &[&str] = &["queued", "in_progress", "waiting", "requested", "pending"];
const PASS_CONC: &[&str] = &["success", "neutral", "skipped"];
const RETRY_CONC: &[&str] = &["failure", "timed_out"];
const NO_RETRY_CONC: &[&str] = &[
    "cancelled",
    "action_required",
    "startup_failure",
    "stale",
    "error",
];

const PR_META_QUERY: &str = "query($owner: String!, $repo: String!, $number: Int!, $branch: String!) { repository(owner: $owner, name: $repo) { squashMergeAllowed mergeCommitAllowed mergeQueue(branch: $branch) { id } pullRequest(number: $number) { id mergeQueue { id } reviewThreads(first: 100) { nodes { isResolved } pageInfo { hasNextPage } } } } }";
const ENQUEUE_MUTATION: &str = "mutation($pullRequestId: ID!, $expectedHeadOid: GitObjectID!) { enqueuePullRequest(input: { pullRequestId: $pullRequestId, expectedHeadOid: $expectedHeadOid }) { mergeQueueEntry { id state position } } }";

fn actions_url_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"/actions/runs/(\d+)(?:/job/(\d+))?").expect("re"))
}

fn has_ctrl(s: &str) -> bool {
    s.chars().any(|c| (c as u32) < 0x20 || (c as u32) == 0x7f)
}

fn has_windows_drive(s: &str) -> bool {
    let b = s.as_bytes();
    b.len() >= 2 && b[0].is_ascii_alphabetic() && b[1] == b':'
}

fn balanced_glob(pat: &str) -> bool {
    let bytes = pat.as_bytes();
    let mut in_br = false;
    let mut br_start = 0usize;
    let mut braces = 0i32;
    let mut i = 0usize;
    while i < bytes.len() {
        let ch = bytes[i];
        if ch == b'\\' {
            if i + 1 >= bytes.len() {
                return false;
            }
            i += 2;
            continue;
        }
        if in_br {
            if ch == b']' && i > br_start + 1 {
                in_br = false;
            }
            i += 1;
            continue;
        }
        match ch {
            b'[' => {
                in_br = true;
                br_start = i;
            }
            b']' => return false,
            b'{' => {
                if bytes.get(i + 1) == Some(&b'}') {
                    return false;
                }
                braces += 1;
            }
            b'}' => {
                if braces == 0 {
                    return false;
                }
                braces -= 1;
            }
            _ => {}
        }
        i += 1;
    }
    !in_br && braces == 0
}

fn normalize_pattern(raw: &str) -> Option<String> {
    if raw.is_empty()
        || raw.len() > 512
        || raw != raw.trim()
        || has_ctrl(raw)
        || has_windows_drive(raw)
    {
        return None;
    }
    let mut p = raw.replace('\\', "/");
    while p.contains("//") {
        p = p.replace("//", "/");
    }
    while let Some(rest) = p.strip_prefix("./") {
        p = rest.to_string();
    }
    p = p.trim_start_matches('/').to_string();
    if p.ends_with('/') {
        let trimmed = p.trim_end_matches('/');
        p = format!("{trimmed}/**");
    }
    let segs: Vec<&str> = p.split('/').collect();
    if segs.is_empty()
        || segs.iter().any(|s| s.is_empty() || *s == "." || *s == "..")
        || !balanced_glob(&p)
    {
        return None;
    }
    Some(p)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProtectedMatchResult {
    pub protected: bool,
    pub matched: Vec<String>,
}

pub fn match_protected_paths(
    changed_files: &[String],
    custom_protected_paths: &[String],
) -> ProtectedMatchResult {
    let mut patterns = Vec::new();
    for raw in IMMUTABLE_PROTECTED_PATHS
        .iter()
        .copied()
        .chain(custom_protected_paths.iter().map(String::as_str))
    {
        let Some(norm) = normalize_pattern(raw) else {
            return ProtectedMatchResult {
                protected: true,
                matched: vec!["<invalid-protected-pattern>".to_string()],
            };
        };
        patterns.push(norm.to_ascii_lowercase());
    }

    let mut seen = BTreeSet::new();
    let mut matched = Vec::new();
    let mut push = |s: String| {
        if seen.insert(s.clone()) {
            matched.push(s);
        }
    };

    for entry in changed_files {
        if entry.trim().is_empty()
            || entry.len() > 2048
            || has_ctrl(entry)
            || entry.contains('"')
            || has_windows_drive(entry)
        {
            push("<invalid-path>".to_string());
            continue;
        }
        let mut p = entry.replace('\\', "/");
        while p.contains("//") {
            p = p.replace("//", "/");
        }
        while let Some(rest) = p.strip_prefix("./") {
            p = rest.to_string();
        }
        let trimmed = p.trim_start_matches('/').trim_end_matches('/');
        let raw_segs: Vec<&str> = trimmed.split('/').collect();
        if raw_segs.contains(&"..") {
            let lbl = redact_outbound(entry, &[]).trim().to_string();
            push(if lbl.is_empty() {
                "<traversal-path>".to_string()
            } else {
                lbl
            });
            continue;
        }
        let segs: Vec<&str> = raw_segs
            .into_iter()
            .filter(|s| !s.is_empty() && *s != ".")
            .collect();
        if segs.is_empty() {
            push("<invalid-path>".to_string());
            continue;
        }
        let norm_path = segs.join("/");
        let norm_lo = norm_path.to_ascii_lowercase();
        if patterns.iter().any(|pat| match_glob_pattern(&norm_lo, pat)) {
            push(norm_path);
        }
    }
    ProtectedMatchResult {
        protected: !matched.is_empty(),
        matched,
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct BreakItReceipt {
    pub head_sha: String,
    pub passed: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct ReviewReceipt {
    pub head_sha: String,
    pub passed: bool,
    pub verdict: Option<String>,
    #[serde(default)]
    pub must_fix: Vec<Value>,
    #[serde(default)]
    pub advisory: Vec<Value>,
    pub cross_family: bool,
}

#[derive(Debug, Clone)]
pub struct GateReceipts {
    pub verify: VerifyReceipt,
    pub break_it: BreakItReceipt,
    pub review: ReviewReceipt,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
pub struct MergeGateDecision {
    pub action: String,
    pub reason: String,
    pub matched_protected_paths: Vec<String>,
    pub head_sha: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct MergeGateExecResult {
    pub action: String,
    pub executed: bool,
    pub reason: String,
    pub matched_protected_paths: Vec<String>,
    pub head_sha: Option<String>,
    pub details: Option<Value>,
}

#[derive(Debug, Clone)]
struct RerunTarget {
    job_id: Option<String>,
    run_id: Option<String>,
}

struct CiInspection {
    state: &'static str,
    reason: &'static str,
    targets: Vec<RerunTarget>,
}

fn pos_id_str(v: Option<&Value>) -> Option<String> {
    match v? {
        Value::Number(n) => n.as_u64().filter(|&x| x > 0).map(|x| x.to_string()),
        Value::String(s)
            if !s.is_empty()
                && s.len() <= 25
                && !s.starts_with('0')
                && s.bytes().all(|b| b.is_ascii_digit()) =>
        {
            Some(s.clone())
        }
        _ => None,
    }
}

fn inspect_checks(checks: Option<&[Value]>, explicit_reruns: Option<i64>) -> CiInspection {
    let mut reruns_used = explicit_reruns.unwrap_or(0);
    if reruns_used < 0 {
        return CiInspection {
            state: "blocked",
            reason: "invalid-flake-rerun-count",
            targets: Vec::new(),
        };
    }
    let Some(list) = checks else {
        return CiInspection {
            state: "blocked",
            reason: "missing-ci-checks",
            targets: Vec::new(),
        };
    };
    if list.is_empty() {
        return CiInspection {
            state: "blocked",
            reason: "no-ci-checks",
            targets: Vec::new(),
        };
    }
    let mut pending = false;
    let mut failed_count = 0usize;
    let mut all_retryable = true;
    let mut targets = Vec::new();
    let mut seen = BTreeSet::new();

    for c in list {
        let Some(obj) = c.as_object() else {
            return CiInspection {
                state: "blocked",
                reason: "invalid-check-entry",
                targets: Vec::new(),
            };
        };
        for key in ["rerunCount", "rerun_count"] {
            if let Some(v) = obj.get(key).filter(|v| !v.is_null()) {
                let Some(n) = v.as_i64().filter(|&n| n >= 0) else {
                    return CiInspection {
                        state: "blocked",
                        reason: "invalid-flake-rerun-count",
                        targets: Vec::new(),
                    };
                };
                if n > reruns_used {
                    reruns_used = n;
                }
            }
        }
        for key in ["run_attempt", "runAttempt"] {
            if let Some(v) = obj.get(key).filter(|v| !v.is_null()) {
                let Some(n) = v.as_i64().filter(|&n| n >= 1) else {
                    return CiInspection {
                        state: "blocked",
                        reason: "invalid-flake-rerun-count",
                        targets: Vec::new(),
                    };
                };
                if n - 1 > reruns_used {
                    reruns_used = n - 1;
                }
            }
        }

        let mut outcome: Option<&str> = None;
        let mut retryable = obj.get("retryable").and_then(Value::as_bool) != Some(false);
        if obj.contains_key("status") || obj.contains_key("conclusion") {
            let stl = obj
                .get("status")
                .and_then(Value::as_str)
                .map(|s| s.to_ascii_lowercase());
            let cl = obj
                .get("conclusion")
                .and_then(Value::as_str)
                .map(|s| s.to_ascii_lowercase());
            if stl.as_deref().is_some_and(|s| PENDING_STATES.contains(&s)) {
                outcome = Some("pending");
            } else if stl.is_none() || stl.as_deref() == Some("completed") {
                if let Some(ref c_str) = cl {
                    if PASS_CONC.contains(&c_str.as_str()) {
                        outcome = Some("pass");
                    } else if RETRY_CONC.contains(&c_str.as_str()) {
                        outcome = Some("fail");
                    } else if NO_RETRY_CONC.contains(&c_str.as_str()) {
                        outcome = Some("fail");
                        retryable = false;
                    }
                }
            }
        } else if let Some(st) = obj.get("state").and_then(Value::as_str) {
            match st.to_ascii_lowercase().as_str() {
                "pending" => outcome = Some("pending"),
                "success" => outcome = Some("pass"),
                "failure" => outcome = Some("fail"),
                "error" => {
                    outcome = Some("fail");
                    retryable = false;
                }
                _ => {}
            }
        } else if obj
            .get("name")
            .and_then(Value::as_str)
            .is_some_and(|s| !s.trim().is_empty())
        {
            if let Some(p) = obj.get("passed").and_then(Value::as_bool) {
                outcome = Some(if p { "pass" } else { "fail" });
            }
        }

        let Some(out) = outcome else {
            return CiInspection {
                state: "blocked",
                reason: "invalid-check-entry",
                targets: Vec::new(),
            };
        };
        if out == "pending" {
            pending = true;
        } else if out == "fail" {
            failed_count += 1;
            if !retryable {
                all_retryable = false;
            }
            let url_str = obj
                .get("details_url")
                .or_else(|| obj.get("detailsUrl"))
                .or_else(|| obj.get("html_url"))
                .and_then(Value::as_str)
                .unwrap_or("");
            let caps = actions_url_re().captures(url_str);
            let explicit_job =
                pos_id_str(obj.get("jobId").or_else(|| obj.get("job_id"))).or_else(|| {
                    caps.as_ref()
                        .and_then(|c| c.get(2))
                        .map(|m| m.as_str().to_string())
                });
            let bare_id = pos_id_str(obj.get("id"));
            let job_id = explicit_job.or(bare_id);
            let run_id = pos_id_str(obj.get("runId").or_else(|| obj.get("run_id"))).or_else(|| {
                caps.as_ref()
                    .and_then(|c| c.get(1))
                    .map(|m| m.as_str().to_string())
            });
            let key = job_id
                .as_ref()
                .map(|j| format!("job:{j}"))
                .or_else(|| run_id.as_ref().map(|r| format!("run:{r}")));
            if let Some(k) = key {
                if seen.insert(k) {
                    targets.push(RerunTarget { job_id, run_id });
                }
            }
        }
    }

    if pending {
        CiInspection {
            state: "blocked",
            reason: "ci-checks-pending",
            targets: Vec::new(),
        }
    } else if failed_count == 0 {
        CiInspection {
            state: "pass",
            reason: "ci-checks-passed",
            targets: Vec::new(),
        }
    } else if reruns_used > 0 {
        CiInspection {
            state: "blocked",
            reason: "flake-rerun-exhausted",
            targets: Vec::new(),
        }
    } else if all_retryable && !targets.is_empty() {
        CiInspection {
            state: "rerun",
            reason: "retry-failed-ci-shard",
            targets,
        }
    } else {
        CiInspection {
            state: "blocked",
            reason: "ci-checks-failed",
            targets: Vec::new(),
        }
    }
}

fn validate_pull(
    pull: &Value,
    base_branch: &str,
    expected_repo: &str,
    norm_sha: &str,
) -> Result<(), (&'static str, Option<String>)> {
    let Some(obj) = pull.as_object() else {
        return Err(("invalid-pull", None));
    };
    let st = obj
        .get("state")
        .and_then(Value::as_str)
        .unwrap_or("")
        .to_ascii_lowercase();
    let merged = obj.get("merged").and_then(Value::as_bool) == Some(true);
    let merged_at = obj.get("merged_at").is_some_and(|v| !v.is_null());
    if st != "open" || merged || merged_at {
        return Err(("pr-not-open", None));
    }
    if obj.get("draft").and_then(Value::as_bool) == Some(true) {
        return Err(("pr-is-draft", None));
    }
    if base_branch.trim().is_empty()
        || base_branch.chars().any(char::is_whitespace)
        || pull.pointer("/base/ref").and_then(Value::as_str) != Some(base_branch)
    {
        return Err(("base-branch-mismatch", None));
    }
    let pull_repo = pull
        .pointer("/base/repo/full_name")
        .and_then(Value::as_str)
        .unwrap_or("");
    if pull_repo.is_empty() || !same_repo(pull_repo, expected_repo) {
        return Err(("base-repo-mismatch", None));
    }
    let pull_sha = pull
        .pointer("/head/sha")
        .and_then(Value::as_str)
        .unwrap_or("");
    if !is_sha40(pull_sha) || !pull_sha.eq_ignore_ascii_case(norm_sha) {
        return Err((
            "head-sha-mismatch",
            is_sha40(pull_sha).then(|| pull_sha.to_ascii_lowercase()),
        ));
    }
    let m_state = obj
        .get("mergeable_state")
        .and_then(Value::as_str)
        .unwrap_or("");
    if obj.get("mergeable").and_then(Value::as_bool) == Some(false)
        || m_state.eq_ignore_ascii_case("dirty")
    {
        return Err(("pr-merge-conflict", Some(norm_sha.to_string())));
    }
    Ok(())
}

fn validate_receipts(
    receipts: &GateReceipts,
    norm_sha: &str,
    is_auto: bool,
) -> Option<&'static str> {
    if let Err(reason) = verify_receipt_matches_head(&receipts.verify, norm_sha) {
        return Some(reason);
    }
    if !receipts.break_it.passed {
        return Some("break-it-not-passed");
    }
    if !is_sha40(&receipts.break_it.head_sha)
        || !receipts.break_it.head_sha.eq_ignore_ascii_case(norm_sha)
    {
        return Some("break-it-sha-mismatch");
    }
    if !receipts.review.passed
        || receipts
            .review
            .verdict
            .as_deref()
            .is_some_and(|v| v != "PASS")
    {
        return Some("review-not-passed");
    }
    if !is_sha40(&receipts.review.head_sha)
        || !receipts.review.head_sha.eq_ignore_ascii_case(norm_sha)
    {
        return Some("review-sha-mismatch");
    }
    if !receipts.review.must_fix.is_empty() {
        return Some("review-has-must-fix");
    }
    if receipts.review.advisory.len() > 7 {
        return Some("review-exceeds-findings-cap");
    }
    if is_auto && !receipts.review.cross_family {
        return Some("cross-family-review-required");
    }
    None
}

pub struct EvaluateMergeGateInput<'a> {
    pub pull: &'a Value,
    pub base_branch: &'a str,
    pub expected_repo: &'a str,
    pub verified_head_sha: &'a str,
    pub changed_files: &'a [String],
    pub config: &'a WorkflowConfig,
    pub receipts: Option<&'a GateReceipts>,
    pub checks: Option<&'a [Value]>,
    pub unresolved_threads: Option<usize>,
    pub breaker_active: bool,
    pub flake_reruns_used: Option<i64>,
    pub merge_queue_enabled: Option<bool>,
    pub allow_squash_merge: Option<bool>,
    pub allow_merge_commit: Option<bool>,
}

pub fn evaluate_merge_gate(input: &EvaluateMergeGateInput<'_>) -> MergeGateDecision {
    let ret = |action: &str, reason: &str, head: Option<String>, matched: Vec<String>| {
        MergeGateDecision {
            action: action.to_string(),
            reason: redact_outbound(reason, &[]),
            matched_protected_paths: matched,
            head_sha: head,
        }
    };
    if !is_sha40(input.verified_head_sha) {
        return ret("blocked", "invalid-verified-head-sha", None, Vec::new());
    }
    let norm_sha = input.verified_head_sha.to_ascii_lowercase();
    if let Err((reason, h)) = validate_pull(
        input.pull,
        input.base_branch,
        input.expected_repo,
        &norm_sha,
    ) {
        return ret("blocked", reason, h, Vec::new());
    }
    let is_auto = input.config.mode == "auto";
    let Some(receipts) = input.receipts else {
        return ret("blocked", "missing-receipts", Some(norm_sha), Vec::new());
    };
    if let Some(err) = validate_receipts(receipts, &norm_sha, is_auto) {
        return ret("blocked", err, Some(norm_sha), Vec::new());
    }
    let Some(ut) = input.unresolved_threads else {
        return ret(
            "blocked",
            "unknown-unresolved-threads",
            Some(norm_sha),
            Vec::new(),
        );
    };
    if ut > 0 {
        return ret(
            "blocked",
            "unresolved-review-threads",
            Some(norm_sha),
            Vec::new(),
        );
    }
    if input.breaker_active {
        return ret(
            "held-breaker",
            "circuit-breaker-active",
            Some(norm_sha),
            Vec::new(),
        );
    }
    let prot = match_protected_paths(input.changed_files, &input.config.protected_paths);
    if prot.protected {
        return ret(
            "held-protected",
            "protected-path-human-hold",
            Some(norm_sha),
            prot.matched,
        );
    }
    if input.config.mode == "observe" {
        return ret(
            "held-observe",
            "observe-mode-hold",
            Some(norm_sha),
            Vec::new(),
        );
    }
    if !is_auto {
        return ret(
            "blocked",
            "invalid-workflow-mode",
            Some(norm_sha),
            Vec::new(),
        );
    }
    let ci = inspect_checks(input.checks, input.flake_reruns_used);
    if ci.state == "rerun" {
        return ret("rerun-flake", ci.reason, Some(norm_sha), Vec::new());
    }
    if ci.state != "pass" {
        return ret("blocked", ci.reason, Some(norm_sha), Vec::new());
    }
    let mq = input.merge_queue_enabled.unwrap_or(false);
    let squash_ok = input
        .allow_squash_merge
        .or_else(|| {
            input
                .pull
                .pointer("/base/repo/allow_squash_merge")
                .and_then(Value::as_bool)
        })
        .unwrap_or(true);
    let merge_ok = input
        .allow_merge_commit
        .or_else(|| {
            input
                .pull
                .pointer("/base/repo/allow_merge_commit")
                .and_then(Value::as_bool)
        })
        .unwrap_or(true);

    match input.config.merge_strategy.as_str() {
        "merge-queue" => {
            if mq {
                ret(
                    "enqueue-mq",
                    "ready-for-merge-queue",
                    Some(norm_sha),
                    Vec::new(),
                )
            } else if squash_ok {
                ret(
                    "merge-squash",
                    "merge-queue-disabled-using-squash",
                    Some(norm_sha),
                    Vec::new(),
                )
            } else if merge_ok {
                ret(
                    "merge-commit",
                    "merge-queue-disabled-using-merge-commit",
                    Some(norm_sha),
                    Vec::new(),
                )
            } else {
                ret(
                    "blocked",
                    "no-allowed-merge-method",
                    Some(norm_sha),
                    Vec::new(),
                )
            }
        }
        "squash" => {
            if squash_ok {
                ret(
                    "merge-squash",
                    "ready-for-squash-merge",
                    Some(norm_sha),
                    Vec::new(),
                )
            } else {
                ret(
                    "blocked",
                    "squash-merge-disallowed",
                    Some(norm_sha),
                    Vec::new(),
                )
            }
        }
        "merge" => {
            if merge_ok {
                ret(
                    "merge-commit",
                    "ready-for-merge-commit",
                    Some(norm_sha),
                    Vec::new(),
                )
            } else if squash_ok {
                ret(
                    "merge-squash",
                    "merge-commit-disallowed-using-squash",
                    Some(norm_sha),
                    Vec::new(),
                )
            } else {
                ret(
                    "blocked",
                    "no-allowed-merge-method",
                    Some(norm_sha),
                    Vec::new(),
                )
            }
        }
        _ => ret(
            "blocked",
            "invalid-merge-strategy",
            Some(norm_sha),
            Vec::new(),
        ),
    }
}

pub struct ExecuteMergeGateInput<'a> {
    pub owner: &'a str,
    pub repo: &'a str,
    pub pr_number: u64,
    pub expected_head_sha: &'a str,
    pub base_branch: &'a str,
    pub config: &'a WorkflowConfig,
    pub receipts: Option<&'a GateReceipts>,
    pub changed_files: Option<&'a [String]>,
    pub checks: Option<&'a [Value]>,
    pub unresolved_threads: Option<usize>,
    pub breaker_active: bool,
    pub flake_reruns_used: Option<i64>,
    pub merge_queue_enabled: Option<bool>,
    pub allow_squash_merge: Option<bool>,
    pub allow_merge_commit: Option<bool>,
}

pub fn execute_merge_gate(
    input: &ExecuteMergeGateInput<'_>,
    gh: &dyn GhClient,
) -> MergeGateExecResult {
    let fail_exec =
        |reason: &str, head: Option<String>, matched: Vec<String>| MergeGateExecResult {
            action: "blocked".to_string(),
            executed: false,
            reason: redact_outbound(reason, &[]),
            matched_protected_paths: matched,
            head_sha: head,
            details: None,
        };
    if !valid_repo(input.owner, input.repo)
        || input.pr_number == 0
        || !is_sha40(input.expected_head_sha)
        || input.base_branch.trim().is_empty()
        || input.base_branch.chars().any(char::is_whitespace)
    {
        return fail_exec("invalid-input", None, Vec::new());
    }
    let full_repo = format!("{}/{}", input.owner, input.repo);
    let norm_sha = input.expected_head_sha.to_ascii_lowercase();
    let pull = match gh.rest(
        "GET",
        &format!(
            "repos/{}/{}/pulls/{}",
            input.owner, input.repo, input.pr_number
        ),
        None,
    ) {
        Ok(v) => v,
        Err(e) => {
            return fail_exec(
                &format!("pull-fetch-failed: {}", e.message),
                None,
                Vec::new(),
            )
        }
    };
    if let Err((reason, h)) = validate_pull(&pull, input.base_branch, &full_repo, &norm_sha) {
        return fail_exec(reason, h, Vec::new());
    }

    let changed_files: Vec<String> = match input.changed_files {
        Some(cf) => cf.to_vec(),
        None => match gh.rest(
            "GET",
            &format!(
                "repos/{}/{}/pulls/{}/files?per_page=100",
                input.owner, input.repo, input.pr_number
            ),
            None,
        ) {
            Ok(Value::Array(items)) => {
                let mut out = Vec::new();
                for it in items {
                    if let Some(f) = it.get("filename").and_then(Value::as_str) {
                        out.push(f.to_string());
                    }
                    if let Some(prev) = it.get("previous_filename").and_then(Value::as_str) {
                        out.push(prev.to_string());
                    }
                }
                out
            }
            Ok(_) => return fail_exec("invalid-pr-files-response", Some(norm_sha), Vec::new()),
            Err(e) => {
                return fail_exec(
                    &format!("files-fetch-failed: {}", e.message),
                    Some(norm_sha),
                    Vec::new(),
                );
            }
        },
    };

    let mut unresolved = input.unresolved_threads;
    let mut mq_enabled = input.merge_queue_enabled;
    let mut sq_allowed = input.allow_squash_merge;
    let mut mc_allowed = input.allow_merge_commit;
    let mut meta_pr_id: Option<String> = None;

    let fetch_meta = |mq: &mut Option<bool>,
                      sq: &mut Option<bool>,
                      mc: &mut Option<bool>,
                      pr_id: &mut Option<String>|
     -> Result<usize, String> {
        let res = gh
            .graphql(
                PR_META_QUERY,
                &json!({
                    "owner": input.owner,
                    "repo": input.repo,
                    "number": input.pr_number,
                    "branch": input.base_branch,
                }),
            )
            .map_err(|e| format!("graphql-error: {}", e.message))?;
        let pr_node = res
            .pointer("/data/repository/pullRequest")
            .ok_or_else(|| "invalid-pr-meta".to_string())?;
        let has_next = pr_node
            .pointer("/reviewThreads/pageInfo/hasNextPage")
            .and_then(Value::as_bool)
            .ok_or_else(|| "invalid-pr-meta".to_string())?;
        if has_next {
            return Err("review-threads-truncated".to_string());
        }
        let nodes = pr_node
            .pointer("/reviewThreads/nodes")
            .and_then(Value::as_array)
            .ok_or_else(|| "invalid-pr-meta".to_string())?;
        *pr_id = pr_node
            .get("id")
            .and_then(Value::as_str)
            .map(str::to_string);
        if mq.is_none() {
            let r_mq = res
                .pointer("/data/repository/mergeQueue")
                .is_some_and(|v| !v.is_null());
            let p_mq = pr_node.get("mergeQueue").is_some_and(|v| !v.is_null());
            *mq = Some(r_mq || p_mq);
        }
        if sq.is_none() {
            *sq = res
                .pointer("/data/repository/squashMergeAllowed")
                .and_then(Value::as_bool);
        }
        if mc.is_none() {
            *mc = res
                .pointer("/data/repository/mergeCommitAllowed")
                .and_then(Value::as_bool);
        }
        let cnt = nodes
            .iter()
            .filter(|n| n.get("isResolved").and_then(Value::as_bool) != Some(true))
            .count();
        Ok(cnt)
    };

    if unresolved.is_none() {
        match fetch_meta(
            &mut mq_enabled,
            &mut sq_allowed,
            &mut mc_allowed,
            &mut meta_pr_id,
        ) {
            Ok(cnt) => unresolved = Some(cnt),
            Err(r) => return fail_exec(&r, Some(norm_sha), Vec::new()),
        }
    }

    let checks_owned: Option<Vec<Value>> = match input.checks {
        Some(c) => Some(c.to_vec()),
        None if input.config.mode == "auto" && !input.breaker_active => {
            match gh.rest(
                "GET",
                &format!(
                    "repos/{}/{}/commits/{norm_sha}/check-runs?per_page=100",
                    input.owner, input.repo
                ),
                None,
            ) {
                Ok(v) => v
                    .get("check_runs")
                    .and_then(Value::as_array)
                    .or_else(|| v.as_array())
                    .cloned(),
                Err(e) => {
                    return fail_exec(
                        &format!("check-runs-fetch-failed: {}", e.message),
                        Some(norm_sha),
                        Vec::new(),
                    );
                }
            }
        }
        None => None,
    };

    let decision = evaluate_merge_gate(&EvaluateMergeGateInput {
        pull: &pull,
        base_branch: input.base_branch,
        expected_repo: &full_repo,
        verified_head_sha: &norm_sha,
        changed_files: &changed_files,
        config: input.config,
        receipts: input.receipts,
        checks: checks_owned.as_deref(),
        unresolved_threads: unresolved,
        breaker_active: input.breaker_active,
        flake_reruns_used: input.flake_reruns_used,
        merge_queue_enabled: mq_enabled,
        allow_squash_merge: sq_allowed,
        allow_merge_commit: mc_allowed,
    });

    if matches!(
        decision.action.as_str(),
        "held-observe" | "held-protected" | "held-breaker" | "blocked"
    ) {
        return MergeGateExecResult {
            action: decision.action,
            executed: false,
            reason: decision.reason,
            matched_protected_paths: decision.matched_protected_paths,
            head_sha: decision.head_sha,
            details: None,
        };
    }

    if decision.action == "rerun-flake" {
        let ci = inspect_checks(checks_owned.as_deref(), input.flake_reruns_used);
        let run_wide: BTreeSet<&str> = ci
            .targets
            .iter()
            .filter(|t| t.job_id.is_none())
            .filter_map(|t| t.run_id.as_deref())
            .collect();
        let mut invoked = Vec::new();
        for t in &ci.targets {
            if t.job_id.is_some() && t.run_id.as_deref().is_some_and(|r| run_wide.contains(r)) {
                continue;
            }
            let endpoint = if let Some(ref jid) = t.job_id {
                format!(
                    "repos/{}/{}/actions/jobs/{jid}/rerun",
                    input.owner, input.repo
                )
            } else if let Some(ref rid) = t.run_id {
                format!(
                    "repos/{}/{}/actions/runs/{rid}/rerun-failed-jobs",
                    input.owner, input.repo
                )
            } else {
                continue;
            };
            if let Err(e) = gh.rest("POST", &endpoint, None) {
                return fail_exec(
                    &format!("flake-rerun-failed: {}", e.message),
                    decision.head_sha,
                    decision.matched_protected_paths,
                );
            }
            invoked.push(json!({
                "jobId": t.job_id,
                "runId": t.run_id,
                "endpoint": endpoint,
            }));
        }
        return MergeGateExecResult {
            action: decision.action,
            executed: true,
            reason: decision.reason,
            matched_protected_paths: decision.matched_protected_paths,
            head_sha: decision.head_sha,
            details: Some(json!({ "targets": invoked })),
        };
    }

    if decision.action == "enqueue-mq" {
        let mut pr_id = pull
            .get("node_id")
            .and_then(Value::as_str)
            .filter(|s| !s.trim().is_empty())
            .map(str::to_string)
            .or(meta_pr_id);
        if pr_id.is_none() {
            let _ = fetch_meta(
                &mut mq_enabled,
                &mut sq_allowed,
                &mut mc_allowed,
                &mut pr_id,
            );
        }
        let Some(pull_request_id) = pr_id else {
            return fail_exec(
                "missing-pull-request-id",
                decision.head_sha,
                decision.matched_protected_paths,
            );
        };
        let gql = match gh.graphql(
            ENQUEUE_MUTATION,
            &json!({ "pullRequestId": pull_request_id, "expectedHeadOid": norm_sha }),
        ) {
            Ok(v) => v,
            Err(e) => {
                return fail_exec(
                    &format!("graphql-error: {}", e.message),
                    decision.head_sha,
                    decision.matched_protected_paths,
                );
            }
        };
        let entry = gql.pointer("/data/enqueuePullRequest/mergeQueueEntry");
        if entry
            .and_then(|e| e.get("id"))
            .and_then(Value::as_str)
            .is_none_or(|s| s.trim().is_empty())
        {
            return fail_exec(
                "enqueue-mq-invalid-response",
                decision.head_sha,
                decision.matched_protected_paths,
            );
        }
        return MergeGateExecResult {
            action: decision.action,
            executed: true,
            reason: decision.reason,
            matched_protected_paths: decision.matched_protected_paths,
            head_sha: decision.head_sha,
            details: Some(json!({ "mergeQueueEntry": entry })),
        };
    }

    let merge_method = if decision.action == "merge-squash" {
        "squash"
    } else {
        "merge"
    };
    match gh.rest(
        "PUT",
        &format!(
            "repos/{}/{}/pulls/{}/merge",
            input.owner, input.repo, input.pr_number
        ),
        Some(&json!({ "sha": norm_sha, "merge_method": merge_method })),
    ) {
        Ok(res) if res.get("merged").and_then(Value::as_bool) == Some(true) => {
            let sha = res
                .get("sha")
                .and_then(Value::as_str)
                .map(str::to_string)
                .unwrap_or(norm_sha);
            MergeGateExecResult {
                action: decision.action,
                executed: true,
                reason: decision.reason,
                matched_protected_paths: decision.matched_protected_paths,
                head_sha: decision.head_sha,
                details: Some(json!({ "merged": true, "sha": sha, "mergeMethod": merge_method })),
            }
        }
        Ok(res) => {
            let msg = res
                .get("message")
                .and_then(Value::as_str)
                .unwrap_or("not merged");
            fail_exec(
                &format!("merge-rejected: {msg}"),
                decision.head_sha,
                decision.matched_protected_paths,
            )
        }
        Err(e) => fail_exec(
            &format!("merge-failed: {}", e.message),
            decision.head_sha,
            decision.matched_protected_paths,
        ),
    }
}

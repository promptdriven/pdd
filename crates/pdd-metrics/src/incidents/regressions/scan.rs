//! GitHub post-merge regression scan engine and CLI runner (`regressionScan` / `runAutopilotRegressions`).

use super::{
    blames_merge_pr, encode_uri_component, exact_targets, extract_next_link, extract_references,
    has_machine_marker, has_regression_label, is_descending_past_since, is_sha40, is_valid_repo,
    latest_by_key, parse_gh_reply_full, parse_iso, positive_u64, resolve_next_page,
    safe_https_link, safe_text, valid_check_row, valid_commit_row, valid_issue_row, valid_pull_row,
    valid_status_row, valid_timeline_event, RED_STATES,
};
use crate::core::tz::{now_utc_ms, parse_timestamp_ms, utc_ms_to_iso};
use pdd_infra::fs_safe::write_atomic_private;
use pdd_infra::git::{git_exec, git_root};
use pdd_infra::github::github_origin_repository;
use pdd_infra::subprocess::run_direct_command;
use regex::Regex;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

#[derive(Debug, Clone)]
pub struct RegressionScanRequest {
    pub root: Option<PathBuf>,
    pub repo: String,
    pub candidates: Vec<Value>,
    pub include_ci: bool,
    pub max_requests: usize,
    pub now_ms: i64,
    pub env: BTreeMap<String, String>,
    pub cwd: PathBuf,
}

#[derive(Debug, Clone, Default)]
pub struct RegressionScanOptions {
    pub prs: Option<Vec<u64>>,
    pub bounded_pulls: bool,
}

#[derive(Debug, Clone)]
struct CandidateRow {
    pr: u64,
    issue: Option<u64>,
    issues: Vec<u64>,
    claimed_merged: bool,
    merge_commit: Option<String>,
    merged_at: Option<String>,
    title: Option<String>,
}

fn row_issues(row: &Value) -> Vec<u64> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    if let Some(n) = positive_u64(row.get("issue")) {
        if seen.insert(n) {
            out.push(n);
        }
    }
    if let Some(arr) = row.get("issues").and_then(Value::as_array) {
        for item in arr {
            if let Some(n) = positive_u64(Some(item)) {
                if seen.insert(n) {
                    out.push(n);
                }
            }
        }
    }
    out
}

fn collect_candidate_rows(
    history: &str,
    candidates: &[Value],
    repo: &str,
    prs_filter: Option<&[u64]>,
    errors: &mut Vec<String>,
) -> Vec<CandidateRow> {
    let repo_low = repo.to_ascii_lowercase();
    let mut ordered: Vec<CandidateRow> = Vec::new();
    let mut index_by_pr: BTreeMap<u64, usize> = BTreeMap::new();

    let mut accept = |row: &Value, from_history: bool| {
        if !row.is_object() {
            if from_history {
                errors.push("Invalid core history line.".to_string());
            }
            return;
        }
        let claimed_merged = row.get("outcome").and_then(Value::as_str) == Some("merged");
        if let Some(r_val) = row.get("repo") {
            let valid = r_val.as_str().is_some_and(is_valid_repo);
            if !valid {
                errors.push(if claimed_merged {
                    "Merged history row has no valid repository.".to_string()
                } else {
                    "History row has no valid repository.".to_string()
                });
                return;
            }
            if let Some(r_str) = r_val.as_str() {
                if r_str.to_ascii_lowercase() != repo_low {
                    return;
                }
            }
        }
        let Some(pr) = positive_u64(row.get("pr")) else {
            if claimed_merged {
                errors.push("Merged history row has no valid PR.".to_string());
            }
            return;
        };
        let issues = row_issues(row);
        let primary_issue = positive_u64(row.get("issue")).or_else(|| issues.first().copied());
        let merge_commit = row
            .get("mergeCommit")
            .and_then(Value::as_str)
            .filter(|s| is_sha40(s))
            .map(str::to_ascii_lowercase);
        let merged_at = parse_iso(row.get("mergedAt"));
        let title = row.get("title").and_then(Value::as_str).map(String::from);

        if let Some(&idx) = index_by_pr.get(&pr) {
            let existing = &mut ordered[idx];
            if claimed_merged {
                existing.claimed_merged = true;
            }
            if existing.issue.is_none() && primary_issue.is_some() {
                existing.issue = primary_issue;
            }
            for iss in issues {
                if !existing.issues.contains(&iss) {
                    existing.issues.push(iss);
                }
            }
            if existing.merge_commit.is_none() && merge_commit.is_some() {
                existing.merge_commit = merge_commit;
            }
            if existing.merged_at.is_none() && merged_at.is_some() {
                existing.merged_at = merged_at;
            }
            if existing.title.is_none() && title.is_some() {
                existing.title = title;
            }
            return;
        }
        let idx = ordered.len();
        ordered.push(CandidateRow {
            pr,
            issue: primary_issue,
            issues,
            claimed_merged,
            merge_commit,
            merged_at,
            title,
        });
        index_by_pr.insert(pr, idx);
    };

    for line in history.lines() {
        if line.trim().is_empty() {
            continue;
        }
        match serde_json::from_str::<Value>(line) {
            Ok(v) => accept(&v, true),
            Err(_) => accept(&Value::Null, true),
        }
    }
    for cand in candidates {
        accept(cand, false);
    }
    if let Some(prs) = prs_filter {
        let allowed: BTreeSet<u64> = prs.iter().copied().filter(|&n| n > 0).collect();
        if !allowed.is_empty() {
            ordered.retain(|item| allowed.contains(&item.pr));
        }
    }
    ordered
}

struct ScanReadError {
    scan_stop: Option<String>,
    partial: Option<Vec<Value>>,
}

struct GithubScanReader<'a> {
    prefix: String,
    cwd: &'a Path,
    env: &'a BTreeMap<String, String>,
    requests: usize,
    max_requests: usize,
    stopped: Option<String>,
}

impl<'a> GithubScanReader<'a> {
    fn new(
        repo: &str,
        cwd: &'a Path,
        env: &'a BTreeMap<String, String>,
        max_requests: usize,
    ) -> Self {
        Self {
            prefix: format!("repos/{repo}/"),
            cwd,
            env,
            requests: 0,
            max_requests: if max_requests == 0 { 100 } else { max_requests },
            stopped: None,
        }
    }

    fn request(&mut self, full_endpoint: &str) -> Result<(Value, Option<String>), ScanReadError> {
        if self.requests >= self.max_requests && self.stopped.is_none() {
            self.stopped = Some(format!(
                "request budget exhausted ({} reads)",
                self.max_requests
            ));
        }
        if self.stopped.is_some() {
            return Err(ScanReadError {
                scan_stop: self.stopped.clone(),
                partial: None,
            });
        }
        self.requests += 1;
        let args = vec![
            "api".to_string(),
            "--include".to_string(),
            "--method".to_string(),
            "GET".to_string(),
            full_endpoint.to_string(),
        ];
        let res = run_direct_command("gh", &args, self.cwd, self.env, 30_000);
        let parsed = parse_gh_reply_full(res.stdout());
        if let Some(ref p) = parsed {
            if p.status == 429 || p.rate_remaining.is_some_and(|r| r <= 0) {
                self.stopped = Some("GitHub rate limit exhausted".to_string());
            } else if p.has_retry_after {
                self.stopped = Some("GitHub Retry-After received".to_string());
            }
        }
        let Some(reply) = parsed else {
            return Err(ScanReadError {
                scan_stop: self.stopped.clone(),
                partial: None,
            });
        };
        if !res.ok() || reply.status != 200 {
            return Err(ScanReadError {
                scan_stop: self.stopped.clone(),
                partial: None,
            });
        }
        let val = serde_json::from_str::<Value>(&reply.body).map_err(|_| ScanReadError {
            scan_stop: self.stopped.clone(),
            partial: None,
        })?;
        Ok((val, extract_next_link(reply.link.as_deref())))
    }

    fn one(&mut self, endpoint: &str) -> Result<Value, ScanReadError> {
        let full = format!("{}{endpoint}", self.prefix);
        self.request(&full).map(|(v, _)| v)
    }

    fn all<V, S>(
        &mut self,
        endpoint: &str,
        field: Option<&str>,
        valid: V,
        stop_after_page: Option<S>,
    ) -> Result<Vec<Value>, ScanReadError>
    where
        V: Fn(&Value) -> bool,
        S: Fn(&[Value]) -> bool,
    {
        let mut next = Some(format!("{}{endpoint}", self.prefix));
        let mut seen = BTreeSet::new();
        let mut rows = Vec::new();
        while let Some(cur) = next {
            if !cur.starts_with(&self.prefix) || !seen.insert(cur.clone()) {
                return Err(ScanReadError {
                    scan_stop: self.stopped.clone(),
                    partial: Some(rows),
                });
            }
            let (page_val, next_link) = match self.request(&cur) {
                Ok(p) => p,
                Err(mut err) => {
                    err.partial = Some(rows);
                    return Err(err);
                }
            };
            let values_opt = match field {
                Some(f) => page_val.get(f).and_then(Value::as_array),
                None => page_val.as_array(),
            };
            let Some(values) = values_opt else {
                return Err(ScanReadError {
                    scan_stop: self.stopped.clone(),
                    partial: Some(rows),
                });
            };
            if values.iter().any(|row| !row.is_object() || !valid(row)) {
                return Err(ScanReadError {
                    scan_stop: self.stopped.clone(),
                    partial: Some(rows),
                });
            }
            rows.extend(values.iter().cloned());
            if stop_after_page.as_ref().is_some_and(|stop| stop(values)) {
                break;
            }
            next = match next_link {
                Some(ref raw_url) => match resolve_next_page(raw_url, &self.prefix, endpoint) {
                    Ok(resolved) => Some(resolved),
                    Err(_) => {
                        return Err(ScanReadError {
                            scan_stop: self.stopped.clone(),
                            partial: Some(rows),
                        });
                    }
                },
                None => None,
            };
        }
        Ok(rows)
    }
}

struct MergeRecord {
    repo: String,
    pr: u64,
    issue: Option<u64>,
    issues: Vec<u64>,
    merge_commit: Option<String>,
    parent: Option<String>,
    merged_at: Option<String>,
    merged_at_ms: Option<i64>,
    title: Option<String>,
    signals: Vec<Value>,
}

fn push_unavailable(
    label: &str,
    scan_stop: Option<&str>,
    errors: &mut Vec<String>,
    signals: Option<&mut Vec<Value>>,
) {
    let raw = match scan_stop {
        Some(stop) => format!("Unavailable {label}: {stop}"),
        None => format!("Unavailable {label}"),
    };
    let detail = safe_text(&raw, 500);
    errors.push(detail.clone());
    if let Some(sigs) = signals {
        sigs.push(json!({
            "kind": "unavailable",
            "level": "suspect",
            "at": Value::Null,
            "url": Value::Null,
            "detail": detail,
            "parentUrl": Value::Null,
        }));
    }
}

fn scan_merge_ci(
    api: &mut GithubScanReader<'_>,
    merge: &mut MergeRecord,
    now_ms: i64,
    errors: &mut Vec<String>,
) {
    let Some(ref merge_sha) = merge.merge_commit else {
        return;
    };
    let Some(merged_ms) = merge.merged_at_ms else {
        return;
    };
    match api.one(&format!("commits/{merge_sha}")) {
        Ok(commit_val) => {
            let sha_ok = commit_val
                .get("sha")
                .and_then(Value::as_str)
                .is_some_and(|s| s.eq_ignore_ascii_case(merge_sha));
            let parent_sha = commit_val
                .get("parents")
                .and_then(Value::as_array)
                .and_then(|arr| arr.first())
                .and_then(|p| p.get("sha"))
                .and_then(Value::as_str)
                .filter(|s| is_sha40(s))
                .map(str::to_ascii_lowercase);
            if sha_ok && parent_sha.is_some() {
                merge.parent = parent_sha;
            } else {
                push_unavailable(
                    &format!("merge parent for PR #{}", merge.pr),
                    api.stopped.as_deref(),
                    errors,
                    Some(&mut merge.signals),
                );
            }
        }
        Err(err) => {
            push_unavailable(
                &format!("merge parent for PR #{}", merge.pr),
                err.scan_stop.as_deref(),
                errors,
                Some(&mut merge.signals),
            );
        }
    }

    let mut refs = vec![merge_sha.clone()];
    if let Some(ref p) = merge.parent {
        refs.push(p.clone());
    }
    let mut observations: BTreeMap<String, BTreeMap<String, Value>> = BTreeMap::new();
    for sha_ref in refs {
        let checks = match api.all(
            &format!("commits/{sha_ref}/check-runs?filter=all&per_page=100"),
            Some("check_runs"),
            valid_check_row,
            None::<fn(&[Value]) -> bool>,
        ) {
            Ok(rows) => rows,
            Err(err) => {
                push_unavailable(
                    &format!("check runs at {sha_ref}"),
                    err.scan_stop.as_deref(),
                    errors,
                    Some(&mut merge.signals),
                );
                err.partial.unwrap_or_default()
            }
        };
        let statuses = match api.all(
            &format!("commits/{sha_ref}/statuses?per_page=100"),
            None,
            valid_status_row,
            None::<fn(&[Value]) -> bool>,
        ) {
            Ok(rows) => rows,
            Err(err) => {
                push_unavailable(
                    &format!("commit statuses at {sha_ref}"),
                    err.scan_stop.as_deref(),
                    errors,
                    Some(&mut merge.signals),
                );
                err.partial.unwrap_or_default()
            }
        };
        let mut obs = latest_by_key(&checks, |row| {
            let name = row.get("name").and_then(Value::as_str)?;
            let app_id = positive_u64(row.get("app").and_then(|a| a.get("id")))?;
            Some(format!("check:{app_id}:{name}"))
        });
        for (k, v) in latest_by_key(&statuses, |row| {
            let ctx = row.get("context").and_then(Value::as_str)?;
            Some(format!("status:{ctx}"))
        }) {
            obs.insert(k, v);
        }
        observations.insert(sha_ref, obs);
    }

    let parent_obs = merge.parent.as_ref().and_then(|p| observations.get(p));
    if let Some(merge_obs) = observations.get(merge_sha) {
        for (key, row) in merge_obs {
            let state = row
                .get("state")
                .or_else(|| row.get("conclusion"))
                .and_then(Value::as_str)
                .unwrap_or("");
            if !RED_STATES.contains(&state) {
                continue;
            }
            let at_iso = parse_iso(
                row.get("completed_at")
                    .or_else(|| row.get("created_at"))
                    .or_else(|| row.get("started_at")),
            );
            let at_ms = at_iso.as_deref().and_then(parse_timestamp_ms);
            if at_ms.is_some_and(|t| t > now_ms) {
                continue;
            }
            let before = parent_obs.and_then(|po| po.get(key));
            let green = before.is_some_and(|b| {
                b.get("state")
                    .or_else(|| b.get("conclusion"))
                    .and_then(Value::as_str)
                    == Some("success")
            });
            let proven = green && at_ms.is_some_and(|t| t >= merged_ms);
            let label = row
                .get("name")
                .or_else(|| row.get("context"))
                .and_then(Value::as_str)
                .unwrap_or("");
            let detail = safe_text(
                &format!(
                    "{label}: {state}{}",
                    if proven {
                        "; success on first parent"
                    } else {
                        "; no matching green parent"
                    }
                ),
                500,
            );
            let url = safe_https_link(row.get("html_url").or_else(|| row.get("target_url")));
            let parent_url = before
                .and_then(|b| safe_https_link(b.get("html_url").or_else(|| b.get("target_url"))));
            merge.signals.push(json!({
                "kind": "ci",
                "level": if proven { "proven" } else { "suspect" },
                "at": at_iso,
                "url": url,
                "detail": detail,
                "parentUrl": parent_url,
            }));
        }
    }
}

struct MergeIssueCtx<'a> {
    repo: &'a str,
    repo_low: &'a str,
    merged_ms: i64,
    now_ms: i64,
}

fn inspect_issue_for_merge(
    issue: &Value,
    merge: &mut MergeRecord,
    ctx: &MergeIssueCtx<'_>,
    via_cross_ref: bool,
    ref_target: Option<u64>,
) {
    if !issue.is_object() || issue.get("pull_request").is_some_and(|v| !v.is_null()) {
        return;
    }
    let Some(num) = positive_u64(issue.get("number")) else {
        return;
    };
    let Some(created_at_str) = issue.get("created_at").and_then(Value::as_str) else {
        return;
    };
    let Some(created_ms) = parse_timestamp_ms(created_at_str) else {
        return;
    };
    if created_ms <= ctx.merged_ms || created_ms > ctx.now_ms {
        return;
    }
    let own_url = format!("https://github.com/{}/issues/", ctx.repo_low);
    if let Some(hurl) = issue.get("html_url").and_then(Value::as_str) {
        if !hurl.to_ascii_lowercase().starts_with(&own_url) {
            return;
        }
    }
    if let Some(rurl) = issue.get("repository_url").and_then(Value::as_str) {
        if rurl.to_ascii_lowercase() != format!("https://api.github.com/repos/{}", ctx.repo_low) {
            return;
        }
    }
    let title = issue.get("title").and_then(Value::as_str).unwrap_or("");
    let body = issue.get("body").and_then(Value::as_str).unwrap_or("");
    let text = format!("{title}\n{body}");
    let links_merge = via_cross_ref
        || extract_references(&text, ctx.repo).iter().any(|r| {
            r.repo_lower == ctx.repo_low
                && (r.number == merge.pr || merge.issues.contains(&r.number))
        });
    let url = safe_https_link(issue.get("html_url"));
    let at_iso = utc_ms_to_iso(created_ms);
    if blames_merge_pr(&text, ctx.repo, merge.pr) {
        merge.signals.push(json!({
            "kind": "reference",
            "level": "proven",
            "at": at_iso,
            "url": url,
            "detail": safe_text(&format!("Issue #{num}: Regressed by #{}", merge.pr), 500),
            "parentUrl": Value::Null,
        }));
    } else if has_regression_label(issue) && links_merge {
        merge.signals.push(json!({
            "kind": "reference",
            "level": "proven",
            "at": at_iso,
            "url": url,
            "detail": safe_text(&format!("Issue #{num} (regression) links to #{}", merge.pr), 500),
            "parentUrl": Value::Null,
        }));
    } else if links_merge {
        let detail = match (via_cross_ref, ref_target) {
            (true, Some(t)) => format!("Issue #{num} cross-references #{t}"),
            _ => format!("Issue #{num} links to the merged PR or issue"),
        };
        merge.signals.push(json!({
            "kind": "reference",
            "level": "suspect",
            "at": at_iso,
            "url": url,
            "detail": safe_text(&detail, 500),
            "parentUrl": Value::Null,
        }));
    }
}

fn scan_shared_and_timelines(
    api: &mut GithubScanReader<'_>,
    merges: &mut [MergeRecord],
    repo: &str,
    bounded_pulls: bool,
    now_ms: i64,
    errors: &mut Vec<String>,
) {
    static REVERT_COMMIT_RE: OnceLock<Regex> = OnceLock::new();
    let revert_re = REVERT_COMMIT_RE.get_or_init(|| {
        Regex::new(r"(?i)\bThis reverts commit ([a-f\d]{40})(?:\.|,\s+reversing\s+changes made to [a-f\d]{40}\.)")
            .expect("re")
    });

    let Some(since_iso) = merges.iter().filter_map(|m| m.merged_at.clone()).min() else {
        return;
    };
    let since_ms = parse_timestamp_ms(&since_iso).unwrap_or(0);
    let enc_since = encode_uri_component(&since_iso);
    let before_err_len = errors.len();

    let issues = match api.all(
        &format!("issues?state=all&since={enc_since}&per_page=100"),
        None,
        valid_issue_row,
        None::<fn(&[Value]) -> bool>,
    ) {
        Ok(rows) => rows,
        Err(err) => {
            push_unavailable("repository issues", err.scan_stop.as_deref(), errors, None);
            err.partial.unwrap_or_default()
        }
    };

    let pulls_endpoint = if bounded_pulls {
        "pulls?state=all&sort=updated&direction=desc&per_page=100"
    } else {
        "pulls?state=all&per_page=100"
    };
    let pulls = if bounded_pulls {
        match api.all(
            pulls_endpoint,
            None,
            valid_pull_row,
            Some(|rows: &[Value]| is_descending_past_since(rows, since_ms)),
        ) {
            Ok(rows) => rows,
            Err(err) => {
                push_unavailable("repository PRs", err.scan_stop.as_deref(), errors, None);
                err.partial.unwrap_or_default()
            }
        }
    } else {
        match api.all(
            pulls_endpoint,
            None,
            valid_pull_row,
            None::<fn(&[Value]) -> bool>,
        ) {
            Ok(rows) => rows,
            Err(err) => {
                push_unavailable("repository PRs", err.scan_stop.as_deref(), errors, None);
                err.partial.unwrap_or_default()
            }
        }
    };

    let commits = match api.all(
        &format!("commits?since={enc_since}&per_page=100"),
        None,
        valid_commit_row,
        None::<fn(&[Value]) -> bool>,
    ) {
        Ok(rows) => rows,
        Err(err) => {
            push_unavailable(
                "default branch commits",
                err.scan_stop.as_deref(),
                errors,
                None,
            );
            err.partial.unwrap_or_default()
        }
    };

    let shared_errors: Vec<String> = errors[before_err_len..].to_vec();
    let repo_low = repo.to_ascii_lowercase();
    let own_issue_url = format!("https://github.com/{repo_low}/issues/");

    for merge in merges.iter_mut() {
        let Some(merged_ms) = merge.merged_at_ms else {
            continue;
        };
        let later = |ts_opt: Option<&str>| -> Option<i64> {
            let ms = parse_timestamp_ms(ts_opt?)?;
            (ms > merged_ms && ms <= now_ms).then_some(ms)
        };
        for detail in &shared_errors {
            merge.signals.push(json!({
                "kind": "unavailable",
                "level": "suspect",
                "at": Value::Null,
                "url": Value::Null,
                "detail": safe_text(detail, 500),
                "parentUrl": Value::Null,
            }));
        }

        // 1. Default-branch revert commits naming the exact merge SHA.
        if let Some(ref merge_sha) = merge.merge_commit {
            for commit in &commits {
                let date_str = commit
                    .get("commit")
                    .and_then(|c| c.get("committer"))
                    .and_then(|cm| cm.get("date"))
                    .and_then(Value::as_str);
                let Some(at_ms) = later(date_str) else {
                    continue;
                };
                let msg = commit
                    .get("commit")
                    .and_then(|c| c.get("message"))
                    .and_then(Value::as_str)
                    .unwrap_or("");
                let matches_sha = revert_re.captures_iter(msg).any(|cap| {
                    cap.get(1)
                        .is_some_and(|m| m.as_str().eq_ignore_ascii_case(merge_sha))
                });
                if matches_sha {
                    let c_sha = commit.get("sha").and_then(Value::as_str).unwrap_or("");
                    merge.signals.push(json!({
                        "kind": "revert",
                        "level": "proven",
                        "at": utc_ms_to_iso(at_ms),
                        "url": safe_https_link(commit.get("html_url")),
                        "detail": safe_text(&format!("Commit {c_sha} reverts merge {merge_sha}"), 500),
                        "parentUrl": Value::Null,
                    }));
                }
            }
        }

        // 2. Revert pull requests (body `Reverts #N` or `Revert "<title>"`).
        for pull in &pulls {
            let Some(pnum) = positive_u64(pull.get("number")) else {
                continue;
            };
            if pnum == merge.pr {
                continue;
            }
            let merged_pull = pull.get("merged_at").and_then(Value::as_str);
            let at_str = merged_pull.or_else(|| pull.get("created_at").and_then(Value::as_str));
            let Some(at_ms) = later(at_str) else {
                continue;
            };
            let body = pull.get("body").and_then(Value::as_str).unwrap_or("");
            let exact = exact_targets(body, "Reverts", repo).contains(&merge.pr);
            let title_match = merge.title.as_deref().is_some_and(|t| {
                !t.is_empty()
                    && pull.get("title").and_then(Value::as_str)
                        == Some(format!("Revert \"{t}\"").as_str())
            });
            if exact || title_match {
                let is_merged = merged_pull.is_some();
                let level = if exact && is_merged {
                    "proven"
                } else {
                    "suspect"
                };
                let verb = if is_merged { "merged" } else { "proposed" };
                merge.signals.push(json!({
                    "kind": "revert",
                    "level": level,
                    "at": utc_ms_to_iso(at_ms),
                    "url": safe_https_link(pull.get("html_url")),
                    "detail": safe_text(&format!("PR #{pnum} {verb} revert of #{}", merge.pr), 500),
                    "parentUrl": Value::Null,
                }));
            }
        }

        // 3. Follow-up issues (blame phrases, `regression` label, or generic reference).
        let issue_ctx = MergeIssueCtx {
            repo,
            repo_low: &repo_low,
            merged_ms,
            now_ms,
        };
        for issue in &issues {
            inspect_issue_for_merge(issue, merge, &issue_ctx, false, None);
        }

        // 4. Timelines for PR and linked issues (human reopens + cross-references).
        let mut timeline_nums = Vec::new();
        let mut seen_t = BTreeSet::new();
        if seen_t.insert(merge.pr) {
            timeline_nums.push(merge.pr);
        }
        for &iss in &merge.issues {
            if seen_t.insert(iss) {
                timeline_nums.push(iss);
            }
        }
        for number in timeline_nums {
            let events = match api.all(
                &format!("issues/{number}/timeline?per_page=100"),
                None,
                valid_timeline_event,
                None::<fn(&[Value]) -> bool>,
            ) {
                Ok(rows) => rows,
                Err(err) => {
                    push_unavailable(
                        &format!("timeline #{number}"),
                        err.scan_stop.as_deref(),
                        errors,
                        Some(&mut merge.signals),
                    );
                    err.partial.unwrap_or_default()
                }
            };
            for event in &events {
                let Some(ev_ms) = later(event.get("created_at").and_then(Value::as_str)) else {
                    continue;
                };
                let ev_kind = event.get("event").and_then(Value::as_str).unwrap_or("");
                if ev_kind == "reopened" && merge.issues.contains(&number) {
                    let ev_actor = event
                        .get("actor")
                        .and_then(|a| a.get("login"))
                        .and_then(Value::as_str)
                        .filter(|s| !s.is_empty());
                    let marked = has_machine_marker(event.get("body"))
                        || events.iter().any(|c| {
                            c.get("event").and_then(Value::as_str) == Some("commented")
                                && has_machine_marker(c.get("body"))
                                && ev_actor.is_some()
                                && c.get("user")
                                    .and_then(|u| u.get("login"))
                                    .and_then(Value::as_str)
                                    == ev_actor
                                && c.get("created_at")
                                    .and_then(Value::as_str)
                                    .and_then(parse_timestamp_ms)
                                    .is_some_and(|cm| (cm - ev_ms).abs() <= 5 * 60 * 1000)
                        });
                    if !marked {
                        let id_suffix = match event.get("id") {
                            Some(Value::Number(n)) => n.to_string(),
                            Some(Value::String(s)) => s.clone(),
                            _ => String::new(),
                        };
                        let ev_url =
                            format!("https://github.com/{repo}/issues/{number}#event-{id_suffix}");
                        merge.signals.push(json!({
                            "kind": "reopened",
                            "level": "proven",
                            "at": utc_ms_to_iso(ev_ms),
                            "url": safe_text(&ev_url, 500),
                            "detail": safe_text(&format!("Issue #{number} reopened after merge"), 500),
                            "parentUrl": Value::Null,
                        }));
                    }
                }
                if ev_kind == "cross-referenced" {
                    let Some(source) = event.get("source").and_then(|s| s.get("issue")) else {
                        continue;
                    };
                    if source.get("pull_request").is_some_and(|v| !v.is_null()) {
                        continue;
                    }
                    if later(source.get("created_at").and_then(Value::as_str)).is_none() {
                        continue;
                    }
                    let ok_url = source
                        .get("html_url")
                        .and_then(Value::as_str)
                        .is_some_and(|u| u.to_ascii_lowercase().starts_with(&own_issue_url));
                    if !ok_url {
                        continue;
                    }
                    inspect_issue_for_merge(source, merge, &issue_ctx, true, Some(number));
                }
            }
        }
    }
}

/// Run the read-only post-merge regression scan (`regressionScan` in `src/autopilot-regressions.mjs`).
pub fn regression_scan(req: &RegressionScanRequest) -> Result<Value, String> {
    regression_scan_with_options(req, &RegressionScanOptions::default())
}

/// Extended regression scan supporting PR filtering and bounded pull pagination (`#3530`).
pub fn regression_scan_with_options(
    req: &RegressionScanRequest,
    opts: &RegressionScanOptions,
) -> Result<Value, String> {
    if !is_valid_repo(&req.repo) {
        return Err("Regression scan requires a valid OWNER/REPO.".to_string());
    }
    let mut errors = Vec::new();
    let history = match req.root {
        Some(ref root) => match fs::read_to_string(root.join("history.jsonl")) {
            Ok(raw) => raw,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => String::new(),
            Err(_) => {
                errors.push("Core merge history is unreadable.".to_string());
                String::new()
            }
        },
        None => String::new(),
    };
    let candidates = collect_candidate_rows(
        &history,
        &req.candidates,
        &req.repo,
        opts.prs.as_deref(),
        &mut errors,
    );

    let mut api = GithubScanReader::new(&req.repo, &req.cwd, &req.env, req.max_requests);
    let mut records: Vec<MergeRecord> = Vec::new();

    for cand in candidates {
        let pre_merged_ms = cand.merged_at.as_deref().and_then(parse_timestamp_ms);
        let pre_resolved = !req.include_ci
            && cand.merge_commit.is_some()
            && pre_merged_ms.is_some_and(|ms| ms <= req.now_ms);

        let (raw_pull, pull_ok) = if pre_resolved {
            (
                json!({
                    "number": cand.pr,
                    "merge_commit_sha": cand.merge_commit,
                    "merged_at": cand.merged_at,
                    "title": cand.title,
                }),
                true,
            )
        } else {
            match api.one(&format!("pulls/{}", cand.pr)) {
                Ok(val) => {
                    let ok = val.is_object() && positive_u64(val.get("number")) == Some(cand.pr);
                    if !cand.claimed_merged && ok && val.get("merged_at").is_none_or(Value::is_null)
                    {
                        // Unmerged observe/stopped candidate: skip cleanly with no error.
                        continue;
                    }
                    (val, ok)
                }
                Err(err) => {
                    let mut sigs = Vec::new();
                    push_unavailable(
                        &format!("PR #{}", cand.pr),
                        err.scan_stop.as_deref(),
                        &mut errors,
                        Some(&mut sigs),
                    );
                    records.push(MergeRecord {
                        repo: req.repo.clone(),
                        pr: cand.pr,
                        issue: cand.issue,
                        issues: cand.issues,
                        merge_commit: None,
                        parent: None,
                        merged_at: None,
                        merged_at_ms: None,
                        title: None,
                        signals: sigs,
                    });
                    continue;
                }
            }
        };

        let sha_opt = raw_pull
            .get("merge_commit_sha")
            .and_then(Value::as_str)
            .filter(|s| is_sha40(s))
            .map(str::to_ascii_lowercase);
        let m_ms = raw_pull
            .get("merged_at")
            .and_then(Value::as_str)
            .and_then(parse_timestamp_ms);
        let title = raw_pull
            .get("title")
            .and_then(Value::as_str)
            .map(String::from);

        let mut rec = MergeRecord {
            repo: req.repo.clone(),
            pr: cand.pr,
            issue: cand.issue,
            issues: cand.issues,
            merge_commit: None,
            parent: None,
            merged_at: None,
            merged_at_ms: None,
            title: None,
            signals: Vec::new(),
        };
        if !pull_ok || sha_opt.is_none() || m_ms.is_none_or(|ms| ms > req.now_ms) {
            push_unavailable(
                &format!("PR #{}", rec.pr),
                api.stopped.as_deref(),
                &mut errors,
                Some(&mut rec.signals),
            );
            records.push(rec);
            continue;
        }
        rec.merge_commit = sha_opt;
        rec.merged_at_ms = m_ms;
        rec.merged_at = m_ms.map(utc_ms_to_iso);
        rec.title = title;

        if req.include_ci {
            scan_merge_ci(&mut api, &mut rec, req.now_ms, &mut errors);
        }
        records.push(rec);
    }

    scan_shared_and_timelines(
        &mut api,
        &mut records,
        &req.repo,
        opts.bounded_pulls,
        req.now_ms,
        &mut errors,
    );

    let mut merges_json = Vec::with_capacity(records.len());
    let mut ok_cnt = 0usize;
    let mut suspect_cnt = 0usize;
    let mut proven_cnt = 0usize;
    let mut days: BTreeMap<String, usize> = BTreeMap::new();

    for rec in records {
        let mut deduped = Vec::new();
        let mut seen_sigs = BTreeSet::new();
        for sig in rec.signals {
            if let Ok(encoded) = serde_json::to_string(&sig) {
                if seen_sigs.insert(encoded) {
                    deduped.push(sig);
                }
            }
        }
        let proofs: Vec<&Value> = deduped
            .iter()
            .filter(|s| s.get("level").and_then(Value::as_str) == Some("proven"))
            .collect();
        let classification = if !proofs.is_empty() {
            proven_cnt += 1;
            "proven"
        } else if !deduped.is_empty() {
            suspect_cnt += 1;
            "suspect"
        } else {
            ok_cnt += 1;
            "ok"
        };
        let proven_at = proofs
            .iter()
            .filter_map(|s| s.get("at").and_then(Value::as_str))
            .min()
            .map(String::from);
        if let Some(ref pa) = proven_at {
            if pa.len() >= 10 {
                *days.entry(pa[..10].to_string()).or_insert(0) += 1;
            }
        }
        merges_json.push(json!({
            "repo": rec.repo,
            "pr": rec.pr,
            "issue": rec.issue,
            "mergeCommit": rec.merge_commit,
            "parent": rec.parent,
            "mergedAt": rec.merged_at,
            "classification": classification,
            "provenAt": proven_at,
            "signals": deduped,
        }));
    }

    let days_json: Vec<Value> = days
        .into_iter()
        .map(|(date, proven)| json!({ "date": date, "proven": proven }))
        .collect();

    Ok(json!({
        "schema": "pdd.autopilot-regressions.v1",
        "scannedAt": utc_ms_to_iso(req.now_ms),
        "complete": errors.is_empty(),
        "merges": merges_json,
        "counts": { "ok": ok_cnt, "suspect": suspect_cnt, "proven": proven_cnt },
        "days": days_json,
        "errors": errors,
    }))
}

pub fn render_regressions_text(scan: &Value) -> String {
    let counts = scan.get("counts");
    let ok = counts
        .and_then(|c| c.get("ok"))
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let suspect = counts
        .and_then(|c| c.get("suspect"))
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let proven = counts
        .and_then(|c| c.get("proven"))
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let mut lines = vec![format!(
        "Autopilot regressions: {ok} ok, {suspect} suspect, {proven} proven (none detected does not prove health)."
    )];
    if let Some(merges) = scan.get("merges").and_then(Value::as_array) {
        for m in merges {
            let repo = m.get("repo").and_then(Value::as_str).unwrap_or("");
            let pr = m.get("pr").and_then(Value::as_u64).unwrap_or(0);
            let cls = m
                .get("classification")
                .and_then(Value::as_str)
                .unwrap_or("ok");
            let sigs = m
                .get("signals")
                .and_then(Value::as_array)
                .map(|arr| {
                    arr.iter()
                        .map(|s| {
                            let k = s.get("kind").and_then(Value::as_str).unwrap_or("");
                            let d = s.get("detail").and_then(Value::as_str).unwrap_or("");
                            match s.get("url").and_then(Value::as_str) {
                                Some(u) => format!("{k}: {d} ({u})"),
                                None => format!("{k}: {d}"),
                            }
                        })
                        .collect::<Vec<_>>()
                        .join("; ")
                })
                .unwrap_or_default();
            if sigs.is_empty() {
                lines.push(format!("{repo}#{pr} {cls}"));
            } else {
                lines.push(format!("{repo}#{pr} {cls}: {sigs}"));
            }
        }
    }
    if let Some(errs) = scan.get("errors").and_then(Value::as_array) {
        for e in errs {
            if let Some(s) = e.as_str() {
                lines.push(format!("Incomplete: {s}"));
            }
        }
    }
    lines.join("\n")
}

/// CLI entrypoint for `pdd autopilot regressions [--json] [--file PATH]`.
pub fn run_autopilot_regressions(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    json_mode: bool,
    file: Option<&str>,
) -> (i32, String) {
    let Some(checkout) = git_root(cwd) else {
        return (
            1,
            "Regression scan failed: could not read repository state or create the report file."
                .to_string(),
        );
    };
    let mut hasher = Sha256::new();
    hasher.update(checkout.to_string_lossy().as_bytes());
    let id = &hex::encode(hasher.finalize())[..20];
    let state_base = env
        .get("PDD_STATE_DIR")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            let home = env
                .get("HOME")
                .cloned()
                .unwrap_or_else(|| "/tmp".to_string());
            PathBuf::from(home).join(".local/state/pdd")
        });
    let folder = state_base.join("autopilot");
    let root = folder.join(format!("{id}-core"));
    let saved_repo = fs::read_to_string(folder.join(format!("{id}.json")))
        .ok()
        .and_then(|s| serde_json::from_str::<Value>(&s).ok())
        .and_then(|v| v.get("repo").and_then(Value::as_str).map(String::from));
    let origin_repo = {
        let out = git_exec(&checkout, &["remote", "get-url", "origin"]);
        if out.ok() {
            github_origin_repository(out.stdout_utf8().trim())
        } else {
            None
        }
    };
    let Some(repo) = saved_repo.or(origin_repo) else {
        return (
            1,
            "Regression scan failed: could not read repository state or create the report file."
                .to_string(),
        );
    };
    let scan = match regression_scan(&RegressionScanRequest {
        root: Some(root),
        repo,
        candidates: Vec::new(),
        include_ci: true,
        max_requests: 100,
        now_ms: now_utc_ms(),
        env: env.clone(),
        cwd: checkout.clone(),
    }) {
        Ok(v) => v,
        Err(_) => return (
            1,
            "Regression scan failed: could not read repository state or create the report file."
                .to_string(),
        ),
    };
    let message = if json_mode {
        serde_json::to_string_pretty(&scan).unwrap_or_else(|_| "{}".to_string())
    } else {
        render_regressions_text(&scan)
    };
    if let Some(f) = file {
        if f.trim().is_empty() {
            return (
                1,
                "Regression scan failed: could not read repository state or create the report file."
                    .to_string(),
            );
        }
        let target = cwd.join(f.trim());
        if target.exists() {
            return (
                1,
                "Regression scan failed: could not read repository state or create the report file."
                    .to_string(),
            );
        }
        if write_atomic_private(&target, format!("{message}\n").as_bytes(), 0o700, 0o600).is_err() {
            return (
                1,
                "Regression scan failed: could not read repository state or create the report file."
                    .to_string(),
            );
        }
    }
    let code = if scan.get("complete").and_then(Value::as_bool) == Some(true) {
        0
    } else {
        1
    };
    (code, message)
}

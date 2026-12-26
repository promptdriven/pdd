// Prompt: prompts/cli/autopilot-watch-host.prompt.md

//! GitHub pagination, ETag caching, check-run/status inspection, comment trust,
//! strict content-bound approval, and PR diff surface delta helpers.

use super::*;

pub(super) fn build_gh_command(opts: &RunCliOptions<'_>) -> Command {
    let mut gh_env = opts.env.clone();
    pdd_accounts::wrappers::session::remove_herdr_pane_env(&mut gh_env);
    let mut cmd = Command::new("gh");
    cmd.env_clear().envs(&gh_env);
    cmd
}

pub(super) fn gh_api_raw(
    opts: &RunCliOptions<'_>,
    endpoint: &str,
    etag: Option<&str>,
) -> Result<GithubReply, String> {
    let mut cmd = build_gh_command(opts);
    cmd.arg("api").arg("-i").arg(endpoint);
    if let Some(tag) = etag.filter(|t| !t.trim().is_empty()) {
        cmd.arg("-H").arg(format!("If-None-Match: {tag}"));
    }
    let output = cmd
        .output()
        .map_err(|e| format!("Failed invoking gh api {endpoint}: {e}"))?;
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    if let Some(reply) = github_reply(&stdout) {
        return Ok(reply);
    }
    if output.status.success() {
        return Ok(GithubReply {
            status: 200,
            etag: None,
            link: None,
            rate: None,
            body: stdout.trim().to_string(),
        });
    }
    Err(format!(
        "gh api {endpoint} failed (exit {:?}): {}",
        output.status.code(),
        stderr.trim()
    ))
}

pub(super) fn extract_next_link(link_header: &str) -> Option<String> {
    static NEXT_RE: OnceLock<Regex> = OnceLock::new();
    let re = NEXT_RE.get_or_init(|| Regex::new(r#"<([^>]+)>;\s*rel="next""#).expect("link regex"));
    let caps = re.captures(link_header)?;
    let url = caps.get(1)?.as_str();
    if let Some(rest) = url.strip_prefix("https://api.github.com/") {
        Some(rest.to_string())
    } else {
        Some(url.to_string())
    }
}

pub(super) fn fetch_paginated_issues(
    opts: &RunCliOptions<'_>,
    repo: &str,
    cache_path: &Path,
) -> Result<(Vec<Value>, bool), String> {
    let mut cache: GithubCache = fs::read_to_string(cache_path)
        .ok()
        .and_then(|s| serde_json::from_str(&s).ok())
        .unwrap_or_default();

    let force_full = cache
        .last_full_relist
        .as_deref()
        .and_then(|s| DateTime::parse_from_rfc3339(s).ok())
        .is_none_or(|dt| {
            Utc::now().signed_duration_since(dt.with_timezone(&Utc))
                >= ChronoDuration::hours(FULL_RELIST_HOURS)
        });

    let first_etag = if force_full {
        None
    } else {
        cache.issues_etag.as_deref()
    };

    let first_endpoint =
        format!("repos/{repo}/issues?state=open&per_page=100&sort=updated&direction=desc");
    let first_reply = gh_api_raw(opts, &first_endpoint, first_etag)?;

    if first_reply.status == 304 && !force_full {
        return Ok((cache.raw_issues, true));
    }
    if !(200..300).contains(&first_reply.status) {
        return Err(format!(
            "GitHub issues query returned HTTP {}: {}",
            first_reply.status,
            first_reply.body.chars().take(200).collect::<String>()
        ));
    }

    let mut all_issues: Vec<Value> = Vec::new();
    let page1: Vec<Value> = serde_json::from_str(&first_reply.body)
        .map_err(|e| format!("Invalid JSON from GitHub issues page 1: {e}"))?;
    for item in page1 {
        if item.get("pull_request").is_none() {
            all_issues.push(item);
        }
    }

    let mut next_endpoint = first_reply.link.as_deref().and_then(extract_next_link);
    let mut page_guard = 1usize;
    while let Some(endpoint) = next_endpoint {
        page_guard += 1;
        if page_guard > 100 {
            break;
        }
        let reply = gh_api_raw(opts, &endpoint, None)?;
        if !(200..300).contains(&reply.status) {
            return Err(format!(
                "GitHub issues page {page_guard} returned HTTP {}",
                reply.status
            ));
        }
        let items: Vec<Value> = serde_json::from_str(&reply.body)
            .map_err(|e| format!("Invalid JSON from GitHub issues page {page_guard}: {e}"))?;
        if items.is_empty() {
            break;
        }
        for item in items {
            if item.get("pull_request").is_none() {
                all_issues.push(item);
            }
        }
        next_endpoint = reply.link.as_deref().and_then(extract_next_link);
    }

    cache.issues_etag = first_reply.etag;
    cache.last_full_relist = Some(Utc::now().to_rfc3339());
    cache.raw_issues = all_issues.clone();
    let _ = atomic_write_json(
        cache_path,
        &serde_json::to_value(&cache).unwrap_or(json!({})),
    );

    Ok((all_issues, false))
}

pub(super) fn fetch_paginated_pulls(
    opts: &RunCliOptions<'_>,
    repo: &str,
) -> Result<Vec<Value>, String> {
    let mut all_prs = Vec::new();
    let mut endpoint = Some(format!("repos/{repo}/pulls?state=open&per_page=100"));
    let mut page_guard = 0usize;
    while let Some(ep) = endpoint {
        page_guard += 1;
        if page_guard > 50 {
            break;
        }
        let reply = gh_api_raw(opts, &ep, None)?;
        if !(200..300).contains(&reply.status) {
            return Err(format!("GitHub pulls query returned HTTP {}", reply.status));
        }
        let items: Vec<Value> = serde_json::from_str(&reply.body)
            .map_err(|e| format!("Invalid JSON from GitHub pulls: {e}"))?;
        if items.is_empty() {
            break;
        }
        all_prs.extend(items);
        endpoint = reply.link.as_deref().and_then(extract_next_link);
    }
    Ok(all_prs)
}

/// Fetch recently merged PRs fail-closed (including merged fork PRs, which are maintainer-merged
/// repo history!) so an issue left open after merge ALWAYS triggers re-decision instead of a rebuild.
pub(super) fn fetch_recent_merged_prs(
    opts: &RunCliOptions<'_>,
    repo: &str,
) -> Result<Vec<Value>, String> {
    let mut merged = Vec::new();
    let mut endpoint = Some(format!(
        "repos/{repo}/pulls?state=closed&sort=updated&direction=desc&per_page=100"
    ));
    let mut page_guard = 0usize;
    while let Some(ep) = endpoint {
        page_guard += 1;
        if page_guard > 3 {
            break;
        }
        let reply = gh_api_raw(opts, &ep, None)?;
        if !(200..300).contains(&reply.status) {
            return Err(format!(
                "GitHub closed pulls query returned HTTP {}",
                reply.status
            ));
        }
        let items: Vec<Value> = serde_json::from_str(&reply.body)
            .map_err(|e| format!("Invalid JSON from GitHub closed pulls: {e}"))?;
        if items.is_empty() {
            break;
        }
        for pr in items {
            let is_merged = pr
                .get("merged_at")
                .and_then(Value::as_str)
                .is_some_and(|s| !s.trim().is_empty());
            if is_merged {
                merged.push(pr);
            }
        }
        endpoint = reply.link.as_deref().and_then(extract_next_link);
    }
    Ok(merged)
}

/// Read actual PR mergeability from single-PR detail endpoint (list endpoint omits `mergeable`).
pub(super) fn fetch_pr_mergeable(
    opts: &RunCliOptions<'_>,
    repo: &str,
    pr_num: u64,
    fallback: Option<bool>,
) -> bool {
    let endpoint = format!("repos/{repo}/pulls/{pr_num}");
    if let Ok(reply) = gh_api_raw(opts, &endpoint, None) {
        if (200..300).contains(&reply.status) {
            if let Ok(val) = serde_json::from_str::<Value>(&reply.body) {
                if let Some(m) = val.get("mergeable").and_then(Value::as_bool) {
                    return m;
                }
            }
        }
    }
    fallback.unwrap_or(true)
}

/// Fail-closed CI check: paginates ALL check-runs (`per_page=100`) AND queries legacy commit statuses.
/// Empty check-runs + empty commit statuses returns `"pending"` (NEVER `"green"`).
pub(super) fn fetch_pr_ci_state(opts: &RunCliOptions<'_>, repo: &str, head_sha: &str) -> String {
    if head_sha.is_empty() {
        return "pending".to_string();
    }
    let mut total_checks = 0usize;
    let mut any_pending = false;

    // 1. Paginate all check-runs across Link: rel="next"
    let mut endpoint = Some(format!(
        "repos/{repo}/commits/{head_sha}/check-runs?per_page=100"
    ));
    let mut pages = 0usize;
    while let Some(ep) = endpoint {
        pages += 1;
        if pages > 20 {
            // Fail closed if check-runs exceed pagination guard!
            return "pending".to_string();
        }
        let Ok(reply) = gh_api_raw(opts, &ep, None) else {
            return "pending".to_string();
        };
        if !(200..300).contains(&reply.status) {
            return "pending".to_string();
        }
        let Ok(parsed) = serde_json::from_str::<Value>(&reply.body) else {
            return "pending".to_string();
        };
        if let Some(runs) = parsed.get("check_runs").and_then(Value::as_array) {
            for run in runs {
                total_checks += 1;
                let status = run.get("status").and_then(Value::as_str).unwrap_or("");
                let conclusion = run.get("conclusion").and_then(Value::as_str).unwrap_or("");
                if status != "completed" {
                    any_pending = true;
                } else if !matches!(conclusion, "success" | "neutral" | "skipped") {
                    return "red".to_string();
                }
            }
        }
        endpoint = reply.link.as_deref().and_then(extract_next_link);
    }

    // 2. Also query legacy combined commit status API — fail closed on ANY transport/HTTP/parse error!
    let status_ep = format!("repos/{repo}/commits/{head_sha}/status");
    let Ok(reply) = gh_api_raw(opts, &status_ep, None) else {
        return "pending".to_string();
    };
    if !(200..300).contains(&reply.status) {
        return "pending".to_string();
    }
    let Ok(parsed) = serde_json::from_str::<Value>(&reply.body) else {
        return "pending".to_string();
    };
    let count = parsed
        .get("total_count")
        .and_then(Value::as_u64)
        .unwrap_or(0) as usize;
    if count > 0 {
        total_checks += count;
        match parsed
            .get("state")
            .and_then(Value::as_str)
            .unwrap_or("pending")
        {
            "failure" | "error" => return "red".to_string(),
            "success" => {}
            _ => any_pending = true,
        }
    }

    // Fail closed when zero checks/statuses have registered yet!
    if total_checks == 0 || any_pending {
        "pending".to_string()
    } else {
        "green".to_string()
    }
}

/// Fetch trusted comments (owner/member/collaborator/trusted_users/stage_approvers), excluding Autopilot's own comments.
pub(super) fn is_trusted_actor(item: &Value, policy: &PolicyResult) -> bool {
    let login = item
        .get("user")
        .and_then(|u| u.get("login"))
        .and_then(Value::as_str)
        .unwrap_or("");
    let assoc = item
        .get("author_association")
        .and_then(Value::as_str)
        .unwrap_or("");
    matches!(assoc, "OWNER" | "MEMBER" | "COLLABORATOR")
        || (!login.is_empty()
            && (policy
                .trusted_users
                .iter()
                .any(|u| u.eq_ignore_ascii_case(login))
                || policy
                    .stage_approvers
                    .iter()
                    .any(|u| u.eq_ignore_ascii_case(login))))
}

pub(super) fn is_explicit_maintainer_approval(body: &str) -> bool {
    let mut fence: Option<(char, usize)> = None;
    for raw_line in body.lines() {
        let trimmed = raw_line.trim();
        let fence_marker = if trimmed.starts_with("```") {
            let n = trimmed.chars().take_while(|&c| c == '`').count();
            Some(('`', n, trimmed[n..].trim()))
        } else if trimmed.starts_with("~~~") {
            let n = trimmed.chars().take_while(|&c| c == '~').count();
            Some(('~', n, trimmed[n..].trim()))
        } else {
            None
        };
        if let Some((ch, n, rest)) = fence_marker {
            match fence {
                None => {
                    fence = Some((ch, n));
                    continue;
                }
                Some((open_ch, open_n)) if ch == open_ch && n >= open_n && rest.is_empty() => {
                    fence = None;
                    continue;
                }
                Some(_) => continue,
            }
        }
        if fence.is_some() || trimmed.starts_with('>') {
            continue;
        }
        let lower = trimmed.to_ascii_lowercase();
        if matches!(
            lower.as_str(),
            "autopilot: approve"
                | "autopilot:approve"
                | "/approve"
                | "a"
                | "b"
                | "c"
                | "option a"
                | "option b"
                | "option c"
        ) {
            return true;
        }
    }
    false
}

pub(super) fn comment_approves_issue_content(
    records: &[TrustedCommentRecord],
    issue_updated_at: &str,
) -> bool {
    // Fail closed when issue.updated_at is missing or unparsable!
    let Some(iss_t) = DateTime::parse_from_rfc3339(issue_updated_at)
        .ok()
        .map(|d| d.with_timezone(&Utc))
    else {
        return false;
    };
    records.iter().any(|rec| {
        if !is_explicit_maintainer_approval(&rec.body) {
            return false;
        }
        DateTime::parse_from_rfc3339(&rec.created_at)
            .ok()
            .map(|d| d.with_timezone(&Utc))
            .is_some_and(|com_t| com_t >= iss_t)
    })
}

pub(super) fn load_approved_content_sha(state_dir: &Path, issue_num: u64) -> Option<String> {
    let path = state_dir
        .join("issue-approvals")
        .join(format!("{issue_num}.json"));
    fs::read_to_string(path)
        .ok()
        .and_then(|s| serde_json::from_str::<Value>(&s).ok())
        .and_then(|v| {
            v.get("approved_content_sha")
                .and_then(Value::as_str)
                .map(String::from)
        })
}

pub(super) fn save_approved_content_sha(state_dir: &Path, issue_num: u64, content_sha: &str) {
    let path = state_dir
        .join("issue-approvals")
        .join(format!("{issue_num}.json"));
    let _ = atomic_write_json(
        &path,
        &json!({ "issue": issue_num, "approved_content_sha": content_sha }),
    );
}

/// Decide PER PROVIDER (`claude` or `codex`) whether to invoke `<pdd> <provider>` using
/// `pdd_accounts::cloud::state::is_cloud_accounts_active` (honoring `PDD_STATE_DIR`,
/// `enrolled: true`, and per-provider seat enrollment!). Single-provider pools route ONLY
/// their enrolled provider through the wrapper and leave the other provider on its standalone CLI.
pub(super) fn use_pdd_account_wrapper_for(env: &BTreeMap<String, String>, provider: &str) -> bool {
    if let Some(v) = env.get("PDD_AUTOPILOT_USE_PDD_WRAPPERS") {
        return v == "1" || v.eq_ignore_ascii_case("true");
    }
    pdd_accounts::cloud::state::is_cloud_accounts_active(env, None, Some(provider))
}

pub(super) fn fetch_trusted_issue_comments(
    opts: &RunCliOptions<'_>,
    repo: &str,
    issue_num: u64,
    policy: &PolicyResult,
) -> Result<Vec<TrustedCommentRecord>, String> {
    let mut trusted = Vec::new();
    let mut endpoint = Some(format!(
        "repos/{repo}/issues/{issue_num}/comments?per_page=100"
    ));
    let mut pages = 0usize;
    while let Some(ep) = endpoint {
        pages += 1;
        if pages > 10 {
            return Err("comment pagination guard exceeded".to_string());
        }
        let reply = gh_api_raw(opts, &ep, None)?;
        if !(200..300).contains(&reply.status) {
            return Err(format!("comments HTTP {}", reply.status));
        }
        let items: Vec<Value> =
            serde_json::from_str(&reply.body).map_err(|e| format!("invalid comments JSON: {e}"))?;
        for item in &items {
            let body = item
                .get("body")
                .and_then(Value::as_str)
                .unwrap_or("")
                .trim();
            if body.is_empty()
                || body.starts_with("[DECIDE]")
                || body.starts_with("[WATCH]")
                || body.starts_with("[SHIP]")
                || body.starts_with("[BREAKER]")
            {
                continue;
            }
            let login = item
                .get("user")
                .and_then(|u| u.get("login"))
                .and_then(Value::as_str)
                .unwrap_or("");
            let created_at = item.get("created_at").and_then(Value::as_str).unwrap_or("");
            if is_trusted_actor(item, policy) {
                trusted.push(TrustedCommentRecord {
                    login: login.to_string(),
                    body: body.to_string(),
                    created_at: created_at.to_string(),
                });
            }
        }
        endpoint = reply.link.as_deref().and_then(extract_next_link);
    }
    Ok(trusted)
}

pub(super) fn extract_linked_issues_from_pr(pr: &Value) -> (Option<u64>, Vec<u64>) {
    static BRANCH_RE: OnceLock<Regex> = OnceLock::new();
    static REF_RE: OnceLock<Regex> = OnceLock::new();
    let branch_re =
        BRANCH_RE.get_or_init(|| Regex::new(r"(?:^|/|-)issue-(\d+)(?:\b|-)").expect("re"));
    let ref_re = REF_RE.get_or_init(|| {
        Regex::new(r"(?i)(?:closes|fixes|resolves|refs)\s+#(\d+)|\(#(\d+)\)").expect("re")
    });

    let mut primary = None;
    let mut linked = BTreeSet::new();
    if let Some(branch) = pr
        .get("head")
        .and_then(|h| h.get("ref"))
        .and_then(Value::as_str)
    {
        for cap in branch_re.captures_iter(branch) {
            if let Some(num) = cap.get(1).and_then(|m| m.as_str().parse::<u64>().ok()) {
                if primary.is_none() {
                    primary = Some(num);
                }
                linked.insert(num);
            }
        }
    }
    for field in ["title", "body"] {
        if let Some(text) = pr.get(field).and_then(Value::as_str) {
            for cap in ref_re.captures_iter(text) {
                let matched = cap.get(1).or_else(|| cap.get(2));
                if let Some(num) = matched.and_then(|m| m.as_str().parse::<u64>().ok()) {
                    linked.insert(num);
                }
            }
        }
    }
    let all: Vec<u64> = linked.into_iter().collect();
    let chosen = primary.or_else(|| all.first().copied());
    (chosen, all)
}

/// Detect newly added CLI command forms in `base_sha...head_sha` for the anti-bloat `undeclared_surface` gate.
pub(super) fn detect_observed_surface_delta(
    root: &Path,
    base_sha: &str,
    head_sha: &str,
) -> Result<Vec<String>, String> {
    let range = format!("{base_sha}...{head_sha}");
    let out = git_exec(
        root,
        &[
            "diff",
            "--unified=0",
            &range,
            "--",
            "docs/cli.md",
            "crates/pdd-cli/src/catalog/routes.rs",
        ],
    );
    if !out.ok() {
        return Err(format!(
            "Failed diffing surface files for {range}: {}",
            out.stderr_utf8()
        ));
    }
    static DOC_FORM_RE: OnceLock<Regex> = OnceLock::new();
    static ROUTE_FORM_RE: OnceLock<Regex> = OnceLock::new();
    let doc_re = DOC_FORM_RE.get_or_init(|| {
        Regex::new(r#"^([+-])\|\s*`(pdd [a-z0-9][a-z0-9 .-]*)"#).expect("doc form regex")
    });
    let route_re = ROUTE_FORM_RE.get_or_init(|| {
        Regex::new(r#"^([+-])\s*form:\s*"(pdd [a-z0-9][a-z0-9 .-]*)"#).expect("route form regex")
    });
    let mut added = BTreeSet::new();
    let mut removed = BTreeSet::new();
    for line in out.stdout_utf8().lines() {
        for re in [doc_re, route_re] {
            if let Some(cap) = re.captures(line) {
                let sign = cap.get(1).map(|m| m.as_str()).unwrap_or("");
                let cmd = cap.get(2).map(|m| m.as_str()).unwrap_or("");
                let verb = cmd
                    .split(['[', '<', '`', '"'])
                    .next()
                    .unwrap_or("")
                    .split_whitespace()
                    .take(3)
                    .collect::<Vec<_>>()
                    .join(" ");
                if !verb.is_empty() {
                    if sign == "+" {
                        added.insert(verb);
                    } else if sign == "-" {
                        removed.insert(verb);
                    }
                }
            }
        }
    }
    Ok(added.difference(&removed).cloned().collect())
}

pub(super) fn detect_public_repo(opts: &RunCliOptions<'_>, repo: &str, state_dir: &Path) -> bool {
    let meta_path = state_dir.join("repo-meta.json");
    if let Ok(raw) = fs::read_to_string(&meta_path) {
        if let Ok(val) = serde_json::from_str::<Value>(&raw) {
            let fresh = val
                .get("checked_at")
                .and_then(Value::as_str)
                .and_then(|s| DateTime::parse_from_rfc3339(s).ok())
                .is_some_and(|dt| {
                    Utc::now().signed_duration_since(dt.with_timezone(&Utc))
                        < ChronoDuration::hours(FULL_RELIST_HOURS)
                });
            if fresh {
                if let Some(is_priv) = val.get("private").and_then(Value::as_bool) {
                    return !is_priv;
                }
            }
        }
    }
    if let Ok(reply) = gh_api_raw(opts, &format!("repos/{repo}"), None) {
        if (200..300).contains(&reply.status) {
            if let Ok(val) = serde_json::from_str::<Value>(&reply.body) {
                if let Some(is_priv) = val.get("private").and_then(Value::as_bool) {
                    let _ = atomic_write_json(
                        &meta_path,
                        &json!({ "repo": repo, "private": is_priv, "checked_at": Utc::now().to_rfc3339() }),
                    );
                    return !is_priv;
                }
            }
        }
    }
    true
}

//! Native `pdd metrics` CLI command runner (`src/metrics-command.mjs`).

use crate::core::funnel::{DEFAULT_STANDUP_HOUR, DEFAULT_STANDUP_TIMEZONE};
use crate::core::tz::{
    local_anchor_utc_ms, now_utc_ms, parse_calendar_date, parse_timestamp_ms, prev_calendar_date,
    utc_ms_to_iso, DAY_MS,
};
use crate::incidents::investigator::load_investigation_ledger;
use crate::incidents::regressions::{
    regression_scan_with_options, RegressionScanOptions, RegressionScanRequest,
};
use crate::metrics::model::{
    build_standup_investigation_summary, calculate_autopilot_metrics, is_metrics_enabled,
    validate_repo_name, MetricsCalculationInput,
};
use crate::metrics::render::{format_metrics_text, render_metrics_html};
use crate::metrics::store::{read_autopilot_metrics_state, set_autopilot_metrics_recording};
use pdd_infra::fs_safe::write_atomic_private;
use pdd_infra::subprocess::run_direct_command;
use regex::Regex;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

const PR_ALIAS_CHUNK: usize = 40;
const MAX_ISSUE_PAGES: usize = 10;
const REOPENED_TIMELINE_FIELDS: &str = "timelineItems(last: 10, itemTypes: [REOPENED_EVENT]) { nodes { ... on ReopenedEvent { createdAt actor { login } } } }";

#[derive(Debug, Clone)]
pub struct ParsedMetricsArgs {
    pub subcommand: Option<String>,
    pub repos_breakdown: bool,
    pub repo: Option<String>,
    pub date: Option<String>,
    pub timezone: Option<String>,
    pub standup: bool,
    pub json_mode: bool,
    pub html_mode: bool,
    pub file: Option<String>,
}

pub fn parse_metrics_argv(argv: &[String]) -> Result<ParsedMetricsArgs, String> {
    let mut idx = 0usize;
    let mut subcommand = None;
    if let Some(first) = argv.first() {
        if !first.starts_with('-') {
            if !matches!(first.as_str(), "stages" | "skills" | "full" | "on" | "off") {
                return Err(format!(
                    "Unknown metrics subcommand \"{first}\". Use stages, skills, full, on, or off."
                ));
            }
            subcommand = Some(first.clone());
            idx = 1;
        }
    }

    let mut seen = BTreeSet::new();
    let mut repos_breakdown = false;
    let mut repo = None;
    let mut date = None;
    let mut timezone = None;
    let mut standup = false;
    let mut json_mode = false;
    let mut html_mode = false;
    let mut file = None;

    while idx < argv.len() {
        let tok = &argv[idx];
        idx += 1;
        if !tok.starts_with('-') {
            return Err(format!("Unexpected argument \"{tok}\" for pdd metrics."));
        }
        if !seen.insert(tok.clone()) {
            return Err(format!("Duplicate option \"{tok}\"."));
        }
        match tok.as_str() {
            "--repos" => repos_breakdown = true,
            "--standup" => standup = true,
            "--json" => json_mode = true,
            "--html" => html_mode = true,
            "--repo" | "--date" | "--timezone" | "--file" => {
                let Some(val) = argv.get(idx).map(|s| s.trim()).filter(|s| !s.is_empty()) else {
                    return Err(format!("Option \"{tok}\" requires a value."));
                };
                idx += 1;
                match tok.as_str() {
                    "--repo" => repo = Some(val.to_string()),
                    "--date" => date = Some(val.to_string()),
                    "--timezone" => timezone = Some(val.to_string()),
                    "--file" => file = Some(val.to_string()),
                    _ => {}
                }
            }
            other => return Err(format!("Unknown metrics option \"{other}\".")),
        }
    }

    if json_mode && html_mode {
        return Err("Choose either --json or --html, not both.".to_string());
    }
    if file.is_some() && !html_mode {
        return Err("Option \"--file\" requires \"--html\".".to_string());
    }
    if let Some(ref sc) = subcommand {
        if sc == "on" || sc == "off" {
            for (flag, used) in [
                ("--repos", repos_breakdown),
                ("--date", date.is_some()),
                ("--timezone", timezone.is_some()),
                ("--standup", standup),
                ("--html", html_mode),
                ("--file", file.is_some()),
            ] {
                if used {
                    return Err(format!(
                        "Option \"{flag}\" cannot be used with \"pdd metrics {sc}\"."
                    ));
                }
            }
        } else if (sc == "stages" || sc == "skills") && repos_breakdown {
            return Err(
                "Option \"--repos\" is only supported on \"pdd metrics\" and \"pdd metrics full\"."
                    .to_string(),
            );
        }
    }

    Ok(ParsedMetricsArgs {
        subcommand,
        repos_breakdown,
        repo,
        date,
        timezone,
        standup,
        json_mode,
        html_mode,
        file,
    })
}

pub fn compute_window_bounds(
    now_ms: i64,
    date_opt: Option<&str>,
    standup: bool,
    timezone: Option<&str>,
) -> (String, i64, i64) {
    if let Some(d_str) = date_opt {
        if let Ok((_, y, m, d)) = parse_calendar_date(d_str) {
            if standup {
                if let Some(tz) = timezone.filter(|s| !s.trim().is_empty()) {
                    let (py, pm, pd) = prev_calendar_date(y, m, d);
                    if let (Ok(s_ms), Ok(e_excl)) = (
                        local_anchor_utc_ms(py, pm, pd, DEFAULT_STANDUP_HOUR, tz),
                        local_anchor_utc_ms(y, m, d, DEFAULT_STANDUP_HOUR, tz),
                    ) {
                        let e_ms = e_excl - 1;
                        if e_ms >= s_ms {
                            return (utc_ms_to_iso(s_ms), s_ms, e_ms);
                        }
                    }
                }
            }
            if let Some(base_ms) = parse_timestamp_ms(&format!("{d_str}T00:00:00Z")) {
                let s_ms = base_ms - 2 * DAY_MS;
                return (utc_ms_to_iso(s_ms), s_ms, base_ms + 2 * DAY_MS);
            }
        }
    }
    let s_ms = now_ms - 8 * DAY_MS;
    (utc_ms_to_iso(s_ms), s_ms, now_ms)
}

fn parse_val_ms(val: Option<&Value>) -> Option<i64> {
    let v = val?;
    if let Some(n) = v.as_i64() {
        return Some(n);
    }
    if let Some(f) = v.as_f64() {
        if f.is_finite() {
            return Some(f as i64);
        }
    }
    v.as_str().and_then(parse_timestamp_ms)
}

fn positive_u64(val: Option<&Value>) -> Option<u64> {
    val.and_then(Value::as_u64).filter(|&n| n > 0)
}

fn is_sha40(s: &str) -> bool {
    s.len() == 40 && s.bytes().all(|b| b.is_ascii_hexdigit())
}

fn is_run_in_bounds(run: &Value, since_ms: i64, until_ms: i64, merged_at_ms: Option<i64>) -> bool {
    let at_ms = parse_val_ms(run.get("at")).or_else(|| parse_val_ms(run.get("startedAt")));
    if at_ms.is_some_and(|t| t >= since_ms - DAY_MS && t <= until_ms) {
        return true;
    }
    if merged_at_ms.is_some_and(|t| t >= since_ms - DAY_MS && t <= until_ms) {
        return true;
    }
    if run.get("status").and_then(Value::as_str) == Some("running") {
        let start_ms = parse_val_ms(run.get("startedAt")).or_else(|| parse_val_ms(run.get("at")));
        if start_ms.is_some_and(|t| t <= until_ms) {
            return true;
        }
    }
    false
}

fn collect_active_prs_by_repo(
    runs: &[Value],
    target_repos: &[String],
    since_ms: i64,
    until_ms: i64,
) -> BTreeMap<String, BTreeSet<u64>> {
    let mut by_repo: BTreeMap<String, BTreeSet<u64>> = target_repos
        .iter()
        .map(|r| (r.to_ascii_lowercase(), BTreeSet::new()))
        .collect();
    for run in runs {
        let Some(repo) = run.get("repo").and_then(Value::as_str) else {
            continue;
        };
        let lower = repo.to_ascii_lowercase();
        let Some(bucket) = by_repo.get_mut(&lower) else {
            continue;
        };
        let Some(pr) = positive_u64(run.get("pr")) else {
            continue;
        };
        let merged_at_ms = parse_val_ms(run.get("mergedAt"));
        if is_run_in_bounds(run, since_ms, until_ms, merged_at_ms) {
            bucket.insert(pr);
        }
    }
    by_repo
}

/// Execute a GitHub GraphQL query via `gh api graphql`, preserving partial `data` when `gh`
/// exits non-zero because of individual field errors (e.g. a deleted PR alias).
fn exec_graphql(
    query: &str,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Option<serde_json::Map<String, Value>> {
    let args = vec![
        "api".to_string(),
        "graphql".to_string(),
        "-f".to_string(),
        format!("query={query}"),
    ];
    let res = run_direct_command("gh", &args, cwd, env, 15_000);
    let parsed = serde_json::from_str::<Value>(res.stdout()).ok()?;
    parsed.get("data").and_then(Value::as_object).cloned()
}

#[derive(Debug, Clone)]
struct GraphqlReopenEvent {
    at: String,
}

#[derive(Debug, Clone)]
pub struct PrMeta {
    pub merged: bool,
    pub merged_at: Option<String>,
    pub merge_commit: Option<String>,
    pub title: Option<String>,
}

struct GithubMetricsBatch {
    open_counts: Option<BTreeMap<String, Option<usize>>>,
    open_nums: BTreeMap<String, BTreeSet<u64>>,
    closed: Vec<(String, u64, i64)>,
    pr_states: Vec<Value>,
    pr_meta_by_key: BTreeMap<String, PrMeta>,
    reopened_events_by_issue: BTreeMap<String, Vec<GraphqlReopenEvent>>,
    online: bool,
}

fn record_graphql_reopened_events(
    map: &mut BTreeMap<String, Vec<GraphqlReopenEvent>>,
    repo_lower: &str,
    node: &Value,
) {
    let Some(num) = positive_u64(node.get("number")) else {
        return;
    };
    let Some(events) = node
        .get("timelineItems")
        .and_then(|t| t.get("nodes"))
        .and_then(Value::as_array)
    else {
        return;
    };
    if events.is_empty() {
        return;
    }
    let key = format!("{repo_lower}#{num}");
    for ev in events {
        let Some(ms) = ev
            .get("createdAt")
            .and_then(Value::as_str)
            .and_then(parse_timestamp_ms)
        else {
            continue;
        };
        let at = utc_ms_to_iso(ms);
        let bucket = map.entry(key.clone()).or_default();
        if !bucket.iter().any(|item| item.at == at) {
            bucket.push(GraphqlReopenEvent { at });
        }
    }
}

struct PaginateCtx<'a> {
    owner: &'a str,
    name: &'a str,
    kind: &'a str,
    since_iso: &'a str,
    cwd: &'a Path,
    env: &'a BTreeMap<String, String>,
}

/// Follow bounded `UPDATED_AT DESC` cursor pagination for open or closed issues.
fn paginate_repo_issues(ctx: &PaginateCtx<'_>, start_cursor: &str) -> Vec<Value> {
    let Ok(o_json) = serde_json::to_string(ctx.owner) else {
        return Vec::new();
    };
    let Ok(n_json) = serde_json::to_string(ctx.name) else {
        return Vec::new();
    };
    let Ok(s_json) = serde_json::to_string(ctx.since_iso) else {
        return Vec::new();
    };
    let mut collected = Vec::new();
    let mut cursor = Some(start_cursor.to_string());
    for _ in 0..MAX_ISSUE_PAGES {
        let Some(cur) = cursor.take() else {
            break;
        };
        let Ok(c_json) = serde_json::to_string(&cur) else {
            break;
        };
        let field_expr = if ctx.kind == "closed" {
            format!(
                "issues(states: CLOSED, filterBy: {{ since: {s_json} }}, first: 100, after: {c_json}, orderBy: {{ field: UPDATED_AT, direction: DESC }}) {{ pageInfo {{ hasNextPage endCursor }} nodes {{ number closedAt {REOPENED_TIMELINE_FIELDS} }} }}"
            )
        } else {
            format!(
                "issues(states: OPEN, first: 100, after: {c_json}, orderBy: {{ field: UPDATED_AT, direction: DESC }}) {{ pageInfo {{ hasNextPage endCursor }} nodes {{ number {REOPENED_TIMELINE_FIELDS} }} }}"
            )
        };
        let query = format!(
            "query {{ repo: repository(owner: {o_json}, name: {n_json}) {{ {field_expr} }} }}"
        );
        let Some(data) = exec_graphql(&query, ctx.cwd, ctx.env) else {
            break;
        };
        let Some(block) = data
            .get("repo")
            .and_then(|r| r.get("issues"))
            .and_then(Value::as_object)
        else {
            break;
        };
        let Some(nodes) = block.get("nodes").and_then(Value::as_array) else {
            break;
        };
        if nodes.is_empty() {
            break;
        }
        collected.extend(nodes.iter().cloned());
        let has_next = block
            .get("pageInfo")
            .and_then(|p| p.get("hasNextPage"))
            .and_then(Value::as_bool)
            == Some(true);
        let next_cur = block
            .get("pageInfo")
            .and_then(|p| p.get("endCursor"))
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
            .map(String::from);
        if has_next {
            cursor = next_cur;
        }
    }
    collected
}

fn collect_pr_nodes(
    repo: &str,
    prs: &[u64],
    repo_data: Option<&serde_json::Map<String, Value>>,
    pr_states: &mut Vec<Value>,
    pr_meta_by_key: &mut BTreeMap<String, PrMeta>,
) {
    let Some(rd) = repo_data else {
        return;
    };
    let lower = repo.to_ascii_lowercase();
    for &pr in prs {
        let Some(node) = rd.get(&format!("pr_{pr}")).and_then(Value::as_object) else {
            continue;
        };
        let state = node
            .get("state")
            .and_then(Value::as_str)
            .map(|s| s.to_ascii_uppercase());
        let merged_at = node
            .get("mergedAt")
            .and_then(Value::as_str)
            .filter(|s| parse_timestamp_ms(s).is_some())
            .map(String::from);
        let merged = node.get("merged").and_then(Value::as_bool) == Some(true)
            || state.as_deref() == Some("MERGED")
            || merged_at.is_some();
        let merge_commit = node
            .get("mergeCommit")
            .and_then(|m| m.get("oid"))
            .and_then(Value::as_str)
            .filter(|s| is_sha40(s))
            .map(str::to_ascii_lowercase);
        let title = node.get("title").and_then(Value::as_str).map(String::from);
        pr_states.push(json!({
            "repo": repo,
            "pr": pr,
            "merged": merged,
            "mergedAt": merged_at,
            "state": state,
        }));
        pr_meta_by_key.insert(
            format!("{lower}#{pr}"),
            PrMeta {
                merged,
                merged_at,
                merge_commit,
                title,
            },
        );
    }
}

fn query_github_metrics_batch(
    repos: &[String],
    prs_by_repo: &BTreeMap<String, BTreeSet<u64>>,
    since_iso: &str,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> GithubMetricsBatch {
    if repos.is_empty() {
        return GithubMetricsBatch {
            open_counts: Some(BTreeMap::new()),
            open_nums: BTreeMap::new(),
            closed: Vec::new(),
            pr_states: Vec::new(),
            pr_meta_by_key: BTreeMap::new(),
            reopened_events_by_issue: BTreeMap::new(),
            online: true,
        };
    }

    struct RepoAlias {
        alias: String,
        repo: String,
        owner: String,
        name: String,
        lower: String,
        prs: Vec<u64>,
    }
    struct ExtraPrChunk {
        repo: String,
        owner: String,
        name: String,
        prs: Vec<u64>,
    }

    let mut aliases = Vec::new();
    let mut fields = Vec::new();
    let mut extra_pr_chunks = Vec::new();
    let Ok(s_json) = serde_json::to_string(since_iso) else {
        return GithubMetricsBatch {
            open_counts: None,
            open_nums: BTreeMap::new(),
            closed: Vec::new(),
            pr_states: Vec::new(),
            pr_meta_by_key: BTreeMap::new(),
            reopened_events_by_issue: BTreeMap::new(),
            online: false,
        };
    };

    for (idx, repo) in repos.iter().enumerate() {
        let Some((owner, name)) = repo.split_once('/') else {
            continue;
        };
        let (Ok(o_json), Ok(n_json)) = (serde_json::to_string(owner), serde_json::to_string(name))
        else {
            continue;
        };
        let alias = format!("r{idx}");
        let lower = repo.to_ascii_lowercase();
        let all_prs: Vec<u64> = prs_by_repo
            .get(&lower)
            .map(|s| s.iter().copied().collect())
            .unwrap_or_default();
        let first_end = all_prs.len().min(PR_ALIAS_CHUNK);
        let first_chunk = all_prs[..first_end].to_vec();
        let mut offset = PR_ALIAS_CHUNK;
        while offset < all_prs.len() {
            let end = (offset + PR_ALIAS_CHUNK).min(all_prs.len());
            extra_pr_chunks.push(ExtraPrChunk {
                repo: repo.clone(),
                owner: owner.to_string(),
                name: name.to_string(),
                prs: all_prs[offset..end].to_vec(),
            });
            offset += PR_ALIAS_CHUNK;
        }
        let pr_fields = first_chunk
            .iter()
            .map(|n| {
                format!(
                    "pr_{n}: pullRequest(number: {n}) {{ number state merged mergedAt title mergeCommit {{ oid }} }}"
                )
            })
            .collect::<Vec<_>>()
            .join(" ");
        let pr_tail = if pr_fields.is_empty() {
            String::new()
        } else {
            format!(" {pr_fields}")
        };
        fields.push(format!(
            "{alias}: repository(owner: {o_json}, name: {n_json}) {{ issues(states: OPEN, first: 100, orderBy: {{ field: UPDATED_AT, direction: DESC }}) {{ totalCount pageInfo {{ hasNextPage endCursor }} nodes {{ number {REOPENED_TIMELINE_FIELDS} }} }} closedIssues: issues(states: CLOSED, filterBy: {{ since: {s_json} }}, first: 100, orderBy: {{ field: UPDATED_AT, direction: DESC }}) {{ pageInfo {{ hasNextPage endCursor }} nodes {{ number closedAt {REOPENED_TIMELINE_FIELDS} }} }}{pr_tail} }}"
        ));
        aliases.push(RepoAlias {
            alias,
            repo: repo.clone(),
            owner: owner.to_string(),
            name: name.to_string(),
            lower,
            prs: first_chunk,
        });
    }

    if fields.is_empty() {
        return GithubMetricsBatch {
            open_counts: Some(BTreeMap::new()),
            open_nums: BTreeMap::new(),
            closed: Vec::new(),
            pr_states: Vec::new(),
            pr_meta_by_key: BTreeMap::new(),
            reopened_events_by_issue: BTreeMap::new(),
            online: true,
        };
    }

    let query = format!("query {{ {} }}", fields.join(" "));
    let Some(data) = exec_graphql(&query, cwd, env) else {
        return GithubMetricsBatch {
            open_counts: None,
            open_nums: BTreeMap::new(),
            closed: Vec::new(),
            pr_states: Vec::new(),
            pr_meta_by_key: BTreeMap::new(),
            reopened_events_by_issue: BTreeMap::new(),
            online: false,
        };
    };

    let mut open_counts = BTreeMap::new();
    let mut open_nums = BTreeMap::new();
    let mut closed = Vec::new();
    let mut pr_states = Vec::new();
    let mut pr_meta_by_key = BTreeMap::new();
    let mut reopened_events_by_issue = BTreeMap::new();

    for ra in &aliases {
        let rd = data.get(&ra.alias).and_then(Value::as_object);
        let open_block = rd.and_then(|o| o.get("issues")).and_then(Value::as_object);
        let total = open_block
            .and_then(|ib| ib.get("totalCount"))
            .and_then(Value::as_u64)
            .map(|n| n as usize);
        open_counts.insert(ra.lower.clone(), total);

        if let Some(ib) = open_block {
            if let Some(nodes) = ib.get("nodes").and_then(Value::as_array) {
                let mut all_open = nodes.clone();
                let has_next = ib
                    .get("pageInfo")
                    .and_then(|p| p.get("hasNextPage"))
                    .and_then(Value::as_bool)
                    == Some(true);
                if has_next {
                    if let Some(cur) = ib
                        .get("pageInfo")
                        .and_then(|p| p.get("endCursor"))
                        .and_then(Value::as_str)
                        .filter(|s| !s.is_empty())
                    {
                        let pctx = PaginateCtx {
                            owner: &ra.owner,
                            name: &ra.name,
                            kind: "open",
                            since_iso,
                            cwd,
                            env,
                        };
                        all_open.extend(paginate_repo_issues(&pctx, cur));
                    }
                }
                let mut nums = BTreeSet::new();
                for node in &all_open {
                    if let Some(n) = positive_u64(node.get("number")) {
                        nums.insert(n);
                        record_graphql_reopened_events(
                            &mut reopened_events_by_issue,
                            &ra.lower,
                            node,
                        );
                    }
                }
                open_nums.insert(ra.lower.clone(), nums);
            }
        }

        if let Some(cb) = rd
            .and_then(|o| o.get("closedIssues"))
            .and_then(Value::as_object)
        {
            if let Some(nodes) = cb.get("nodes").and_then(Value::as_array) {
                let mut all_closed = nodes.clone();
                let has_next = cb
                    .get("pageInfo")
                    .and_then(|p| p.get("hasNextPage"))
                    .and_then(Value::as_bool)
                    == Some(true);
                if has_next {
                    if let Some(cur) = cb
                        .get("pageInfo")
                        .and_then(|p| p.get("endCursor"))
                        .and_then(Value::as_str)
                        .filter(|s| !s.is_empty())
                    {
                        let pctx = PaginateCtx {
                            owner: &ra.owner,
                            name: &ra.name,
                            kind: "closed",
                            since_iso,
                            cwd,
                            env,
                        };
                        all_closed.extend(paginate_repo_issues(&pctx, cur));
                    }
                }
                for node in &all_closed {
                    if let Some(num) = positive_u64(node.get("number")) {
                        record_graphql_reopened_events(
                            &mut reopened_events_by_issue,
                            &ra.lower,
                            node,
                        );
                        if let Some(ts) = node
                            .get("closedAt")
                            .and_then(Value::as_str)
                            .and_then(parse_timestamp_ms)
                        {
                            closed.push((ra.lower.clone(), num, ts));
                        }
                    }
                }
            }
        }

        collect_pr_nodes(&ra.repo, &ra.prs, rd, &mut pr_states, &mut pr_meta_by_key);
    }

    for chunk in extra_pr_chunks {
        let (Ok(o_json), Ok(n_json)) = (
            serde_json::to_string(&chunk.owner),
            serde_json::to_string(&chunk.name),
        ) else {
            continue;
        };
        let pr_fields = chunk
            .prs
            .iter()
            .map(|n| {
                format!(
                    "pr_{n}: pullRequest(number: {n}) {{ number state merged mergedAt title mergeCommit {{ oid }} }}"
                )
            })
            .collect::<Vec<_>>()
            .join(" ");
        let extra_q = format!(
            "query {{ repo: repository(owner: {o_json}, name: {n_json}) {{ {pr_fields} }} }}"
        );
        if let Some(extra_data) = exec_graphql(&extra_q, cwd, env) {
            collect_pr_nodes(
                &chunk.repo,
                &chunk.prs,
                extra_data.get("repo").and_then(Value::as_object),
                &mut pr_states,
                &mut pr_meta_by_key,
            );
        }
    }

    GithubMetricsBatch {
        open_counts: Some(open_counts),
        open_nums,
        closed,
        pr_states,
        pr_meta_by_key,
        reopened_events_by_issue,
        online: true,
    }
}

fn extract_issue_number_from_signal(signal: &Value) -> Option<u64> {
    static URL_RE: OnceLock<Regex> = OnceLock::new();
    static DETAIL_RE: OnceLock<Regex> = OnceLock::new();
    if let Some(url) = signal.get("url").and_then(Value::as_str) {
        let re = URL_RE.get_or_init(|| Regex::new(r"/issues/(\d+)(?:[?#]|$)").expect("re"));
        if let Some(n) = re
            .captures(url)
            .and_then(|c| c.get(1))
            .and_then(|m| m.as_str().parse::<u64>().ok())
            .filter(|&n| n > 0)
        {
            return Some(n);
        }
    }
    if let Some(detail) = signal.get("detail").and_then(Value::as_str) {
        let re = DETAIL_RE.get_or_init(|| Regex::new(r"(?i)\bIssue\s+#(\d+)\b").expect("re"));
        if let Some(n) = re
            .captures(detail)
            .and_then(|c| c.get(1))
            .and_then(|m| m.as_str().parse::<u64>().ok())
            .filter(|&n| n > 0)
        {
            return Some(n);
        }
    }
    None
}

fn earliest_at(list: &[Option<&str>]) -> Option<String> {
    list.iter()
        .flatten()
        .filter_map(|s| parse_timestamp_ms(s))
        .min()
        .map(utc_ms_to_iso)
}

#[derive(Debug, Clone)]
pub struct MergedPrCandidate {
    pub pr: u64,
    pub issue: Option<u64>,
    pub issues: Vec<u64>,
    pub outcome: String,
    pub merge_commit: Option<String>,
    pub merged_at: Option<String>,
    pub title: Option<String>,
}

/// Build deduplicated merged-PR regression candidates per target repo across auto, observe, and
/// stopped runs, backfilling `mergedAt`/`mergeCommit`/`title` across shared-PR runs (`#3530`).
pub fn build_merged_regression_candidates(
    target_repos: &[String],
    runs: &[Value],
    pr_states: &[Value],
    pr_meta_by_key: &BTreeMap<String, PrMeta>,
    since_ms: i64,
    until_ms: i64,
) -> BTreeMap<String, BTreeMap<u64, MergedPrCandidate>> {
    let mut pr_state_by_key: BTreeMap<String, &Value> = BTreeMap::new();
    for st in pr_states {
        if let (Some(r), Some(p)) = (
            st.get("repo").and_then(Value::as_str),
            positive_u64(st.get("pr")),
        ) {
            pr_state_by_key.insert(format!("{}#{p}", r.to_ascii_lowercase()), st);
        }
    }
    let mut by_repo: BTreeMap<String, BTreeMap<u64, MergedPrCandidate>> = target_repos
        .iter()
        .map(|r| (r.to_ascii_lowercase(), BTreeMap::new()))
        .collect();

    for run in runs {
        let Some(repo) = run.get("repo").and_then(Value::as_str) else {
            continue;
        };
        let Some(pr) = positive_u64(run.get("pr")) else {
            continue;
        };
        let lower = repo.to_ascii_lowercase();
        let Some(bucket) = by_repo.get_mut(&lower) else {
            continue;
        };
        let key = format!("{lower}#{pr}");
        let state = pr_state_by_key.get(&key).copied();
        let meta = pr_meta_by_key.get(&key);

        let merged_at_iso = state
            .and_then(|s| s.get("mergedAt").and_then(Value::as_str))
            .map(String::from)
            .or_else(|| meta.and_then(|m| m.merged_at.clone()))
            .or_else(|| {
                run.get("mergedAt").and_then(|v| {
                    v.as_str()
                        .map(String::from)
                        .or_else(|| v.as_i64().map(utc_ms_to_iso))
                })
            });
        let merged_at_ms = merged_at_iso.as_deref().and_then(parse_timestamp_ms);
        if !is_run_in_bounds(run, since_ms, until_ms, merged_at_ms) {
            continue;
        }
        let is_merged = if let Some(st) = state {
            st.get("merged").and_then(Value::as_bool) == Some(true)
        } else {
            run.get("status").and_then(Value::as_str) == Some("merged")
                || run.get("prMerged").and_then(Value::as_bool) == Some(true)
                || merged_at_ms.is_some()
        };
        if !is_merged {
            continue;
        }
        if merged_at_ms.is_some_and(|m| m > until_ms) {
            continue;
        }
        let mut issues = Vec::new();
        if let Some(i) = positive_u64(run.get("issue")) {
            issues.push(i);
        }
        if let Some(arr) = run.get("issues").and_then(Value::as_array) {
            for item in arr {
                if let Some(i) = positive_u64(Some(item)) {
                    if !issues.contains(&i) {
                        issues.push(i);
                    }
                }
            }
        }
        let outcome = run
            .get("status")
            .or_else(|| run.get("outcome"))
            .and_then(Value::as_str)
            .unwrap_or("ended")
            .to_string();

        if let Some(prev) = bucket.get_mut(&pr) {
            for i in issues {
                if !prev.issues.contains(&i) {
                    prev.issues.push(i);
                }
            }
            if prev.issue.is_none() {
                prev.issue = prev.issues.first().copied();
            }
            if prev.merged_at.is_none() && merged_at_iso.is_some() {
                prev.merged_at = merged_at_iso;
            }
            if prev.merge_commit.is_none() {
                prev.merge_commit = meta.and_then(|m| m.merge_commit.clone());
            }
            if prev.title.is_none() {
                prev.title = meta.and_then(|m| m.title.clone());
            }
        } else {
            bucket.insert(
                pr,
                MergedPrCandidate {
                    pr,
                    issue: issues.first().copied(),
                    issues,
                    outcome,
                    merge_commit: meta.and_then(|m| m.merge_commit.clone()),
                    merged_at: merged_at_iso,
                    title: meta.and_then(|m| m.title.clone()),
                },
            );
        }
    }
    by_repo
}

struct MergedRegressionScanCtx<'a> {
    target_repos: &'a [String],
    runs: &'a [Value],
    pr_states: &'a [Value],
    pr_meta_by_key: &'a BTreeMap<String, PrMeta>,
    reopened_events_by_issue: &'a BTreeMap<String, Vec<GraphqlReopenEvent>>,
    core_dirs: &'a BTreeMap<String, PathBuf>,
    now_ms: i64,
    since_ms: i64,
    until_ms: i64,
    cwd: &'a Path,
    env: &'a BTreeMap<String, String>,
}

/// Reuse the shared `regression_scan_with_options` engine across active merged PRs
/// (auto, observe, and stopped) and combine with GraphQL `REOPENED_EVENT` signals.
fn scan_merged_regressions(ctx: &MergedRegressionScanCtx<'_>) -> (Vec<Value>, bool) {
    let candidates_by_repo = build_merged_regression_candidates(
        ctx.target_repos,
        ctx.runs,
        ctx.pr_states,
        ctx.pr_meta_by_key,
        ctx.since_ms,
        ctx.until_ms,
    );

    let graphql_reopens_for =
        |repo: &str, lower: &str, cand: Option<&MergedPrCandidate>| -> Vec<Value> {
            let Some(c) = cand else {
                return Vec::new();
            };
            if ctx.reopened_events_by_issue.is_empty() {
                return Vec::new();
            }
            let Some(merged_ms) = c.merged_at.as_deref().and_then(parse_timestamp_ms) else {
                return Vec::new();
            };
            let mut found = Vec::new();
            for &iss in &c.issues {
                if let Some(events) = ctx.reopened_events_by_issue.get(&format!("{lower}#{iss}")) {
                    for ev in events {
                        if let Some(at_ms) = parse_timestamp_ms(&ev.at) {
                            if at_ms > merged_ms && at_ms <= ctx.until_ms {
                                found.push(json!({
                                    "kind": "reopened",
                                    "level": "proven",
                                    "at": ev.at,
                                    "url": format!("https://github.com/{repo}/issues/{iss}"),
                                }));
                            }
                        }
                    }
                }
            }
            found
        };

    let mut regressions = Vec::new();
    let mut complete = true;

    for repo in ctx.target_repos {
        let lower = repo.to_ascii_lowercase();
        let Some(repo_map) = candidates_by_repo.get(&lower) else {
            continue;
        };
        if repo_map.is_empty() {
            continue;
        }
        let cand_values: Vec<Value> = repo_map
            .values()
            .map(|c| {
                let mut obj = serde_json::Map::new();
                obj.insert("pr".to_string(), json!(c.pr));
                obj.insert("issue".to_string(), json!(c.issue));
                obj.insert("issues".to_string(), json!(c.issues));
                obj.insert("outcome".to_string(), json!(c.outcome));
                if let Some(ref mc) = c.merge_commit {
                    obj.insert("mergeCommit".to_string(), json!(mc));
                }
                if let Some(ref ma) = c.merged_at {
                    obj.insert("mergedAt".to_string(), json!(ma));
                }
                if let Some(ref t) = c.title {
                    obj.insert("title".to_string(), json!(t));
                }
                Value::Object(obj)
            })
            .collect();
        let pr_list: Vec<u64> = repo_map.keys().copied().collect();
        let mut seen_prs = BTreeSet::new();

        let scan_res = regression_scan_with_options(
            &RegressionScanRequest {
                root: ctx.core_dirs.get(&lower).cloned(),
                repo: repo.clone(),
                candidates: cand_values,
                include_ci: false,
                max_requests: (pr_list.len() * 3 + 20).max(100),
                now_ms: ctx.now_ms,
                env: ctx.env.clone(),
                cwd: ctx.cwd.to_path_buf(),
            },
            &RegressionScanOptions {
                prs: Some(pr_list),
                bounded_pulls: true,
            },
        );

        match scan_res {
            Ok(scan) => {
                if scan.get("complete").and_then(Value::as_bool) == Some(false) {
                    complete = false;
                }
                if let Some(merges) = scan.get("merges").and_then(Value::as_array) {
                    for merge in merges {
                        let Some(m_pr) = positive_u64(merge.get("pr")) else {
                            continue;
                        };
                        seen_prs.insert(m_pr);
                        let cand = repo_map.get(&m_pr);
                        let raw_signals = merge
                            .get("signals")
                            .and_then(Value::as_array)
                            .map(Vec::as_slice)
                            .unwrap_or(&[]);
                        let gql_reopens = graphql_reopens_for(repo, &lower, cand);
                        let mut reopened_signals: Vec<Value> = raw_signals
                            .iter()
                            .filter(|s| {
                                s.get("kind").and_then(Value::as_str) == Some("reopened")
                                    && matches!(
                                        s.get("level").and_then(Value::as_str),
                                        Some("proven") | None
                                    )
                            })
                            .cloned()
                            .collect();
                        reopened_signals.extend(gql_reopens);
                        let reverted_signals: Vec<Value> = raw_signals
                            .iter()
                            .filter(|s| {
                                s.get("kind").and_then(Value::as_str) == Some("revert")
                                    && s.get("level").and_then(Value::as_str) == Some("proven")
                            })
                            .cloned()
                            .collect();
                        let reference_signals: Vec<Value> = raw_signals
                            .iter()
                            .filter(|s| {
                                s.get("kind").and_then(Value::as_str) == Some("reference")
                                    && s.get("level").and_then(Value::as_str) == Some("proven")
                            })
                            .cloned()
                            .collect();

                        let reopened = !reopened_signals.is_empty();
                        let reverted = !reverted_signals.is_empty();
                        let mut reg_issues = BTreeSet::new();
                        for sig in &reference_signals {
                            if let Some(num) = extract_issue_number_from_signal(sig) {
                                reg_issues.insert(num);
                            }
                        }
                        if reopened || reverted || !reg_issues.is_empty() {
                            let cand_issues = cand.map(|c| c.issues.clone()).unwrap_or_default();
                            let m_issue = positive_u64(merge.get("issue"))
                                .or_else(|| cand_issues.first().copied());
                            let issues_vec = if !cand_issues.is_empty() {
                                cand_issues
                            } else if let Some(i) = m_issue {
                                vec![i]
                            } else {
                                Vec::new()
                            };
                            let mut norm_signals = Vec::new();
                            for s in reopened_signals
                                .iter()
                                .chain(reverted_signals.iter())
                                .chain(reference_signals.iter())
                            {
                                let at = s
                                    .get("at")
                                    .and_then(Value::as_str)
                                    .and_then(parse_timestamp_ms)
                                    .map(utc_ms_to_iso);
                                norm_signals.push(json!({
                                    "kind": s.get("kind").and_then(Value::as_str).unwrap_or(""),
                                    "level": s.get("level").and_then(Value::as_str).unwrap_or("proven"),
                                    "at": at,
                                    "url": s.get("url").and_then(Value::as_str),
                                }));
                            }
                            let ro_ats: Vec<Option<&str>> = reopened_signals
                                .iter()
                                .map(|s| s.get("at").and_then(Value::as_str))
                                .collect();
                            let rv_ats: Vec<Option<&str>> = reverted_signals
                                .iter()
                                .map(|s| s.get("at").and_then(Value::as_str))
                                .collect();
                            let ri_ats: Vec<Option<&str>> = reference_signals
                                .iter()
                                .map(|s| s.get("at").and_then(Value::as_str))
                                .collect();
                            let reopened_at = earliest_at(&ro_ats);
                            let reverted_at = earliest_at(&rv_ats);
                            let regression_issue_at = earliest_at(&ri_ats);
                            let detected_at = earliest_at(&[
                                reopened_at.as_deref(),
                                reverted_at.as_deref(),
                                regression_issue_at.as_deref(),
                            ]);
                            let mut entry = json!({
                                "repo": repo,
                                "pr": m_pr,
                                "issue": m_issue,
                                "issues": issues_vec,
                                "reopened": reopened,
                                "reverted": reverted,
                                "regressionIssues": reg_issues.into_iter().collect::<Vec<_>>(),
                            });
                            if let Some(ref v) = reopened_at {
                                entry["reopenedAt"] = json!(v);
                            }
                            if let Some(ref v) = reverted_at {
                                entry["revertedAt"] = json!(v);
                            }
                            if let Some(ref v) = regression_issue_at {
                                entry["regressionIssueAt"] = json!(v);
                            }
                            if let Some(ref v) = detected_at {
                                entry["detectedAt"] = json!(v);
                            }
                            if !norm_signals.is_empty() {
                                entry["signals"] = json!(norm_signals);
                            }
                            regressions.push(entry);
                        }
                    }
                }
            }
            Err(_) => {
                complete = false;
            }
        }

        // Preserve GraphQL REOPENED_EVENT signals for any merged candidate not returned by REST scan.
        for cand in repo_map.values() {
            if seen_prs.contains(&cand.pr) {
                continue;
            }
            let gql_reopens = graphql_reopens_for(repo, &lower, Some(cand));
            if gql_reopens.is_empty() {
                continue;
            }
            let ro_ats: Vec<Option<&str>> = gql_reopens
                .iter()
                .map(|s| s.get("at").and_then(Value::as_str))
                .collect();
            let reopened_at = earliest_at(&ro_ats);
            let mut entry = json!({
                "repo": repo,
                "pr": cand.pr,
                "issue": cand.issue.or_else(|| cand.issues.first().copied()),
                "issues": cand.issues,
                "reopened": true,
                "reverted": false,
                "regressionIssues": [],
                "signals": gql_reopens,
            });
            if let Some(ref v) = reopened_at {
                entry["reopenedAt"] = json!(v);
                entry["detectedAt"] = json!(v);
            }
            regressions.push(entry);
        }
    }

    (regressions, complete)
}

#[derive(Debug, Clone)]
pub struct MetricsCommandOutput {
    pub exit_code: i32,
    pub stdout: String,
    pub stderr: String,
}

/// Execute `pdd metrics [stages|skills|full|on|off] [flags]`.
pub fn run_metrics(
    argv: &[String],
    cwd: &Path,
    state_dir: Option<&Path>,
    env: &BTreeMap<String, String>,
    now_override: Option<i64>,
    offline: bool,
) -> MetricsCommandOutput {
    if crate::metrics::universal::has_universal_metrics_flags(argv) {
        let mut uni_argv = argv.to_vec();
        if offline && !uni_argv.iter().any(|a| a == "--offline") {
            uni_argv.push("--offline".to_string());
        }
        let u = crate::metrics::universal::run_universal_metrics(
            &uni_argv,
            cwd,
            state_dir,
            env,
            now_override,
        );
        return MetricsCommandOutput {
            exit_code: u.exit_code,
            stdout: u.stdout,
            stderr: u.stderr,
        };
    }
    let parsed = match parse_metrics_argv(argv) {
        Ok(p) => p,
        Err(msg) => {
            return MetricsCommandOutput {
                exit_code: 2,
                stdout: String::new(),
                stderr: format!("{msg}\n"),
            };
        }
    };
    let now_ms = now_override.unwrap_or_else(now_utc_ms);

    let validated_repo = match parsed.repo.as_deref() {
        Some(rf) => match validate_repo_name(rf) {
            Ok(valid) => Some(valid),
            Err(msg) => {
                return MetricsCommandOutput {
                    exit_code: 2,
                    stdout: String::new(),
                    stderr: format!("{msg}\n"),
                };
            }
        },
        None => None,
    };

    // Handle `pdd metrics on` / `pdd metrics off`
    if let Some(ref sc) = parsed.subcommand {
        if sc == "on" || sc == "off" {
            let updated = match set_autopilot_metrics_recording(
                sc,
                validated_repo.as_deref(),
                state_dir,
                env,
                now_ms,
            ) {
                Ok(c) => c,
                Err(msg) => {
                    return MetricsCommandOutput {
                        exit_code: 2,
                        stdout: String::new(),
                        stderr: format!("{msg}\n"),
                    };
                }
            };
            let enabled = is_metrics_enabled(&updated, validated_repo.as_deref());
            if parsed.json_mode {
                let payload = json!({
                    "ok": true,
                    "action": sc,
                    "repo": validated_repo,
                    "enabled": enabled,
                    "globalEnabled": updated.enabled,
                    "repoOverrides": updated.repos,
                    "updatedAt": updated.updated_at,
                });
                return MetricsCommandOutput {
                    exit_code: 0,
                    stdout: format!(
                        "{}\n",
                        serde_json::to_string_pretty(&payload).unwrap_or_default()
                    ),
                    stderr: String::new(),
                };
            }
            let target = validated_repo
                .as_deref()
                .map(|r| format!(" for {r}"))
                .unwrap_or_default();
            let msg = if sc == "on" {
                format!("Autopilot metrics recording is ON{target}.\n")
            } else {
                format!(
                    "Autopilot metrics recording is OFF{target} (existing history preserved).\n"
                )
            };
            return MetricsCommandOutput {
                exit_code: 0,
                stdout: msg,
                stderr: String::new(),
            };
        }
    }

    let resolved_tz = parsed
        .timezone
        .clone()
        .or_else(|| parsed.standup.then(|| DEFAULT_STANDUP_TIMEZONE.to_string()));
    let (since_iso, since_ms, until_ms) = compute_window_bounds(
        now_ms,
        parsed.date.as_deref(),
        parsed.standup,
        resolved_tz.as_deref(),
    );
    let state = read_autopilot_metrics_state(state_dir, env, Some(since_ms));

    // In unified rollups, exclude repos explicitly turned off via `pdd metrics off --repo`
    // from GitHub queries and regression scans too (#3530).
    let target_repos: Vec<String> = if let Some(ref vr) = validated_repo {
        vec![vr.clone()]
    } else {
        state
            .repos
            .iter()
            .filter(|r| state.config.repos.get(&r.to_ascii_lowercase()) != Some(&false))
            .cloned()
            .collect()
    };

    let (
        open_issues,
        open_issue_numbers,
        closed_issues,
        pr_states,
        regressions,
        regressions_complete,
        reopened_events,
    ) = if offline {
        (
            None,
            BTreeMap::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            target_repos.is_empty(),
            Vec::new(),
        )
    } else {
        let prs_by_repo =
            collect_active_prs_by_repo(&state.runs, &target_repos, since_ms, until_ms);
        let batch = query_github_metrics_batch(&target_repos, &prs_by_repo, &since_iso, cwd, env);
        let (regs, reg_complete) = if batch.online && !target_repos.is_empty() {
            scan_merged_regressions(&MergedRegressionScanCtx {
                target_repos: &target_repos,
                runs: &state.runs,
                pr_states: &batch.pr_states,
                pr_meta_by_key: &batch.pr_meta_by_key,
                reopened_events_by_issue: &batch.reopened_events_by_issue,
                core_dirs: &state.core_dirs,
                now_ms,
                since_ms,
                until_ms,
                cwd,
                env,
            })
        } else if !batch.online && !target_repos.is_empty() {
            (Vec::new(), false)
        } else {
            (Vec::new(), true)
        };

        let mut re_list = Vec::new();
        for (key, list) in &batch.reopened_events_by_issue {
            let Some((repo_low, num_str)) = key.rsplit_once('#') else {
                continue;
            };
            let Ok(issue_num) = num_str.parse::<u64>() else {
                continue;
            };
            if issue_num == 0 {
                continue;
            }
            let repo_name = target_repos
                .iter()
                .find(|r| r.eq_ignore_ascii_case(repo_low))
                .cloned()
                .unwrap_or_else(|| repo_low.to_string());
            for ev in list {
                re_list.push(json!({
                    "repo": repo_name,
                    "issue": issue_num,
                    "reopenedAt": ev.at,
                }));
            }
        }
        (
            batch.open_counts,
            batch.open_nums,
            batch.closed,
            batch.pr_states,
            regs,
            reg_complete,
            re_list,
        )
    };

    let allowed_repos: BTreeSet<String> = target_repos
        .iter()
        .map(|r| r.to_ascii_lowercase())
        .collect();
    let is_historical_date = parsed.date.is_some();
    let scoped_incidents: Vec<Value> = state
        .local_incidents
        .iter()
        .filter(|inc| {
            if !inc.is_object() {
                return false;
            }
            let repo_match = match inc.get("repo").and_then(Value::as_str) {
                Some(r) if !r.trim().is_empty() => {
                    allowed_repos.contains(&r.trim().to_ascii_lowercase())
                }
                _ => validated_repo.is_none() && !target_repos.is_empty(),
            };
            if !repo_match {
                return false;
            }
            let at_ms = parse_val_ms(inc.get("at").or_else(|| inc.get("ts")));
            match at_ms {
                Some(t) => t >= since_ms && t <= until_ms,
                None => !is_historical_date,
            }
        })
        .cloned()
        .collect();

    let investigation = if !scoped_incidents.is_empty() {
        let (known_fps, _) = load_investigation_ledger(&state.root);
        let inv_repo = validated_repo
            .as_deref()
            .or_else(|| (target_repos.len() == 1).then(|| target_repos[0].as_str()));
        let (inv_report, _) = build_standup_investigation_summary(
            &scoped_incidents,
            inv_repo,
            parsed.date.as_deref(),
            resolved_tz.as_deref(),
            now_ms,
            &known_fps,
            &[],
        );
        let unique = inv_report
            .pointer("/summary/uniqueFindings")
            .and_then(Value::as_u64)
            .unwrap_or(0);
        if unique > 0 {
            Some(inv_report)
        } else {
            None
        }
    } else {
        None
    };

    let view = parsed
        .subcommand
        .clone()
        .unwrap_or_else(|| "overview".to_string());
    let report = match calculate_autopilot_metrics(&MetricsCalculationInput {
        view: view.clone(),
        standup: parsed.standup,
        by_repo: parsed.repos_breakdown,
        timezone: resolved_tz,
        date: parsed.date.clone(),
        repo_filter: validated_repo.clone(),
        now_ms,
        recording: state.config,
        repos: if validated_repo.is_some() {
            target_repos
        } else {
            state.repos
        },
        runs: state.runs,
        open_issues,
        open_issue_numbers,
        closed_issues,
        pr_states,
        regressions,
        regressions_complete,
        flake_entries: state.flake_entries,
        reopened_events,
        investigation,
    }) {
        Ok(r) => r,
        Err(msg) => {
            return MetricsCommandOutput {
                exit_code: 2,
                stdout: String::new(),
                stderr: format!("{msg}\n"),
            };
        }
    };

    if parsed.json_mode {
        return MetricsCommandOutput {
            exit_code: 0,
            stdout: format!(
                "{}\n",
                serde_json::to_string_pretty(&report).unwrap_or_default()
            ),
            stderr: String::new(),
        };
    }
    if parsed.html_mode {
        let html = render_metrics_html(&report);
        let out_path = match parsed.file {
            Some(ref f) => {
                let p = PathBuf::from(f);
                if p.is_absolute() {
                    p
                } else {
                    cwd.join(p)
                }
            }
            None => state.root.join("metrics/report.html"),
        };
        if let Err(err) = write_atomic_private(&out_path, html.as_bytes(), 0o700, 0o600) {
            return MetricsCommandOutput {
                exit_code: 1,
                stdout: String::new(),
                stderr: format!("Could not write HTML metrics report: {err}\n"),
            };
        }
        return MetricsCommandOutput {
            exit_code: 0,
            stdout: format!("Metrics HTML report written to {}\n", out_path.display()),
            stderr: String::new(),
        };
    }

    let text = format_metrics_text(&report, Some(&view));
    MetricsCommandOutput {
        exit_code: 0,
        stdout: format!("{text}\n"),
        stderr: String::new(),
    }
}

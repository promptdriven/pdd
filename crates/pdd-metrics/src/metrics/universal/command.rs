// Prompt: prompts/cli/metrics-command.prompt.md

//! CLI parsing, `machine.json` + `WORKFLOW.md` config loading, GitHub GraphQL/REST
//! fetching, local ledger loading, and `run_universal_metrics` entry point.

use super::format::{
    format_universal_metrics_markdown_with_options, format_universal_metrics_text_with_options,
};
use super::model::{
    calculate_universal_metrics_report_with_scope, UniversalIssueInput, UniversalMetricsReport,
    UniversalPrInput, UniversalRepoInput,
};
use super::window::{
    parse_day_start, parse_group_by, parse_positive_int_option, parse_scope, resolve_time_window,
    validate_universal_timezone, MetricsInputError, TimeWindowRequest,
};
use crate::core::tz::{now_utc_ms, parse_timestamp_ms};
use pdd_infra::fs_safe::{resolve_pdd_state_base, short_hash};
use pdd_infra::git::git_exec;
use pdd_infra::github::{github_origin_repository, github_reply, validate_repo_name};
use pdd_infra::subprocess::run_direct_command;
use regex::Regex;
use serde_json::{json, Value};
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

const MAX_PR_PAGES: usize = 15;
const MAX_ISSUE_PAGES: usize = 20;
const MAX_COMMIT_PAGES: usize = 5;

const PR_FIELDS: &str = r#"number title state headRefName createdAt updatedAt mergedAt closedAt url body
  mergeCommit { oid }
  labels(first: 20) { nodes { name } }
  closingIssuesReferences(first: 10) {
    nodes {
      number state
      timelineItems(last: 10, itemTypes: [REOPENED_EVENT]) {
        nodes { ... on ReopenedEvent { createdAt } }
      }
    }
  }"#;

fn repo_initial_query() -> String {
    format!(
        r#"query($owner: String!, $repo: String!, $since: DateTime!) {{
  repository(owner: $owner, name: $repo) {{
    issues(states: OPEN, first: 100, orderBy: {{ field: CREATED_AT, direction: DESC }}) {{
      totalCount
      pageInfo {{ hasNextPage endCursor }}
      nodes {{ number state createdAt closedAt }}
    }}
    closedIssues: issues(states: CLOSED, filterBy: {{ since: $since }}, first: 100, orderBy: {{ field: UPDATED_AT, direction: DESC }}) {{
      pageInfo {{ hasNextPage endCursor }}
      nodes {{ number state createdAt closedAt }}
    }}
    pullRequests(first: 100, orderBy: {{ field: UPDATED_AT, direction: DESC }}) {{
      pageInfo {{ hasNextPage endCursor }}
      nodes {{ {PR_FIELDS} }}
    }}
  }}
}}"#
    )
}

fn repo_prs_page_query() -> String {
    format!(
        r#"query($owner: String!, $repo: String!, $cursor: String) {{
  repository(owner: $owner, name: $repo) {{
    pullRequests(first: 100, after: $cursor, orderBy: {{ field: UPDATED_AT, direction: DESC }}) {{
      pageInfo {{ hasNextPage endCursor }}
      nodes {{ {PR_FIELDS} }}
    }}
  }}
}}"#
    )
}

const REPO_OPEN_ISSUES_PAGE_QUERY: &str = r#"query($owner: String!, $repo: String!, $cursor: String!) {
  repository(owner: $owner, name: $repo) {
    issues(states: OPEN, first: 100, after: $cursor, orderBy: { field: CREATED_AT, direction: DESC }) {
      pageInfo { hasNextPage endCursor }
      nodes { number state createdAt closedAt }
    }
  }
}"#;

const REPO_CLOSED_ISSUES_PAGE_QUERY: &str = r#"query($owner: String!, $repo: String!, $since: DateTime!, $cursor: String!) {
  repository(owner: $owner, name: $repo) {
    closedIssues: issues(states: CLOSED, filterBy: { since: $since }, first: 100, after: $cursor, orderBy: { field: UPDATED_AT, direction: DESC }) {
      pageInfo { hasNextPage endCursor }
      nodes { number state createdAt closedAt }
    }
  }
}"#;

fn window_spec_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)^(?:today|yesterday|([1-9]\d{0,3})([hdw]))$").expect("re"))
}

fn validate_window_spec(raw: &str, label: &str) -> Result<String, MetricsInputError> {
    let clean = raw.trim();
    let Some(cap) = window_spec_re().captures(clean) else {
        return Err(MetricsInputError::new(
            "invalid_machine_config",
            format!("Invalid {label} \"{clean}\". Use today, yesterday, <N>h, <N>d, or <N>w."),
        ));
    };
    if let (Some(nm), Some(um)) = (cap.get(1), cap.get(2)) {
        let n: i64 = nm.as_str().parse().unwrap_or(0);
        let max = match um.as_str().to_ascii_lowercase().as_str() {
            "h" => 8760,
            "d" => 365,
            _ => 52,
        };
        if !(1..=max).contains(&n) {
            return Err(MetricsInputError::new(
                "invalid_machine_config",
                format!("Invalid {label} \"{clean}\" (out of range)."),
            ));
        }
    }
    Ok(clean.to_string())
}

#[derive(Debug, Clone, Default)]
pub struct MachineMetricsConfig {
    pub timezone: Option<String>,
    pub day_start: Option<String>,
    pub window: Option<String>,
    pub days: Option<String>,
    pub weeks: Option<String>,
    pub by: Option<String>,
    pub scope: Option<String>,
    pub repos: Vec<String>,
}

pub fn resolve_machine_metrics_config_path(env: &BTreeMap<String, String>) -> PathBuf {
    if let Some(p) = env
        .get("PDD_MACHINE_CONFIG")
        .map(String::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        return PathBuf::from(p);
    }
    if let Some(xdg) = env
        .get("XDG_CONFIG_HOME")
        .map(String::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        return PathBuf::from(xdg).join("pdd").join("machine.json");
    }
    let home = env
        .get("HOME")
        .map(String::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .or_else(dirs::home_dir)
        .unwrap_or_else(|| PathBuf::from("/tmp"));
    home.join(".config").join("pdd").join("machine.json")
}

pub fn load_machine_metrics_config(
    env: &BTreeMap<String, String>,
    path_override: Option<&Path>,
) -> Result<MachineMetricsConfig, MetricsInputError> {
    let cfg_path = path_override
        .map(Path::to_path_buf)
        .unwrap_or_else(|| resolve_machine_metrics_config_path(env));
    let Ok(meta) = fs::symlink_metadata(&cfg_path) else {
        return Ok(MachineMetricsConfig::default());
    };
    if !meta.file_type().is_file() || meta.file_type().is_symlink() {
        return Ok(MachineMetricsConfig::default());
    }
    let raw_str = fs::read_to_string(&cfg_path).map_err(|e| {
        MetricsInputError::new(
            "invalid_machine_config",
            format!("Could not read {}: {e}", cfg_path.display()),
        )
    })?;
    let parsed: Value = serde_json::from_str(&raw_str).map_err(|e| {
        MetricsInputError::new(
            "invalid_machine_config",
            format!("Invalid JSON in {}: {e}", cfg_path.display()),
        )
    })?;
    let Some(top) = parsed.as_object() else {
        return Ok(MachineMetricsConfig::default());
    };
    let Some(mval) = top.get("metrics") else {
        return Ok(MachineMetricsConfig::default());
    };
    if mval.is_null() {
        return Ok(MachineMetricsConfig::default());
    }
    let Some(mobj) = mval.as_object() else {
        return Err(MetricsInputError::new(
            "invalid_machine_config",
            format!("\"metrics\" in {} must be an object.", cfg_path.display()),
        ));
    };
    for k in mobj.keys() {
        if !matches!(
            k.as_str(),
            "timezone" | "day_start" | "window" | "days" | "weeks" | "by" | "scope" | "repos"
        ) {
            return Err(MetricsInputError::new(
                "invalid_machine_config",
                format!(
                    "Unknown metrics config key \"{k}\" in {}.",
                    cfg_path.display()
                ),
            ));
        }
    }
    let mut cfg = MachineMetricsConfig::default();
    if let Some(v) = mobj.get("timezone").filter(|v| !v.is_null()) {
        let s = v.as_str().ok_or_else(|| {
            MetricsInputError::new(
                "invalid_machine_config",
                "metrics.timezone must be a string.",
            )
        })?;
        if !s.is_empty() {
            cfg.timezone = Some(validate_universal_timezone(s)?);
        }
    }
    if let Some(v) = mobj.get("day_start").filter(|v| !v.is_null()) {
        let s = v.as_str().ok_or_else(|| {
            MetricsInputError::new("invalid_machine_config", "metrics.day_start must be HH:MM.")
        })?;
        if !s.is_empty() {
            cfg.day_start = Some(parse_day_start(s)?.text);
        }
    }
    if let Some(v) = mobj.get("window").filter(|v| !v.is_null()) {
        let s = v.as_str().ok_or_else(|| {
            MetricsInputError::new("invalid_machine_config", "metrics.window must be a string.")
        })?;
        if !s.is_empty() {
            cfg.window = Some(validate_window_spec(s, "metrics.window")?);
        }
    }
    if let Some(v) = mobj.get("days").filter(|v| !v.is_null()) {
        let s = value_to_int_str(v, "metrics.days")?;
        if !s.is_empty() {
            let n =
                parse_positive_int_option(&s, "metrics.days", 1, 365, "invalid_machine_config")?;
            cfg.days = Some(n.to_string());
        }
    }
    if let Some(v) = mobj.get("weeks").filter(|v| !v.is_null()) {
        let s = value_to_int_str(v, "metrics.weeks")?;
        if !s.is_empty() {
            let n =
                parse_positive_int_option(&s, "metrics.weeks", 1, 52, "invalid_machine_config")?;
            cfg.weeks = Some(n.to_string());
        }
    }
    let range_cnt = usize::from(cfg.window.is_some())
        + usize::from(cfg.days.is_some())
        + usize::from(cfg.weeks.is_some());
    if range_cnt > 1 {
        return Err(MetricsInputError::new(
            "invalid_machine_config",
            format!(
                "Choose only one of metrics.window, metrics.days, or metrics.weeks in {}.",
                cfg_path.display()
            ),
        ));
    }
    if let Some(v) = mobj.get("by").filter(|v| !v.is_null()) {
        let s = v.as_str().ok_or_else(|| {
            MetricsInputError::new("invalid_machine_config", "metrics.by must be day or week.")
        })?;
        if !s.is_empty() {
            cfg.by = Some(parse_group_by(s)?);
        }
    }
    if let Some(v) = mobj.get("scope").filter(|v| !v.is_null()) {
        let s = v.as_str().ok_or_else(|| {
            MetricsInputError::new(
                "invalid_machine_config",
                "metrics.scope must be autopilot or all.",
            )
        })?;
        if !s.is_empty() {
            cfg.scope = Some(parse_scope(s)?);
        }
    }
    if let Some(v) = mobj.get("repos").filter(|v| !v.is_null()) {
        let arr = v.as_array().ok_or_else(|| {
            MetricsInputError::new(
                "invalid_machine_config",
                format!(
                    "\"metrics.repos\" in {} must be an array of OWNER/REPO strings.",
                    cfg_path.display()
                ),
            )
        })?;
        let mut seen = HashSet::new();
        for item in arr {
            let raw = item.as_str().ok_or_else(|| {
                MetricsInputError::new(
                    "invalid_machine_config",
                    format!(
                        "\"metrics.repos\" in {} must be an array of OWNER/REPO strings.",
                        cfg_path.display()
                    ),
                )
            })?;
            let valid =
                validate_repo_name(raw).map_err(|e| MetricsInputError::new("invalid_repo", e))?;
            if seen.insert(valid.to_ascii_lowercase()) {
                cfg.repos.push(valid);
            }
        }
    }
    Ok(cfg)
}

fn value_to_int_str(v: &Value, field: &str) -> Result<String, MetricsInputError> {
    if let Some(n) = v.as_i64() {
        return Ok(n.to_string());
    }
    if let Some(s) = v.as_str() {
        return Ok(s.trim().to_string());
    }
    Err(MetricsInputError::new(
        "invalid_machine_config",
        format!("Invalid {field}."),
    ))
}

#[derive(Debug, Clone, Default)]
struct WorkflowMetricsDefaults {
    label: Option<String>,
    metrics: MachineMetricsConfig,
}

fn unquote_yaml_scalar(s: &str) -> String {
    let t = s.trim();
    let stripped = if (t.starts_with('"') && t.ends_with('"') && t.len() >= 2)
        || (t.starts_with('\'') && t.ends_with('\'') && t.len() >= 2)
    {
        &t[1..t.len() - 1]
    } else {
        t
    };
    stripped.trim().to_string()
}

fn load_workflow_metrics_defaults(cwd: &Path) -> WorkflowMetricsDefaults {
    let mut out = WorkflowMetricsDefaults::default();
    let base_branch = {
        let sym = git_exec(
            cwd,
            &["symbolic-ref", "--short", "refs/remotes/origin/HEAD"],
        );
        if sym.ok() {
            let s = sym.stdout_utf8().trim().to_string();
            s.strip_prefix("origin/").unwrap_or(&s).to_string()
        } else if git_exec(cwd, &["rev-parse", "--verify", "origin/main"]).ok() {
            "main".to_string()
        } else if git_exec(cwd, &["rev-parse", "--verify", "origin/master"]).ok() {
            "master".to_string()
        } else {
            return out;
        }
    };
    let show = git_exec(cwd, &["show", &format!("origin/{base_branch}:WORKFLOW.md")]);
    if !show.ok() {
        return out;
    }
    let content = show.stdout_utf8();
    let norm = content.replace("\r\n", "\n");
    let mut lines = norm.lines();
    if lines.next().map(str::trim) != Some("---") {
        return out;
    }
    let mut in_metrics = false;
    let mut metrics_indent: Option<usize> = None;
    for line in lines {
        if line.trim() == "---" {
            break;
        }
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        let indent = line.len() - line.trim_start_matches(' ').len();
        if indent == 0 {
            in_metrics = false;
            metrics_indent = None;
            if let Some((k, v)) = trimmed.split_once(':') {
                let key = k.trim();
                let val = unquote_yaml_scalar(v.split('#').next().unwrap_or(""));
                if key == "label" && !val.is_empty() {
                    out.label = Some(val);
                } else if key == "metrics" {
                    in_metrics = true;
                }
            }
            continue;
        }
        if in_metrics {
            let expected = *metrics_indent.get_or_insert(indent);
            if indent < expected {
                in_metrics = false;
                continue;
            }
            if indent == expected {
                if let Some((k, v)) = trimmed.split_once(':') {
                    let key = k.trim();
                    let val = unquote_yaml_scalar(v.split('#').next().unwrap_or(""));
                    if val.is_empty() {
                        continue;
                    }
                    match key {
                        "timezone" => out.metrics.timezone = Some(val),
                        "day_start" => out.metrics.day_start = Some(val),
                        "window" => out.metrics.window = Some(val),
                        "days" => out.metrics.days = Some(val),
                        "weeks" => out.metrics.weeks = Some(val),
                        "by" => out.metrics.by = Some(val),
                        "scope" => out.metrics.scope = Some(val),
                        _ => {}
                    }
                }
            }
        }
    }
    out
}

fn detect_system_timezone(env: &BTreeMap<String, String>) -> String {
    if let Some(tz) = env
        .get("TZ")
        .map(String::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        if validate_universal_timezone(tz).is_ok() {
            return tz.to_string();
        }
    }
    if let Ok(target) = fs::read_link("/etc/localtime") {
        let s = target.to_string_lossy();
        if let Some((_, zone)) = s.split_once("zoneinfo/") {
            let clean = zone.trim_start_matches('/');
            if !clean.is_empty() && validate_universal_timezone(clean).is_ok() {
                return clean.to_string();
            }
        }
    }
    "UTC".to_string()
}

#[derive(Debug, Clone, Default)]
pub struct ParsedUniversalMetricsArgs {
    pub repos: Vec<String>,
    pub tz: Option<String>,
    pub day_start: Option<String>,
    pub days: Option<String>,
    pub weeks: Option<String>,
    pub by: Option<String>,
    pub window: Option<String>,
    pub since: Option<String>,
    pub until: Option<String>,
    pub scope: Option<String>,
    pub details: bool,
    pub json_mode: bool,
    pub markdown_mode: bool,
    pub offline: bool,
    pub runtime: bool,
}

pub fn has_universal_metrics_flags(argv: &[String]) -> bool {
    argv.iter().any(|a| {
        matches!(
            a.as_str(),
            "--tz"
                | "--day-start"
                | "--days"
                | "--weeks"
                | "--by"
                | "--window"
                | "--since"
                | "--until"
                | "--scope"
                | "--details"
                | "--markdown"
                | "--offline"
                | "--runtime"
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
            "--details" => out.details = true,
            "--runtime" => out.runtime = true,
            "--tz" | "--timezone" | "--day-start" | "--days" | "--weeks" | "--by" | "--window"
            | "--since" | "--until" | "--scope" | "--repo" => {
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
                match tok.as_str() {
                    "--tz" | "--timezone" => out.tz = Some(val.to_string()),
                    "--day-start" => out.day_start = Some(val.to_string()),
                    "--days" => out.days = Some(val.to_string()),
                    "--weeks" => out.weeks = Some(val.to_string()),
                    "--by" => out.by = Some(val.to_string()),
                    "--window" => out.window = Some(val.to_string()),
                    "--since" => out.since = Some(val.to_string()),
                    "--until" => out.until = Some(val.to_string()),
                    "--scope" => out.scope = Some(val.to_string()),
                    "--repo" => {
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
                    _ => {}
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
    resolve_pdd_state_base(env).join("autopilot")
}

fn read_local_repo_ledger(state_root: &Path, repo: &str) -> (bool, Vec<Value>) {
    let lower = repo.to_ascii_lowercase();
    let file = state_root
        .join("ledger")
        .join(format!("{}.jsonl", short_hash(&lower)));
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
                closing_issue_reopened_at: Vec::new(),
            },
        );
    }
    by_pr.into_values().collect()
}

fn issue_from_value(v: &Value) -> Option<UniversalIssueInput> {
    let obj = v.as_object()?;
    let number = obj.get("number")?.as_u64().filter(|&n| n > 0)?;
    Some(UniversalIssueInput {
        number,
        state: obj
            .get("state")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string(),
        created_at: obj
            .get("createdAt")
            .or_else(|| obj.get("created_at"))
            .and_then(Value::as_str)
            .map(String::from),
        closed_at: obj
            .get("closedAt")
            .or_else(|| obj.get("closed_at"))
            .and_then(Value::as_str)
            .map(String::from),
    })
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
    let mut closing_issue_reopened_at = Vec::new();
    if let Some(refs) = obj
        .get("closingIssuesReferences")
        .and_then(|c| c.get("nodes").or(Some(c)))
        .and_then(Value::as_array)
    {
        for iss in refs {
            if let Some(ra) = iss.get("reopenedAt").and_then(Value::as_str) {
                closing_issue_reopened_at.push(ra.to_string());
            }
            if let Some(ev_nodes) = iss
                .pointer("/timelineItems/nodes")
                .or_else(|| iss.get("reopenedEvents"))
                .and_then(Value::as_array)
            {
                for ev in ev_nodes {
                    if let Some(ts) = ev
                        .as_str()
                        .or_else(|| ev.get("createdAt").and_then(Value::as_str))
                        .or_else(|| ev.get("at").and_then(Value::as_str))
                    {
                        closing_issue_reopened_at.push(ts.to_string());
                    }
                }
            }
        }
    }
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
        closing_issue_reopened_at,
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
    issues: Option<Vec<UniversalIssueInput>>,
    warning: Option<String>,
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
    let mut issues: Option<Vec<UniversalIssueInput>> = None;
    let mut truncated_issues = false;

    let init_args = vec![
        "api".to_string(),
        "graphql".to_string(),
        "-f".to_string(),
        format!("query={}", repo_initial_query()),
        "-f".to_string(),
        format!("owner={owner}"),
        "-f".to_string(),
        format!("repo={name}"),
        "-f".to_string(),
        format!("since={since_iso}"),
    ];
    if let Ok(first) = gh_api_json(cwd, env, &init_args) {
        if let Some(repo_node) = first.pointer("/data/repository") {
            if let Some(pr_nodes) = repo_node
                .pointer("/pullRequests/nodes")
                .and_then(Value::as_array)
            {
                open_issues = repo_node
                    .pointer("/issues/totalCount")
                    .and_then(Value::as_u64);

                if let Some(open_nodes) =
                    repo_node.pointer("/issues/nodes").and_then(Value::as_array)
                {
                    let mut collected: Vec<UniversalIssueInput> =
                        open_nodes.iter().filter_map(issue_from_value).collect();
                    let mut open_has_next = repo_node
                        .pointer("/issues/pageInfo/hasNextPage")
                        .and_then(Value::as_bool)
                        .unwrap_or(false);
                    let mut open_cursor = repo_node
                        .pointer("/issues/pageInfo/endCursor")
                        .and_then(Value::as_str)
                        .map(String::from);
                    for _ in 2..=MAX_ISSUE_PAGES {
                        if !open_has_next {
                            break;
                        }
                        let Some(cur) = open_cursor.take() else {
                            break;
                        };
                        let args = vec![
                            "api".to_string(),
                            "graphql".to_string(),
                            "-f".to_string(),
                            format!("query={REPO_OPEN_ISSUES_PAGE_QUERY}"),
                            "-f".to_string(),
                            format!("owner={owner}"),
                            "-f".to_string(),
                            format!("repo={name}"),
                            "-f".to_string(),
                            format!("cursor={cur}"),
                        ];
                        let Ok(val) = gh_api_json(cwd, env, &args) else {
                            break;
                        };
                        let Some(nodes) = val
                            .pointer("/data/repository/issues/nodes")
                            .and_then(Value::as_array)
                        else {
                            break;
                        };
                        collected.extend(nodes.iter().filter_map(issue_from_value));
                        open_has_next = val
                            .pointer("/data/repository/issues/pageInfo/hasNextPage")
                            .and_then(Value::as_bool)
                            .unwrap_or(false);
                        open_cursor = val
                            .pointer("/data/repository/issues/pageInfo/endCursor")
                            .and_then(Value::as_str)
                            .map(String::from);
                    }
                    if open_has_next {
                        truncated_issues = true;
                    }

                    if let Some(closed_nodes) = repo_node
                        .pointer("/closedIssues/nodes")
                        .and_then(Value::as_array)
                    {
                        collected.extend(closed_nodes.iter().filter_map(issue_from_value));
                        let mut closed_has_next = repo_node
                            .pointer("/closedIssues/pageInfo/hasNextPage")
                            .and_then(Value::as_bool)
                            .unwrap_or(false);
                        let mut closed_cursor = repo_node
                            .pointer("/closedIssues/pageInfo/endCursor")
                            .and_then(Value::as_str)
                            .map(String::from);
                        for _ in 2..=MAX_ISSUE_PAGES {
                            if !closed_has_next {
                                break;
                            }
                            let Some(cur) = closed_cursor.take() else {
                                break;
                            };
                            let args = vec![
                                "api".to_string(),
                                "graphql".to_string(),
                                "-f".to_string(),
                                format!("query={REPO_CLOSED_ISSUES_PAGE_QUERY}"),
                                "-f".to_string(),
                                format!("owner={owner}"),
                                "-f".to_string(),
                                format!("repo={name}"),
                                "-f".to_string(),
                                format!("since={since_iso}"),
                                "-f".to_string(),
                                format!("cursor={cur}"),
                            ];
                            let Ok(val) = gh_api_json(cwd, env, &args) else {
                                break;
                            };
                            let Some(nodes) = val
                                .pointer("/data/repository/closedIssues/nodes")
                                .and_then(Value::as_array)
                            else {
                                break;
                            };
                            collected.extend(nodes.iter().filter_map(issue_from_value));
                            closed_has_next = val
                                .pointer("/data/repository/closedIssues/pageInfo/hasNextPage")
                                .and_then(Value::as_bool)
                                .unwrap_or(false);
                            closed_cursor = val
                                .pointer("/data/repository/closedIssues/pageInfo/endCursor")
                                .and_then(Value::as_str)
                                .map(String::from);
                        }
                        if closed_has_next {
                            truncated_issues = true;
                        }
                    }
                    issues = Some(collected);
                }

                let mut gql_prs: Vec<UniversalPrInput> =
                    pr_nodes.iter().filter_map(pr_from_value).collect();
                let mut pr_has_next = repo_node
                    .pointer("/pullRequests/pageInfo/hasNextPage")
                    .and_then(Value::as_bool)
                    .unwrap_or(false);
                let mut pr_cursor = repo_node
                    .pointer("/pullRequests/pageInfo/endCursor")
                    .and_then(Value::as_str)
                    .map(String::from);
                let mut last_updated = pr_nodes
                    .last()
                    .and_then(|n| n.get("updatedAt").and_then(Value::as_str))
                    .and_then(parse_timestamp_ms);
                let page_q = repo_prs_page_query();
                for _ in 2..=MAX_PR_PAGES {
                    if !pr_has_next || last_updated.is_some_and(|u| u < since_ms) {
                        break;
                    }
                    let Some(cur) = pr_cursor.take() else {
                        break;
                    };
                    let args = vec![
                        "api".to_string(),
                        "graphql".to_string(),
                        "-f".to_string(),
                        format!("query={page_q}"),
                        "-f".to_string(),
                        format!("owner={owner}"),
                        "-f".to_string(),
                        format!("repo={name}"),
                        "-f".to_string(),
                        format!("cursor={cur}"),
                    ];
                    let Ok(val) = gh_api_json(cwd, env, &args) else {
                        break;
                    };
                    let Some(nodes) = val
                        .pointer("/data/repository/pullRequests/nodes")
                        .and_then(Value::as_array)
                    else {
                        break;
                    };
                    last_updated = nodes
                        .last()
                        .and_then(|n| n.get("updatedAt").and_then(Value::as_str))
                        .and_then(parse_timestamp_ms);
                    gql_prs.extend(nodes.iter().filter_map(pr_from_value));
                    pr_has_next = val
                        .pointer("/data/repository/pullRequests/pageInfo/hasNextPage")
                        .and_then(Value::as_bool)
                        .unwrap_or(false);
                    pr_cursor = val
                        .pointer("/data/repository/pullRequests/pageInfo/endCursor")
                        .and_then(Value::as_str)
                        .map(String::from);
                }
                prs = Some(gql_prs);
            }
        }
    }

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
                rest_prs.extend(arr.iter().filter_map(pr_from_value));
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
        for page in 1..=MAX_COMMIT_PAGES {
            let endpoint = format!(
                "repos/{owner}/{name}/commits?since={encoded_since}&per_page=100&page={page}"
            );
            let Ok(Value::Array(arr)) = gh_api_json(cwd, env, &["api".to_string(), endpoint])
            else {
                break;
            };
            let len = arr.len();
            for c in arr {
                if let Some(msg) = c
                    .get("message")
                    .or_else(|| c.pointer("/commit/message"))
                    .and_then(Value::as_str)
                {
                    commit_messages.push(msg.to_string());
                }
            }
            if len < 100 {
                break;
            }
        }
    }
    let warning = truncated_issues.then(|| {
        format!(
            "Issue history reached the {}-issue page cap; Pool values are lower bounds.",
            MAX_ISSUE_PAGES * 100
        )
    });
    Ok(RepoGithubData {
        prs,
        commits: commit_messages,
        open_issues,
        issues,
        warning,
    })
}

fn infer_cli_group_by(parsed: &ParsedUniversalMetricsArgs) -> Option<String> {
    if let Some(ref b) = parsed.by {
        return Some(b.clone());
    }
    if parsed.weeks.is_some() {
        return Some("week".to_string());
    }
    if parsed.days.is_some() {
        return Some("day".to_string());
    }
    if let Some(ref w) = parsed.window {
        return Some(if w.trim().to_ascii_lowercase().ends_with('w') {
            "week".to_string()
        } else {
            "day".to_string()
        });
    }
    None
}

#[derive(Debug, Clone)]
pub struct UniversalMetricsCommandResult {
    pub exit_code: i32,
    pub stdout: String,
    pub stderr: String,
    pub report: Option<UniversalMetricsReport>,
}

pub fn run_universal_metrics(
    argv: &[String],
    cwd: &Path,
    state_root_override: Option<&Path>,
    env: &BTreeMap<String, String>,
    now_ms_override: Option<i64>,
) -> UniversalMetricsCommandResult {
    if argv.iter().any(|a| a == "--runtime") {
        let usage = crate::usage::run_usage_command(argv, cwd, None, env, now_ms_override);
        return UniversalMetricsCommandResult {
            exit_code: usage.exit_code,
            stdout: usage.stdout,
            stderr: usage.stderr,
            report: None,
        };
    }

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

    let machine_cfg = match load_machine_metrics_config(env, None) {
        Ok(c) => c,
        Err(err) => {
            return UniversalMetricsCommandResult {
                exit_code: err.exit_code,
                stdout: String::new(),
                stderr: format!("{}\n", err.message),
                report: None,
            };
        }
    };
    let wf_defaults = load_workflow_metrics_defaults(cwd);
    let autopilot_label = wf_defaults
        .label
        .unwrap_or_else(|| "pdd:autopilot".to_string());
    let wf_metrics = wf_defaults.metrics;

    let mut repos = parsed.repos.clone();
    if repos.is_empty() {
        let origin = git_exec(cwd, &["remote", "get-url", "origin"]);
        if origin.ok() {
            if let Some(slug) = github_origin_repository(origin.stdout_utf8().trim()) {
                repos.push(slug);
            }
        }
    }
    if repos.is_empty() && !machine_cfg.repos.is_empty() {
        repos = machine_cfg.repos.clone();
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
        .clone()
        .or_else(|| wf_metrics.timezone.clone())
        .or_else(|| machine_cfg.timezone.clone())
        .unwrap_or_else(|| detect_system_timezone(env));
    let day_start = parsed
        .day_start
        .clone()
        .or_else(|| wf_metrics.day_start.clone())
        .or_else(|| machine_cfg.day_start.clone())
        .unwrap_or_else(|| "00:00".to_string());
    let raw_scope = parsed
        .scope
        .clone()
        .or_else(|| wf_metrics.scope.clone())
        .or_else(|| machine_cfg.scope.clone())
        .unwrap_or_else(|| "autopilot".to_string());
    let scope = match parse_scope(&raw_scope) {
        Ok(s) => s,
        Err(err) => {
            return UniversalMetricsCommandResult {
                exit_code: err.exit_code,
                stdout: String::new(),
                stderr: format!("{}\n", err.message),
                report: None,
            };
        }
    };

    let cli_has_range = parsed.window.is_some()
        || parsed.days.is_some()
        || parsed.weeks.is_some()
        || parsed.since.is_some()
        || parsed.until.is_some();
    let wf_has_range =
        wf_metrics.window.is_some() || wf_metrics.days.is_some() || wf_metrics.weeks.is_some();
    let machine_has_range =
        machine_cfg.window.is_some() || machine_cfg.days.is_some() || machine_cfg.weeks.is_some();

    let (mut window_opt, mut days_opt, mut weeks_opt, since_opt, until_opt) = if cli_has_range {
        (
            parsed.window.clone(),
            parsed.days.clone(),
            parsed.weeks.clone(),
            parsed.since.clone(),
            parsed.until.clone(),
        )
    } else if let Some(ref b) = parsed.by {
        let exp = match parse_group_by(b) {
            Ok(g) => g,
            Err(err) => {
                return UniversalMetricsCommandResult {
                    exit_code: err.exit_code,
                    stdout: String::new(),
                    stderr: format!("{}\n", err.message),
                    report: None,
                };
            }
        };
        if wf_has_range {
            (
                wf_metrics.window.clone(),
                wf_metrics.days.clone(),
                wf_metrics.weeks.clone(),
                None,
                None,
            )
        } else if machine_has_range {
            (
                machine_cfg.window.clone(),
                machine_cfg.days.clone(),
                machine_cfg.weeks.clone(),
                None,
                None,
            )
        } else if exp == "week" {
            (None, None, Some("4".to_string()), None, None)
        } else {
            (None, None, None, None, None)
        }
    } else if wf_has_range {
        (
            wf_metrics.window.clone(),
            wf_metrics.days.clone(),
            wf_metrics.weeks.clone(),
            None,
            None,
        )
    } else if machine_has_range {
        (
            machine_cfg.window.clone(),
            machine_cfg.days.clone(),
            machine_cfg.weeks.clone(),
            None,
            None,
        )
    } else {
        (None, None, None, None, None)
    };

    if window_opt.is_none() && days_opt.is_none() && weeks_opt.is_none() && since_opt.is_none() {
        // Let resolve_time_window pick 4w for week or 7d for day
        window_opt = None;
        days_opt = None;
        weeks_opt = None;
    }

    let group_by = infer_cli_group_by(&parsed)
        .or_else(|| wf_metrics.by.clone())
        .or_else(|| machine_cfg.by.clone());

    let window_spec = match resolve_time_window(&TimeWindowRequest {
        now_ms,
        tz: &tz,
        day_start: &day_start,
        window: window_opt.as_deref(),
        days: days_opt.as_deref(),
        weeks: weeks_opt.as_deref(),
        group_by: group_by.as_deref(),
        since: since_opt.as_deref(),
        until: until_opt.as_deref(),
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
                autopilot_label: autopilot_label.clone(),
                ledger_available,
                prs: synthesize_prs_from_ledger(repo, &entries),
                ledger_entries: entries,
                github_status: "offline".to_string(),
                warning: None,
                commit_messages: Vec::new(),
                open_issues: None,
                issues: None,
            });
            continue;
        }
        match fetch_repo_github_data(cwd, env, repo, window_spec.since_ms, &window_spec.since_iso) {
            Ok(RepoGithubData {
                prs,
                commits,
                open_issues,
                issues,
                warning,
            }) => {
                live_success += 1;
                repo_inputs.push(UniversalRepoInput {
                    repo: repo.clone(),
                    autopilot_label: autopilot_label.clone(),
                    ledger_available,
                    ledger_entries: entries,
                    github_status: "live".to_string(),
                    warning,
                    prs,
                    commit_messages: commits,
                    open_issues,
                    issues,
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
                    autopilot_label: autopilot_label.clone(),
                    ledger_available,
                    ledger_entries: entries,
                    github_status: "unavailable".to_string(),
                    warning: Some(format!("GitHub API unavailable ({compact})")),
                    prs: fallback_prs,
                    commit_messages: Vec::new(),
                    open_issues: None,
                    issues: None,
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

    let report =
        calculate_universal_metrics_report_with_scope(&repo_inputs, &window_spec, now_ms, &scope);
    let body = if parsed.json_mode {
        serde_json::to_string_pretty(&report).unwrap_or_else(|_| json!({}).to_string())
    } else if parsed.markdown_mode {
        format_universal_metrics_markdown_with_options(&report, parsed.details)
    } else {
        format_universal_metrics_text_with_options(&report, parsed.details)
    };
    UniversalMetricsCommandResult {
        exit_code: 0,
        stdout: format!("{body}\n"),
        stderr: String::new(),
        report: Some(report),
    }
}

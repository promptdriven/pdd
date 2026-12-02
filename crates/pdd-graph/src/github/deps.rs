use crate::dag::{
    issue_key, project_issue_graph, validate_dependency_change, ConditionSource, CoverageIssueRow,
    DependencySnapshot, ReviewDependency, RevisionRow, SnapshotCoverage, SnapshotEdge,
    SnapshotImpact, SnapshotIssue, SnapshotReview,
};
use chrono::Utc;
use pdd_infra::github::{github_origin_repository, github_reply, is_valid_repo_name, same_repo};
use pdd_infra::glob_regex::sha256_hex;
use pdd_infra::subprocess::{current_env_map, run_command_with_stdin, run_direct_command};
use regex::Regex;
use serde_json::{json, Value};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::Path;
use std::sync::OnceLock;

const REVIEW_MARKER: &str = "pdd-dependency-review:v1";
const IMPACT_MARKER: &str = "pdd-dependency-impact:v1";

pub struct IssueInfo {
    pub repository: String,
    pub issue: u64,
    pub key: String,
    pub comment: Option<String>,
}

pub fn parse_issue_info(key: &str) -> Option<IssueInfo> {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| {
        Regex::new(r"^https://github\.com/([A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+)/issues/([1-9][0-9]*)(?:#issuecomment-([1-9][0-9]*))?$")
            .expect("valid regex")
    });
    let caps = re.captures(key)?;
    let repo = caps[1].to_ascii_lowercase();
    let num: u64 = caps[2].parse().ok()?;
    let canonical_key = format!("https://github.com/{repo}/issues/{num}");
    let comment = caps.get(3).map(|m| m.as_str().to_string());
    Some(IssueInfo {
        repository: repo,
        issue: num,
        key: canonical_key,
        comment,
    })
}

fn is_bookkeeping(body: &str) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| {
        Regex::new(r"(?i)<!--\s*pdd(?:-issue-(?:sort|route):v1|-dependency-(?:review|impact)|[: -](?:autopilot|claim|working|sync))")
            .expect("valid regex")
    });
    re.is_match(body) || (body.contains("\"coordinatorId\"") && body.contains("\"labelEventId\""))
}

enum ParsedCommentRecord {
    Review { value: Value, valid: bool },
    Impact { value: Value, valid: bool },
}

fn parse_record(body: &str) -> Option<ParsedCommentRecord> {
    static MARKER_RE: OnceLock<Regex> = OnceLock::new();
    static BLOCK_RE: OnceLock<Regex> = OnceLock::new();
    let marker_re = MARKER_RE.get_or_init(|| {
        Regex::new(r"<!--\s*pdd-dependency-(review|impact):v([^\s]+)\s*-->").expect("valid regex")
    });
    let block_re =
        BLOCK_RE.get_or_init(|| Regex::new(r"(?s)```json\s*\n(.*?)\n```").expect("valid regex"));

    let caps = marker_re.captures(body)?;
    let kind = &caps[1];
    let ver = &caps[2];
    let tail = &body[caps.get(0)?.start()..];
    let block = block_re.captures(tail).and_then(|c| c.get(1));
    let Some(block_match) = block else {
        return Some(if kind == "review" {
            ParsedCommentRecord::Review {
                value: json!({}),
                valid: false,
            }
        } else {
            ParsedCommentRecord::Impact {
                value: json!({}),
                valid: false,
            }
        });
    };
    let parsed = serde_json::from_str::<Value>(block_match.as_str());
    let Ok(envelope) = parsed else {
        return Some(if kind == "review" {
            ParsedCommentRecord::Review {
                value: json!({}),
                valid: false,
            }
        } else {
            ParsedCommentRecord::Impact {
                value: json!({}),
                valid: false,
            }
        });
    };
    let expected_schema = format!("pdd.dependency-{kind}.v1");
    let value = envelope.get(kind).cloned().unwrap_or_else(|| json!({}));
    let valid = ver == "1"
        && envelope.get("schema_version").and_then(Value::as_str) == Some(expected_schema.as_str())
        && value.is_object();
    Some(if kind == "review" {
        ParsedCommentRecord::Review { value, valid }
    } else {
        ParsedCommentRecord::Impact { value, valid }
    })
}

fn valid_rows(val: Option<&Value>) -> bool {
    let Some(arr) = val.and_then(Value::as_array) else {
        return false;
    };
    arr.iter().all(|r| {
        r.get("key").and_then(Value::as_str).is_some()
            && r.get("revision")
                .and_then(Value::as_str)
                .is_some_and(|s| !s.is_empty())
    })
}

pub fn is_valid_review_value(v: &Value) -> bool {
    let Some(obj) = v.as_object() else {
        return false;
    };
    let fields = [
        "analysis",
        "base",
        "continuation",
        "issue",
        "inputs",
        "candidates",
        "outcome",
        "dependencies",
        "questions",
        "effects",
    ];
    if obj.len() != fields.len() || !fields.iter().all(|k| obj.contains_key(*k)) {
        return false;
    }
    let analysis_ok = obj
        .get("analysis")
        .and_then(Value::as_str)
        .is_some_and(|s| !s.is_empty());
    let base_ok = obj
        .get("base")
        .and_then(Value::as_array)
        .is_some_and(|a| a.iter().all(Value::is_string));
    let cont_ok = obj.get("continuation").and_then(Value::as_str).is_some();
    let issue_ok = obj
        .get("issue")
        .and_then(Value::as_str)
        .and_then(parse_issue_info)
        .is_some();
    let outcome = obj.get("outcome").and_then(Value::as_str).unwrap_or("");
    let effects = obj.get("effects").and_then(Value::as_str).unwrap_or("");
    let outcome_ok = matches!(outcome, "complete" | "question" | "pending");
    let effects_ok = matches!(effects, "none" | "pending" | "confirmed");
    let deps_ok = obj
        .get("dependencies")
        .and_then(Value::as_array)
        .is_some_and(|arr| {
            arr.iter().all(|d| {
                d.get("key")
                    .and_then(Value::as_str)
                    .and_then(parse_issue_info)
                    .is_some()
                    && d.get("reason")
                        .and_then(Value::as_str)
                        .is_some_and(|s| !s.trim().is_empty())
                    && d.get("evidence")
                        .and_then(Value::as_array)
                        .is_some_and(|ev| !ev.is_empty() && ev.iter().all(Value::is_string))
            })
        });
    let questions = obj.get("questions").and_then(Value::as_array);
    let questions_ok = questions.is_some_and(|arr| {
        arr.iter()
            .all(|q| q.as_str().is_some_and(|s| !s.trim().is_empty()))
    });
    let q_count = questions.map(Vec::len).unwrap_or(0);
    let q_outcome_ok =
        (outcome != "complete" || q_count == 0) && (outcome != "question" || q_count > 0);
    analysis_ok
        && base_ok
        && cont_ok
        && issue_ok
        && valid_rows(obj.get("inputs"))
        && valid_rows(obj.get("candidates"))
        && outcome_ok
        && effects_ok
        && deps_ok
        && questions_ok
        && q_outcome_ok
}

pub fn is_valid_impact_value(v: &Value) -> bool {
    let Some(obj) = v.as_object() else {
        return false;
    };
    let keys: Vec<&str> = {
        let mut ks: Vec<&str> = obj.keys().map(String::as_str).collect();
        ks.sort();
        ks
    };
    keys == ["affected", "complete", "inputs", "reviews"]
        && valid_rows(obj.get("inputs"))
        && obj
            .get("reviews")
            .and_then(Value::as_array)
            .is_some_and(|a| a.iter().all(Value::is_string))
        && obj
            .get("affected")
            .and_then(Value::as_array)
            .is_some_and(|a| {
                a.iter()
                    .all(|x| x.as_str().and_then(parse_issue_info).is_some())
            })
        && obj.get("complete").and_then(Value::as_bool).is_some()
}

fn parse_revision_rows(v: Option<&Value>) -> Vec<RevisionRow> {
    v.and_then(Value::as_array)
        .map(|arr| {
            arr.iter()
                .filter_map(|r| {
                    Some(RevisionRow {
                        key: r.get("key")?.as_str()?.to_string(),
                        revision: r.get("revision")?.as_str()?.to_string(),
                    })
                })
                .collect()
        })
        .unwrap_or_default()
}

fn id_to_string(v: Option<&Value>) -> String {
    match v {
        Some(Value::String(s)) => s.clone(),
        Some(Value::Number(n)) => n.to_string(),
        _ => String::new(),
    }
}

pub struct PageReply {
    pub items: Vec<Value>,
    pub next: String,
}

pub trait DependencyGithubPorts {
    fn resolve_repository(&self, cwd: &Path) -> Result<String, String>;
    fn page(
        &self,
        repository: &str,
        kind: &str,
        issue: u64,
        cursor: &str,
    ) -> Result<PageReply, String>;
    fn issue(&self, repository: &str, issue: u64) -> Result<Value, String>;
    fn authority(&self, repository: &str, author: &str) -> Result<String, String>;
    fn append_comment(&self, repository: &str, issue: u64, body: &str) -> Result<String, String>;
    fn add_blocker(&self, repository: &str, issue: u64, blocker_id: &str) -> Result<(), String>;
    fn now_iso(&self) -> String {
        Utc::now().to_rfc3339()
    }
}

pub struct NativeDependencyPorts {
    cwd: std::path::PathBuf,
    env: BTreeMap<String, String>,
}

impl NativeDependencyPorts {
    pub fn new(cwd: &Path, env: BTreeMap<String, String>) -> Self {
        Self {
            cwd: cwd.to_path_buf(),
            env,
        }
    }

    pub fn from_env(cwd: &Path) -> Self {
        Self::new(cwd, current_env_map())
    }

    fn gh_api(
        &self,
        endpoint: &str,
        method: &str,
        body: Option<&str>,
    ) -> Result<(Value, String), String> {
        let mut args = vec![
            "api".to_string(),
            "--include".to_string(),
            "--method".to_string(),
            method.to_string(),
            endpoint.to_string(),
            "-H".to_string(),
            "Accept: application/vnd.github+json".to_string(),
        ];
        if body.is_some() {
            args.push("--input".to_string());
            args.push("-".to_string());
        }
        let res = run_command_with_stdin(
            "gh",
            &args,
            &self.cwd,
            &self.env,
            body.map(str::as_bytes),
            30_000,
        );
        if res.exit_code() != Some(0) || res.spawn_error().is_some() {
            return Err("GitHub observation unavailable".to_string());
        }
        let raw = res.stdout();
        let parsed = github_reply(raw);
        let (status, link_header, resp_body) = match parsed {
            Some(r) => (r.status, r.link.unwrap_or_default(), r.body),
            None => (200, String::new(), raw.to_string()),
        };
        if !(200..300).contains(&status) {
            return Err(format!("GitHub observation unavailable (HTTP {status})"));
        }
        static NEXT_RE: OnceLock<Regex> = OnceLock::new();
        let next_re = NEXT_RE.get_or_init(|| {
            Regex::new(r#"(?i)<https://api\.github\.com/([^>#]+)>\s*;\s*rel=(?:"next"|next)"#)
                .expect("valid")
        });
        let next = next_re
            .captures(&link_header)
            .and_then(|c| c.get(1))
            .map(|m| m.as_str().to_string())
            .unwrap_or_default();
        let val = if status == 204 || resp_body.trim().is_empty() {
            Value::Null
        } else {
            serde_json::from_str(&resp_body).map_err(|e| e.to_string())?
        };
        Ok((val, next))
    }
}

impl DependencyGithubPorts for NativeDependencyPorts {
    fn resolve_repository(&self, cwd: &Path) -> Result<String, String> {
        let res = run_direct_command(
            "git",
            &[
                "remote".to_string(),
                "get-url".to_string(),
                "origin".to_string(),
            ],
            cwd,
            &self.env,
            10_000,
        );
        if !res.ok() {
            return Err("workflow_github_command_failed".to_string());
        }
        let remote = res.stdout().trim();
        let repo = github_origin_repository(remote)
            .ok_or_else(|| "workflow_github_origin_invalid".to_string())?;
        Ok(repo.to_ascii_lowercase())
    }

    fn page(
        &self,
        repository: &str,
        kind: &str,
        issue: u64,
        cursor: &str,
    ) -> Result<PageReply, String> {
        if !is_valid_repo_name(repository) {
            return Err("Invalid GitHub scope".to_string());
        }
        let default_endpoint = match kind {
            "issues" => format!("repos/{repository}/issues?state=open&per_page=100"),
            "comments" => format!("repos/{repository}/issues/{issue}/comments?per_page=100"),
            "blockedBy" => {
                format!("repos/{repository}/issues/{issue}/dependencies/blocked_by?per_page=100")
            }
            "blocking" => {
                format!("repos/{repository}/issues/{issue}/dependencies/blocking?per_page=100")
            }
            "timeline" => format!("repos/{repository}/issues/{issue}/timeline?per_page=100"),
            _ => return Err("Invalid GitHub scope".to_string()),
        };
        let endpoint = if cursor.is_empty() {
            default_endpoint
        } else {
            cursor.to_string()
        };
        let (val, next) = self.gh_api(&endpoint, "GET", None)?;
        let items = val
            .as_array()
            .cloned()
            .ok_or_else(|| format!("Incomplete {kind} observation"))?;
        Ok(PageReply { items, next })
    }

    fn issue(&self, repository: &str, issue: u64) -> Result<Value, String> {
        let (val, _) = self.gh_api(&format!("repos/{repository}/issues/{issue}"), "GET", None)?;
        Ok(val)
    }

    fn authority(&self, repository: &str, author: &str) -> Result<String, String> {
        let trimmed = author.trim();
        if trimmed.is_empty()
            || trimmed
                .chars()
                .any(|c| c.is_whitespace() || c.is_control() || c == '/')
        {
            return Ok("unverified".to_string());
        }
        let endpoint = format!("repos/{repository}/collaborators/{trimmed}/permission");
        match self.gh_api(&endpoint, "GET", None) {
            Ok((val, _)) => {
                let perm = val.get("permission").and_then(Value::as_str).unwrap_or("");
                if matches!(perm, "admin" | "maintain" | "write") {
                    Ok("trusted".to_string())
                } else {
                    Ok("outsider".to_string())
                }
            }
            Err(_) => Ok("unverified".to_string()),
        }
    }

    fn append_comment(&self, repository: &str, issue: u64, body: &str) -> Result<String, String> {
        let payload = json!({ "body": body }).to_string();
        let (val, _) = self.gh_api(
            &format!("repos/{repository}/issues/{issue}/comments"),
            "POST",
            Some(&payload),
        )?;
        let id = id_to_string(val.get("id"));
        if id.is_empty() || !id.chars().all(|c| c.is_ascii_digit()) {
            return Err("Append has no native comment identity".to_string());
        }
        Ok(id)
    }

    fn add_blocker(&self, repository: &str, issue: u64, blocker_id: &str) -> Result<(), String> {
        if blocker_id.is_empty()
            || blocker_id.starts_with('0')
            || !blocker_id.chars().all(|c| c.is_ascii_digit())
        {
            return Err("Invalid REST issue identity".to_string());
        }
        let payload = format!(r#"{{"issue_id":{blocker_id}}}"#);
        let _ = self.gh_api(
            &format!("repos/{repository}/issues/{issue}/dependencies/blocked_by"),
            "POST",
            Some(&payload),
        )?;
        Ok(())
    }
}

fn all_pages(
    ports: &dyn DependencyGithubPorts,
    repository: &str,
    kind: &str,
    issue: u64,
) -> (Vec<Value>, bool) {
    let mut items = Vec::new();
    let mut cursors = HashSet::new();
    let mut cursor = String::new();
    loop {
        if !cursors.insert(cursor.clone()) {
            return (items, false);
        }
        match ports.page(repository, kind, issue, &cursor) {
            Ok(reply) => {
                items.extend(reply.items);
                if reply.next.is_empty() {
                    return (items, true);
                }
                cursor = reply.next;
            }
            Err(_) => return (items, false),
        }
    }
}

pub struct ReadSnapshotResult {
    pub snapshot: DependencySnapshot,
    pub warnings: Vec<String>,
}

pub fn read_dependency_snapshot(
    cwd: &Path,
    repository_opt: Option<&str>,
    ports: &dyn DependencyGithubPorts,
) -> Result<ReadSnapshotResult, String> {
    let repository = match repository_opt {
        Some(r) if !r.is_empty() => {
            if !is_valid_repo_name(r) {
                return Err("invalid-repository".to_string());
            }
            r.to_ascii_lowercase()
        }
        _ => {
            let r = ports.resolve_repository(cwd)?;
            if !is_valid_repo_name(&r) {
                return Err("invalid-repository".to_string());
            }
            r.to_ascii_lowercase()
        }
    };

    let mut warnings = Vec::new();
    let mut complete = true;
    let mut scope_ok = true;
    let mut issues: Vec<SnapshotIssue> = Vec::new();
    let mut edges: Vec<SnapshotEdge> = Vec::new();
    let mut reviews: Vec<SnapshotReview> = Vec::new();
    let mut impacts: Vec<SnapshotImpact> = Vec::new();
    let mut inputs: Vec<RevisionRow> = Vec::new();
    let mut coverage_issues: Vec<CoverageIssueRow> = Vec::new();
    let mut auth_cache: HashMap<String, String> = HashMap::new();

    let mut auth_for = |repo: &str, author: &str| -> String {
        let key = format!(
            "{}\n{}",
            repo.to_ascii_lowercase(),
            author.to_ascii_lowercase()
        );
        if let Some(cached) = auth_cache.get(&key) {
            return cached.clone();
        }
        let val = ports
            .authority(repo, author)
            .unwrap_or_else(|_| "unverified".to_string());
        auth_cache.insert(key, val.clone());
        val
    };

    let (roots, list_ok) = all_pages(ports, &repository, "issues", 0);
    if !list_ok {
        complete = false;
        scope_ok = false;
        warnings.push("Open issue pages are incomplete".to_string());
    }
    let mut root_index: HashMap<String, Value> = HashMap::new();
    let mut queue: Vec<String> = Vec::new();
    for raw in roots {
        if raw.get("pull_request").is_some_and(|p| !p.is_null()) {
            continue;
        }
        let url = raw.get("html_url").and_then(Value::as_str).unwrap_or("");
        if let Some(info) = parse_issue_info(url) {
            if info.repository == repository && !root_index.contains_key(&info.key) {
                queue.push(info.key.clone());
                root_index.insert(info.key, raw);
            }
        }
    }

    let mut known: HashSet<String> = HashSet::new();
    let mut cursor = 0usize;
    while cursor < queue.len() {
        let key = queue[cursor].clone();
        cursor += 1;
        if !known.insert(key.clone()) {
            continue;
        }
        let Some(info) = parse_issue_info(&key) else {
            continue;
        };
        let mut cov = CoverageIssueRow {
            key: key.clone(),
            issue: true,
            authority: true,
            comments: true,
            blocked_by: true,
            blocking: true,
            timeline: true,
            context: true,
            execution: true,
            review_impact: true,
            missing: Vec::new(),
        };

        let mut detail_known = true;
        let raw = match ports.issue(&info.repository, info.issue) {
            Ok(v)
                if v.get("error").is_none()
                    && v.get("html_url")
                        .and_then(Value::as_str)
                        .and_then(parse_issue_info)
                        .is_some_and(|i| i.key == key) =>
            {
                v
            }
            _ => {
                detail_known = false;
                complete = false;
                cov.issue = false;
                let msg = format!("Issue unavailable: {key}");
                cov.missing.push(msg.clone());
                warnings.push(msg);
                match root_index.get(&key).cloned() {
                    Some(r) => r,
                    None => {
                        cov.authority = false;
                        cov.comments = false;
                        cov.blocked_by = false;
                        cov.blocking = false;
                        cov.timeline = false;
                        cov.context = false;
                        cov.execution = false;
                        cov.review_impact = false;
                        cov.missing
                            .push("Linked issue observations unavailable".to_string());
                        coverage_issues.push(cov);
                        issues.push(SnapshotIssue {
                            key: key.clone(),
                            node_id: String::new(),
                            title: key.clone(),
                            revision: String::new(),
                            state: "unknown".to_string(),
                            authority: "unknown".to_string(),
                            conditions: Vec::new(),
                            execution: "unknown".to_string(),
                            holds: Vec::new(),
                            assignees: None,
                            condition_sources: None,
                        });
                        continue;
                    }
                }
            }
        };

        let author_login = raw
            .get("user")
            .and_then(|u| u.get("login"))
            .and_then(Value::as_str)
            .unwrap_or("");
        let auth = auth_for(&info.repository, author_login);
        if auth != "trusted" && auth != "outsider" {
            complete = false;
            cov.authority = false;
            let msg = format!("Issue authority unavailable: {key}");
            cov.missing.push(msg.clone());
            warnings.push(msg);
        }

        let title = raw
            .get("title")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string();
        let body = raw
            .get("body")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string();
        let revision = sha256_hex(
            json!({ "title": title, "body": body })
                .to_string()
                .as_bytes(),
        );
        let labels: Vec<String> = raw
            .get("labels")
            .and_then(Value::as_array)
            .map(|arr| {
                arr.iter()
                    .filter_map(|l| {
                        l.as_str()
                            .or_else(|| l.get("name").and_then(Value::as_str))
                            .map(str::to_string)
                    })
                    .collect()
            })
            .unwrap_or_default();
        let mut holds = Vec::new();
        if labels.iter().any(|l| l == "pdd:working") {
            holds.push("Claimed".to_string());
        }
        if labels.iter().any(|l| l == "pdd:stuck") {
            holds.push("Stuck".to_string());
        }
        if labels.iter().any(|l| l == "pdd:code-pending") {
            holds.push("Code pending".to_string());
        }
        let assignees = raw
            .get("assignees")
            .and_then(Value::as_array)
            .and_then(|arr| {
                let mut names = Vec::new();
                for a in arr {
                    let login = a.get("login").and_then(Value::as_str)?.trim();
                    if login.is_empty() {
                        return None;
                    }
                    names.push(login.to_string());
                }
                Some(names)
            });
        let raw_state = raw.get("state").and_then(Value::as_str).unwrap_or("");
        let state_reason = raw
            .get("state_reason")
            .and_then(Value::as_str)
            .unwrap_or("");
        let state = if !detail_known {
            "unknown"
        } else if raw_state == "open" {
            "open"
        } else if raw_state == "closed" {
            if state_reason == "not_planned" {
                "not_planned"
            } else {
                "completed"
            }
        } else {
            "unknown"
        };
        let mapped_auth = if auth == "trusted" {
            "trusted"
        } else if auth == "outsider" {
            "untrusted"
        } else {
            "unknown"
        };
        let execution = if labels.iter().any(|l| l == "pdd:working") {
            "running"
        } else {
            "idle"
        };
        let node_id = id_to_string(raw.get("id"));
        let valid_node_id = if !node_id.is_empty()
            && !node_id.starts_with('0')
            && node_id.chars().all(|c| c.is_ascii_digit())
        {
            node_id
        } else {
            String::new()
        };

        issues.push(SnapshotIssue {
            key: key.clone(),
            node_id: valid_node_id,
            title,
            revision,
            state: state.to_string(),
            authority: mapped_auth.to_string(),
            conditions: Vec::new(),
            execution: execution.to_string(),
            holds,
            assignees,
            condition_sources: Option::<Vec<ConditionSource>>::None,
        });

        for kind in ["comments", "blockedBy", "blocking", "timeline"] {
            let (items, ok) = all_pages(ports, &info.repository, kind, info.issue);
            if !ok {
                complete = false;
                match kind {
                    "comments" => cov.comments = false,
                    "blockedBy" => cov.blocked_by = false,
                    "blocking" => cov.blocking = false,
                    "timeline" => cov.timeline = false,
                    _ => {}
                }
                let msg = format!("Incomplete {kind}: {key}");
                cov.missing.push(msg.clone());
                warnings.push(msg);
            }
            if kind == "comments" {
                for comment in items {
                    let c_author = comment
                        .get("user")
                        .and_then(|u| u.get("login"))
                        .and_then(Value::as_str)
                        .unwrap_or("");
                    let c_auth = auth_for(&info.repository, c_author);
                    if c_auth != "trusted" && c_auth != "outsider" {
                        complete = false;
                        cov.comments = false;
                        let msg = format!("Comment authority unavailable: {key}");
                        cov.missing.push(msg.clone());
                        warnings.push(msg);
                    }
                    let c_body = comment.get("body").and_then(Value::as_str).unwrap_or("");
                    let c_id = id_to_string(comment.get("id"));
                    let created_at = comment.get("created_at").and_then(Value::as_str);
                    let updated_at = comment.get("updated_at").and_then(Value::as_str);
                    let unmodified = created_at.is_some() && created_at == updated_at;

                    if let Some(rec) = parse_record(c_body) {
                        match rec {
                            ParsedCommentRecord::Review { value, valid } => {
                                let ok_shape = valid && is_valid_review_value(&value);
                                let issue_match = ok_shape
                                    && value
                                        .get("issue")
                                        .and_then(Value::as_str)
                                        .and_then(parse_issue_info)
                                        .is_some_and(|i| i.key == key);
                                let deps: Vec<ReviewDependency> = if ok_shape {
                                    value
                                        .get("dependencies")
                                        .and_then(Value::as_array)
                                        .map(|arr| {
                                            arr.iter()
                                                .filter_map(|d| {
                                                    let dk = d.get("key")?.as_str()?;
                                                    let k = parse_issue_info(dk)?.key;
                                                    queue.push(k.clone());
                                                    Some(ReviewDependency {
                                                        key: k,
                                                        reason: d
                                                            .get("reason")
                                                            .and_then(Value::as_str)
                                                            .unwrap_or("")
                                                            .to_string(),
                                                        evidence: d
                                                            .get("evidence")
                                                            .and_then(Value::as_array)
                                                            .map(|ev| {
                                                                ev.iter()
                                                                    .filter_map(|s| {
                                                                        s.as_str()
                                                                            .map(str::to_string)
                                                                    })
                                                                    .collect()
                                                            })
                                                            .unwrap_or_default(),
                                                    })
                                                })
                                                .collect()
                                        })
                                        .unwrap_or_default()
                                } else {
                                    Vec::new()
                                };
                                reviews.push(SnapshotReview {
                                    id: c_id,
                                    analysis: if ok_shape {
                                        value
                                            .get("analysis")
                                            .and_then(Value::as_str)
                                            .unwrap_or("")
                                            .to_string()
                                    } else {
                                        String::new()
                                    },
                                    base: if ok_shape {
                                        value
                                            .get("base")
                                            .and_then(Value::as_array)
                                            .map(|a| {
                                                a.iter()
                                                    .filter_map(|s| s.as_str().map(str::to_string))
                                                    .collect()
                                            })
                                            .unwrap_or_default()
                                    } else {
                                        Vec::new()
                                    },
                                    continuation: if ok_shape {
                                        value
                                            .get("continuation")
                                            .and_then(Value::as_str)
                                            .unwrap_or("")
                                            .to_string()
                                    } else {
                                        String::new()
                                    },
                                    issue: key.clone(),
                                    inputs: if ok_shape {
                                        parse_revision_rows(value.get("inputs"))
                                    } else {
                                        Vec::new()
                                    },
                                    candidates: if ok_shape {
                                        parse_revision_rows(value.get("candidates"))
                                    } else {
                                        Vec::new()
                                    },
                                    outcome: if ok_shape {
                                        value
                                            .get("outcome")
                                            .and_then(Value::as_str)
                                            .unwrap_or("pending")
                                            .to_string()
                                    } else {
                                        "pending".to_string()
                                    },
                                    dependencies: deps,
                                    questions: if ok_shape {
                                        value
                                            .get("questions")
                                            .and_then(Value::as_array)
                                            .map(|a| {
                                                a.iter()
                                                    .filter_map(|s| s.as_str().map(str::to_string))
                                                    .collect()
                                            })
                                            .unwrap_or_default()
                                    } else {
                                        Vec::new()
                                    },
                                    effects: if ok_shape {
                                        value
                                            .get("effects")
                                            .and_then(Value::as_str)
                                            .unwrap_or("pending")
                                            .to_string()
                                    } else {
                                        "pending".to_string()
                                    },
                                    authority: c_auth,
                                    intact: unmodified && ok_shape && issue_match,
                                });
                            }
                            ParsedCommentRecord::Impact { value, valid } => {
                                let ok_shape = valid && is_valid_impact_value(&value);
                                impacts.push(SnapshotImpact {
                                    id: c_id,
                                    host: key.clone(),
                                    inputs: if ok_shape {
                                        parse_revision_rows(value.get("inputs"))
                                    } else {
                                        Vec::new()
                                    },
                                    reviews: if ok_shape {
                                        value
                                            .get("reviews")
                                            .and_then(Value::as_array)
                                            .map(|a| {
                                                a.iter()
                                                    .filter_map(|s| s.as_str().map(str::to_string))
                                                    .collect()
                                            })
                                            .unwrap_or_default()
                                    } else {
                                        Vec::new()
                                    },
                                    affected: if ok_shape {
                                        value
                                            .get("affected")
                                            .and_then(Value::as_array)
                                            .map(|a| {
                                                a.iter()
                                                    .filter_map(|s| s.as_str().map(str::to_string))
                                                    .collect()
                                            })
                                            .unwrap_or_default()
                                    } else {
                                        Vec::new()
                                    },
                                    complete: ok_shape
                                        && value
                                            .get("complete")
                                            .and_then(Value::as_bool)
                                            .unwrap_or(false),
                                    trusted: c_auth == "trusted",
                                    authority: c_auth,
                                    intact: unmodified && ok_shape,
                                });
                            }
                        }
                    } else if !is_bookkeeping(c_body) && c_auth == "trusted" && !c_id.is_empty() {
                        inputs.push(RevisionRow {
                            key: format!("{key}#issuecomment-{c_id}"),
                            revision: sha256_hex(c_body.as_bytes()),
                        });
                    }
                }
            } else if kind == "blockedBy" || kind == "blocking" {
                for linked in items {
                    let url = linked.get("html_url").and_then(Value::as_str).unwrap_or("");
                    let Some(other) = parse_issue_info(url).map(|i| i.key) else {
                        complete = false;
                        if kind == "blockedBy" {
                            cov.blocked_by = false;
                        } else {
                            cov.blocking = false;
                        }
                        let msg = format!("Relationship identity unavailable: {key}");
                        cov.missing.push(msg.clone());
                        warnings.push(msg);
                        continue;
                    };
                    let edge = if kind == "blockedBy" {
                        SnapshotEdge {
                            dependent: key.clone(),
                            blocker: other.clone(),
                        }
                    } else {
                        SnapshotEdge {
                            dependent: other.clone(),
                            blocker: key.clone(),
                        }
                    };
                    edges.push(edge);
                    queue.push(other);
                }
            }
        }

        cov.review_impact = cov.issue && cov.authority && cov.comments;
        if !cov.review_impact {
            cov.missing
                .push("Relevant impact discovery unavailable".to_string());
        }
        coverage_issues.push(cov);
    }

    let mut dedup_edges = Vec::new();
    let mut seen_e = HashSet::new();
    for e in edges {
        let id = format!("{}\n{}", e.dependent, e.blocker);
        if seen_e.insert(id) {
            dedup_edges.push(e);
        }
    }

    let captured_at = ports.now_iso();
    let snapshot = DependencySnapshot {
        repository,
        captured_at,
        complete,
        issues,
        edges: dedup_edges,
        reviews,
        impacts,
        inputs,
        coverage: Some(SnapshotCoverage {
            scope: scope_ok,
            issues: coverage_issues,
        }),
        warnings: warnings.clone(),
    };
    Ok(ReadSnapshotResult { snapshot, warnings })
}

#[derive(Debug, Clone)]
pub struct SaveRecordResult {
    pub id: String,
    pub state: String,
    pub warnings: Vec<String>,
}

fn save_record(
    repository: &str,
    issue: &str,
    value: &Value,
    kind: &str,
    ports: &dyn DependencyGithubPorts,
) -> Result<SaveRecordResult, String> {
    let info = parse_issue_info(issue).ok_or_else(|| "invalid-review".to_string())?;
    if !is_valid_repo_name(repository)
        || info.comment.is_some()
        || !same_repo(&info.repository, repository)
    {
        return Err("invalid-review".to_string());
    }
    let title = if kind == "review" {
        "Dependency review"
    } else {
        "Dependency impact"
    };
    let readable = if kind == "review" {
        let outcome = value.get("outcome").and_then(Value::as_str).unwrap_or("");
        let deps = value
            .get("dependencies")
            .and_then(Value::as_array)
            .cloned()
            .unwrap_or_default();
        let questions = value
            .get("questions")
            .and_then(Value::as_array)
            .cloned()
            .unwrap_or_default();
        let mut lines = vec![if outcome == "complete" && deps.is_empty() {
            "Dependencies checked: none.".to_string()
        } else {
            format!("Review: {outcome}.")
        }];
        for d in deps {
            lines.push(format!(
                "- {}: {}",
                d.get("key").and_then(Value::as_str).unwrap_or(""),
                d.get("reason").and_then(Value::as_str).unwrap_or("")
            ));
        }
        for q in questions {
            if let Some(s) = q.as_str() {
                lines.push(format!("Question: {s}"));
            }
        }
        lines.join("\n")
    } else {
        let complete = value
            .get("complete")
            .and_then(Value::as_bool)
            .unwrap_or(false);
        let aff = value
            .get("affected")
            .and_then(Value::as_array)
            .map(|arr| {
                arr.iter()
                    .filter_map(Value::as_str)
                    .map(|k| format!("- {k}"))
                    .collect::<Vec<_>>()
                    .join("\n")
            })
            .unwrap_or_default();
        format!(
            "Impact checked: {}.\n{aff}",
            if complete { "complete" } else { "pending" }
        )
    };
    let marker = if kind == "review" {
        REVIEW_MARKER
    } else {
        IMPACT_MARKER
    };
    let mut env_obj = serde_json::Map::new();
    env_obj.insert(
        "schema_version".into(),
        json!(format!("pdd.dependency-{kind}.v1")),
    );
    env_obj.insert(kind.into(), value.clone());
    let body = format!(
        "{readable}\n\n<!-- {marker} -->\n<details><summary>{title}</summary>\n\n```json\n{}\n```\n</details>",
        Value::Object(env_obj)
    );
    match ports.append_comment(repository, info.issue, &body) {
        Ok(id) if !id.is_empty() => Ok(SaveRecordResult {
            id,
            state: "saved".to_string(),
            warnings: Vec::new(),
        }),
        _ => Ok(SaveRecordResult {
            id: String::new(),
            state: "pending".to_string(),
            warnings: vec![
                "The comment append is unresolved; reread this analysis before retry.".to_string(),
            ],
        }),
    }
}

pub fn save_dependency_review(
    repository: &str,
    issue: &str,
    review: &Value,
    ports: &dyn DependencyGithubPorts,
) -> Result<SaveRecordResult, String> {
    if !is_valid_review_value(review)
        || review
            .get("issue")
            .and_then(Value::as_str)
            .and_then(issue_key)
            != issue_key(issue)
    {
        return Err("invalid-review".to_string());
    }
    save_record(repository, issue, review, "review", ports)
}

pub fn save_dependency_impact(
    repository: &str,
    issue: &str,
    impact: &Value,
    ports: &dyn DependencyGithubPorts,
) -> Result<SaveRecordResult, String> {
    if !is_valid_impact_value(impact) {
        return Err("invalid-review".to_string());
    }
    save_record(repository, issue, impact, "impact", ports)
}

#[derive(Debug, Clone)]
pub struct ApplyChangesResult {
    pub state: String,
    pub added: Vec<String>,
    pub warnings: Vec<String>,
}

pub fn apply_dependency_changes(
    cwd: &Path,
    repository: &str,
    issue: &str,
    review_id: &str,
    ports: &dyn DependencyGithubPorts,
) -> Result<ApplyChangesResult, String> {
    let target = parse_issue_info(issue).ok_or_else(|| "invalid-review".to_string())?;
    if !same_repo(&target.repository, repository) {
        return Err("invalid-review".to_string());
    }
    let mut added = Vec::new();
    let warnings = Vec::new();
    let pending = |text: &str, added: Vec<String>, mut w: Vec<String>| {
        w.push(text.to_string());
        Ok(ApplyChangesResult {
            state: "pending".to_string(),
            added,
            warnings: w,
        })
    };

    let Ok(snap_res) = read_dependency_snapshot(cwd, Some(repository), ports) else {
        return pending(
            "Current dependency observations are unavailable",
            added,
            warnings,
        );
    };
    let snapshot = snap_res.snapshot;
    let Some(intent) = snapshot
        .reviews
        .iter()
        .find(|r| r.id == review_id && issue_key(&r.issue).as_deref() == Some(target.key.as_str()))
        .cloned()
    else {
        return pending("No current pending intent", added, warnings);
    };
    if intent.outcome != "pending" || intent.effects != "pending" {
        return pending("No current pending intent", added, warnings);
    }

    let Ok(projected) = project_issue_graph(&snapshot) else {
        return pending("Dependency graph projection failed", added, warnings);
    };
    let accepted = projected
        .nodes
        .iter()
        .find(|n| n.key == target.key)
        .is_some_and(|n| n.review == review_id && n.review_state == "pending");
    if !accepted {
        return pending("Pending intent is no longer current", added, warnings);
    }

    for dep in &intent.dependencies {
        let Some(blk_key) = issue_key(&dep.key) else {
            return pending("Invalid blocker identity", added, warnings);
        };
        let verdict = validate_dependency_change(&snapshot, &target.key, &blk_key)?;
        if verdict.reason == "duplicate" {
            continue;
        }
        if !verdict.allowed {
            return pending(
                &format!("Refused dependency link ({})", verdict.reason),
                added,
                warnings,
            );
        }
        let Some(blk_node) = snapshot.issues.iter().find(|i| i.key == blk_key) else {
            return pending("Blocker issue identity unavailable", added, warnings);
        };
        if blk_node.node_id.is_empty() {
            return pending("Blocker REST issue id unavailable", added, warnings);
        }
        if ports
            .add_blocker(repository, target.issue, &blk_node.node_id)
            .is_err()
        {
            return pending(
                &format!("Failed to add blocker link to {blk_key}"),
                added,
                warnings,
            );
        }
        added.push(blk_key);
    }

    let mut confirmed = serde_json::to_value(&intent).map_err(|e| e.to_string())?;
    if let Some(obj) = confirmed.as_object_mut() {
        obj.remove("id");
        obj.remove("authority");
        obj.remove("intact");
        obj.insert("continuation".into(), json!(review_id));
        obj.insert("outcome".into(), json!("complete"));
        obj.insert("effects".into(), json!("confirmed"));
    }
    let saved = save_dependency_review(repository, &target.key, &confirmed, ports)?;
    if saved.state != "saved" {
        return pending(
            "Confirmation review comment is pending",
            added,
            saved.warnings,
        );
    }
    Ok(ApplyChangesResult {
        state: "applied".to_string(),
        added,
        warnings,
    })
}

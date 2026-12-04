//! GitHub claim leases, trusted collaborator filtering, atomic local tick lock,
//! native GraphQL blocked-by checks, cycle detection, and bundle resolution matching
//! `src/autopilot/claims-and-trust.mjs`.

use crate::breaker::{iso_from_ms, now_ms};
use crate::redaction::{redact_json_line, redact_outbound, FAIL_CLOSED_REDACTED};
use chrono::DateTime;
use pdd_infra::fs_safe::{open_options_mode, open_options_nofollow, set_unix_mode};

pub(crate) fn is_eloop(err: &std::io::Error) -> bool {
    #[cfg(unix)]
    {
        err.raw_os_error() == Some(libc::ELOOP)
    }
    #[cfg(not(unix))]
    {
        let _ = err;
        false
    }
}

fn open_options_nofollow_nonblock(opts: &mut OpenOptions) -> &mut OpenOptions {
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
    }
    #[cfg(not(unix))]
    {
        opts
    }
}
use pdd_infra::github::{github_origin_repository, github_reply, same_repo, GithubReply};
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, OpenOptions};
use std::io::{Read, Write};
#[cfg(unix)]
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::OnceLock;
use uuid::Uuid;

pub const CLAIM_LABEL: &str = "pdd:working";
pub const CLAIM_PREFIX: &str = "<!-- pdd:claim ";
pub const CLAIM_SUFFIX: &str = " -->";
pub const DEFAULT_LEASE_TTL_MS: i64 = 4 * 3600 * 1000;
const MAX_FUTURE_SKEW_MS: i64 = 5 * 60 * 1000;
const MAX_ZOMBIE_SKEW_MS: i64 = 15 * 60 * 1000;
const MAX_STALE_GAPS: usize = 16;

pub const BLOCKED_BY_QUERY: &str = "query($owner: String!, $repo: String!, $number: Int!) { repository(owner: $owner, name: $repo) { issue(number: $number) { blockedBy(first: 100) { nodes { id number state } pageInfo { hasNextPage } } } } }";
pub const ADD_BLOCKED_BY_MUTATION: &str = "mutation($issueId: ID!, $blockingIssueId: ID!) { addBlockedBy(input: { issueId: $issueId, blockingIssueId: $blockingIssueId }) { issue { id number } blockingIssue { id number } } }";

fn login_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[A-Za-z0-9](?:[A-Za-z0-9-]{0,37}[A-Za-z0-9])?$").expect("re"))
}

fn repo_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,99}$").expect("re"))
}

fn has_ctrl(s: &str) -> bool {
    s.chars().any(|c| (c as u32) < 0x20 || (c as u32) == 0x7f)
}

pub fn valid_login(s: &str) -> bool {
    login_re().is_match(s) && !s.contains("--")
}

pub fn valid_repo(owner: &str, repo: &str) -> bool {
    valid_login(owner) && repo_re().is_match(repo)
}

fn valid_comment_id_str(s: &str) -> bool {
    !s.is_empty() && s.len() <= 31 && !s.starts_with('0') && s.bytes().all(|b| b.is_ascii_digit())
}

fn valid_event_id_str(s: &str) -> bool {
    !s.trim().is_empty() && !has_ctrl(s) && s.len() <= 64
}

fn parse_iso_ms(s: &str) -> Option<i64> {
    DateTime::parse_from_rfc3339(s)
        .ok()
        .map(|d| d.timestamp_millis())
}

fn id_to_str(v: Option<&Value>) -> Option<String> {
    match v? {
        Value::Number(n) => n.as_u64().filter(|&x| x > 0).map(|x| x.to_string()),
        Value::String(s) if !s.trim().is_empty() => Some(s.trim().to_string()),
        _ => None,
    }
}

fn cmp_id(a: &str, b: &str) -> std::cmp::Ordering {
    if a.bytes().all(|c| c.is_ascii_digit()) && b.bytes().all(|c| c.is_ascii_digit()) {
        a.len().cmp(&b.len()).then_with(|| a.cmp(b))
    } else {
        a.cmp(b)
    }
}

#[derive(Debug, Clone)]
pub struct GhApiError {
    pub message: String,
    pub status: Option<u16>,
    pub code: String,
}

impl GhApiError {
    pub fn new(message: impl Into<String>, status: Option<u16>, code: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            status,
            code: code.into(),
        }
    }
}

pub trait GhClient: Sync {
    fn rest(&self, method: &str, path: &str, body: Option<&Value>) -> Result<Value, GhApiError>;

    fn conditional_page(&self, path: &str, _etag: Option<&str>) -> Result<GithubReply, GhApiError> {
        self.rest("GET", path, None).map(|value| GithubReply {
            status: 200,
            etag: None,
            link: None,
            rate: None,
            body: value.to_string(),
        })
    }

    fn graphql(&self, query: &str, variables: &Value) -> Result<Value, GhApiError> {
        self.rest(
            "POST",
            "graphql",
            Some(&json!({ "query": query, "variables": variables })),
        )
    }
}

pub struct NativeGhClient {
    pub env: BTreeMap<String, String>,
    pub timeout_ms: u64,
}

impl NativeGhClient {
    pub fn new(env: &BTreeMap<String, String>) -> Self {
        Self {
            env: env.clone(),
            timeout_ms: 45_000,
        }
    }
}

fn strip_interim_http(text: &str) -> &str {
    static INTERIM_RE: OnceLock<Regex> = OnceLock::new();
    let re = INTERIM_RE.get_or_init(|| Regex::new(r"^HTTP/\S+\s+1\d\d\b").expect("re"));
    let mut s = text;
    while re.is_match(s) {
        let Some(pos) = s
            .find("\r\n\r\n")
            .map(|i| i + 4)
            .or_else(|| s.find("\n\n").map(|i| i + 2))
        else {
            break;
        };
        let rest = &s[pos..];
        if !rest.starts_with("HTTP/") {
            break;
        }
        s = rest;
    }
    s
}

impl NativeGhClient {
    fn send(
        &self,
        method: &str,
        path: &str,
        body: Option<&Value>,
        etag: Option<&str>,
    ) -> Result<GithubReply, GhApiError> {
        let clean = path.trim_start_matches('/');
        let mut cmd = Command::new("gh");
        cmd.args([
            "api",
            "--include",
            "--method",
            method,
            clean,
            "-H",
            "Accept: application/vnd.github+json",
        ]);
        if let Some(etag) = etag.filter(|tag| !has_ctrl(tag)) {
            cmd.args(["-H", &format!("If-None-Match: {etag}")]);
        }
        if body.is_some() {
            cmd.args(["--input", "-"]);
        }
        cmd.envs(&self.env)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        if body.is_some() {
            cmd.stdin(Stdio::piped());
        } else {
            cmd.stdin(Stdio::null());
        }
        let mut child = cmd
            .spawn()
            .map_err(|e| GhApiError::new(format!("spawn gh: {e}"), None, "spawn_error"))?;
        if let Some(payload) = body {
            if let Some(mut stdin) = child.stdin.take() {
                let bytes = serde_json::to_vec(payload).unwrap_or_default();
                let _ = stdin.write_all(&bytes);
            }
        }
        let output = child
            .wait_with_output()
            .map_err(|e| GhApiError::new(format!("wait gh: {e}"), None, "io_error"))?;
        let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
        let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
        let text = strip_interim_http(&stdout);
        let parsed_reply = github_reply(text);
        if parsed_reply
            .as_ref()
            .is_some_and(|reply| reply.status == 304)
        {
            return Ok(parsed_reply.unwrap());
        }
        if !output.status.success() {
            let status = parsed_reply.as_ref().map(|r| r.status).or_else(|| {
                static HTTP_RE: OnceLock<Regex> = OnceLock::new();
                HTTP_RE
                    .get_or_init(|| Regex::new(r"\bHTTP ([0-9]{3})\b").expect("re"))
                    .captures(&stderr)
                    .and_then(|c| c.get(1)?.as_str().parse::<u16>().ok())
            });
            let msg = if !stderr.trim().is_empty() {
                stderr.trim().to_string()
            } else {
                format!(
                    "gh api HTTP {}",
                    status
                        .map(|s| s.to_string())
                        .unwrap_or_else(|| "error".to_string())
                )
            };
            return Err(GhApiError::new(msg, status, "gh_api_error"));
        }
        let reply = parsed_reply.unwrap_or_else(|| GithubReply {
            status: 200,
            etag: None,
            link: None,
            rate: None,
            body: text.trim().to_string(),
        });
        if !(200..300).contains(&reply.status) {
            return Err(GhApiError::new(
                format!("GitHub API HTTP {}", reply.status),
                Some(reply.status),
                "gh_api_error",
            ));
        }
        Ok(reply)
    }
}

impl GhClient for NativeGhClient {
    fn rest(&self, method: &str, path: &str, body: Option<&Value>) -> Result<Value, GhApiError> {
        let reply = self.send(method, path, body, None)?;
        if reply.status == 204 || reply.body.trim().is_empty() {
            return Ok(Value::Null);
        }
        serde_json::from_str(&reply.body).map_err(|e| {
            GhApiError::new(
                format!("parse gh json: {e}"),
                Some(reply.status),
                "invalid_response",
            )
        })
    }

    fn conditional_page(&self, path: &str, etag: Option<&str>) -> Result<GithubReply, GhApiError> {
        self.send("GET", path, None, etag)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
pub struct PinnedRepo {
    pub owner: String,
    pub repo: String,
    pub full_name: String,
}

pub fn resolve_pinned_repo(cwd: &Path) -> Result<PinnedRepo, String> {
    let cwd_str = cwd.to_string_lossy();
    if cwd_str.is_empty() || has_ctrl(&cwd_str) {
        return Err("Invalid cwd".to_string());
    }
    let out = Command::new("git")
        .args(["remote", "get-url", "origin"])
        .current_dir(cwd)
        .env("GIT_TERMINAL_PROMPT", "0")
        .stdin(Stdio::null())
        .output()
        .map_err(|_| "Unable to read git origin remote".to_string())?;
    if !out.status.success() {
        return Err("Unable to read git origin remote".to_string());
    }
    let raw = String::from_utf8_lossy(&out.stdout).trim().to_string();
    parse_pinned_repo_url(&raw)
}

pub fn parse_pinned_repo_url(raw: &str) -> Result<PinnedRepo, String> {
    let t = raw.trim();
    if t.is_empty()
        || !t.bytes().all(|b| (0x21..=0x7e).contains(&b))
        || t.contains('\\')
        || t.contains('?')
        || t.contains('%')
        || t.contains('#')
        || t.contains("/../")
        || t.contains("/./")
        || t.ends_with("/..")
        || t.ends_with("/.")
        || t.to_ascii_lowercase().ends_with(".git/")
    {
        return Err("Origin remote is not a valid GitHub repository URL".to_string());
    }
    let lo = t.to_ascii_lowercase();
    let prefixes = [
        "https://github.com/",
        "ssh://git@github.com/",
        "git@github.com:",
    ];
    let matched_prefix = prefixes.iter().find(|p| lo.starts_with(*p));
    let Some(prefix) = matched_prefix else {
        return Err("Origin remote is not a valid GitHub repository URL".to_string());
    };
    let norm = format!("{prefix}{}", &t[prefix.len()..]);
    let trimmed = norm.trim_end_matches('/');
    let Some(full) = github_origin_repository(trimmed) else {
        return Err("Origin remote is not a valid GitHub repository URL".to_string());
    };
    let mut parts = full.split('/');
    let (Some(owner), Some(repo), None) = (parts.next(), parts.next(), parts.next()) else {
        return Err("Origin remote is not a valid GitHub repository URL".to_string());
    };
    if !valid_repo(owner, repo) || repo.to_ascii_lowercase().ends_with(".git") {
        return Err("Origin remote is not a valid GitHub repository URL".to_string());
    }
    Ok(PinnedRepo {
        owner: owner.to_string(),
        repo: repo.to_string(),
        full_name: format!("{owner}/{repo}"),
    })
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TrustResult {
    pub trusted: bool,
    pub permission: Option<String>,
    pub reason: String,
}

pub fn is_trusted_collaborator(
    owner: &str,
    repo: &str,
    login: &str,
    trusted_users: &[String],
    gh: &dyn GhClient,
) -> TrustResult {
    let deny = |reason: &str, permission: Option<String>| TrustResult {
        trusted: false,
        permission,
        reason: reason.to_string(),
    };
    if !valid_repo(owner, repo) {
        return deny("invalid_repo", None);
    }
    if !valid_login(login) {
        return deny("invalid_login", None);
    }
    if trusted_users
        .iter()
        .any(|u| valid_login(u) && u.eq_ignore_ascii_case(login))
    {
        return TrustResult {
            trusted: true,
            permission: Some("trusted_user".to_string()),
            reason: "trusted_user".to_string(),
        };
    }
    let data = match gh.rest(
        "GET",
        &format!("repos/{owner}/{repo}/collaborators/{login}/permission"),
        None,
    ) {
        Ok(v) => v,
        Err(err) => {
            return deny(
                if err.status == Some(404) {
                    "not_collaborator"
                } else {
                    "api_error"
                },
                None,
            );
        }
    };
    let Some(obj) = data.as_object() else {
        return deny("api_error", None);
    };
    if let Some(du) = obj.get("user") {
        let du_login = du.get("login").and_then(Value::as_str);
        if du_login.is_none_or(|l| !l.eq_ignore_ascii_case(login)) {
            return deny("login_mismatch", None);
        }
    }
    let perm = obj.get("permission").and_then(Value::as_str);
    match perm {
        Some(p @ ("admin" | "maintain" | "write")) => TrustResult {
            trusted: true,
            permission: Some(p.to_string()),
            reason: "collaborator".to_string(),
        },
        Some(p @ ("read" | "triage" | "none")) => deny("untrusted_permission", Some(p.to_string())),
        _ => deny("unknown_permission", perm.map(str::to_string)),
    }
}

#[derive(Debug, Clone)]
pub struct FilteredComments {
    pub trusted_comments: Vec<Value>,
    pub stripped_count: usize,
    pub stripped_authors: Vec<String>,
}

fn actor_field(obj: &serde_json::Map<String, Value>, key: &str) -> (bool, Option<String>) {
    match obj.get(key) {
        None | Some(Value::Null) => (false, None),
        Some(Value::Object(m)) => {
            let login = m
                .get("login")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
                .map(str::to_string);
            (true, login)
        }
        Some(_) => (true, None),
    }
}

pub fn filter_trusted_comments(
    owner: &str,
    repo: &str,
    comments: &[Value],
    trusted_users: &[String],
    gh: &dyn GhClient,
) -> FilteredComments {
    filter_trusted_comments_with_cache(
        owner,
        repo,
        comments,
        trusted_users,
        gh,
        &mut BTreeMap::new(),
    )
}

pub(crate) fn filter_trusted_comments_with_cache(
    owner: &str,
    repo: &str,
    comments: &[Value],
    trusted_users: &[String],
    gh: &dyn GhClient,
    cache: &mut BTreeMap<String, TrustResult>,
) -> FilteredComments {
    let mut trusted_comments = Vec::new();
    let mut stripped_authors = Vec::new();
    let mut seen_stripped = BTreeSet::new();
    let mut stripped_count = 0usize;

    let mut note = |n: Option<&str>| {
        if let Some(name) = n.filter(|s| !s.is_empty()) {
            if seen_stripped.insert(name.to_ascii_lowercase()) {
                stripped_authors.push(name.to_string());
            }
        }
    };

    for c in comments {
        let Some(obj) = c.as_object() else {
            stripped_count += 1;
            continue;
        };
        let (u_pres, u_login) = actor_field(obj, "user");
        let (a_pres, a_login) = actor_field(obj, "author");
        let conflict = u_login
            .as_deref()
            .zip(a_login.as_deref())
            .is_some_and(|(u, a)| !u.eq_ignore_ascii_case(a));
        if (u_pres && u_login.is_none()) || (a_pres && a_login.is_none()) || conflict {
            stripped_count += 1;
            note(u_login.as_deref());
            note(a_login.as_deref());
            continue;
        }
        let Some(login) = u_login.or(a_login) else {
            stripped_count += 1;
            continue;
        };
        let key = login.to_ascii_lowercase();
        let res = cache
            .entry(key)
            .or_insert_with(|| is_trusted_collaborator(owner, repo, &login, trusted_users, gh));
        if res.trusted {
            trusted_comments.push(c.clone());
        } else {
            stripped_count += 1;
            note(Some(&login));
        }
    }
    FilteredComments {
        trusted_comments,
        stripped_count,
        stripped_authors,
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
#[serde(rename_all = "camelCase")]
pub struct ClaimRecord {
    pub v: i64,
    pub repository: String,
    pub issue_number: u64,
    pub coordinator_id: String,
    pub machine: String,
    pub claimed_at: String,
    pub last_seen: String,
    #[serde(default)]
    pub stale_gaps: Vec<[String; 2]>,
    pub lease_ttl_ms: i64,
    pub label_event_id: String,
    pub takeover_count: u64,
    pub supersedes_comment_id: Option<String>,
    pub released: bool,
}

fn sup_ok(tc: u64, sup: Option<&str>) -> bool {
    match tc {
        0 => sup.is_none(),
        1 => sup.is_none() || sup.is_some_and(valid_comment_id_str),
        _ => sup.is_some_and(valid_comment_id_str),
    }
}

fn is_valid_claim_record(rec: &ClaimRecord) -> bool {
    let mut parts = rec.repository.split('/');
    let (Some(o), Some(r), None) = (parts.next(), parts.next(), parts.next()) else {
        return false;
    };
    if !valid_repo(o, r)
        || rec.v != 1
        || rec.issue_number == 0
        || rec.coordinator_id.trim().is_empty()
        || has_ctrl(&rec.coordinator_id)
        || rec.machine.trim().is_empty()
        || has_ctrl(&rec.machine)
        || !valid_event_id_str(&rec.label_event_id)
        || parse_iso_ms(&rec.claimed_at).is_none()
        || parse_iso_ms(&rec.last_seen).is_none()
        || rec.lease_ttl_ms <= 0
        || rec.stale_gaps.len() > MAX_STALE_GAPS
        || !sup_ok(rec.takeover_count, rec.supersedes_comment_id.as_deref())
    {
        return false;
    }
    for [gs, ge] in &rec.stale_gaps {
        let (Some(s), Some(e)) = (parse_iso_ms(gs), parse_iso_ms(ge)) else {
            return false;
        };
        if s > e {
            return false;
        }
    }
    true
}

pub fn format_claim_comment(record: &ClaimRecord) -> Result<String, String> {
    let val = serde_json::to_value(record).map_err(|e| e.to_string())?;
    let raw_json = redact_json_line(&val, &[]);
    let parsed: Value = serde_json::from_str(&raw_json).map_err(|e| e.to_string())?;
    let summary = redact_outbound(
        &format!(
            "PDD Autopilot claim ({}): coordinator={} machine={} takeover={}",
            if record.released {
                "released"
            } else {
                "active"
            },
            record.coordinator_id,
            record.machine,
            record.takeover_count
        ),
        &[],
    );
    if parsed.get("v").and_then(Value::as_i64) != Some(1) || summary == FAIL_CLOSED_REDACTED {
        return Err("Claim redaction failed closed".to_string());
    }
    let safe_summary = summary.replace("<!--", "[!--").replace("-->", "--]");
    let safe_json = raw_json.replace('<', "\\u003c").replace('>', "\\u003e");
    Ok(format!(
        "{safe_summary}\n\n{CLAIM_PREFIX}{safe_json}{CLAIM_SUFFIX}"
    ))
}

pub fn parse_claim_marker(body: &str) -> Option<ClaimRecord> {
    let mut pos = 0usize;
    let mut last: Option<ClaimRecord> = None;
    let try_slice = |a: usize, b: usize, out: &mut Option<ClaimRecord>| -> bool {
        let slice = &body[a + CLAIM_PREFIX.len()..b];
        if let Ok(rec) = serde_json::from_str::<ClaimRecord>(slice) {
            if is_valid_claim_record(&rec) {
                *out = Some(rec);
                return true;
            }
        }
        false
    };
    while pos < body.len() {
        let Some(rel_s) = body[pos..].find(CLAIM_PREFIX) else {
            break;
        };
        let s = pos + rel_s;
        let search_from = s + CLAIM_PREFIX.len();
        let Some(rel_e) = body[search_from..].find(CLAIM_SUFFIX) else {
            break;
        };
        let e = search_from + rel_e;
        pos = e + CLAIM_SUFFIX.len();
        let mut ok = false;
        let mut cur_end = e;
        for _ in 0..4 {
            let Some(p) = body[s..cur_end].rfind(CLAIM_PREFIX).map(|off| s + off) else {
                break;
            };
            if try_slice(p, e, &mut last) {
                ok = true;
                break;
            }
            if p == 0 {
                break;
            }
            cur_end = p;
        }
        if !ok {
            let _ = try_slice(s, e, &mut last);
        }
    }
    last
}

fn list_pages(gh: &dyn GhClient, base_path: &str) -> Result<Vec<Value>, String> {
    let mut items = Vec::new();
    for page in 1..=25 {
        let data = gh
            .rest(
                "GET",
                &format!("{base_path}?per_page=100&page={page}"),
                None,
            )
            .map_err(|e| e.message)?;
        let Some(arr) = data.as_array() else {
            return Err(format!("Expected array from {base_path}"));
        };
        let len = arr.len();
        items.extend(arr.iter().cloned());
        if len < 100 {
            return Ok(items);
        }
    }
    Err(format!("Pagination limit exceeded for {base_path}"))
}

fn find_current_epoch(timeline: &[Value]) -> Option<&Value> {
    let mut epoch: Option<&Value> = None;
    for ev in timeline {
        let Some(obj) = ev.as_object() else {
            continue;
        };
        let lbl = obj
            .get("label")
            .and_then(|l| l.get("name"))
            .and_then(Value::as_str);
        if lbl != Some(CLAIM_LABEL) {
            continue;
        }
        match obj.get("event").and_then(Value::as_str) {
            Some("unlabeled") => epoch = None,
            Some("labeled")
                if epoch.is_none()
                    && id_to_str(obj.get("id")).is_some_and(|s| valid_event_id_str(&s)) =>
            {
                epoch = Some(ev);
            }
            _ => {}
        }
    }
    epoch
}

struct ActiveClaim {
    coordinator_id: Option<String>,
    label_event_id: String,
    comment_id: Option<String>,
    takeover_count: u64,
    record: Option<ClaimRecord>,
    claimed_ms: Option<i64>,
    last_seen_ms: Option<i64>,
    lease_ttl_ms: i64,
    released: bool,
    orphan: bool,
    stale: bool,
}

fn resolve_active_claim(
    owner: &str,
    repo: &str,
    issue_number: u64,
    timeline: &[Value],
    comments: &[Value],
    fallback_ttl_ms: i64,
    now: i64,
) -> Option<ActiveClaim> {
    let epoch = find_current_epoch(timeline)?;
    let ep_id = id_to_str(epoch.get("id"))?;
    let ep_ms = epoch
        .get("created_at")
        .and_then(Value::as_str)
        .and_then(parse_iso_ms);
    let ep_actor = epoch
        .get("actor")
        .and_then(|a| a.get("login"))
        .and_then(Value::as_str)
        .map(str::to_string);

    let full_repo = format!("{owner}/{repo}");
    let mut matched: Vec<(&Value, String, ClaimRecord)> = comments
        .iter()
        .filter_map(|c| {
            let cid = id_to_str(c.get("id")).filter(|s| valid_comment_id_str(s))?;
            let body = c.get("body").and_then(Value::as_str)?;
            let rec = parse_claim_marker(body)?;
            if same_repo(&rec.repository, &full_repo)
                && rec.issue_number == issue_number
                && rec.label_event_id == ep_id
            {
                Some((c, cid, rec))
            } else {
                None
            }
        })
        .collect();
    matched.sort_by(|a, b| cmp_id(&a.1, &b.1));

    let gen0 = matched.iter().find(|(c, _, rec)| {
        if rec.takeover_count != 0 {
            return false;
        }
        let author = c
            .get("user")
            .or_else(|| c.get("author"))
            .and_then(|u| u.get("login"))
            .and_then(Value::as_str);
        match (ep_actor.as_deref(), author) {
            (Some(ea), Some(a)) => ea.eq_ignore_ascii_case(a),
            _ => true,
        }
    });

    let build_active = |entry: Option<&(&Value, String, ClaimRecord)>, gen: u64| -> ActiveClaim {
        match entry {
            None => {
                let stale = ep_ms.is_some_and(|t| now - t >= fallback_ttl_ms);
                ActiveClaim {
                    coordinator_id: ep_actor.clone(),
                    label_event_id: ep_id.clone(),
                    comment_id: None,
                    takeover_count: 0,
                    record: None,
                    claimed_ms: ep_ms,
                    last_seen_ms: ep_ms,
                    lease_ttl_ms: fallback_ttl_ms,
                    released: false,
                    orphan: true,
                    stale,
                }
            }
            Some((c, cid, rec)) => {
                let ttl = if rec.lease_ttl_ms > 0 {
                    rec.lease_ttl_ms
                } else {
                    fallback_ttl_ms
                };
                let f_skew = MAX_FUTURE_SKEW_MS.min(ttl / 4);
                let z_skew = MAX_ZOMBIE_SKEW_MS.min(f_skew.max(ttl / 2));
                let c_created = c
                    .get("created_at")
                    .and_then(Value::as_str)
                    .and_then(parse_iso_ms);
                let c_updated = c
                    .get("updated_at")
                    .and_then(Value::as_str)
                    .and_then(parse_iso_ms);
                let raw_c = parse_iso_ms(&rec.claimed_at).unwrap_or(now);
                let raw_l = parse_iso_ms(&rec.last_seen).unwrap_or(raw_c);
                let clamp = |raw: i64, srv: Option<i64>, fb: i64| -> i64 {
                    if let Some(s) = srv.filter(|&s| s <= now + MAX_ZOMBIE_SKEW_MS) {
                        if raw > s + f_skew {
                            return s.min(now);
                        }
                    }
                    if raw > now + f_skew {
                        if raw <= now + z_skew {
                            now
                        } else {
                            fb.min(now)
                        }
                    } else {
                        raw
                    }
                };
                let claimed_ms = clamp(raw_c, c_created, c_created.or(ep_ms).unwrap_or(now));
                let last_seen_ms = clamp(
                    raw_l,
                    c_updated,
                    c_updated.or(c_created).unwrap_or(claimed_ms),
                );
                let stale = rec.released || (now - last_seen_ms >= ttl);
                ActiveClaim {
                    coordinator_id: Some(rec.coordinator_id.clone()),
                    label_event_id: ep_id.clone(),
                    comment_id: Some(cid.clone()),
                    takeover_count: gen,
                    record: Some(rec.clone()),
                    claimed_ms: Some(claimed_ms),
                    last_seen_ms: Some(last_seen_ms),
                    lease_ttl_ms: ttl,
                    released: rec.released,
                    orphan: false,
                    stale,
                }
            }
        }
    };

    let can_takeover = |active: &ActiveClaim, cand: &(&Value, String, ClaimRecord)| -> bool {
        let Some(c_claimed) = parse_iso_ms(&cand.2.claimed_at) else {
            return false;
        };
        let ttl = active.lease_ttl_ms;
        let f_skew = MAX_FUTURE_SKEW_MS.min(ttl / 4);
        let eff_ms = c_claimed.min(now);
        if active.released {
            return active.last_seen_ms.is_none_or(|ls| eff_ms >= ls - f_skew);
        }
        let (Some(a_claim), Some(a_last)) = (active.claimed_ms, active.last_seen_ms) else {
            return false;
        };
        if eff_ms - a_claim < ttl {
            return false;
        }
        if eff_ms - a_last >= ttl {
            return true;
        }
        if let Some(ref rec) = active.record {
            for [gs_str, ge_str] in &rec.stale_gaps {
                if let (Some(gs), Some(ge)) = (parse_iso_ms(gs_str), parse_iso_ms(ge_str)) {
                    if ge - gs >= ttl && gs >= a_claim - f_skew && eff_ms >= gs + ttl {
                        return true;
                    }
                }
            }
        }
        false
    };

    let mut active = build_active(gen0, 0);
    let mut gen = 1u64;
    loop {
        let next = matched.iter().find(|cand| {
            if cand.2.takeover_count != gen {
                return false;
            }
            let link_ok = match active.comment_id.as_deref() {
                Some(aid) => {
                    cmp_id(&cand.1, aid) == std::cmp::Ordering::Greater
                        && cand.2.supersedes_comment_id.as_deref() == Some(aid)
                }
                None => cand.2.supersedes_comment_id.is_none(),
            };
            link_ok && can_takeover(&active, cand)
        });
        let Some(n) = next else {
            break;
        };
        active = build_active(Some(n), gen);
        gen += 1;
    }
    Some(active)
}

fn read_live_claim(
    owner: &str,
    repo: &str,
    issue_number: u64,
    lease_ttl_ms: i64,
    now: i64,
    trusted_users: &[String],
    gh: &dyn GhClient,
) -> Result<Option<ActiveClaim>, String> {
    let base = format!("repos/{owner}/{repo}/issues/{issue_number}");
    let timeline = list_pages(gh, &format!("{base}/timeline"))?;
    let raw_comments = list_pages(gh, &format!("{base}/comments"))?;
    let filt = filter_trusted_comments(owner, repo, &raw_comments, trusted_users, gh);
    Ok(resolve_active_claim(
        owner,
        repo,
        issue_number,
        &timeline,
        &filt.trusted_comments,
        lease_ttl_ms,
        now,
    ))
}

#[derive(Debug, Clone)]
pub struct ClaimOutcome {
    pub claimed: bool,
    pub owner: Option<String>,
    pub label_event_id: Option<String>,
    pub comment_id: Option<String>,
    pub takeover_count: u64,
    pub supersedes_comment_id: Option<String>,
    pub claim_record: Option<ClaimRecord>,
    pub reason: String,
}

#[allow(clippy::too_many_arguments)]
pub fn claim_issue(
    owner: &str,
    repo: &str,
    issue_number: u64,
    coordinator_id: &str,
    machine: &str,
    lease_ttl_ms: i64,
    max_takeovers: u64,
    now_override_ms: Option<i64>,
    trusted_users: &[String],
    gh: &dyn GhClient,
) -> Result<ClaimOutcome, String> {
    if !valid_repo(owner, repo) || issue_number == 0 || lease_ttl_ms <= 0 {
        return Err("Invalid claimIssue arguments".to_string());
    }
    let now = now_override_ms.unwrap_or_else(now_ms);
    let safe_coord = redact_outbound(coordinator_id.trim(), &[]);
    let safe_machine = redact_outbound(machine.trim(), &[]);
    if safe_coord.is_empty()
        || safe_coord == FAIL_CLOSED_REDACTED
        || safe_machine.is_empty()
        || safe_machine == FAIL_CLOSED_REDACTED
    {
        return Err("Invalid coordinatorId or machine".to_string());
    }
    let base = format!("repos/{owner}/{repo}/issues/{issue_number}");
    let pre = read_live_claim(
        owner,
        repo,
        issue_number,
        lease_ttl_ms,
        now,
        trusted_users,
        gh,
    )?;
    if let Some(ref p) = pre {
        if !p.stale {
            let owned = !p.orphan && p.coordinator_id.as_deref() == Some(safe_coord.as_str());
            return Ok(ClaimOutcome {
                claimed: owned,
                owner: p.coordinator_id.clone(),
                label_event_id: Some(p.label_event_id.clone()),
                comment_id: p.comment_id.clone(),
                takeover_count: p.takeover_count,
                supersedes_comment_id: p
                    .record
                    .as_ref()
                    .and_then(|r| r.supersedes_comment_id.clone()),
                claim_record: owned.then(|| p.record.clone()).flatten(),
                reason: if owned {
                    "already-owned".to_string()
                } else {
                    "already-claimed".to_string()
                },
            });
        }
        if p.takeover_count >= max_takeovers {
            return Ok(ClaimOutcome {
                claimed: false,
                owner: p.coordinator_id.clone(),
                label_event_id: Some(p.label_event_id.clone()),
                comment_id: p.comment_id.clone(),
                takeover_count: p.takeover_count,
                supersedes_comment_id: p
                    .record
                    .as_ref()
                    .and_then(|r| r.supersedes_comment_id.clone()),
                claim_record: None,
                reason: "max-takeovers-exceeded".to_string(),
            });
        }
    }

    let (mut next_takeover, mut supersedes, mut is_takeover) = match pre {
        Some(ref p) if p.stale => (p.takeover_count + 1, p.comment_id.clone(), true),
        _ => (0, None, false),
    };
    let _ = gh
        .rest(
            "POST",
            &format!("{base}/labels"),
            Some(&json!({ "labels": [CLAIM_LABEL] })),
        )
        .map_err(|e| e.message)?;
    let timeline = list_pages(gh, &format!("{base}/timeline"))?;
    let Some(epoch) = find_current_epoch(&timeline) else {
        return Ok(ClaimOutcome {
            claimed: false,
            owner: None,
            label_event_id: None,
            comment_id: None,
            takeover_count: 0,
            supersedes_comment_id: None,
            claim_record: None,
            reason: "no-label-event".to_string(),
        });
    };
    let ep_id = id_to_str(epoch.get("id")).ok_or_else(|| "Missing label event id".to_string())?;
    if is_takeover && pre.as_ref().is_some_and(|p| p.label_event_id != ep_id) {
        next_takeover = 0;
        supersedes = None;
        is_takeover = false;
    }
    let iso = iso_from_ms(now);
    let record = ClaimRecord {
        v: 1,
        repository: format!("{owner}/{repo}"),
        issue_number,
        coordinator_id: safe_coord.clone(),
        machine: safe_machine,
        claimed_at: iso.clone(),
        last_seen: iso,
        stale_gaps: Vec::new(),
        lease_ttl_ms,
        label_event_id: ep_id.clone(),
        takeover_count: next_takeover,
        supersedes_comment_id: supersedes.clone(),
        released: false,
    };
    let comment_body = format_claim_comment(&record)?;
    let created = gh
        .rest(
            "POST",
            &format!("{base}/comments"),
            Some(&json!({ "body": comment_body })),
        )
        .map_err(|e| e.message)?;
    let my_cid = id_to_str(created.get("id"))
        .filter(|s| valid_comment_id_str(s))
        .ok_or_else(|| "Claim comment creation returned invalid id".to_string())?;

    let active = read_live_claim(
        owner,
        repo,
        issue_number,
        lease_ttl_ms,
        now,
        trusted_users,
        gh,
    )?;
    if let Some(ref a) = active {
        if a.comment_id.as_deref() == Some(my_cid.as_str()) && a.label_event_id == ep_id {
            return Ok(ClaimOutcome {
                claimed: true,
                owner: Some(safe_coord),
                label_event_id: Some(ep_id),
                comment_id: Some(my_cid),
                takeover_count: next_takeover,
                supersedes_comment_id: supersedes,
                claim_record: Some(a.record.clone().unwrap_or(record)),
                reason: if is_takeover {
                    "takeover".to_string()
                } else {
                    "claimed".to_string()
                },
            });
        }
    }
    // Lost race: delete our comment cleanly
    let _ = gh.rest(
        "DELETE",
        &format!("repos/{owner}/{repo}/issues/comments/{my_cid}"),
        None,
    );
    Ok(ClaimOutcome {
        claimed: false,
        owner: active.as_ref().and_then(|a| a.coordinator_id.clone()),
        label_event_id: active
            .as_ref()
            .map(|a| a.label_event_id.clone())
            .or(Some(ep_id)),
        comment_id: active.as_ref().and_then(|a| a.comment_id.clone()),
        takeover_count: active.as_ref().map(|a| a.takeover_count).unwrap_or(0),
        supersedes_comment_id: active
            .as_ref()
            .and_then(|a| a.record.as_ref())
            .and_then(|r| r.supersedes_comment_id.clone()),
        claim_record: None,
        reason: "lost-race".to_string(),
    })
}

pub struct HeartbeatOutcome {
    pub updated: bool,
    pub comment_id: String,
    pub owner: Option<String>,
    pub last_seen: Option<String>,
    pub claim_record: Option<ClaimRecord>,
    pub reason: String,
}

#[allow(clippy::too_many_arguments)]
pub fn heartbeat_claim(
    owner: &str,
    repo: &str,
    comment_id: &str,
    claim_record: &ClaimRecord,
    lease_ttl_ms: Option<i64>,
    now_override_ms: Option<i64>,
    trusted_users: &[String],
    gh: &dyn GhClient,
) -> Result<HeartbeatOutcome, String> {
    if !valid_repo(owner, repo)
        || !valid_comment_id_str(comment_id)
        || !is_valid_claim_record(claim_record)
    {
        return Err("Invalid heartbeat arguments".to_string());
    }
    let now = now_override_ms.unwrap_or_else(now_ms);
    let ttl = lease_ttl_ms.unwrap_or(claim_record.lease_ttl_ms);
    let active = read_live_claim(
        owner,
        repo,
        claim_record.issue_number,
        ttl,
        now,
        trusted_users,
        gh,
    )?;
    let Some(a) = active else {
        return Ok(HeartbeatOutcome {
            updated: false,
            comment_id: comment_id.to_string(),
            owner: None,
            last_seen: None,
            claim_record: None,
            reason: "not-claimed".to_string(),
        });
    };
    if a.orphan
        || a.released
        || a.coordinator_id.as_deref() != Some(claim_record.coordinator_id.as_str())
        || a.takeover_count != claim_record.takeover_count
        || a.label_event_id != claim_record.label_event_id
        || a.comment_id.as_deref() != Some(comment_id)
    {
        return Ok(HeartbeatOutcome {
            updated: false,
            comment_id: comment_id.to_string(),
            owner: a.coordinator_id,
            last_seen: None,
            claim_record: None,
            reason: "not-owner".to_string(),
        });
    }
    let srv_rec = a.record.as_ref().unwrap_or(claim_record);
    let prev_ms = parse_iso_ms(&srv_rec.last_seen).or(a.last_seen_ms);
    let eff_ms = prev_ms.map(|p| now.max(p)).unwrap_or(now);
    let last_seen = iso_from_ms(eff_ms);
    let mut stale_gaps = srv_rec.stale_gaps.clone();
    if let Some(p) = prev_ms {
        if eff_ms - p >= a.lease_ttl_ms {
            stale_gaps.push([iso_from_ms(p), last_seen.clone()]);
            if stale_gaps.len() > MAX_STALE_GAPS {
                let drop_n = stale_gaps.len() - MAX_STALE_GAPS;
                stale_gaps.drain(..drop_n);
            }
        }
    }
    let next_rec = ClaimRecord {
        v: 1,
        repository: format!("{owner}/{repo}"),
        issue_number: claim_record.issue_number,
        coordinator_id: claim_record.coordinator_id.clone(),
        machine: claim_record.machine.clone(),
        claimed_at: srv_rec.claimed_at.clone(),
        last_seen: last_seen.clone(),
        stale_gaps,
        lease_ttl_ms: a.lease_ttl_ms,
        label_event_id: a.label_event_id,
        takeover_count: a.takeover_count,
        supersedes_comment_id: srv_rec.supersedes_comment_id.clone(),
        released: false,
    };
    let body = format_claim_comment(&next_rec)?;
    let _ = gh
        .rest(
            "PATCH",
            &format!("repos/{owner}/{repo}/issues/comments/{comment_id}"),
            Some(&json!({ "body": body })),
        )
        .map_err(|e| e.message)?;
    Ok(HeartbeatOutcome {
        updated: true,
        comment_id: comment_id.to_string(),
        owner: Some(next_rec.coordinator_id.clone()),
        last_seen: Some(last_seen),
        claim_record: Some(next_rec),
        reason: "updated".to_string(),
    })
}

pub struct ReleaseClaimOutcome {
    pub released: bool,
    pub owner: Option<String>,
    pub reason: String,
}

#[allow(clippy::too_many_arguments)]
pub fn release_claim(
    owner: &str,
    repo: &str,
    issue_number: u64,
    coordinator_id: &str,
    label_event_id: Option<&str>,
    comment_id: Option<&str>,
    lease_ttl_ms: Option<i64>,
    now_override_ms: Option<i64>,
    trusted_users: &[String],
    gh: &dyn GhClient,
) -> Result<ReleaseClaimOutcome, String> {
    if !valid_repo(owner, repo) || issue_number == 0 {
        return Err("Invalid releaseClaim arguments".to_string());
    }
    let now = now_override_ms.unwrap_or_else(now_ms);
    let safe_coord = redact_outbound(coordinator_id.trim(), &[]);
    let active = read_live_claim(
        owner,
        repo,
        issue_number,
        lease_ttl_ms.unwrap_or(DEFAULT_LEASE_TTL_MS),
        now,
        trusted_users,
        gh,
    )?;
    let Some(a) = active else {
        return Ok(ReleaseClaimOutcome {
            released: false,
            owner: None,
            reason: "not-claimed".to_string(),
        });
    };
    if a.orphan
        || a.coordinator_id.as_deref() != Some(safe_coord.as_str())
        || label_event_id.is_some_and(|id| a.label_event_id != id)
        || comment_id.is_some_and(|cid| a.comment_id.as_deref() != Some(cid))
    {
        return Ok(ReleaseClaimOutcome {
            released: false,
            owner: a.coordinator_id,
            reason: "not-owner".to_string(),
        });
    }
    let _ = gh.rest(
        "DELETE",
        &format!("repos/{owner}/{repo}/issues/{issue_number}/labels/pdd%3Aworking"),
        None,
    );
    if let (Some(cid), Some(mut rec)) = (a.comment_id, a.record) {
        let eff_ms = a.last_seen_ms.map(|ls| now.max(ls)).unwrap_or(now);
        rec.last_seen = iso_from_ms(eff_ms);
        rec.released = true;
        if let Ok(body) = format_claim_comment(&rec) {
            let _ = gh.rest(
                "PATCH",
                &format!("repos/{owner}/{repo}/issues/comments/{cid}"),
                Some(&json!({ "body": body })),
            );
        }
    }
    Ok(ReleaseClaimOutcome {
        released: true,
        owner: Some(safe_coord),
        reason: "released".to_string(),
    })
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
pub struct LockHolder {
    pub pid: u32,
    pub token: String,
    pub created_at: i64,
}

#[derive(Debug, Clone)]
pub struct LocalTickLockHandle {
    pub acquired: bool,
    pub lock_path: PathBuf,
    pub pid: Option<u32>,
    pub token: Option<String>,
    pub created_at: Option<i64>,
    pub ino: Option<u64>,
    pub dev: Option<u64>,
    pub holder: Option<LockHolder>,
    pub reason: String,
}

fn pid_alive(pid: u32) -> bool {
    if pid == 0 {
        return false;
    }
    #[cfg(unix)]
    {
        let res = unsafe { libc::kill(pid as libc::pid_t, 0) };
        if res == 0 {
            return true;
        }
        let err = std::io::Error::last_os_error().raw_os_error().unwrap_or(0);
        err == libc::EPERM
    }
    #[cfg(not(unix))]
    {
        true
    }
}

fn meta_ino_dev(meta: &fs::Metadata) -> (u64, u64) {
    #[cfg(unix)]
    {
        (meta.ino(), meta.dev())
    }
    #[cfg(not(unix))]
    {
        (meta.len(), 0)
    }
}

type LockSnapshot = (String, u64, u64, Option<LockHolder>);

fn read_lock_snapshot(path: &Path) -> Result<Option<LockSnapshot>, String> {
    let mut ropts = OpenOptions::new();
    ropts.read(true);
    open_options_nofollow_nonblock(&mut ropts);
    let file = match ropts.open(path) {
        Ok(f) => f,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) if is_eloop(&e) => {
            return Err(format!("Symlink rejected at {}", path.display()));
        }
        Err(e) => return Err(e.to_string()),
    };
    let meta = file.metadata().map_err(|e| e.to_string())?;
    if !meta.is_file() {
        return Err(format!("Non-file lock path {}", path.display()));
    }
    let mut buf = Vec::new();
    file.take(4097)
        .read_to_end(&mut buf)
        .map_err(|e| e.to_string())?;
    let raw = String::from_utf8_lossy(&buf).into_owned();
    let parsed = if !buf.is_empty() && buf.len() <= 4096 {
        serde_json::from_str::<LockHolder>(&raw).ok().filter(|h| {
            h.pid > 0 && h.token.len() >= 8 && h.token.len() <= 128 && !has_ctrl(&h.token)
        })
    } else {
        None
    };
    let (ino, dev) = meta_ino_dev(&meta);
    Ok(Some((raw, ino, dev, parsed)))
}

fn write_excl_lock(path: &Path, payload: &str) -> Result<Option<(u64, u64)>, String> {
    let mut wopts = OpenOptions::new();
    wopts.write(true).create_new(true);
    open_options_mode(&mut wopts, 0o600);
    open_options_nofollow(&mut wopts);
    let mut f = match wopts.open(path) {
        Ok(f) => f,
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => return Ok(None),
        Err(e) if is_eloop(&e) => {
            return Err(format!("Symlink rejected at {}", path.display()));
        }
        Err(e) => return Err(e.to_string()),
    };
    f.write_all(payload.as_bytes()).map_err(|e| e.to_string())?;
    let _ = f.sync_all();
    let meta = f.metadata().map_err(|e| e.to_string())?;
    Ok(Some(meta_ino_dev(&meta)))
}

fn publish_lock(lock_path: &Path, payload: &str) -> Result<Option<(u64, u64)>, String> {
    let tmp = PathBuf::from(format!(
        "{}.{}.{}.tmp",
        lock_path.display(),
        std::process::id(),
        Uuid::new_v4().simple()
    ));
    let Some(st) = write_excl_lock(&tmp, payload)? else {
        return Ok(None);
    };
    let res = match fs::hard_link(&tmp, lock_path) {
        Ok(()) => Ok(Some(st)),
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => Ok(None),
        Err(e)
            if {
                #[cfg(unix)]
                {
                    matches!(
                        e.raw_os_error(),
                        Some(libc::EXDEV | libc::ENOTSUP | libc::EPERM)
                    )
                }
                #[cfg(not(unix))]
                {
                    let _ = &e;
                    true
                }
            } =>
        {
            write_excl_lock(lock_path, payload)
        }
        Err(e) => Err(e.to_string()),
    };
    let _ = fs::remove_file(&tmp);
    res
}

fn assert_safe_lock_dir(lock_path: &Path, create: bool) -> Result<(), String> {
    let Some(dir) = lock_path.parent() else {
        return Err("Invalid lockPath".to_string());
    };
    let st = match fs::symlink_metadata(dir) {
        Ok(s) => s,
        Err(e) if create && e.kind() == std::io::ErrorKind::NotFound => {
            fs::create_dir_all(dir).map_err(|ce| ce.to_string())?;
            let _ = set_unix_mode(dir, 0o700);
            fs::symlink_metadata(dir).map_err(|se| se.to_string())?
        }
        Err(e) => return Err(e.to_string()),
    };
    if st.file_type().is_symlink() || !st.is_dir() {
        return Err("Lock directory must not be a symlink".to_string());
    }
    Ok(())
}

pub fn acquire_local_tick_lock(
    lock_path: &Path,
    ttl_ms: i64,
    now_override_ms: Option<i64>,
    pid_override: Option<u32>,
) -> Result<LocalTickLockHandle, String> {
    let lp_str = lock_path.to_string_lossy();
    if lp_str.is_empty() || has_ctrl(&lp_str) || lp_str.ends_with('/') || lp_str.ends_with('\\') {
        return Err("Invalid lockPath".to_string());
    }
    if ttl_ms <= 0 {
        return Err("Invalid ttlMs".to_string());
    }
    let pid = pid_override.unwrap_or_else(std::process::id);
    if pid == 0 {
        return Err("Invalid pid".to_string());
    }
    let now = now_override_ms.unwrap_or_else(now_ms);
    let token = Uuid::new_v4().to_string();
    let payload = serde_json::to_string(&LockHolder {
        pid,
        token: token.clone(),
        created_at: now,
    })
    .unwrap_or_default();
    assert_safe_lock_dir(lock_path, true)?;

    for _ in 0..4 {
        if let Some((ino, dev)) = publish_lock(lock_path, &payload)? {
            return Ok(LocalTickLockHandle {
                acquired: true,
                lock_path: lock_path.to_path_buf(),
                pid: Some(pid),
                token: Some(token),
                created_at: Some(now),
                ino: Some(ino),
                dev: Some(dev),
                holder: None,
                reason: "acquired".to_string(),
            });
        }
        let Some((raw, ino, dev, parsed)) = read_lock_snapshot(lock_path)? else {
            continue;
        };
        let is_stale = match &parsed {
            None => true,
            Some(h) => !pid_alive(h.pid) || now - h.created_at >= ttl_ms,
        };
        if !is_stale {
            return Ok(LocalTickLockHandle {
                acquired: false,
                lock_path: lock_path.to_path_buf(),
                pid: None,
                token: None,
                created_at: None,
                ino: None,
                dev: None,
                holder: parsed,
                reason: "locked".to_string(),
            });
        }
        if let Some((cur_raw, cur_ino, cur_dev, _)) = read_lock_snapshot(lock_path)? {
            if cur_raw == raw && cur_ino == ino && cur_dev == dev {
                let _ = fs::remove_file(lock_path);
                if let Some((ino2, dev2)) = publish_lock(lock_path, &payload)? {
                    return Ok(LocalTickLockHandle {
                        acquired: true,
                        lock_path: lock_path.to_path_buf(),
                        pid: Some(pid),
                        token: Some(token),
                        created_at: Some(now),
                        ino: Some(ino2),
                        dev: Some(dev2),
                        holder: None,
                        reason: "reclaimed".to_string(),
                    });
                }
            }
        }
    }
    let holder = read_lock_snapshot(lock_path)
        .ok()
        .flatten()
        .and_then(|(_, _, _, p)| p);
    Ok(LocalTickLockHandle {
        acquired: false,
        lock_path: lock_path.to_path_buf(),
        pid: None,
        token: None,
        created_at: None,
        ino: None,
        dev: None,
        holder,
        reason: "locked".to_string(),
    })
}

pub fn release_local_tick_lock(handle: &LocalTickLockHandle) -> (bool, String) {
    if !handle.acquired {
        return (false, "not_acquired".to_string());
    }
    let (Some(pid), Some(ref token)) = (handle.pid, &handle.token) else {
        return (false, "not_acquired".to_string());
    };
    if assert_safe_lock_dir(&handle.lock_path, false).is_err() {
        return (false, "symlink_rejected".to_string());
    }
    let snap = match read_lock_snapshot(&handle.lock_path) {
        Ok(Some(s)) => s,
        Ok(None) => return (false, "already_released".to_string()),
        Err(_) => return (false, "release_error".to_string()),
    };
    let owner_ok = snap
        .3
        .as_ref()
        .is_some_and(|h| h.pid == pid && h.token == *token)
        && handle.ino.is_none_or(|i| i == snap.1)
        && handle.dev.is_none_or(|d| d == snap.2);
    if !owner_ok {
        return (false, "owner_mismatch".to_string());
    }
    match fs::remove_file(&handle.lock_path) {
        Ok(()) => (true, "released".to_string()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (true, "released".to_string()),
        Err(_) => (false, "release_error".to_string()),
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct OpenBlocker {
    pub id: String,
    pub number: u64,
    pub state: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
pub struct BlockedByResult {
    pub blocked: bool,
    pub open_blockers: Vec<OpenBlocker>,
    pub truncated: bool,
    pub reason: String,
}

pub fn fetch_blocked_by(
    owner: &str,
    repo: &str,
    issue_number: u64,
    gh: &dyn GhClient,
) -> BlockedByResult {
    let deny = |reason: &str, open: Vec<OpenBlocker>, truncated: bool| BlockedByResult {
        blocked: true,
        open_blockers: open,
        truncated,
        reason: reason.to_string(),
    };
    if !valid_repo(owner, repo) || issue_number == 0 {
        return deny("invalid-input", Vec::new(), false);
    }
    let res = match gh.graphql(
        BLOCKED_BY_QUERY,
        &json!({ "owner": owner, "repo": repo, "number": issue_number }),
    ) {
        Ok(v) => v,
        Err(_) => return deny("graphql-error", Vec::new(), false),
    };
    let Some(obj) = res.as_object() else {
        return deny("malformed-response", Vec::new(), false);
    };
    if let Some(errs) = obj.get("errors") {
        if !errs.as_array().is_some_and(Vec::is_empty) {
            return deny("graphql-errors", Vec::new(), false);
        }
    }
    let Some(bb) = res
        .pointer("/data/repository/issue/blockedBy")
        .and_then(Value::as_object)
    else {
        return deny("missing-issue-data", Vec::new(), false);
    };
    let Some(nodes) = bb.get("nodes").and_then(Value::as_array) else {
        return deny("malformed-response", Vec::new(), false);
    };
    let Some(has_next) = bb
        .get("pageInfo")
        .and_then(|pi| pi.get("hasNextPage"))
        .and_then(Value::as_bool)
    else {
        return deny("malformed-response", Vec::new(), false);
    };
    let mut open = Vec::new();
    for n in nodes {
        let Some(no) = n.as_object() else {
            return deny("malformed-blocker-node", open, has_next);
        };
        let Some(id) = no
            .get("id")
            .and_then(Value::as_str)
            .filter(|s| !s.trim().is_empty() && !has_ctrl(s))
        else {
            return deny("malformed-blocker-node", open, has_next);
        };
        let Some(num) = no.get("number").and_then(Value::as_u64).filter(|&x| x > 0) else {
            return deny("malformed-blocker-node", open, has_next);
        };
        let Some(st) = no
            .get("state")
            .and_then(Value::as_str)
            .filter(|s| *s == "OPEN" || *s == "CLOSED")
        else {
            return deny("malformed-blocker-node", open, has_next);
        };
        if st == "OPEN" {
            open.push(OpenBlocker {
                id: id.to_string(),
                number: num,
                state: st.to_string(),
            });
        }
    }
    if has_next {
        deny("truncated", open, true)
    } else if !open.is_empty() {
        deny("open-blockers", open, false)
    } else {
        BlockedByResult {
            blocked: false,
            open_blockers: Vec::new(),
            truncated: false,
            reason: "clear".to_string(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CycleDetectionResult {
    pub has_cycle: bool,
    pub cycles: Vec<Vec<String>>,
}

pub fn detect_dependency_cycles(edges: &[(String, String)]) -> CycleDetectionResult {
    let mut adj: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (u, v) in edges {
        adj.entry(u.clone()).or_default().insert(v.clone());
        adj.entry(v.clone()).or_default();
    }
    let nodes: Vec<String> = adj.keys().cloned().collect();
    let mut color: BTreeMap<String, u8> = BTreeMap::new();
    let mut seen_sigs: BTreeSet<String> = BTreeSet::new();
    let mut cycles: Vec<Vec<String>> = Vec::new();

    for start in &nodes {
        if color.get(start).copied().unwrap_or(0) != 0 {
            continue;
        }
        let mut stack: Vec<(String, usize)> = vec![(start.clone(), 0)];
        let mut path: Vec<String> = vec![start.clone()];
        let mut path_idx: BTreeMap<String, usize> = BTreeMap::new();
        path_idx.insert(start.clone(), 0);
        color.insert(start.clone(), 1);

        while let Some((node, idx)) = stack.last_mut() {
            let nexts: Vec<String> = adj
                .get(node)
                .map(|s| s.iter().cloned().collect())
                .unwrap_or_default();
            if *idx >= nexts.len() {
                let done = node.clone();
                stack.pop();
                path.pop();
                path_idx.remove(&done);
                color.insert(done, 2);
                continue;
            }
            let next = nexts[*idx].clone();
            *idx += 1;
            let c = color.get(&next).copied().unwrap_or(0);
            if c == 0 {
                color.insert(next.clone(), 1);
                path_idx.insert(next.clone(), path.len());
                path.push(next.clone());
                stack.push((next, 0));
            } else if c == 1 {
                if let Some(&pi) = path_idx.get(&next) {
                    let body = &path[pi..];
                    let mut min_i = 0usize;
                    for i in 1..body.len() {
                        if body[i] < body[min_i] {
                            min_i = i;
                        }
                    }
                    let mut rot: Vec<String> = Vec::with_capacity(body.len() + 1);
                    rot.extend_from_slice(&body[min_i..]);
                    rot.extend_from_slice(&body[..min_i]);
                    rot.push(body[min_i].clone());
                    let sig = serde_json::to_string(&rot).unwrap_or_default();
                    if seen_sigs.insert(sig) {
                        cycles.push(rot);
                    }
                }
            }
        }
    }
    cycles.sort();
    CycleDetectionResult {
        has_cycle: !cycles.is_empty(),
        cycles,
    }
}

pub struct LinkBlockedByOutcome {
    pub linked: bool,
    pub reason: String,
    pub cycles: Vec<Vec<String>>,
}

#[allow(clippy::too_many_arguments)]
pub fn link_blocked_by(
    issue_id: &str,
    blocking_issue_id: &str,
    issue_number: Option<u64>,
    blocking_issue_number: Option<u64>,
    existing_edges: &[(String, String)],
    gh: &dyn GhClient,
) -> LinkBlockedByOutcome {
    let id = issue_id.trim();
    let blk_id = blocking_issue_id.trim();
    if id.is_empty() || has_ctrl(id) || blk_id.is_empty() || has_ctrl(blk_id) {
        return LinkBlockedByOutcome {
            linked: false,
            reason: "invalid-input".to_string(),
            cycles: Vec::new(),
        };
    }
    if id == blk_id || (issue_number.is_some() && issue_number == blocking_issue_number) {
        return LinkBlockedByOutcome {
            linked: false,
            reason: "self-loop".to_string(),
            cycles: vec![vec![id.to_string(), id.to_string()]],
        };
    }
    let mut check_edges = existing_edges.to_vec();
    check_edges.push((id.to_string(), blk_id.to_string()));
    if let (Some(a), Some(b)) = (issue_number, blocking_issue_number) {
        check_edges.push((a.to_string(), b.to_string()));
    }
    let cyc = detect_dependency_cycles(&check_edges);
    if cyc.has_cycle {
        return LinkBlockedByOutcome {
            linked: false,
            reason: "cycle-detected".to_string(),
            cycles: cyc.cycles,
        };
    }
    let res = match gh.graphql(
        ADD_BLOCKED_BY_MUTATION,
        &json!({ "issueId": id, "blockingIssueId": blk_id }),
    ) {
        Ok(v) => v,
        Err(_) => {
            return LinkBlockedByOutcome {
                linked: false,
                reason: "graphql-error".to_string(),
                cycles: Vec::new(),
            };
        }
    };
    let ok_iss = res
        .pointer("/data/addBlockedBy/issue/id")
        .and_then(Value::as_str)
        .is_some_and(|s| !s.trim().is_empty());
    let ok_blk = res
        .pointer("/data/addBlockedBy/blockingIssue/id")
        .and_then(Value::as_str)
        .is_some_and(|s| !s.trim().is_empty());
    if ok_iss && ok_blk {
        LinkBlockedByOutcome {
            linked: true,
            reason: "linked".to_string(),
            cycles: Vec::new(),
        }
    } else {
        LinkBlockedByOutcome {
            linked: false,
            reason: "malformed-response".to_string(),
            cycles: Vec::new(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BundleClaimInfo {
    pub skip_as_bundled_child: bool,
    pub parent_issue: Option<u64>,
    pub bundled_children: Vec<u64>,
}

pub fn resolve_bundle_claim(
    issue_number: u64,
    bundles: &[Value],
    open_issue_numbers: &[u64],
) -> BundleClaimInfo {
    if issue_number == 0 {
        return BundleClaimInfo {
            skip_as_bundled_child: false,
            parent_issue: None,
            bundled_children: Vec::new(),
        };
    }
    let open_set: BTreeSet<u64> = open_issue_numbers
        .iter()
        .copied()
        .filter(|&n| n > 0)
        .collect();
    let mut open_parent_of: BTreeMap<u64, u64> = BTreeMap::new();
    for b in bundles {
        let Some(obj) = b.as_object() else {
            continue;
        };
        let Some(p) = obj
            .get("parent")
            .and_then(Value::as_u64)
            .filter(|&n| n > 0 && open_set.contains(&n))
        else {
            continue;
        };
        let Some(children) = obj.get("children").and_then(Value::as_array) else {
            continue;
        };
        for c_val in children {
            if let Some(c) = c_val.as_u64().filter(|&c| c > 0 && c != p) {
                open_parent_of.entry(c).or_insert(p);
            }
        }
    }
    if let Some(&parent) = open_parent_of.get(&issue_number) {
        let mut seen = BTreeSet::new();
        let mut cur = Some(issue_number);
        while let Some(n) = cur {
            if !seen.insert(n) {
                break;
            }
            cur = open_parent_of.get(&n).copied();
        }
        let is_cycle_min = cur == Some(issue_number) && !seen.iter().any(|&n| n < issue_number);
        if !is_cycle_min {
            return BundleClaimInfo {
                skip_as_bundled_child: true,
                parent_issue: Some(parent),
                bundled_children: Vec::new(),
            };
        }
    }
    let kids: Vec<u64> = open_parent_of
        .iter()
        .filter(|(c, p)| **p == issue_number && open_set.contains(*c))
        .map(|(c, _)| *c)
        .collect();
    if !kids.is_empty() {
        BundleClaimInfo {
            skip_as_bundled_child: false,
            parent_issue: Some(issue_number),
            bundled_children: kids,
        }
    } else {
        BundleClaimInfo {
            skip_as_bundled_child: false,
            parent_issue: None,
            bundled_children: Vec::new(),
        }
    }
}

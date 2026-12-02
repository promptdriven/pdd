use crate::fs_safe::{open_options_mode, set_unix_mode};
use crate::fs_safe::{resolve_pdd_state_base, short_hash, write_atomic_private};
use chrono::{DateTime, Utc};
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, HashMap};
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use url::Url;

pub const GITHUB_PURPOSES: &[&str] = &[
    "dependencies",
    "claims",
    "issues",
    "pulls",
    "writes",
    "setup",
    "other",
];
pub const GITHUB_SHARE: u64 = 30;
pub const GITHUB_FLOOR: u64 = 1000;

const HOUR_MS: i64 = 60 * 60 * 1000;
const KEEP_MS: i64 = 2 * HOUR_MS;
const DEFAULT_LIMIT: u64 = 5000;
const ETAG_KEEP_MS: i64 = 24 * HOUR_MS;
const ETAG_ENTRIES: usize = 5000;
const ETAG_BYTES: usize = 32 * 1024 * 1024;

const VALUE_OPTIONS: &[&str] = &[
    "-X",
    "--method",
    "-H",
    "--header",
    "-f",
    "--raw-field",
    "-F",
    "--field",
    "--input",
    "-q",
    "--jq",
    "-t",
    "--template",
    "--hostname",
    "--cache",
    "-p",
    "--preview",
];
const FIELD_OPTIONS: &[&str] = &["-f", "--raw-field", "-F", "--field", "--input"];

fn repo_pattern() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"^[A-Za-z0-9][A-Za-z0-9_.-]*/[A-Za-z0-9][A-Za-z0-9_.-]*$").expect("regex")
    })
}

fn repo_lax_pattern() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$").expect("regex"))
}

pub fn same_repo(a: &str, b: &str) -> bool {
    a.eq_ignore_ascii_case(b)
}

pub fn is_valid_repo_name(repo: &str) -> bool {
    repo_pattern().is_match(repo)
}

pub fn validate_repo_name(repo: &str) -> Result<String, String> {
    let trimmed = repo.trim();
    if !repo_lax_pattern().is_match(trimmed) {
        return Err(format!(
            "Invalid repository \"{repo}\". Expected OWNER/REPO (for example \"owner/repo\")."
        ));
    }
    let Some((owner, name)) = trimmed.split_once('/') else {
        return Err(format!(
            "Invalid repository \"{repo}\". Expected OWNER/REPO (for example \"owner/repo\")."
        ));
    };
    if owner == "." || owner == ".." || name == "." || name == ".." {
        return Err(format!(
            "Invalid repository \"{repo}\". Expected OWNER/REPO without \".\" or \"..\" path segments."
        ));
    }
    Ok(trimmed.to_string())
}

pub fn github_origin_repository(remote: &str) -> Option<String> {
    let trimmed = remote.trim();
    if trimmed.is_empty() {
        return None;
    }
    let normalized = if let Some(rest) = trimmed.strip_prefix("git@github.com:") {
        format!("https://github.com/{rest}")
    } else {
        trimmed.to_string()
    };
    let parsed = Url::parse(&normalized).ok()?;
    let scheme = parsed.scheme();
    if parsed.host_str() != Some("github.com")
        || parsed.port().is_some()
        || parsed.query().is_some()
        || parsed.fragment().is_some()
        || parsed.password().is_some()
        || (scheme != "https" && scheme != "ssh")
        || (!parsed.username().is_empty() && !(scheme == "ssh" && parsed.username() == "git"))
    {
        return None;
    }
    let raw_path = parsed.path().strip_prefix('/').unwrap_or(parsed.path());
    let repo = raw_path.strip_suffix(".git").unwrap_or(raw_path);
    if !repo_pattern().is_match(repo) {
        return None;
    }
    let (owner, name) = repo.split_once('/')?;
    if owner == "." || owner == ".." || name == "." || name == ".." {
        return None;
    }
    Some(repo.to_string())
}

pub fn parse_github_issue_url(raw: &str) -> Option<(String, u64)> {
    static ISSUE_PATH_RE: OnceLock<Regex> = OnceLock::new();
    let cleaned: String = raw
        .chars()
        .filter(|&c| {
            let code = c as u32;
            !(code <= 0x1f || code == 0x7f)
        })
        .collect();
    let trimmed = cleaned
        .trim()
        .trim_end_matches(['.', ',', ';', ':', '!', '?', ')', '\'', '"', ']']);
    let candidate = if trimmed.len() >= 7
        && (trimmed[..7].eq_ignore_ascii_case("http://")
            || (trimmed.len() >= 8 && trimmed[..8].eq_ignore_ascii_case("https://")))
    {
        trimmed.to_string()
    } else if trimmed.len() >= 11 && trimmed[..11].eq_ignore_ascii_case("github.com/") {
        format!("https://{trimmed}")
    } else {
        return None;
    };
    let parsed = Url::parse(&candidate).ok()?;
    if (parsed.scheme() != "https" && parsed.scheme() != "http")
        || !parsed
            .host_str()
            .is_some_and(|h| h.eq_ignore_ascii_case("github.com"))
        || !parsed.username().is_empty()
        || parsed.password().is_some()
        || parsed.port().is_some()
    {
        return None;
    }
    let re = ISSUE_PATH_RE
        .get_or_init(|| Regex::new(r"^/([\w.-]+/[\w.-]+)/issues/([1-9]\d*)/?$").expect("regex"));
    let caps = re.captures(parsed.path())?;
    let issue: u64 = caps[2].parse().ok()?;
    Some((caps[1].to_ascii_lowercase(), issue))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GithubCall {
    pub api: String,
    pub method: Option<String>,
    pub endpoint: String,
    pub conditional: bool,
}

pub fn github_call(args: &[String]) -> GithubCall {
    if args.first().map(String::as_str) != Some("api") {
        return GithubCall {
            api: "graphql".to_string(),
            method: None,
            endpoint: String::new(),
            conditional: false,
        };
    }
    let mut method: Option<String> = None;
    let mut endpoint: Option<String> = None;
    let mut fields = false;
    let mut conditional = false;
    let mut at = 1usize;
    while at < args.len() {
        let word = args[at].as_str();
        if VALUE_OPTIONS.contains(&word) {
            at += 1;
            let value = args.get(at).map(String::as_str).unwrap_or("");
            if word == "-X" || word == "--method" {
                method = Some(value.to_ascii_uppercase());
            }
            if (word == "-H" || word == "--header")
                && value
                    .trim_start()
                    .to_ascii_lowercase()
                    .starts_with("if-none-match")
                && value.contains(':')
            {
                conditional = true;
            }
            if FIELD_OPTIONS.contains(&word) {
                fields = true;
            }
        } else if !word.starts_with('-') && endpoint.is_none() {
            endpoint = Some(word.to_string());
        }
        at += 1;
    }
    let ep = endpoint.unwrap_or_default();
    let api = if ep == "graphql" { "graphql" } else { "rest" }.to_string();
    let eff_method = method.or_else(|| Some(if fields { "POST" } else { "GET" }.to_string()));
    GithubCall {
        api,
        method: eff_method,
        endpoint: ep,
        conditional,
    }
}

pub fn github_purpose(args: &[String]) -> &'static str {
    let call = github_call(args);
    let w0 = args.first().map(String::as_str).unwrap_or("");
    let w1 = args.get(1).map(String::as_str).unwrap_or("");
    if w0 == "auth" || w0 == "repo" {
        return "setup";
    }
    if w0 == "pr" {
        return if matches!(w1, "view" | "checks" | "list" | "status" | "diff") {
            "pulls"
        } else {
            "writes"
        };
    }
    if w0 == "issue" {
        return if matches!(w1, "view" | "list" | "status") {
            "issues"
        } else {
            "writes"
        };
    }
    if w0 != "api" || call.api == "graphql" {
        return "other";
    }
    if call.method.as_deref() != Some("GET") {
        return "writes";
    }
    let path = call.endpoint.split('?').next().unwrap_or("");
    if path.contains("/dependencies/")
        || path.ends_with("/timeline")
        || path.contains("/sub_issues")
    {
        return "dependencies";
    }
    static CLAIMS_RE: OnceLock<Regex> = OnceLock::new();
    static PULLS_RE: OnceLock<Regex> = OnceLock::new();
    static ISSUES_RE: OnceLock<Regex> = OnceLock::new();
    static SETUP_RE: OnceLock<Regex> = OnceLock::new();
    if CLAIMS_RE
        .get_or_init(|| Regex::new(r"/issues/comments/[0-9]+$").expect("re"))
        .is_match(path)
    {
        return "claims";
    }
    if PULLS_RE
        .get_or_init(|| {
            Regex::new(r"/pulls(?:/|$)|/check-runs|/check-suites|/commits/[^/]+/status|/statuses/")
                .expect("re")
        })
        .is_match(path)
    {
        return "pulls";
    }
    if ISSUES_RE
        .get_or_init(|| Regex::new(r"/issues(?:/|$)|/collaborators(?:/|$)").expect("re"))
        .is_match(path)
    {
        return "issues";
    }
    if SETUP_RE
        .get_or_init(|| {
            Regex::new(
                r"^user$|^rate_limit$|^repos/[^/]+/[^/]+$|/contents/|/labels(?:/|$)|/git/ref",
            )
            .expect("re")
        })
        .is_match(path)
    {
        return "setup";
    }
    "other"
}

pub fn github_repository(args: &[String]) -> Option<String> {
    static EP_REPO_RE: OnceLock<Regex> = OnceLock::new();
    static URL_REPO_RE: OnceLock<Regex> = OnceLock::new();
    let call = github_call(args);
    let ep_re = EP_REPO_RE.get_or_init(|| Regex::new(r"^repos/([^/?#]+/[^/?#]+)").expect("re"));
    if let Some(cap) = ep_re.captures(&call.endpoint) {
        if repo_pattern().is_match(&cap[1]) {
            return Some(cap[1].to_ascii_lowercase());
        }
    }
    let url_re = URL_REPO_RE.get_or_init(|| {
        Regex::new(r"^https://github\.com/([^/]+/[^/]+)/(?:pull|issues)/[0-9]+").expect("re")
    });
    for (idx, word) in args.iter().enumerate() {
        if (word == "--repo" || word == "-R")
            && args
                .get(idx + 1)
                .is_some_and(|v| repo_pattern().is_match(v))
        {
            return Some(args[idx + 1].to_ascii_lowercase());
        }
        if let Some(cap) = url_re.captures(word) {
            if repo_pattern().is_match(&cap[1]) {
                return Some(cap[1].to_ascii_lowercase());
            }
        }
    }
    if args.first().map(String::as_str) == Some("repo")
        && args.get(1).map(String::as_str) == Some("view")
        && args.get(2).is_some_and(|v| repo_pattern().is_match(v))
    {
        return Some(args[2].to_ascii_lowercase());
    }
    None
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct GithubRate {
    pub resource: String,
    pub remaining: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub limit: Option<u64>,
    #[serde(rename = "resetAt", skip_serializing_if = "Option::is_none")]
    pub reset_at: Option<i64>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GithubReply {
    pub status: u16,
    pub etag: Option<String>,
    pub link: Option<String>,
    pub rate: Option<GithubRate>,
    pub body: String,
}

pub fn github_reply(text: &str) -> Option<GithubReply> {
    static STATUS_RE: OnceLock<Regex> = OnceLock::new();
    let status_re = STATUS_RE.get_or_init(|| Regex::new(r"^HTTP/\S+\s+([0-9]{3})").expect("re"));
    let caps = status_re.captures(text)?;
    let status: u16 = caps[1].parse().ok()?;
    let (head, body) = split_http_head_body(text);
    let etag = extract_header(head, "etag");
    let link = extract_header(head, "link");
    let remaining =
        extract_header(head, "x-ratelimit-remaining").and_then(|v| v.parse::<u64>().ok());
    let limit = extract_header(head, "x-ratelimit-limit").and_then(|v| v.parse::<u64>().ok());
    let reset = extract_header(head, "x-ratelimit-reset").and_then(|v| v.parse::<i64>().ok());
    let rate = remaining.map(|rem| GithubRate {
        resource: extract_header(head, "x-ratelimit-resource")
            .filter(|s| !s.is_empty())
            .unwrap_or_else(|| "core".to_string()),
        remaining: rem,
        limit,
        reset_at: reset.map(|s| s.saturating_mul(1000)),
    });
    Some(GithubReply {
        status,
        etag,
        link,
        rate,
        body: body.trim().to_string(),
    })
}

fn split_http_head_body(text: &str) -> (&str, &str) {
    if let Some(pos) = text.find("\r\n\r\n") {
        (&text[..pos], &text[pos + 4..])
    } else if let Some(pos) = text.find("\n\n") {
        (&text[..pos], &text[pos + 2..])
    } else {
        (text, "")
    }
}

fn extract_header(head: &str, name: &str) -> Option<String> {
    for raw_line in head.lines() {
        let line = raw_line.trim_end_matches('\r');
        if let Some((k, v)) = line.split_once(':') {
            if k.trim().eq_ignore_ascii_case(name) {
                return Some(v.trim().to_string());
            }
        }
    }
    None
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GithubLedgerEntry {
    pub at: i64,
    pub api: String,
    pub purpose: String,
    pub status: Option<u16>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub conditional: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub resource: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub remaining: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub limit: Option<u64>,
    #[serde(rename = "resetAt", skip_serializing_if = "Option::is_none")]
    pub reset_at: Option<i64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub repo: Option<String>,
}

pub fn github_state_root(env: &BTreeMap<String, String>, explicit: Option<&Path>) -> PathBuf {
    match explicit {
        Some(p) => p.to_path_buf(),
        None => resolve_pdd_state_base(env).join("autopilot"),
    }
}

pub struct GithubLedger {
    file: PathBuf,
    repository: String,
}

impl GithubLedger {
    pub fn new(root: &Path, repository: &str) -> Self {
        let repo = repository.to_ascii_lowercase();
        let file = root
            .join("github")
            .join(format!("{}.jsonl", short_hash(&repo)));
        Self {
            file,
            repository: repo,
        }
    }

    pub fn file(&self) -> &Path {
        &self.file
    }

    pub fn record(&self, mut entry: GithubLedgerEntry) {
        entry.repo = Some(self.repository.clone());
        if let Some(parent) = self.file.parent() {
            let _ = fs::create_dir_all(parent);
            let _ = set_unix_mode(parent, 0o700);
        }
        if let Ok(line) = serde_json::to_string(&entry) {
            let mut opts = OpenOptions::new();
            opts.create(true).append(true);
            open_options_mode(&mut opts, 0o600);
            if let Ok(mut f) = opts.open(&self.file) {
                let _ = writeln!(f, "{line}");
            }
        }
    }

    pub fn read(&self) -> Vec<GithubLedgerEntry> {
        read_ledger_lines(&self.file)
    }

    pub fn compact(&self, now_ms: i64) {
        let entries = self.read();
        if entries.iter().any(|e| e.at <= now_ms - KEEP_MS) {
            let mut text = String::new();
            for entry in entries.into_iter().filter(|e| e.at > now_ms - KEEP_MS) {
                if let Ok(line) = serde_json::to_string(&entry) {
                    text.push_str(&line);
                    text.push('\n');
                }
            }
            let _ = write_atomic_private(&self.file, text.as_bytes(), 0o700, 0o600);
        }
    }
}

fn read_ledger_lines(file: &Path) -> Vec<GithubLedgerEntry> {
    let Ok(text) = fs::read_to_string(file) else {
        return Vec::new();
    };
    let mut entries = Vec::new();
    for line in text.lines() {
        if line.is_empty() {
            continue;
        }
        if let Ok(entry) = serde_json::from_str::<GithubLedgerEntry>(line) {
            entries.push(entry);
        }
    }
    entries
}

pub fn github_machine_entries(root: &Path) -> Vec<GithubLedgerEntry> {
    static HASH_FILE_RE: OnceLock<Regex> = OnceLock::new();
    let re = HASH_FILE_RE.get_or_init(|| Regex::new(r"^[0-9a-f]{20}\.jsonl$").expect("re"));
    let folder = root.join("github");
    let Ok(rd) = fs::read_dir(&folder) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for entry in rd.flatten() {
        let name = entry.file_name();
        if let Some(s) = name.to_str() {
            if re.is_match(s) {
                out.extend(read_ledger_lines(&entry.path()));
            }
        }
    }
    out
}

#[derive(Debug, Clone)]
pub struct RateObserved {
    pub remaining: u64,
    pub limit: Option<u64>,
    pub reset_at: i64,
    pub at: i64,
}

#[derive(Debug, Clone)]
pub struct GithubUsage {
    pub calls: usize,
    pub rest: usize,
    pub graphql: usize,
    pub counted: usize,
    pub conditional: usize,
    pub not_modified: usize,
    pub by_purpose: BTreeMap<String, usize>,
    pub rate: BTreeMap<String, RateObserved>,
}

pub fn github_usage(entries: &[GithubLedgerEntry], now_ms: i64) -> GithubUsage {
    let mut calls = 0usize;
    let mut rest = 0usize;
    let mut graphql = 0usize;
    let mut counted = 0usize;
    let mut conditional = 0usize;
    let mut not_modified = 0usize;
    let mut by_purpose: BTreeMap<String, usize> = BTreeMap::new();
    let mut rate: BTreeMap<String, RateObserved> = BTreeMap::new();

    for entry in entries {
        if entry.at > now_ms - HOUR_MS && entry.at <= now_ms {
            calls += 1;
            *by_purpose.entry(entry.purpose.clone()).or_insert(0) += 1;
            if entry.api == "graphql" {
                graphql += 1;
            } else {
                rest += 1;
            }
            if entry.conditional == Some(true) {
                conditional += 1;
                if entry.status == Some(304) {
                    not_modified += 1;
                }
            }
            if entry.api != "graphql" && entry.status != Some(304) {
                counted += 1;
            }
        }
        if let (Some(ref resource), Some(remaining), Some(reset_at)) =
            (&entry.resource, entry.remaining, entry.reset_at)
        {
            if reset_at > now_ms && entry.at <= now_ms {
                let replace = rate
                    .get(resource)
                    .map(|cur| entry.at >= cur.at)
                    .unwrap_or(true);
                if replace {
                    rate.insert(
                        resource.clone(),
                        RateObserved {
                            remaining,
                            limit: entry.limit,
                            reset_at,
                            at: entry.at,
                        },
                    );
                }
            }
        }
    }

    GithubUsage {
        calls,
        rest,
        graphql,
        counted,
        conditional,
        not_modified,
        by_purpose,
        rate,
    }
}

pub fn github_budget_settings(value: Option<&Value>) -> (u64, u64) {
    let obj = value.and_then(Value::as_object);
    let share = obj
        .and_then(|o| o.get("share"))
        .and_then(Value::as_u64)
        .filter(|&s| (1..=100).contains(&s))
        .unwrap_or(GITHUB_SHARE);
    let floor = obj
        .and_then(|o| o.get("floor"))
        .and_then(Value::as_u64)
        .unwrap_or(GITHUB_FLOOR);
    (share, floor)
}

#[derive(Debug, Clone)]
pub struct GithubBudget {
    pub state: &'static str,
    pub allowed: u64,
    pub used: u64,
    pub share: u64,
    pub floor: u64,
    pub resource: Option<String>,
    pub remaining: Option<u64>,
    pub reset_at: Option<i64>,
}

pub fn github_budget(usage: &GithubUsage, share: u64, floor: u64) -> GithubBudget {
    let limit = usage
        .rate
        .get("core")
        .and_then(|r| r.limit)
        .unwrap_or(DEFAULT_LIMIT);
    let allowed = (limit * share) / 100;
    let used = usage.counted as u64;
    for res_name in ["core", "graphql"] {
        if let Some(r) = usage.rate.get(res_name) {
            if r.remaining < floor {
                return GithubBudget {
                    state: "reserve",
                    allowed,
                    used,
                    share,
                    floor,
                    resource: Some(res_name.to_string()),
                    remaining: Some(r.remaining),
                    reset_at: Some(r.reset_at),
                };
            }
        }
    }
    GithubBudget {
        state: if used >= allowed { "low" } else { "normal" },
        allowed,
        used,
        share,
        floor,
        resource: None,
        remaining: None,
        reset_at: None,
    }
}

pub fn github_status_line(
    usage: &GithubUsage,
    machine: &GithubUsage,
    budget: Option<&GithubBudget>,
) -> String {
    let parts: Vec<String> = GITHUB_PURPOSES
        .iter()
        .filter_map(|name| {
            usage
                .by_purpose
                .get(*name)
                .filter(|&&n| n > 0)
                .map(|n| format!("{name} {n}"))
        })
        .collect();
    let hits = if usage.conditional > 0 {
        let pct = ((100.0 * usage.not_modified as f64) / usage.conditional as f64).round() as u64;
        format!(
            "{} of {} conditional reads were 304 ({pct}%)",
            usage.not_modified, usage.conditional
        )
    } else {
        "no conditional reads".to_string()
    };
    let left = if let Some(core) = machine.rate.get("core") {
        let limit_str = core.limit.map(|l| format!(" of {l}")).unwrap_or_default();
        let clock = DateTime::<Utc>::from_timestamp_millis(core.reset_at)
            .map(|dt| dt.format("%H:%MZ").to_string())
            .unwrap_or_else(|| "00:00Z".to_string());
        format!(
            "REST limit {}{limit_str} left until {clock}",
            core.remaining
        )
    } else {
        "REST limit not seen in the last hour".to_string()
    };
    let plan = match budget {
        Some(b) => {
            let reason = if b.state == "reserve" {
                let unit = if b.resource.as_deref() == Some("graphql") {
                    "GraphQL points"
                } else {
                    "REST calls"
                };
                format!(
                    " ({} {unit} left, below the floor of {})",
                    b.remaining.unwrap_or(0),
                    b.floor
                )
            } else {
                String::new()
            };
            format!(
                "; budget {}{reason}: Autopilot on this machine used {} of {} ({}%)",
                b.state, b.used, b.allowed, b.share
            )
        }
        None => String::new(),
    };
    let detail = if usage.calls > 0 {
        format!(" ({})", parts.join(", "))
    } else {
        String::new()
    };
    format!(
        "GitHub calls in the last hour: {}{detail}; {hits}; {left}{plan}.",
        usage.calls
    )
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EtagEntry {
    pub etag: String,
    pub body: String,
    #[serde(default)]
    pub next: String,
    pub at: i64,
}

pub struct GithubEtagCache {
    file: PathBuf,
    saved: Option<HashMap<String, EtagEntry>>,
    used: HashMap<String, EtagEntry>,
}

impl GithubEtagCache {
    pub fn new(root: &Path, repository: &str) -> Self {
        let repo = repository.to_ascii_lowercase();
        let file = root
            .join("github")
            .join(format!("{}.etags.json", short_hash(&repo)));
        Self {
            file,
            saved: None,
            used: HashMap::new(),
        }
    }

    fn load_disk(&self) -> HashMap<String, EtagEntry> {
        fs::read_to_string(&self.file)
            .ok()
            .and_then(|s| serde_json::from_str(&s).ok())
            .unwrap_or_default()
    }

    pub fn get(&mut self, endpoint: &str, now_ms: i64) -> Option<EtagEntry> {
        if let Some(entry) = self.used.get_mut(endpoint) {
            entry.at = now_ms;
            return Some(entry.clone());
        }
        if self.saved.is_none() {
            self.saved = Some(self.load_disk());
        }
        let entry = self.saved.as_ref()?.get(endpoint)?.clone();
        let mut refreshed = entry.clone();
        refreshed.at = now_ms;
        self.used.insert(endpoint.to_string(), refreshed);
        Some(entry)
    }

    pub fn set(&mut self, endpoint: &str, etag: String, body: String, next: String, now_ms: i64) {
        if !etag.is_empty() {
            self.used.insert(
                endpoint.to_string(),
                EtagEntry {
                    etag,
                    body,
                    next,
                    at: now_ms,
                },
            );
        }
    }

    pub fn save(&mut self, now_ms: i64) {
        if self.used.is_empty() {
            return;
        }
        let mut merged = self.load_disk();
        for (k, v) in self.used.drain() {
            merged.insert(k, v);
        }
        let mut list: Vec<(String, EtagEntry)> = merged
            .into_iter()
            .filter(|(_, v)| v.at > now_ms - ETAG_KEEP_MS)
            .collect();
        list.sort_by_key(|a| std::cmp::Reverse(a.1.at));
        list.truncate(ETAG_ENTRIES);
        let mut kept: HashMap<String, EtagEntry> = HashMap::new();
        let mut size = 2usize;
        for (ep, entry) in list {
            let piece_len = serde_json::to_string(&(&ep, &entry))
                .map(|s| s.len())
                .unwrap_or(0);
            if size + piece_len > ETAG_BYTES {
                break;
            }
            size += piece_len + 1;
            kept.insert(ep, entry);
        }
        if let Ok(json) = serde_json::to_string(&kept) {
            let _ = write_atomic_private(&self.file, json.as_bytes(), 0o700, 0o600);
        }
        self.saved = Some(kept);
    }
}

pub struct GithubFloorGuard {
    floor: u64,
    rate: HashMap<String, (u64, i64)>,
    stopped: bool,
}

impl GithubFloorGuard {
    pub fn new(floor: u64, entries: &[GithubLedgerEntry], now_ms: i64) -> Self {
        let usage = github_usage(entries, now_ms);
        let mut rate = HashMap::new();
        for (res, val) in usage.rate {
            rate.insert(res, (val.remaining, val.reset_at));
        }
        Self {
            floor,
            rate,
            stopped: false,
        }
    }

    pub fn observe(&mut self, reply: Option<&GithubReply>) {
        if let Some(rate) = reply.and_then(|r| r.rate.as_ref()) {
            self.rate.insert(
                rate.resource.clone(),
                (rate.remaining, rate.reset_at.unwrap_or(0)),
            );
        }
    }

    pub fn blocked(&mut self, resource: &str, now_ms: i64) -> bool {
        let low = self.rate.get(resource).is_some_and(|&(rem, reset_at)| {
            rem < self.floor && !(reset_at > 0 && reset_at <= now_ms)
        });
        if low {
            self.stopped = true;
        }
        low
    }

    pub fn stopped(&self) -> bool {
        self.stopped
    }
}

pub fn github_full_last_page(endpoint: &str, item_count: usize, next: &str) -> bool {
    if !next.is_empty() {
        return false;
    }
    let query = endpoint
        .split('#')
        .next()
        .unwrap_or("")
        .split_once('?')
        .map(|(_, q)| q)
        .unwrap_or("");
    let mut asked: Option<usize> = None;
    for pair in query.split('&') {
        if let Some((k, v)) = pair.split_once('=') {
            if k == "per_page" {
                asked = v.parse::<usize>().ok();
            }
        }
    }
    let threshold = match asked {
        Some(n) if n >= 1 => n.min(100),
        _ => 30,
    };
    item_count >= threshold
}

pub fn github_list_items(stdout: &str) -> Result<Vec<Value>, String> {
    let mut out = Vec::new();
    for line in stdout.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let val: Value = serde_json::from_str(trimmed).map_err(|e| e.to_string())?;
        if let Value::Array(arr) = val {
            out.extend(arr);
        } else {
            out.push(val);
        }
    }
    Ok(out)
}

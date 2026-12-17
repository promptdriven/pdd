// Prompt: prompts/cli/github-calls.prompt.md

use regex::Regex;
use serde::{Deserialize, Serialize};
use std::sync::OnceLock;
use url::Url;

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

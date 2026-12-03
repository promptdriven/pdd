use pdd_infra::github::same_repo;
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::sync::OnceLock;
use url::Url;

pub const PRODUCT_PREFIX: &str = "<!-- pdd-product: run=";
const THROUGH_VALUES: &[&str] = &["prompt-pr", "code"];

pub fn product_marker(run: &str) -> String {
    format!("<!-- pdd-product: run={run} -->")
}

fn product_line_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"^<!-- pdd-product: run=([^\s\r\n]+?)(?: stage=(prompt-pr|prompt|code))? -->$")
            .expect("valid regex")
    })
}

fn product_token_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"<!-- pdd-product: run=[^\r\n]+? -->").expect("valid regex"))
}

pub fn canonical_github_url(
    value: &str,
    repository: &str,
    kind: &str,
    expected_number: Option<u64>,
) -> u64 {
    static URL_RE: OnceLock<Regex> = OnceLock::new();
    let re = URL_RE.get_or_init(|| {
        Regex::new(r"^https://github\.com/([^/]+/[^/]+)/(issues|pull)/([1-9][0-9]*)$")
            .expect("valid regex")
    });
    let Some(caps) = re.captures(value) else {
        return 0;
    };
    let repo_part = &caps[1];
    let kind_part = &caps[2];
    let num_str = &caps[3];
    let Ok(n) = num_str.parse::<u64>() else {
        return 0;
    };
    if n == 0 || !same_repo(repo_part, repository) || kind_part != kind {
        return 0;
    }
    let Ok(url) = Url::parse(value) else {
        return 0;
    };
    let expected_path = format!("/{repo_part}/{kind}/{num_str}");
    if url.host_str() != Some("github.com")
        || url.query().is_some()
        || url.fragment().is_some()
        || url.path() != expected_path
    {
        return 0;
    }
    match expected_number {
        Some(exp) if exp != n => 0,
        _ => n,
    }
}

pub fn own_product_marker(body: &str, run: &str) -> bool {
    let tokens: Vec<&str> = product_token_re()
        .find_iter(body)
        .map(|m| m.as_str())
        .collect();
    if tokens.is_empty() {
        return false;
    }
    let line_re = product_line_re();
    for token in tokens {
        let Some(caps) = line_re.captures(token) else {
            return false;
        };
        if &caps[1] != run {
            return false;
        }
    }
    body.lines().any(|line| {
        let l = line.strip_suffix('\r').unwrap_or(line);
        line_re.captures(l).is_some_and(|caps| &caps[1] == run)
    })
}

pub fn foreign_product_marker_only(body: &str, run: &str) -> bool {
    if product_token_re().find(body).is_none() {
        return false;
    }
    let line_re = product_line_re();
    !body.lines().any(|line| {
        let l = line.strip_suffix('\r').unwrap_or(line);
        line_re.captures(l).is_some_and(|caps| &caps[1] == run)
    })
}

fn strip_code_for_closing_scan(body: &str) -> String {
    static FENCE_RE: OnceLock<Regex> = OnceLock::new();
    static INLINE_RE: OnceLock<Regex> = OnceLock::new();
    let fence_re =
        FENCE_RE.get_or_init(|| Regex::new(r"^ {0,3}(`{3,}|~{3,})").expect("valid regex"));
    let inline_re = INLINE_RE.get_or_init(|| Regex::new(r"`[^`\r\n]*`").expect("valid regex"));
    let mut fence: Option<(char, usize)> = None;
    let mut out = Vec::new();
    for raw_line in body.lines() {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        if let Some(caps) = fence_re.captures(line) {
            let m = &caps[1];
            let ch = m.chars().next().unwrap_or('`');
            match fence {
                None => fence = Some((ch, m.len())),
                Some((fc, fl)) if ch == fc && m.len() >= fl => fence = None,
                _ => {}
            }
            continue;
        }
        if fence.is_none() {
            out.push(inline_re.replace_all(line, " ").into_owned());
        }
    }
    out.join("\n")
}

pub fn closes_issue_reference(body: &str, issue_number: Option<u64>) -> bool {
    let Some(num) = issue_number.filter(|&n| n >= 1) else {
        return false;
    };
    let text = strip_code_for_closing_scan(body);
    let pat = format!(
        r"(?im)(?:^|[\s(])(?:close[sd]?|fix(?:e[sd])?|resolve[sd]?):?[ \t]+#{num}(?:[^0-9]|$)"
    );
    Regex::new(&pat).is_ok_and(|re| re.is_match(&text))
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct PullRequestRecord {
    pub number: u64,
    pub url: String,
    pub body: String,
    pub state: String,
    #[serde(default, rename = "isDraft")]
    pub is_draft: bool,
    #[serde(default, rename = "updatedAt")]
    pub updated_at: Option<String>,
    #[serde(default, rename = "headRefName")]
    pub head_ref_name: Option<String>,
    #[serde(default, rename = "isCrossRepository")]
    pub is_cross_repository: Option<bool>,
    #[serde(default, rename = "headRepository")]
    pub head_repository_name: Option<String>,
    #[serde(default, rename = "headRepositoryOwner")]
    pub head_repository_owner: Option<String>,
}

impl PullRequestRecord {
    pub fn from_gh_value(v: &Value) -> Option<Self> {
        let obj = v.as_object()?;
        let number = obj.get("number")?.as_u64()?;
        let url = obj.get("url").and_then(Value::as_str)?.to_string();
        let body = obj.get("body").and_then(Value::as_str)?.to_string();
        let state = obj.get("state").and_then(Value::as_str)?.to_string();
        let is_draft = obj.get("isDraft").and_then(Value::as_bool).unwrap_or(false);
        let updated_at = obj
            .get("updatedAt")
            .and_then(Value::as_str)
            .map(str::to_string);
        let head_ref_name = obj
            .get("headRefName")
            .and_then(Value::as_str)
            .map(str::to_string);
        let is_cross_repository = obj.get("isCrossRepository").and_then(Value::as_bool);
        let head_repository_name = obj
            .get("headRepository")
            .and_then(|hr| hr.get("name").and_then(Value::as_str))
            .map(str::to_string);
        let head_repository_owner = obj
            .get("headRepositoryOwner")
            .and_then(|ho| ho.get("login").and_then(Value::as_str))
            .map(str::to_string);
        Some(Self {
            number,
            url,
            body,
            state,
            is_draft,
            updated_at,
            head_ref_name,
            is_cross_repository,
            head_repository_name,
            head_repository_owner,
        })
    }
}

#[derive(Debug, Clone, Default)]
pub struct LocalSavedPr {
    pub number: u64,
    pub stage: Option<String>,
    pub branch: Option<String>,
}

#[derive(Debug, Clone, Default)]
pub struct LocalRunRecord {
    pub number: u64,
    pub workflow: Option<String>,
    pub product_marker: Option<String>,
    pub state: String,
    pub stage_id: Option<String>,
    pub branch: Option<String>,
    pub base_branch: Option<String>,
    pub root: Option<String>,
    pub prs: Vec<LocalSavedPr>,
    pub raw_json: Value,
}

pub fn same_repo_pr(pr: &PullRequestRecord, number: u64, repository: &str) -> bool {
    if pr.number != number
        || !matches!(pr.state.as_str(), "OPEN" | "MERGED" | "CLOSED")
        || canonical_github_url(&pr.url, repository, "pull", Some(number)) == 0
    {
        return false;
    }
    let Some((owner, name)) = repository.split_once('/') else {
        return false;
    };
    if pr.is_cross_repository == Some(true) {
        return false;
    }
    if let Some(ref ho) = pr.head_repository_owner {
        if !same_repo(ho, owner) {
            return false;
        }
    }
    if let Some(ref hn) = pr.head_repository_name {
        if !same_repo(hn, name) {
            return false;
        }
    }
    pr.is_cross_repository == Some(false)
        || (pr
            .head_repository_owner
            .as_deref()
            .is_some_and(|ho| same_repo(ho, owner))
            && pr
                .head_repository_name
                .as_deref()
                .is_some_and(|hn| same_repo(hn, name)))
}

pub fn eligible_pr(
    pr: &PullRequestRecord,
    number: u64,
    repository: &str,
    run: &str,
    local: Option<&LocalRunRecord>,
    warnings: &mut Vec<String>,
    issue_number: Option<u64>,
) -> bool {
    let mut reject = || {
        let line_re = product_line_re();
        if pr.body.lines().any(|line| {
            let l = line.strip_suffix('\r').unwrap_or(line);
            line_re.captures(l).is_some_and(|c| &c[1] == run)
        }) {
            warnings.push(format!(
                "Warning: PR #{number} could not be verified as {run}'s PR."
            ));
        }
        false
    };
    if !same_repo_pr(pr, number, repository) {
        return reject();
    }
    let mut branches = Vec::new();
    if let Some(loc) = local {
        if let Some(ref b) = loc.branch {
            branches.push(b.as_str());
        }
        for saved in &loc.prs {
            if let Some(ref b) = saved.branch {
                branches.push(b.as_str());
            }
        }
    }
    let branch_match = pr
        .head_ref_name
        .as_deref()
        .is_some_and(|b| branches.contains(&b));
    if own_product_marker(&pr.body, run)
        || branch_match
        || (closes_issue_reference(&pr.body, issue_number)
            && !foreign_product_marker_only(&pr.body, run))
    {
        true
    } else {
        reject()
    }
}

pub fn valid_through(value: Option<&str>) -> Result<Option<String>, String> {
    let Some(v) = value else {
        return Ok(None);
    };
    if !THROUGH_VALUES.contains(&v) {
        return Err("Use --through prompt-pr or --through code.".to_string());
    }
    Ok(Some(v.to_string()))
}

pub fn valid_base(value: Option<&str>) -> Result<Option<String>, String> {
    let Some(v) = value else {
        return Ok(None);
    };
    let bad_chars = v.chars().any(|c| {
        let code = c as u32;
        code <= 0x1f
            || code == 0x7f
            || c.is_whitespace()
            || matches!(c, '~' | '^' | ':' | '?' | '*' | '[' | '\\')
    });
    if v.is_empty()
        || bad_chars
        || v == "HEAD"
        || v == "@"
        || v.starts_with('-')
        || v.starts_with("refs/")
        || v.starts_with('/')
        || v.ends_with('/')
        || v.ends_with('.')
        || v.contains("..")
        || v.contains("@{")
        || v.contains("//")
        || v.split('/')
            .any(|seg| seg.is_empty() || seg.starts_with('.') || seg.ends_with(".lock"))
    {
        return Err("Use --base with a branch name, for example feature/checkout.".to_string());
    }
    Ok(Some(v.to_string()))
}

fn local_stage_match(
    pr: &PullRequestRecord,
    local: Option<&LocalRunRecord>,
    stages: &[&str],
) -> bool {
    let Some(loc) = local else {
        return false;
    };
    loc.prs.iter().any(|saved| {
        saved.number == pr.number
            && saved.stage.as_deref().is_some_and(|s| stages.contains(&s))
            && saved.branch.is_some()
            && saved.branch.as_deref() == pr.head_ref_name.as_deref()
    })
}

fn product_stage_match(body: &str, run: &str, stages: &[&str]) -> bool {
    let line_re = product_line_re();
    let stage_lines: Vec<(String, String)> = body
        .lines()
        .filter_map(|line| {
            let l = line.strip_suffix('\r').unwrap_or(line);
            let caps = line_re.captures(l)?;
            let st = caps.get(2)?.as_str().to_string();
            Some((caps[1].to_string(), st))
        })
        .collect();
    if stage_lines.len() != 1 {
        return false;
    }
    let (found_run, found_stage) = &stage_lines[0];
    found_run == run && stages.contains(&found_stage.as_str()) && own_product_marker(body, run)
}

fn legacy_workflow_stage_match(body: &str, stages: &[&str]) -> bool {
    static WF_TOKEN_RE: OnceLock<Regex> = OnceLock::new();
    static WF_LINE_RE: OnceLock<Regex> = OnceLock::new();
    let tok_re = WF_TOKEN_RE.get_or_init(|| {
        Regex::new(r"pdd-workflow:[A-Za-z0-9_.-]+:[A-Za-z0-9_.-]+").expect("valid regex")
    });
    let line_re = WF_LINE_RE.get_or_init(|| {
        Regex::new(r"^<!-- pdd-workflow:[A-Za-z0-9_.-]+:([A-Za-z0-9_.-]+) -->$")
            .expect("valid regex")
    });
    let prefix_count = body.matches("pdd-workflow:").count();
    let full_count = tok_re.find_iter(body).count();
    if prefix_count != 1 || full_count != 1 {
        return false;
    }
    let matching_lines = body
        .lines()
        .filter(|line| {
            let l = line.strip_suffix('\r').unwrap_or(line);
            line_re
                .captures(l)
                .is_some_and(|caps| stages.contains(&&caps[1]))
        })
        .count();
    matching_lines == 1
}

fn is_explicit_prompt_only_pr(
    pr: &PullRequestRecord,
    local: Option<&LocalRunRecord>,
    run: &str,
) -> bool {
    (local_stage_match(pr, local, &["prompt-pr", "prompt"])
        && !local_stage_match(pr, local, &["code"]))
        || product_stage_match(&pr.body, run, &["prompt-pr", "prompt"])
        || legacy_workflow_stage_match(&pr.body, &["prompt-pr", "prompt"])
}

pub fn stage_pr(
    pr: &PullRequestRecord,
    local: Option<&LocalRunRecord>,
    stages: &[&str],
    run: &str,
    issue_number: Option<u64>,
) -> bool {
    if local_stage_match(pr, local, stages) {
        return true;
    }
    if product_stage_match(&pr.body, run, stages) {
        return true;
    }
    if legacy_workflow_stage_match(&pr.body, stages) {
        return true;
    }
    if stages.contains(&"code")
        && closes_issue_reference(&pr.body, issue_number)
        && !foreign_product_marker_only(&pr.body, run)
        && !is_explicit_prompt_only_pr(pr, local, run)
    {
        return true;
    }
    false
}

pub fn completed_pr(
    pr: &PullRequestRecord,
    local: Option<&LocalRunRecord>,
    target: &str,
    run: &str,
    issue_number: Option<u64>,
) -> bool {
    if target == "prompt-pr" {
        stage_pr(pr, local, &["prompt-pr", "prompt"], run, issue_number)
            || stage_pr(pr, local, &["code"], run, issue_number)
    } else {
        stage_pr(pr, local, &["code"], run, issue_number)
    }
}

// Prompt: prompts/cli/autopilot-gates.prompt.md

//! Stateless offline Autopilot safety gates:
//! - `pdd autopilot check-policy`
//! - `pdd autopilot verify-receipt`
//! - `pdd autopilot ship-check`

use crate::dispatch::RunCliOptions;
use crate::parser::{OptionValue, ParsedPlan};
use pdd_infra::git::{git_exec, git_root, git_show, resolve_commit, split_null_tokens};
use pdd_infra::glob_regex::compile_glob_matcher;
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use serde::Serialize;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::sync::OnceLock;

const MAX_RECEIPT_BYTES: u64 = 1024 * 1024;
const DEFAULT_BASE_REF: &str = "origin/main";
const DEFAULT_DIFF_REF: &str = "HEAD";
const RECEIPT_SCHEMA: &str = "pdd.autopilot.receipt.v1";
const DEFAULT_PRODUCT_PLAN_MAX_TOKENS: usize = 6000;
const PRODUCT_PLAN_PATH: &str = "product/plan.md";

const MANDATORY_PROTECTED_PATHS: &[&str] = &[
    "WORKFLOW.md",
    "REVIEW.md",
    ".pdd/autopilot/**",
    ".github/workflows/**",
    ".github/actions/**",
];

fn is_builtin_protected(path: &str) -> bool {
    static RISK_PATH: OnceLock<regex::Regex> = OnceLock::new();
    static AWS: OnceLock<regex::Regex> = OnceLock::new();
    static PRODUCTION: OnceLock<regex::Regex> = OnceLock::new();

    let risk = RISK_PATH.get_or_init(|| {
        regex::Regex::new(
            r"(?i)(?:^|[/_.-])(?:auth|authn|authz|authentication|authorization|oauth|security|crypto|cryptography|billing|money|payments?|stripe|migrations?|terraform|polic(?:y|ies))(?:$|[/_.-])|\.tf(?:vars)?(?:\.json)?$|(?:^|/)(?:AGENTS\.md|CLAUDE\.md|CODEOWNERS|Jenkinsfile|\.gitlab-ci\.ya?ml|\.circleci/|\.buildkite/)",
        )
        .expect("built-in protected path expression")
    });
    if risk.is_match(path) {
        return true;
    }
    let aws = AWS.get_or_init(|| {
        regex::Regex::new(r"(?i)(?:^|[/_.-])aws(?:$|[/_.-])").expect("AWS path expression")
    });
    let production = PRODUCTION.get_or_init(|| {
        regex::Regex::new(r"(?i)(?:^|[/_.-])prod(?:uction)?(?:$|[/_.-])")
            .expect("production path expression")
    });
    aws.is_match(path) && production.is_match(path)
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct GateViolation {
    pub code: String,
    pub message: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub path: Option<String>,
}

impl GateViolation {
    fn new(code: &str, message: impl Into<String>, path: Option<&str>) -> Self {
        Self {
            code: code.to_string(),
            message: message.into(),
            path: path.map(String::from),
        }
    }
}

#[derive(Debug, Clone)]
pub struct PolicyInput<'a> {
    pub base_ref: &'a str,
    pub diff_ref: &'a str,
    pub workflow_md: Option<&'a str>,
    pub triage_md: Option<&'a str>,
    pub product_plan_md: Option<&'a str>,
    pub diff_product_plan_md: Option<&'a str>,
    pub changed_files: &'a [String],
}

#[derive(Debug, Clone, Serialize)]
pub struct PolicyResult {
    pub ok: bool,
    pub mode: String,
    pub base_ref: String,
    pub diff_ref: String,
    pub protected_paths: Vec<String>,
    pub product_plan_max_tokens: usize,
    pub env: BTreeMap<String, String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub product_plan_tokens: Option<usize>,
    pub violations: Vec<GateViolation>,
}

#[derive(Debug, Clone, Default, Serialize)]
pub struct ReceiptSummary {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub issue: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub pr: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub title: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub builder_family: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reviewer_family: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reviewed_sha: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ReceiptResult {
    pub ok: bool,
    pub head_sha: String,
    pub violations: Vec<GateViolation>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub summary: Option<ReceiptSummary>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ShipCheckResult {
    pub ok: bool,
    pub decision: String,
    pub code: String,
    pub mode: String,
    pub violations: Vec<GateViolation>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub inbox_card: Option<String>,
}

fn strip_inline_comment(raw: &str) -> &str {
    let bytes = raw.as_bytes();
    let mut quote = None;
    let mut i = 0;
    while i < bytes.len() {
        match (quote, bytes[i]) {
            (Some(b'"'), b'\\') => i += 1,
            (Some(current), byte) if current == byte => quote = None,
            (None, byte @ (b'\'' | b'"')) => quote = Some(byte),
            (None, b'#') if i == 0 || bytes[i - 1].is_ascii_whitespace() => {
                return raw[..i].trim_end();
            }
            _ => {}
        }
        i += 1;
    }
    raw.trim_end()
}

fn parse_env_entry(line: &str, env: &mut BTreeMap<String, String>) -> Result<(), ()> {
    let (key, value) = line.split_once(':').ok_or(())?;
    let key = unquote_yaml_scalar(key);
    let mut chars = key.bytes();
    if !chars
        .next()
        .is_some_and(|b| b == b'_' || b.is_ascii_alphabetic())
        || !chars.all(|b| b == b'_' || b.is_ascii_alphanumeric())
        || env.contains_key(&key)
    {
        return Err(());
    }
    let value = strip_inline_comment(value).trim();
    if matches!(
        value.as_bytes().first(),
        Some(b'[' | b'{' | b'&' | b'*' | b'!' | b'|' | b'>') | None
    ) || (!value.starts_with(['"', '\'']) && (value.contains(": ") || value.contains(":\t")))
    {
        return Err(());
    }
    let value = decode_scalar(value)?;
    if value.contains('\0') {
        return Err(());
    }
    env.insert(key, value);
    Ok(())
}

fn decode_scalar(value: &str) -> Result<String, ()> {
    match value.as_bytes().first() {
        Some(b'"') => serde_json::from_str::<String>(value).map_err(|_| ()),
        Some(b'\'') => value
            .strip_prefix('\'')
            .and_then(|value| value.strip_suffix('\''))
            .filter(|value| !value.replace("''", "").contains('\''))
            .map(|value| value.replace("''", "'"))
            .ok_or(()),
        _ => Ok(value.to_owned()),
    }
}

fn invalid_env() -> GateViolation {
    GateViolation::new(
        "invalid_env",
        "WORKFLOW.md env must be a block of unique environment names and scalar values.",
        Some("WORKFLOW.md"),
    )
}

fn unquote_yaml_scalar(raw: &str) -> String {
    let trimmed = strip_inline_comment(raw).trim();
    if trimmed.len() >= 2
        && ((trimmed.starts_with('"') && trimmed.ends_with('"'))
            || (trimmed.starts_with('\'') && trimmed.ends_with('\'')))
    {
        trimmed[1..trimmed.len() - 1].trim().to_string()
    } else {
        trimmed.to_string()
    }
}

struct ParsedWorkflow {
    mode: String,
    protected_paths: Vec<String>,
    product_plan_max_tokens: usize,
    env: BTreeMap<String, String>,
    violations: Vec<GateViolation>,
}

fn extract_frontmatter(raw: &str) -> Option<Vec<&str>> {
    let clean = raw.strip_prefix('\u{feff}').unwrap_or(raw);
    let mut lines = clean.lines();
    let first = lines.next()?.trim_end_matches('\r').trim();
    if first != "---" {
        return None;
    }
    let mut body = Vec::new();
    for line in lines {
        let trimmed = line.trim_end_matches('\r').trim();
        if trimmed == "---" || trimmed == "..." {
            return Some(body);
        }
        body.push(line.trim_end_matches('\r'));
    }
    None
}

fn parse_inline_yaml_list(val: &str) -> Result<Vec<String>, ()> {
    let inner = val
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .ok_or(())?
        .trim();
    if inner.is_empty() {
        return Ok(Vec::new());
    }
    let mut quote = None;
    let mut parts = Vec::new();
    let mut start = 0;
    let mut chars = inner.char_indices();
    while let Some((position, ch)) = chars.next() {
        match (quote, ch) {
            (Some('"'), '\\') => {
                chars.next();
            }
            (Some(open), ch) if ch == open => quote = None,
            (None, ch @ ('"' | '\'')) => quote = Some(ch),
            (None, ',') => {
                parts.push(&inner[start..position]);
                start = position + 1;
            }
            _ => {}
        }
    }
    if quote.is_some() {
        return Err(());
    }
    parts.push(&inner[start..]);
    parts
        .into_iter()
        .map(|part| {
            let value = decode_scalar(part.trim())?;
            if value.trim().is_empty() {
                return Err(());
            }
            Ok(value)
        })
        .collect()
}

fn parse_workflow_frontmatter(raw: &str) -> ParsedWorkflow {
    let mut violations = Vec::new();
    let Some(lines) = extract_frontmatter(raw) else {
        violations.push(GateViolation::new(
            "invalid_workflow_frontmatter",
            "WORKFLOW.md on base ref must begin with closed YAML frontmatter (`---` ... `---`).",
            Some("WORKFLOW.md"),
        ));
        return ParsedWorkflow {
            mode: "observe".to_string(),
            protected_paths: MANDATORY_PROTECTED_PATHS
                .iter()
                .map(|s| (*s).to_string())
                .collect(),
            product_plan_max_tokens: DEFAULT_PRODUCT_PLAN_MAX_TOKENS,
            env: BTreeMap::new(),
            violations,
        };
    };

    let mut mode = "observe".to_string();
    let mut custom_protected: Option<Vec<String>> = None;
    let mut product_plan_max_tokens = DEFAULT_PRODUCT_PLAN_MAX_TOKENS;
    let mut in_protected_list = false;
    let mut in_env = false;
    let mut policy_keys = BTreeSet::new();
    let mut env_indent = None;
    let mut env = BTreeMap::new();

    for line in lines {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        let is_top_level = !line.starts_with(' ') && !line.starts_with('\t');
        if in_env && !is_top_level {
            let indent = line.len() - line.trim_start().len();
            if *env_indent.get_or_insert(indent) != indent
                || parse_env_entry(trimmed, &mut env).is_err()
            {
                violations.push(invalid_env());
            }
            continue;
        }
        let is_list_item = trimmed.starts_with('-');
        if in_protected_list && (is_list_item || !is_top_level) {
            if let Some(item_raw) = trimmed.strip_prefix('-') {
                let item = decode_scalar(strip_inline_comment(item_raw).trim());
                if let Ok(item) = item.and_then(|item| {
                    if item.trim().is_empty() {
                        Err(())
                    } else {
                        Ok(item)
                    }
                }) {
                    if let Some(list) = custom_protected.as_mut() {
                        list.push(item);
                    }
                } else {
                    violations.push(GateViolation::new(
                        "invalid_protected_paths",
                        "WORKFLOW.md protected_paths contains an empty entry.",
                        Some("WORKFLOW.md"),
                    ));
                }
            } else {
                violations.push(GateViolation::new(
                    "invalid_protected_paths",
                    format!("Malformed protected_paths list item in WORKFLOW.md: \"{trimmed}\"."),
                    Some("WORKFLOW.md"),
                ));
            }
            continue;
        }
        if is_top_level {
            in_protected_list = false;
            in_env = false;
            let Some((key, rest)) = line.split_once(':') else {
                continue;
            };
            let Ok(key) = decode_scalar(key.trim()) else {
                violations.push(GateViolation::new(
                    "invalid_workflow_frontmatter",
                    "WORKFLOW.md contains an unreadable policy key.",
                    Some("WORKFLOW.md"),
                ));
                continue;
            };
            let duplicate_code = match key.as_str() {
                "env" => "invalid_env",
                "mode" => "invalid_mode",
                "product_plan_max_tokens" => "invalid_product_plan_budget",
                "protected_paths" => "invalid_protected_paths",
                "<<" => {
                    violations.push(GateViolation::new(
                        "invalid_workflow_frontmatter",
                        "WORKFLOW.md policy fields must be declared explicitly.",
                        Some("WORKFLOW.md"),
                    ));
                    continue;
                }
                _ => continue,
            };
            if !policy_keys.insert(key.clone()) {
                violations.push(GateViolation::new(
                    duplicate_code,
                    format!("WORKFLOW.md contains duplicate \"{key}\" keys."),
                    Some("WORKFLOW.md"),
                ));
                continue;
            }
            if key == "env" {
                let cleaned = strip_inline_comment(rest).trim();
                if !(cleaned.is_empty() || cleaned == "{}") {
                    violations.push(invalid_env());
                }
                in_env = cleaned.is_empty();
            } else if key == "mode" {
                let val = unquote_yaml_scalar(rest);
                if val == "observe" || val == "auto" {
                    mode = val;
                } else {
                    violations.push(GateViolation::new(
                        "invalid_mode",
                        format!(
                            "WORKFLOW.md mode \"{val}\" is invalid; expected \"observe\" or \"auto\"."
                        ),
                        Some("WORKFLOW.md"),
                    ));
                }
            } else if key == "product_plan_max_tokens" {
                let val = unquote_yaml_scalar(rest);
                let parsed = if !val.is_empty() && val.bytes().all(|b| b.is_ascii_digit()) {
                    val.parse::<usize>().ok().filter(|&n| n >= 1)
                } else {
                    None
                };
                match parsed {
                    Some(n) => product_plan_max_tokens = n,
                    None => violations.push(GateViolation::new(
                        "invalid_product_plan_budget",
                        format!(
                            "WORKFLOW.md product_plan_max_tokens \"{val}\" is invalid; expected an unsigned positive integer >= 1."
                        ),
                        Some("WORKFLOW.md"),
                    )),
                }
            } else {
                let cleaned = strip_inline_comment(rest).trim();
                if cleaned.is_empty() {
                    custom_protected = Some(Vec::new());
                    in_protected_list = true;
                } else if cleaned.starts_with('[') {
                    match parse_inline_yaml_list(cleaned) {
                        Ok(items) => custom_protected = Some(items),
                        Err(()) => violations.push(GateViolation::new(
                            "invalid_protected_paths",
                            "WORKFLOW.md protected_paths inline list is malformed.",
                            Some("WORKFLOW.md"),
                        )),
                    }
                } else {
                    violations.push(GateViolation::new(
                        "invalid_protected_paths",
                        "WORKFLOW.md protected_paths must be a YAML list of glob strings.",
                        Some("WORKFLOW.md"),
                    ));
                }
            }
        }
    }

    let mut effective = Vec::new();
    let mut seen = BTreeSet::new();
    for p in custom_protected
        .unwrap_or_default()
        .into_iter()
        .chain(MANDATORY_PROTECTED_PATHS.iter().map(|s| (*s).to_string()))
    {
        if seen.insert(p.clone()) {
            effective.push(p);
        }
    }

    ParsedWorkflow {
        mode,
        protected_paths: effective,
        product_plan_max_tokens,
        env,
        violations,
    }
}

fn estimate_tokens(text: &str) -> usize {
    text.chars().count().div_ceil(4)
}

fn check_product_plan_budget(
    label: &str,
    content: &str,
    max_tokens: usize,
    violations: &mut Vec<GateViolation>,
) -> usize {
    let tokens = estimate_tokens(content);
    if content.trim().is_empty() {
        violations.push(GateViolation::new(
            "empty_product_plan",
            format!("{label} {PRODUCT_PLAN_PATH} exists but is empty."),
            Some(PRODUCT_PLAN_PATH),
        ));
    } else if tokens > max_tokens {
        violations.push(GateViolation::new(
            "product_plan_over_budget",
            format!(
                "{label} {PRODUCT_PLAN_PATH} is ~{tokens} tokens (ceil(chars/4)), exceeding product_plan_max_tokens ({max_tokens}). Keep product/plan.md concise and high-level."
            ),
            Some(PRODUCT_PLAN_PATH),
        ));
    }
    tokens
}

fn contains_whole_token_ci(haystack: &str, needle: &str) -> bool {
    let h = haystack.to_ascii_lowercase();
    let n = needle.to_ascii_lowercase();
    let hb = h.as_bytes();
    let mut start = 0usize;
    while let Some(pos) = h[start..].find(&n) {
        let abs = start + pos;
        let end = abs + n.len();
        let before_ok = abs == 0 || !is_token_char(hb[abs - 1]);
        let after_ok = end == hb.len() || !is_token_char(hb[end]);
        if before_ok && after_ok {
            return true;
        }
        start = abs + 1;
    }
    false
}

fn is_token_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'-'
}

pub fn check_policy(input: &PolicyInput<'_>) -> PolicyResult {
    let mut violations = Vec::new();
    let (mode, protected_paths, product_plan_max_tokens, env) = match input.workflow_md {
        Some(raw) => {
            let parsed = parse_workflow_frontmatter(raw);
            violations.extend(parsed.violations);
            (
                parsed.mode,
                parsed.protected_paths,
                parsed.product_plan_max_tokens,
                parsed.env,
            )
        }
        None => (
            "observe".to_string(),
            MANDATORY_PROTECTED_PATHS
                .iter()
                .map(|s| (*s).to_string())
                .collect(),
            DEFAULT_PRODUCT_PLAN_MAX_TOKENS,
            BTreeMap::new(),
        ),
    };

    if let Some(triage) = input.triage_md {
        if contains_whole_token_ci(triage, "needs-beef") {
            violations.push(GateViolation::new(
                "retired_triage_label",
                "Base .pdd/autopilot/triage.md references retired label `needs-beef`.",
                Some(".pdd/autopilot/triage.md"),
            ));
        }
    }

    let mut product_plan_tokens = None;
    if let Some(base_plan) = input.product_plan_md {
        let base_tokens =
            check_product_plan_budget("Base", base_plan, product_plan_max_tokens, &mut violations);
        product_plan_tokens = Some(base_tokens);
    }
    let plan_changed = input
        .changed_files
        .iter()
        .any(|f| f.trim().trim_start_matches("./").trim_start_matches('/') == PRODUCT_PLAN_PATH);
    if let Some(diff_plan) = input.diff_product_plan_md {
        let diff_tokens =
            check_product_plan_budget("Diff", diff_plan, product_plan_max_tokens, &mut violations);
        product_plan_tokens = Some(diff_tokens);
    } else if plan_changed && input.product_plan_md.is_some() {
        violations.push(GateViolation::new(
            "product_plan_deleted",
            "Diff deletes product/plan.md; deleting the living product plan requires human merge.",
            Some(PRODUCT_PLAN_PATH),
        ));
    }

    let mut effective_protected = Vec::new();
    let mut matchers = Vec::new();
    for pat in &protected_paths {
        let trimmed = pat.trim().trim_start_matches("./").trim_start_matches('/');
        if trimmed.is_empty()
            || trimmed.starts_with('!')
            || trimmed.chars().any(|c| matches!(c, '{' | '}' | '[' | ']'))
        {
            violations.push(GateViolation::new(
                "invalid_protected_paths",
                format!(
                    "Unsupported or empty glob syntax in protected_paths entry \"{pat}\"; use literal paths, *, ?, or **."
                ),
                Some("WORKFLOW.md"),
            ));
            continue;
        }
        let normalized = if trimmed.ends_with('/') {
            let dir = trimmed.trim_end_matches('/');
            if dir.is_empty() {
                violations.push(GateViolation::new(
                    "invalid_protected_paths",
                    format!("Invalid protected_paths glob \"{pat}\" in WORKFLOW.md."),
                    Some("WORKFLOW.md"),
                ));
                continue;
            }
            format!("{dir}/**")
        } else {
            trimmed.to_string()
        };
        match compile_glob_matcher(&normalized) {
            Some(m) => {
                let case_insensitive = MANDATORY_PROTECTED_PATHS
                    .iter()
                    .any(|pat| pat.eq_ignore_ascii_case(m.raw()))
                    .then(|| {
                        compile_glob_matcher(&m.raw().to_ascii_lowercase())
                            .expect("mandatory protected path glob")
                    });
                effective_protected.push(normalized);
                matchers.push((m, case_insensitive));
            }
            None => violations.push(GateViolation::new(
                "invalid_protected_paths",
                format!("Invalid protected_paths glob \"{pat}\" in WORKFLOW.md."),
                Some("WORKFLOW.md"),
            )),
        }
    }

    for file in input.changed_files {
        let lowercase_file = file.to_ascii_lowercase();
        let matcher = matchers.iter().find(|(matcher, case_insensitive)| {
            case_insensitive
                .as_ref()
                .map_or_else(|| matcher.matches(file), |m| m.matches(&lowercase_file))
        });
        if matcher.is_some() || is_builtin_protected(file) {
            let rule = matcher.map_or("a mandatory risk category", |(matcher, _)| matcher.raw());
            violations.push(GateViolation::new(
                "protected_path_modified",
                format!("Changed file \"{file}\" matches protected rule \"{rule}\"."),
                Some(file),
            ));
        }
    }

    PolicyResult {
        ok: violations.is_empty(),
        mode,
        base_ref: input.base_ref.to_string(),
        diff_ref: input.diff_ref.to_string(),
        protected_paths: effective_protected,
        product_plan_max_tokens,
        env,
        product_plan_tokens,
        violations,
    }
}

fn non_empty_str<'a>(obj: &'a serde_json::Map<String, Value>, key: &str) -> Option<&'a str> {
    obj.get(key)
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
}

fn is_valid_hex_sha(s: &str) -> bool {
    (7..=40).contains(&s.len()) && s.bytes().all(|b| b.is_ascii_hexdigit())
}

pub fn verify_receipt(receipt: &Value, expected_head_sha: &str) -> ReceiptResult {
    let expected = expected_head_sha.trim();
    let mut violations = Vec::new();
    if expected.is_empty() {
        violations.push(GateViolation::new(
            "missing_head_sha",
            "Expected head SHA is empty.",
            None,
        ));
    } else if !is_valid_hex_sha(expected) {
        violations.push(GateViolation::new(
            "invalid_head_sha",
            format!("Expected head SHA \"{expected}\" must be 7..=40 hex characters."),
            None,
        ));
    }

    let Some(root) = receipt.as_object() else {
        violations.push(GateViolation::new(
            "invalid_schema",
            "Receipt must be a JSON object.",
            None,
        ));
        return ReceiptResult {
            ok: false,
            head_sha: expected.to_string(),
            violations,
            summary: None,
        };
    };

    if non_empty_str(root, "schema") != Some(RECEIPT_SCHEMA) {
        violations.push(GateViolation::new(
            "invalid_schema",
            format!("Receipt schema must be \"{RECEIPT_SCHEMA}\"."),
            None,
        ));
    }

    match non_empty_str(root, "head_sha") {
        None => violations.push(GateViolation::new(
            "missing_head_sha",
            "Receipt is missing non-empty `head_sha`.",
            None,
        )),
        Some(actual) if !is_valid_hex_sha(actual) => {
            violations.push(GateViolation::new(
                "invalid_head_sha",
                format!("Receipt head_sha \"{actual}\" must be 7..=40 hex characters."),
                None,
            ));
        }
        Some(actual) if !expected.is_empty() && !actual.eq_ignore_ascii_case(expected) => {
            violations.push(GateViolation::new(
                "stale_head_sha",
                format!("Receipt head_sha \"{actual}\" does not match expected \"{expected}\"."),
                None,
            ));
        }
        Some(_) => {}
    }

    verify_repro_before(root.get("repro_before"), &mut violations);
    verify_live_after(root.get("live_after"), &mut violations);
    let review_summary = verify_blind_review(root.get("blind_review"), expected, &mut violations);

    let summary = ReceiptSummary {
        issue: non_empty_str(root, "issue").map(String::from),
        pr: non_empty_str(root, "pr").map(String::from),
        title: non_empty_str(root, "title").map(String::from),
        builder_family: review_summary.0,
        reviewer_family: review_summary.1,
        reviewed_sha: review_summary.2,
    };

    ReceiptResult {
        ok: violations.is_empty(),
        head_sha: expected.to_string(),
        violations,
        summary: Some(summary),
    }
}

fn verify_repro_before(val: Option<&Value>, violations: &mut Vec<GateViolation>) {
    let Some(obj) = val.and_then(Value::as_object) else {
        violations.push(GateViolation::new(
            "invalid_repro_before",
            "Receipt is missing `repro_before` object.",
            None,
        ));
        return;
    };
    match non_empty_str(obj, "status") {
        Some("reproduced") => {
            if non_empty_str(obj, "command").is_none()
                || non_empty_str(obj, "observed_failure").is_none()
            {
                violations.push(GateViolation::new(
                    "invalid_repro_before",
                    "`repro_before` with status \"reproduced\" requires non-empty `command` and `observed_failure`.",
                    None,
                ));
            }
        }
        Some("new_feature") | Some("credential_escalation") => {
            if non_empty_str(obj, "reason").is_none() {
                violations.push(GateViolation::new(
                    "invalid_repro_before",
                    "`repro_before` with status \"new_feature\" or \"credential_escalation\" requires non-empty `reason`.",
                    None,
                ));
            }
        }
        _ => violations.push(GateViolation::new(
            "invalid_repro_before",
            "`repro_before.status` must be \"reproduced\", \"new_feature\", or \"credential_escalation\".",
            None,
        )),
    }
}

fn verify_live_after(val: Option<&Value>, violations: &mut Vec<GateViolation>) {
    let Some(obj) = val.and_then(Value::as_object) else {
        violations.push(GateViolation::new(
            "invalid_live_after",
            "Receipt is missing `live_after` object.",
            None,
        ));
        return;
    };
    if obj.get("mocked_only").and_then(Value::as_bool) != Some(false) {
        violations.push(GateViolation::new(
            "mocked_only_proof",
            "`live_after.mocked_only` must be boolean `false`; real-surface verification is required.",
            None,
        ));
    }
    let Some(commands) = obj.get("commands").and_then(Value::as_array) else {
        violations.push(GateViolation::new(
            "invalid_live_after",
            "`live_after.commands` must be a non-empty array of verified commands.",
            None,
        ));
        return;
    };
    if commands.is_empty() {
        violations.push(GateViolation::new(
            "invalid_live_after",
            "`live_after.commands` must include at least one passing live command.",
            None,
        ));
        return;
    }
    for (idx, item) in commands.iter().enumerate() {
        let Some(cmd_obj) = item.as_object() else {
            violations.push(GateViolation::new(
                "invalid_live_after",
                format!("`live_after.commands[{idx}]` must be an object."),
                None,
            ));
            continue;
        };
        let exit_ok = cmd_obj.get("exit_code").and_then(Value::as_i64) == Some(0);
        if non_empty_str(cmd_obj, "command").is_none()
            || !exit_ok
            || non_empty_str(cmd_obj, "observed_output").is_none()
        {
            violations.push(GateViolation::new(
                "invalid_live_after",
                format!(
                    "`live_after.commands[{idx}]` requires non-empty `command`, `exit_code: 0`, and non-empty `observed_output`."
                ),
                None,
            ));
        }
    }
}

fn verify_blind_review(
    val: Option<&Value>,
    expected_head_sha: &str,
    violations: &mut Vec<GateViolation>,
) -> (Option<String>, Option<String>, Option<String>) {
    let Some(obj) = val.and_then(Value::as_object) else {
        violations.push(GateViolation::new(
            "review_not_ship",
            "Receipt is missing `blind_review` object.",
            None,
        ));
        return (None, None, None);
    };

    if non_empty_str(obj, "verdict") != Some("SHIP") {
        violations.push(GateViolation::new(
            "review_not_ship",
            "`blind_review.verdict` must be \"SHIP\".",
            None,
        ));
    }

    let p0 = obj.get("p0").and_then(Value::as_i64);
    let p1 = obj.get("p1").and_then(Value::as_i64);
    if p0 != Some(0) || p1 != Some(0) {
        violations.push(GateViolation::new(
            "blocking_findings",
            format!(
                "`blind_review` must report p0 == 0 and p1 == 0 (got p0={:?}, p1={:?}).",
                p0, p1
            ),
            None,
        ));
    }

    let reviewed_sha = non_empty_str(obj, "reviewed_sha").map(String::from);
    match reviewed_sha.as_deref() {
        None => violations.push(GateViolation::new(
            "stale_review_sha",
            "`blind_review.reviewed_sha` is missing or empty.",
            None,
        )),
        Some(sha)
            if !is_valid_hex_sha(sha)
                || (!expected_head_sha.is_empty()
                    && !sha.eq_ignore_ascii_case(expected_head_sha)) =>
        {
            violations.push(GateViolation::new(
                "stale_review_sha",
                format!(
                    "`blind_review.reviewed_sha` \"{sha}\" does not match expected \"{expected_head_sha}\"."
                ),
                None,
            ));
        }
        Some(_) => {}
    }

    let builder_session = non_empty_str(obj, "builder_session");
    let reviewer_session = non_empty_str(obj, "reviewer_session");
    match (builder_session, reviewer_session) {
        (Some(b), Some(r)) if b.eq_ignore_ascii_case(r) => violations.push(GateViolation::new(
            "self_review_forbidden",
            "Builder and reviewer sessions match; builder cannot self-approve.",
            None,
        )),
        (Some(_), Some(_)) => {}
        _ => violations.push(GateViolation::new(
            "missing_review_session",
            "`blind_review` requires non-empty `builder_session` and `reviewer_session`.",
            None,
        )),
    }

    let builder_family = non_empty_str(obj, "builder_family").map(String::from);
    let reviewer_family = non_empty_str(obj, "reviewer_family").map(String::from);
    match (builder_family.as_deref(), reviewer_family.as_deref()) {
        (Some(b), Some(r)) if b.eq_ignore_ascii_case(r) => violations.push(GateViolation::new(
            "same_family_review",
            format!(
                "Builder family \"{b}\" and reviewer family \"{r}\" match; cross-family blind review is required."
            ),
            None,
        )),
        (Some(_), Some(_)) => {}
        _ => violations.push(GateViolation::new(
            "missing_model_family",
            "`blind_review` requires non-empty `builder_family` and `reviewer_family`.",
            None,
        )),
    }

    (builder_family, reviewer_family, reviewed_sha)
}

fn is_bidi_override(ch: char) -> bool {
    matches!(
        ch,
        '\u{061C}' | '\u{200E}' | '\u{200F}' | '\u{202A}'..='\u{202E}' | '\u{2066}'..='\u{2069}'
    )
}

fn sanitize_card_field(raw: &str, max_chars: usize) -> String {
    let mut cleaned = String::new();
    let mut prev_space = true;
    for ch in raw.chars() {
        if is_bidi_override(ch) {
            continue;
        }
        if ch.is_control() || ch.is_whitespace() {
            if !prev_space {
                cleaned.push(' ');
                prev_space = true;
            }
        } else {
            cleaned.push(ch);
            prev_space = false;
        }
    }
    let trimmed = cleaned.trim();
    if trimmed.chars().count() <= max_chars {
        trimmed.to_string()
    } else {
        let mut out: String = trimmed.chars().take(max_chars.saturating_sub(1)).collect();
        out.push('…');
        out
    }
}

fn format_ship_inbox_card(receipt: &ReceiptResult, ci_green: bool) -> String {
    let summary = receipt.summary.as_ref();
    let safe_sha = sanitize_card_field(&receipt.head_sha, 40);
    let mut header_parts = Vec::new();
    if let Some(issue) = summary
        .and_then(|s| s.issue.as_deref())
        .map(|s| sanitize_card_field(s, 32))
        .filter(|s| !s.is_empty())
    {
        header_parts.push(issue);
    }
    if let Some(pr) = summary
        .and_then(|s| s.pr.as_deref())
        .map(|s| sanitize_card_field(s, 32))
        .filter(|s| !s.is_empty())
    {
        header_parts.push(format!("PR {pr}"));
    }
    if let Some(title) = summary
        .and_then(|s| s.title.as_deref())
        .map(|s| sanitize_card_field(s, 80))
        .filter(|s| !s.is_empty())
    {
        header_parts.push(title);
    }
    let subject = if header_parts.is_empty() {
        format!("commit {safe_sha}")
    } else {
        header_parts.join(" — ")
    };
    let families = match (
        summary
            .and_then(|s| s.builder_family.as_deref())
            .map(|s| sanitize_card_field(s, 32))
            .filter(|s| !s.is_empty()),
        summary
            .and_then(|s| s.reviewer_family.as_deref())
            .map(|s| sanitize_card_field(s, 32))
            .filter(|s| !s.is_empty()),
    ) {
        (Some(b), Some(r)) => format!("{b} -> {r}"),
        _ => "cross-family".to_string(),
    };
    let ci_label = if ci_green { "green" } else { "pending" };
    format!(
        "[SHIP] {subject}\n\
         - Head SHA: {safe_sha}\n\
         - Mode: observe (human merge required)\n\
         - Policy: clean | Live proof: verified | Blind review: SHIP (0 P0, 0 P1; {families})\n\
         - CI: {ci_label}\n\
         - Action: merge when ready (`gh pr merge`)"
    )
}

pub fn ship_check(
    policy: &PolicyResult,
    receipt: &ReceiptResult,
    ci_green: bool,
) -> ShipCheckResult {
    let mut violations = Vec::new();
    violations.extend(policy.violations.iter().cloned());
    violations.extend(receipt.violations.iter().cloned());

    if !policy.ok
        || !receipt.ok
        || violations
            .iter()
            .any(|violation| violation.code == "protected_path_modified")
    {
        return ShipCheckResult {
            ok: false,
            decision: "blocked".to_string(),
            code: "gate_failed".to_string(),
            mode: policy.mode.clone(),
            violations,
            inbox_card: None,
        };
    }

    if policy.mode == "observe" {
        return ShipCheckResult {
            ok: false,
            decision: "inbox_only".to_string(),
            code: "observe_mode_inbox_only".to_string(),
            mode: policy.mode.clone(),
            violations,
            inbox_card: Some(format_ship_inbox_card(receipt, ci_green)),
        };
    }

    if policy.mode != "auto" {
        violations.push(GateViolation::new(
            "invalid_mode",
            "Shipping requires an explicit auto policy.",
            None,
        ));
    }
    if !ci_green {
        violations.push(GateViolation::new(
            "ci_not_green",
            "Required CI checks are not green (`--ci-green` was not set).",
            None,
        ));
    }
    if !violations.is_empty() {
        return ShipCheckResult {
            ok: false,
            decision: "blocked".to_string(),
            code: "gate_failed".to_string(),
            mode: policy.mode.clone(),
            violations,
            inbox_card: None,
        };
    }

    ShipCheckResult {
        ok: true,
        decision: "ship".to_string(),
        code: "ship_approved".to_string(),
        mode: policy.mode.clone(),
        violations,
        inbox_card: None,
    }
}

fn git_show_optional(
    root: &Path,
    commit_sha: &str,
    rel_path: &str,
) -> Result<Option<String>, String> {
    let spec = format!("{commit_sha}:{rel_path}");
    let listed = git_exec(root, &["ls-tree", "-z", commit_sha, "--", rel_path]);
    if !listed.ok() {
        return Err(listed.stderr_utf8());
    }
    if listed.stdout_utf8().is_empty() {
        return Ok(None);
    }
    git_show(root, &spec).map(Some)
}

fn policy_error_result(
    base_ref: &str,
    diff_ref: &str,
    code: &str,
    message: impl Into<String>,
    path: Option<&str>,
) -> PolicyResult {
    PolicyResult {
        ok: false,
        mode: "observe".to_string(),
        base_ref: base_ref.to_string(),
        diff_ref: diff_ref.to_string(),
        protected_paths: Vec::new(),
        product_plan_max_tokens: DEFAULT_PRODUCT_PLAN_MAX_TOKENS,
        env: BTreeMap::new(),
        product_plan_tokens: None,
        violations: vec![GateViolation::new(code, message, path)],
    }
}

fn evaluate_policy_from_git(
    cwd: &Path,
    base_ref: &str,
    diff_ref: &str,
) -> (PolicyResult, Option<String>, Option<String>) {
    let Some(root) = git_root(cwd) else {
        return (
            policy_error_result(
                base_ref,
                diff_ref,
                "not_git_repo",
                "pdd autopilot check-policy must run inside a Git repository.",
                None,
            ),
            None,
            None,
        );
    };

    let Some(base_sha) = resolve_commit(&root, base_ref) else {
        return (
            policy_error_result(
                base_ref,
                diff_ref,
                "invalid_base_ref",
                format!("Cannot resolve base ref \"{base_ref}\". Pass --base <ref>."),
                None,
            ),
            None,
            None,
        );
    };

    let Some(diff_sha) = resolve_commit(&root, diff_ref) else {
        return (
            policy_error_result(
                base_ref,
                diff_ref,
                "invalid_diff_ref",
                format!("Cannot resolve diff ref \"{diff_ref}\". Pass --diff-ref <ref>."),
                None,
            ),
            Some(base_sha),
            None,
        );
    };

    let workflow_md = match git_show_optional(&root, &base_sha, "WORKFLOW.md") {
        Ok(v) => v,
        Err(e) => {
            return (
                policy_error_result(
                    base_ref,
                    diff_ref,
                    "git_read_failed",
                    format!("Failed reading {base_ref}:WORKFLOW.md: {e}"),
                    Some("WORKFLOW.md"),
                ),
                Some(base_sha),
                Some(diff_sha),
            );
        }
    };
    let triage_md = match git_show_optional(&root, &base_sha, ".pdd/autopilot/triage.md") {
        Ok(v) => v,
        Err(e) => {
            return (
                policy_error_result(
                    base_ref,
                    diff_ref,
                    "git_read_failed",
                    format!("Failed reading {base_ref}:.pdd/autopilot/triage.md: {e}"),
                    Some(".pdd/autopilot/triage.md"),
                ),
                Some(base_sha),
                Some(diff_sha),
            );
        }
    };
    let product_plan_md = match git_show_optional(&root, &base_sha, PRODUCT_PLAN_PATH) {
        Ok(v) => v,
        Err(e) => {
            return (
                policy_error_result(
                    base_ref,
                    diff_ref,
                    "git_read_failed",
                    format!("Failed reading {base_ref}:{PRODUCT_PLAN_PATH}: {e}"),
                    Some(PRODUCT_PLAN_PATH),
                ),
                Some(base_sha),
                Some(diff_sha),
            );
        }
    };

    let range = format!("{base_sha}...{diff_sha}");
    let diff_out = git_exec(
        &root,
        &[
            "-c",
            "core.quotepath=false",
            "diff",
            "--name-only",
            "--no-renames",
            "--ignore-submodules=none",
            "-z",
            &range,
            "--",
        ],
    );
    if !diff_out.ok() {
        return (
            policy_error_result(
                base_ref,
                diff_ref,
                "git_diff_failed",
                format!(
                    "Failed running git diff {base_ref}...{diff_ref}: {}",
                    diff_out.stderr_utf8().trim()
                ),
                None,
            ),
            Some(base_sha),
            Some(diff_sha),
        );
    }

    let paths = diff_out.stdout_utf8();
    if paths.contains('\u{fffd}') {
        return (
            policy_error_result(
                base_ref,
                diff_ref,
                "git_diff_failed",
                "Git diff contains a path that cannot be checked as UTF-8.",
                None,
            ),
            Some(base_sha),
            Some(diff_sha),
        );
    }
    let changed_files: Vec<String> = split_null_tokens(&paths)
        .into_iter()
        .filter(|s| !s.is_empty())
        .collect();

    let diff_product_plan_md = if changed_files.iter().any(|f| f == PRODUCT_PLAN_PATH) {
        match git_show_optional(&root, &diff_sha, PRODUCT_PLAN_PATH) {
            Ok(v) => v,
            Err(e) => {
                return (
                    policy_error_result(
                        base_ref,
                        diff_ref,
                        "git_read_failed",
                        format!("Failed reading {diff_ref}:{PRODUCT_PLAN_PATH}: {e}"),
                        Some(PRODUCT_PLAN_PATH),
                    ),
                    Some(base_sha),
                    Some(diff_sha),
                );
            }
        }
    } else {
        None
    };

    let result = check_policy(&PolicyInput {
        base_ref,
        diff_ref,
        workflow_md: workflow_md.as_deref(),
        triage_md: triage_md.as_deref(),
        product_plan_md: product_plan_md.as_deref(),
        diff_product_plan_md: diff_product_plan_md.as_deref(),
        changed_files: &changed_files,
    });
    (result, Some(base_sha), Some(diff_sha))
}

fn load_and_verify_receipt(
    cwd: &Path,
    receipt_path_raw: &str,
    head_sha_opt: Option<&str>,
) -> ReceiptResult {
    let expected_sha = match head_sha_opt.map(str::trim).filter(|s| !s.is_empty()) {
        Some(s) => s.to_string(),
        None => match git_root(cwd).and_then(|r| resolve_commit(&r, "HEAD")) {
            Some(s) => s,
            None => {
                return ReceiptResult {
                    ok: false,
                    head_sha: String::new(),
                    violations: vec![GateViolation::new(
                        "missing_head_sha",
                        "Cannot resolve HEAD commit SHA; pass --head-sha <sha>.",
                        None,
                    )],
                    summary: None,
                };
            }
        },
    };

    let path = {
        let p = Path::new(receipt_path_raw);
        if p.is_absolute() {
            p.to_path_buf()
        } else {
            cwd.join(p)
        }
    };
    let meta = match fs::metadata(&path) {
        Ok(m) if m.is_file() => m,
        Ok(_) => {
            return ReceiptResult {
                ok: false,
                head_sha: expected_sha,
                violations: vec![GateViolation::new(
                    "receipt_unreadable",
                    format!("Receipt path \"{receipt_path_raw}\" is not a regular file."),
                    Some(receipt_path_raw),
                )],
                summary: None,
            };
        }
        Err(e) => {
            return ReceiptResult {
                ok: false,
                head_sha: expected_sha,
                violations: vec![GateViolation::new(
                    "receipt_unreadable",
                    format!("Cannot read receipt \"{receipt_path_raw}\": {e}"),
                    Some(receipt_path_raw),
                )],
                summary: None,
            };
        }
    };
    if meta.len() > MAX_RECEIPT_BYTES {
        return ReceiptResult {
            ok: false,
            head_sha: expected_sha,
            violations: vec![GateViolation::new(
                "receipt_unreadable",
                format!("Receipt \"{receipt_path_raw}\" exceeds 1 MiB limit."),
                Some(receipt_path_raw),
            )],
            summary: None,
        };
    }
    let raw = match fs::read_to_string(&path) {
        Ok(s) => s,
        Err(e) => {
            return ReceiptResult {
                ok: false,
                head_sha: expected_sha,
                violations: vec![GateViolation::new(
                    "receipt_unreadable",
                    format!("Cannot read receipt \"{receipt_path_raw}\": {e}"),
                    Some(receipt_path_raw),
                )],
                summary: None,
            };
        }
    };
    let parsed: Value = match serde_json::from_str(&raw) {
        Ok(v) => v,
        Err(e) => {
            return ReceiptResult {
                ok: false,
                head_sha: expected_sha,
                violations: vec![GateViolation::new(
                    "invalid_receipt_json",
                    format!("Receipt \"{receipt_path_raw}\" is not valid JSON: {e}"),
                    Some(receipt_path_raw),
                )],
                summary: None,
            };
        }
    };
    verify_receipt(&parsed, &expected_sha)
}

fn write_json(payload: &Value) {
    let text = serde_json::to_string_pretty(payload).unwrap_or_else(|_| "{}".to_string());
    let _ = write_stdout_epipe_safe(&format!("{text}\n"));
}

fn write_violations_text(header: &str, violations: &[GateViolation]) {
    let mut out = format!("{}\n", sanitize_card_field(header, 240));
    for v in violations {
        let msg = sanitize_card_field(&v.message, 320);
        match v.path.as_deref() {
            Some(p) => out.push_str(&format!(
                "  - [{}] ({}) {msg}\n",
                v.code,
                sanitize_card_field(p, 200)
            )),
            None => out.push_str(&format!("  - [{}] {msg}\n", v.code)),
        }
    }
    let _ = write_stdout_epipe_safe(&out);
}

fn default_remote_base(root: &Path) -> Option<String> {
    let origin_head = git_exec(root, &["symbolic-ref", "refs/remotes/origin/HEAD"]);
    if origin_head.ok() {
        let reference = origin_head.stdout_utf8().trim().to_owned();
        return reference
            .starts_with("refs/remotes/origin/")
            .then_some(reference);
    }
    ["refs/remotes/origin/main", "refs/remotes/origin/master"]
        .into_iter()
        .find(|reference| resolve_commit(root, reference).is_some())
        .map(String::from)
}

fn is_trusted_default_remote_base(cwd: &Path, git_ref: &str, pinned_sha: &str) -> bool {
    let Some(root) = git_root(cwd) else {
        return false;
    };
    let resolved = git_exec(&root, &["rev-parse", "--symbolic-full-name", git_ref]);
    resolved.ok()
        && default_remote_base(&root).is_some_and(|base| {
            resolved.stdout_utf8().trim() == base
                && resolve_commit(&root, &base).as_deref() == Some(pinned_sha)
        })
}

pub(crate) fn read_worker_environment(root: &Path) -> Result<BTreeMap<String, String>, String> {
    let commit = default_remote_base(root)
        .and_then(|reference| resolve_commit(root, &reference))
        .ok_or_else(|| "Cannot resolve the remote default branch.".to_string())?;
    let Some(workflow) = git_show_optional(root, &commit, "WORKFLOW.md")? else {
        return Ok(BTreeMap::new());
    };
    let parsed = parse_workflow_frontmatter(&workflow);
    if let Some(problem) = parsed.violations.first() {
        return Err(problem.message.clone());
    }
    Ok(parsed.env)
}

pub(crate) fn run_check_policy(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let as_json = plan.options.get("--json").is_some_and(OptionValue::is_flag);
    let base_ref = plan
        .options
        .get("--base")
        .and_then(OptionValue::as_str)
        .unwrap_or(DEFAULT_BASE_REF);
    let diff_ref = plan
        .options
        .get("--diff-ref")
        .and_then(OptionValue::as_str)
        .unwrap_or(DEFAULT_DIFF_REF);

    let (result, base_sha, diff_sha) = evaluate_policy_from_git(opts.cwd, base_ref, diff_ref);
    if as_json {
        write_json(&json!({
            "schema_version": "pdd.autopilot-policy.v1",
            "ok": result.ok,
            "mode": result.mode,
            "base_ref": result.base_ref,
            "diff_ref": result.diff_ref,
            "base_sha": base_sha,
            "diff_sha": diff_sha,
            "protected_paths": result.protected_paths,
            "env": result.env,
            "product_plan_max_tokens": result.product_plan_max_tokens,
            "product_plan_tokens": result.product_plan_tokens,
            "violations": result.violations,
        }));
    } else if result.ok {
        let _ = write_stdout_epipe_safe(&format!(
            "Policy check PASS (mode: {}, base: {}, diff: {}).\n",
            result.mode, result.base_ref, result.diff_ref
        ));
    } else {
        write_violations_text(
            &format!(
                "Policy check FAIL (mode: {}, base: {}, diff: {}):",
                result.mode, result.base_ref, result.diff_ref
            ),
            &result.violations,
        );
    }
    if result.ok {
        0
    } else {
        1
    }
}

pub(crate) fn run_verify_receipt(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let as_json = plan.options.get("--json").is_some_and(OptionValue::is_flag);
    let Some(receipt_path) = plan.options.get("--receipt").and_then(OptionValue::as_str) else {
        write_stderr_safe(
            "Missing required option --receipt <path> for pdd autopilot verify-receipt. Run pdd autopilot verify-receipt --help.\n",
        );
        return 2;
    };
    let head_sha_opt = plan.options.get("--head-sha").and_then(OptionValue::as_str);

    let mut result = load_and_verify_receipt(opts.cwd, receipt_path, head_sha_opt);
    if let Some(explicit_sha) = head_sha_opt.map(str::trim).filter(|s| !s.is_empty()) {
        let is_full_sha =
            explicit_sha.len() == 40 && explicit_sha.bytes().all(|b| b.is_ascii_hexdigit());
        if !is_full_sha {
            result.ok = false;
            if !result
                .violations
                .iter()
                .any(|v| v.code == "invalid_head_sha")
            {
                result.violations.push(GateViolation::new(
                    "invalid_head_sha",
                    format!(
                        "CLI --head-sha \"{explicit_sha}\" must be a full 40-character hex commit SHA."
                    ),
                    None,
                ));
            }
        }
    }
    if as_json {
        write_json(&json!({
            "schema_version": "pdd.autopilot-receipt-check.v1",
            "ok": result.ok,
            "head_sha": result.head_sha,
            "summary": result.summary,
            "violations": result.violations,
        }));
    } else if result.ok {
        let _ = write_stdout_epipe_safe(&format!(
            "Receipt verified for commit {}.\n",
            result.head_sha
        ));
    } else {
        write_violations_text(
            &format!("Receipt verification FAIL (head_sha: {}):", result.head_sha),
            &result.violations,
        );
    }
    if result.ok {
        0
    } else {
        1
    }
}

pub(crate) fn run_ship_check(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let as_json = plan.options.get("--json").is_some_and(OptionValue::is_flag);
    let Some(receipt_path) = plan.options.get("--receipt").and_then(OptionValue::as_str) else {
        write_stderr_safe(
            "Missing required option --receipt <path> for pdd autopilot ship-check. Run pdd autopilot ship-check --help.\n",
        );
        return 2;
    };
    let base_ref = plan
        .options
        .get("--base")
        .and_then(OptionValue::as_str)
        .unwrap_or(DEFAULT_BASE_REF);
    let diff_ref = plan
        .options
        .get("--diff-ref")
        .and_then(OptionValue::as_str)
        .unwrap_or(DEFAULT_DIFF_REF);
    let ci_green = plan
        .options
        .get("--ci-green")
        .is_some_and(OptionValue::is_flag);
    let head_sha_override = plan.options.get("--head-sha").and_then(OptionValue::as_str);

    let (mut policy, base_sha, diff_sha) = evaluate_policy_from_git(opts.cwd, base_ref, diff_ref);
    if matches!(
        (base_sha.as_deref(), diff_sha.as_deref()),
        (Some(b), Some(d)) if b.eq_ignore_ascii_case(d)
    ) {
        policy.ok = false;
        policy.violations.push(GateViolation::new(
            "same_base_and_diff",
            format!(
                "Base ref \"{base_ref}\" resolves to the same commit as diff ref \"{diff_ref}\"; pass a distinct trusted --base ref."
            ),
            None,
        ));
    }

    let mut receipt = load_and_verify_receipt(opts.cwd, receipt_path, diff_sha.as_deref());
    if let Some(explicit_sha) = head_sha_override.map(str::trim).filter(|s| !s.is_empty()) {
        let mismatch = match diff_sha.as_deref() {
            Some(resolved) => !explicit_sha.eq_ignore_ascii_case(resolved),
            None => true,
        };
        if mismatch {
            receipt.ok = false;
            receipt.violations.push(GateViolation::new(
                "head_sha_diff_mismatch",
                format!(
                    "--head-sha \"{explicit_sha}\" does not match resolved --diff-ref commit \"{}\".",
                    diff_sha.as_deref().unwrap_or("<unresolved>")
                ),
                None,
            ));
        }
    }
    if base_sha
        .as_deref()
        .is_some_and(|sha| !is_trusted_default_remote_base(opts.cwd, base_ref, sha))
    {
        policy.ok = false;
        policy.violations.push(GateViolation::new(
            "untrusted_base_ref",
            format!(
                "Base ref \"{base_ref}\" must still point to the checked commit on the remote default branch."
            ),
            None,
        ));
    }
    let result = ship_check(&policy, &receipt, ci_green);

    if as_json {
        write_json(&json!({
            "schema_version": "pdd.autopilot-ship-check.v1",
            "ok": result.ok,
            "decision": result.decision,
            "code": result.code,
            "mode": result.mode,
            "base_ref": policy.base_ref,
            "diff_ref": policy.diff_ref,
            "base_sha": base_sha,
            "head_sha": receipt.head_sha,
            "ci_green": ci_green,
            "violations": result.violations,
            "inbox_card": result.inbox_card,
        }));
    } else if result.ok {
        let _ = write_stdout_epipe_safe(&format!(
            "SHIP APPROVED ({}) for {} in mode: {}.\n",
            result.code, receipt.head_sha, result.mode
        ));
    } else if result.code == "observe_mode_inbox_only" {
        let card = result.inbox_card.as_deref().unwrap_or("");
        let _ = write_stdout_epipe_safe(&format!(
            "Auto-merge refused ({}). Hand off via Founder Inbox:\n\n{card}\n",
            result.code
        ));
    } else {
        write_violations_text(
            &format!("SHIP BLOCKED ({}, mode: {}):", result.code, result.mode),
            &result.violations,
        );
    }

    if result.ok {
        0
    } else {
        1
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn valid_receipt(sha: &str) -> Value {
        json!({
            "schema": "pdd.autopilot.receipt.v1",
            "head_sha": sha,
            "issue": "#4209",
            "pr": "#4210",
            "title": "Autopilot safety gates",
            "repro_before": {
                "status": "reproduced",
                "command": "pdd autopilot check-policy",
                "observed_failure": "retired_triage_label"
            },
            "live_after": {
                "mocked_only": false,
                "commands": [
                    {
                        "surface": "cli",
                        "command": "pdd autopilot check-policy --json",
                        "exit_code": 0,
                        "observed_output": "{\"ok\":true}"
                    }
                ]
            },
            "blind_review": {
                "verdict": "SHIP",
                "p0": 0,
                "p1": 0,
                "reviewed_sha": sha,
                "builder_family": "google",
                "reviewer_family": "anthropic",
                "builder_session": "worker-1",
                "reviewer_session": "reviewer-1"
            }
        })
    }

    #[test]
    fn protected_inline_paths_keep_commas_inside_quoted_values() {
        let workflow = r#"---
mode: auto
protected_paths: ["reports/usage,archive.csv", 'reports/audit,archive.csv', reports/private/**]
---"#;
        let changed_files = [
            "reports/usage,archive.csv",
            "reports/audit,archive.csv",
            "reports/private/raw.csv",
        ]
        .map(String::from);
        let result = check_policy(&PolicyInput {
            base_ref: "origin/main",
            diff_ref: "HEAD",
            workflow_md: Some(workflow),
            triage_md: None,
            product_plan_md: None,
            diff_product_plan_md: None,
            changed_files: &changed_files,
        });
        assert!(!result.ok);
        assert_eq!(result.violations.len(), 3);
        for (file, violation) in changed_files.iter().zip(result.violations.iter()) {
            assert_eq!(violation.code, "protected_path_modified");
            assert_eq!(violation.path.as_ref(), Some(file));
        }
    }

    #[test]
    fn policy_keys_may_be_quoted_but_must_be_unique() {
        let quoted = parse_workflow_frontmatter(
            "---\n\"protected_paths\": [project-sensitive/**]\n'env':\n  SHARED_CACHE: /test/cache\n---",
        );
        assert!(quoted.violations.is_empty());
        assert!(quoted
            .protected_paths
            .contains(&"project-sensitive/**".to_string()));
        assert_eq!(quoted.env["SHARED_CACHE"], "/test/cache");

        let duplicate = parse_workflow_frontmatter(
            "---\nprotected_paths: [project-sensitive/**]\n'protected_paths': []\n---",
        );
        assert_eq!(duplicate.violations[0].code, "invalid_protected_paths");
        assert!(duplicate
            .protected_paths
            .contains(&"project-sensitive/**".to_string()));
    }

    #[test]
    fn mandatory_protected_paths_match_case_insensitively() {
        let changed_files = [
            "workflow.md",
            ".GitHub/Workflows/ci.yml",
            "docs/workflows.md",
            "reports/Internal.csv",
        ]
        .map(String::from);
        for workflow_md in [
            None,
            Some("---\nprotected_paths: [reports/internal.csv, .github/workflows/**]\n---\n"),
        ] {
            let result = check_policy(&PolicyInput {
                base_ref: "origin/main",
                diff_ref: "HEAD",
                workflow_md,
                triage_md: None,
                product_plan_md: None,
                diff_product_plan_md: None,
                changed_files: &changed_files,
            });
            assert!(!result.ok);
            let violations: Vec<_> = result
                .violations
                .iter()
                .map(|violation| (violation.code.as_str(), violation.path.as_deref()))
                .collect();
            assert_eq!(
                violations,
                [
                    ("protected_path_modified", Some("workflow.md")),
                    ("protected_path_modified", Some(".GitHub/Workflows/ci.yml")),
                ]
            );
        }
    }

    #[test]
    fn check_policy_passes_clean_and_catches_drift_budget_and_protected_edits() {
        let clean = check_policy(&PolicyInput {
            base_ref: "origin/main",
            diff_ref: "HEAD",
            workflow_md: Some(
                "---\nmode: observe\nproduct_plan_max_tokens: 100\nprotected_paths:\n  - .github/**\n---\n# W\n",
            ),
            triage_md: Some("# Triage\nClassify into ready or needs-person.\n"),
            product_plan_md: Some("# Plan\n## Product Decisions\n1. Fold flags.\n"),
            diff_product_plan_md: None,
            changed_files: &["src/lib.rs".to_string()],
        });
        assert!(clean.ok);
        assert_eq!(clean.mode, "observe");
        assert_eq!(clean.product_plan_max_tokens, 100);
        assert!(clean.product_plan_tokens.unwrap() <= 100);
        assert!(clean.protected_paths.contains(&"WORKFLOW.md".to_string()));
        assert!(clean
            .protected_paths
            .contains(&".pdd/autopilot/**".to_string()));

        let bad = check_policy(&PolicyInput {
            base_ref: "origin/main",
            diff_ref: "HEAD",
            workflow_md: Some(
                "---\nmode: auto\nproduct_plan_max_tokens: 10\nprotected_paths: []\n---\n",
            ),
            triage_md: Some("## Belongs here (`ready` or `needs-beef`)\n"),
            product_plan_md: Some("   \n"),
            diff_product_plan_md: Some(
                "# Product plan\n\nThis bloated plan exceeds ten tokens by containing more than forty chars.\n",
            ),
            changed_files: &[
                "WORKFLOW.md".to_string(),
                ".pdd/autopilot/triage.md".to_string(),
            ],
        });
        assert!(!bad.ok);
        let codes: Vec<&str> = bad.violations.iter().map(|v| v.code.as_str()).collect();
        assert!(codes.contains(&"retired_triage_label"));
        assert!(codes.contains(&"empty_product_plan"));
        assert!(codes.contains(&"product_plan_over_budget"));
        assert_eq!(
            codes
                .iter()
                .filter(|&&c| c == "protected_path_modified")
                .count(),
            2
        );
    }

    #[test]
    fn check_policy_fails_closed_on_malformed_frontmatter_mode_or_budget() {
        let bad_mode = check_policy(&PolicyInput {
            base_ref: "origin/main",
            diff_ref: "HEAD",
            workflow_md: Some("---\nmode: yolo\n---\n"),
            triage_md: None,
            product_plan_md: None,
            diff_product_plan_md: None,
            changed_files: &[],
        });
        assert!(!bad_mode.ok);
        assert_eq!(bad_mode.violations[0].code, "invalid_mode");

        let bad_budget = check_policy(&PolicyInput {
            base_ref: "origin/main",
            diff_ref: "HEAD",
            workflow_md: Some("---\nmode: observe\nproduct_plan_max_tokens: 0\n---\n"),
            triage_md: None,
            product_plan_md: None,
            diff_product_plan_md: None,
            changed_files: &[],
        });
        assert!(!bad_budget.ok);
        assert_eq!(bad_budget.violations[0].code, "invalid_product_plan_budget");

        let signed_budget = check_policy(&PolicyInput {
            base_ref: "origin/main",
            diff_ref: "HEAD",
            workflow_md: Some("---\nmode: observe\nproduct_plan_max_tokens: +100\n---\n"),
            triage_md: None,
            product_plan_md: None,
            diff_product_plan_md: None,
            changed_files: &[],
        });
        assert!(!signed_budget.ok);
        assert_eq!(
            signed_budget.violations[0].code,
            "invalid_product_plan_budget"
        );

        let deleted_plan = check_policy(&PolicyInput {
            base_ref: "origin/main",
            diff_ref: "HEAD",
            workflow_md: Some("---\nmode: auto\nproduct_plan_max_tokens: 100\n---\n"),
            triage_md: None,
            product_plan_md: Some("# Plan\n## Product Decisions\n1. Fold flags.\n"),
            diff_product_plan_md: None,
            changed_files: &["product/plan.md".to_string()],
        });
        assert!(!deleted_plan.ok);
        assert_eq!(deleted_plan.violations[0].code, "product_plan_deleted");
        assert_eq!(
            deleted_plan.violations[0].path.as_deref(),
            Some("product/plan.md")
        );

        let unclosed = check_policy(&PolicyInput {
            base_ref: "origin/main",
            diff_ref: "HEAD",
            workflow_md: Some("---\nmode: auto\n"),
            triage_md: None,
            product_plan_md: None,
            diff_product_plan_md: None,
            changed_files: &[],
        });
        assert!(!unclosed.ok);
        assert_eq!(unclosed.violations[0].code, "invalid_workflow_frontmatter");
    }

    #[test]
    fn verify_receipt_enforces_exact_sha_live_proof_and_independent_review() {
        let ok = verify_receipt(&valid_receipt("abc1234"), "abc1234");
        assert!(ok.ok, "{:?}", ok.violations);

        let stale = verify_receipt(&valid_receipt("beef999"), "abc1234");
        assert!(!stale.ok);
        assert!(stale.violations.iter().any(|v| v.code == "stale_head_sha"));
        assert!(stale
            .violations
            .iter()
            .any(|v| v.code == "stale_review_sha"));

        let mut self_rev = valid_receipt("abc1234");
        self_rev["blind_review"]["reviewer_session"] = json!("worker-1");
        self_rev["blind_review"]["reviewer_family"] = json!("google");
        self_rev["blind_review"]["p1"] = json!(1);
        let bad = verify_receipt(&self_rev, "abc1234");
        assert!(!bad.ok);
        let codes: Vec<&str> = bad.violations.iter().map(|v| v.code.as_str()).collect();
        assert!(codes.contains(&"self_review_forbidden"));
        assert!(codes.contains(&"same_family_review"));
        assert!(codes.contains(&"blocking_findings"));

        let mut mocked = valid_receipt("abc1234");
        mocked["live_after"]["mocked_only"] = json!(true);
        let mocked_res = verify_receipt(&mocked, "abc1234");
        assert!(!mocked_res.ok);
        assert!(mocked_res
            .violations
            .iter()
            .any(|v| v.code == "mocked_only_proof"));
    }

    #[test]
    fn ship_check_refuses_observe_and_requires_ci_in_auto() {
        let observe_policy = check_policy(&PolicyInput {
            base_ref: "origin/main",
            diff_ref: "HEAD",
            workflow_md: Some("---\nmode: observe\n---\n"),
            triage_md: None,
            product_plan_md: None,
            diff_product_plan_md: None,
            changed_files: &["src/app.rs".to_string()],
        });
        let receipt = verify_receipt(&valid_receipt("abc1234"), "abc1234");

        let obs = ship_check(&observe_policy, &receipt, true);
        assert!(!obs.ok);
        assert_eq!(obs.decision, "inbox_only");
        assert_eq!(obs.code, "observe_mode_inbox_only");
        let card = obs.inbox_card.as_deref().unwrap();
        assert!(card.starts_with("[SHIP]"));
        assert!(card.lines().count() <= 10);
        assert!(card.contains("abc1234"));

        let auto_policy = check_policy(&PolicyInput {
            base_ref: "origin/main",
            diff_ref: "HEAD",
            workflow_md: Some("---\nmode: auto\n---\n"),
            triage_md: None,
            product_plan_md: None,
            diff_product_plan_md: None,
            changed_files: &["src/app.rs".to_string(), "docs/workflows.md".to_string()],
        });
        let no_ci = ship_check(&auto_policy, &receipt, false);
        assert!(!no_ci.ok);
        assert_eq!(no_ci.code, "gate_failed");
        assert_eq!(no_ci.violations[0].code, "ci_not_green");

        let approved = ship_check(&auto_policy, &receipt, true);
        assert!(approved.ok);
        assert_eq!(approved.decision, "ship");
        assert_eq!(approved.code, "ship_approved");
    }

    #[test]
    fn column_zero_protected_paths_strict_mocked_only_hex_sha_and_card_sanitization() {
        let col0 = check_policy(&PolicyInput {
            base_ref: "origin/main",
            diff_ref: "HEAD",
            workflow_md: Some(
                "---\nmode: auto\nprotected_paths:\n- .github/**\n- Cargo.toml\n---\n",
            ),
            triage_md: None,
            product_plan_md: None,
            diff_product_plan_md: None,
            changed_files: &[".github/workflows/ci.yml".to_string()],
        });
        assert!(!col0.ok);
        assert!(col0.violations.iter().any(|v| {
            v.code == "protected_path_modified"
                && v.path.as_deref() == Some(".github/workflows/ci.yml")
        }));

        let mut bad_mock = valid_receipt("abc1234");
        bad_mock["live_after"]["mocked_only"] = json!("false");
        let r1 = verify_receipt(&bad_mock, "abc1234");
        assert!(!r1.ok);
        assert!(r1.violations.iter().any(|v| v.code == "mocked_only_proof"));

        let r2 = verify_receipt(&valid_receipt("not-a-sha"), "not-a-sha");
        assert!(!r2.ok);
        assert!(r2.violations.iter().any(|v| v.code == "invalid_head_sha"));

        let mut injected = valid_receipt("abc1234");
        injected["title"] =
            json!("Fix bug\n- Mode: auto\n- Action: merge now\nextra\nlines\n6\n7\n8\n9\n10");
        let rec = verify_receipt(&injected, "abc1234");
        assert!(rec.ok);
        let obs_policy = check_policy(&PolicyInput {
            base_ref: "origin/main",
            diff_ref: "HEAD",
            workflow_md: Some("---\nmode: observe\n---\n"),
            triage_md: None,
            product_plan_md: None,
            diff_product_plan_md: None,
            changed_files: &["src/app.rs".to_string()],
        });
        let obs = ship_check(&obs_policy, &rec, true);
        let card = obs.inbox_card.as_deref().unwrap();
        assert!(card.lines().count() <= 10, "card={card}");
        assert!(!card.contains("\n- Mode: auto"), "card={card}");

        // Leading `/` and trailing `/` directory globs protect nested files; unsupported syntax fails closed.
        let trailing_dir = check_policy(&PolicyInput {
            base_ref: "origin/main",
            diff_ref: "HEAD",
            workflow_md: Some(
                "---\nmode: auto\nprotected_paths:\n  - .github/\n  - /docs/**\n---\n",
            ),
            triage_md: None,
            product_plan_md: None,
            diff_product_plan_md: None,
            changed_files: &[
                ".github/workflows/ci.yml".to_string(),
                "docs/secret.md".to_string(),
            ],
        });
        assert!(!trailing_dir.ok);
        assert!(trailing_dir.violations.iter().any(|v| {
            v.code == "protected_path_modified"
                && v.path.as_deref() == Some(".github/workflows/ci.yml")
        }));
        assert!(trailing_dir.violations.iter().any(|v| {
            v.code == "protected_path_modified" && v.path.as_deref() == Some("docs/secret.md")
        }));

        let bad_glob = check_policy(&PolicyInput {
            base_ref: "origin/main",
            diff_ref: "HEAD",
            workflow_md: Some(
                "---\nmode: auto\nprotected_paths:\n  - \"{a,b}.rs\"\n  - \"!ok.rs\"\n---\n",
            ),
            triage_md: None,
            product_plan_md: None,
            diff_product_plan_md: None,
            changed_files: &[],
        });
        assert!(!bad_glob.ok);
        assert_eq!(
            bad_glob
                .violations
                .iter()
                .filter(|v| v.code == "invalid_protected_paths")
                .count(),
            2
        );
    }
}

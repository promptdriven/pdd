// Prompt: prompts/cli/autopilot-gates.prompt.md

//! Stateless offline Autopilot safety gates:
//! - `pdd autopilot check-policy`
//! - `pdd autopilot verify-receipt`
//! - `pdd autopilot ship-check`

use super::profile::{
    decode_scalar, extract_frontmatter, strip_inline_comment, ProfileMode, LOCAL_ONLY_ENV,
    PROFILE_ENV,
};
use pdd_infra::glob_regex::{compile_glob_matcher, compile_glob_matcher_with_ascii_case_pairs};
use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

pub(super) const MAX_RECEIPT_BYTES: u64 = 1024 * 1024;
pub(super) const DEFAULT_BASE_REF: &str = "origin/main";
pub(super) const DEFAULT_DIFF_REF: &str = "HEAD";
pub(super) const RECEIPT_SCHEMA_V1: &str = "pdd.autopilot.receipt.v1";
pub(super) const RECEIPT_SCHEMA_V2: &str = "pdd.autopilot.receipt.v2";
const DEFAULT_PRODUCT_PLAN_MAX_TOKENS: usize = 6000;
const DEFAULT_MAX_REPAIR_ROUNDS: usize = 2;
const PRD_SOFT_MAX_TOKENS: usize = 4000;
const PRD_HARD_MAX_TOKENS: usize = 5000;
pub(super) const PRODUCT_PLAN_PATH: &str = "product/plan.md";
pub(super) const PRD_PATH: &str = "PRD.md";

const MANDATORY_PROTECTED_PATHS: &[&str] = &[
    "WORKFLOW.md",
    "REVIEW.md",
    "PRD.md",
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
    pub prd_md: Option<&'a str>,
    pub diff_prd_md: Option<&'a str>,
    pub product_plan_md: Option<&'a str>,
    pub diff_product_plan_md: Option<&'a str>,
    pub changed_files: &'a [String],
}

#[derive(Debug, Clone, Serialize)]
pub struct PolicyResult {
    pub ok: bool,
    pub mode: String,
    pub code_space: String,
    pub max_concurrent: Value,
    pub draft_pr_only: bool,
    pub max_repair_rounds: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub max_turns: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub max_cost_usd: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub timeout_minutes: Option<usize>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub trusted_users: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub stage_approvers: Vec<String>,
    pub base_ref: String,
    pub diff_ref: String,
    pub protected_paths: Vec<String>,
    pub product_plan_max_tokens: usize,
    pub env: BTreeMap<String, String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub prd_tokens: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub product_plan_tokens: Option<usize>,
    pub violations: Vec<GateViolation>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub warnings: Vec<GateViolation>,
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

fn parse_env_entry(line: &str, env: &mut BTreeMap<String, String>) -> Result<(), ()> {
    let (key, value) = line.split_once(':').ok_or(())?;
    let key = unquote_yaml_scalar(key);
    if [PROFILE_ENV, LOCAL_ONLY_ENV]
        .iter()
        .any(|name| key.eq_ignore_ascii_case(name))
    {
        return Err(());
    }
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
    code_space: String,
    max_concurrent: Value,
    draft_pr_only: bool,
    max_repair_rounds: usize,
    max_turns: Option<usize>,
    max_cost_usd: Option<f64>,
    timeout_minutes: Option<usize>,
    trusted_users: Vec<String>,
    stage_approvers: Vec<String>,
    protected_paths: Vec<String>,
    product_plan_max_tokens: usize,
    env: BTreeMap<String, String>,
    violations: Vec<GateViolation>,
}

impl ParsedWorkflow {
    fn defaults_with_violations(violations: Vec<GateViolation>) -> Self {
        Self {
            mode: "observe".to_string(),
            code_space: "on_demand".to_string(),
            max_concurrent: Value::String("auto".to_string()),
            draft_pr_only: false,
            max_repair_rounds: DEFAULT_MAX_REPAIR_ROUNDS,
            max_turns: None,
            max_cost_usd: None,
            timeout_minutes: None,
            trusted_users: Vec::new(),
            stage_approvers: Vec::new(),
            protected_paths: MANDATORY_PROTECTED_PATHS
                .iter()
                .map(|s| (*s).to_string())
                .collect(),
            product_plan_max_tokens: DEFAULT_PRODUCT_PLAN_MAX_TOKENS,
            env: BTreeMap::new(),
            violations,
        }
    }
}

fn parse_inline_yaml_list(val: &str) -> Result<Vec<String>, ()> {
    let trimmed = val.trim();
    if !(trimmed.starts_with('[') && trimmed.ends_with(']')) {
        return Err(());
    }
    let inner = trimmed[1..trimmed.len() - 1].trim();
    if inner.is_empty() {
        return Ok(Vec::new());
    }
    let mut items = Vec::new();
    let mut cur = String::new();
    let mut quote: Option<char> = None;
    let mut chars = inner.chars().peekable();
    while let Some(ch) = chars.next() {
        match (quote, ch) {
            (Some('"'), '\\') => {
                cur.push(ch);
                if let Some(next) = chars.next() {
                    cur.push(next);
                }
            }
            (Some('\''), '\'') if chars.peek() == Some(&'\'') => {
                cur.push('\'');
                cur.push(chars.next().expect("peeked quote"));
            }
            (Some(q), c) if q == c => {
                cur.push(c);
                quote = None;
            }
            (None, q @ ('"' | '\'')) => {
                cur.push(q);
                quote = Some(q);
            }
            (None, ',') => {
                items.push(cur.trim().to_string());
                cur.clear();
            }
            _ => cur.push(ch),
        }
    }
    if quote.is_some() {
        return Err(());
    }
    items.push(cur.trim().to_string());
    items
        .into_iter()
        .map(|raw| {
            let item = decode_scalar(&raw)?;
            if item.trim().is_empty() {
                Err(())
            } else {
                Ok(item)
            }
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
        return ParsedWorkflow::defaults_with_violations(violations);
    };

    let mut mode = "observe".to_string();
    let mut code_space = "on_demand".to_string();
    let mut max_concurrent = Value::String("auto".to_string());
    let mut draft_pr_only = false;
    let mut max_repair_rounds = DEFAULT_MAX_REPAIR_ROUNDS;
    let mut max_turns: Option<usize> = None;
    let mut max_cost_usd: Option<f64> = None;
    let mut timeout_minutes: Option<usize> = None;
    let mut trusted_users: Vec<String> = Vec::new();
    let mut stage_approvers: Vec<String> = Vec::new();
    let mut custom_protected: Option<Vec<String>> = None;
    let mut product_plan_max_tokens = DEFAULT_PRODUCT_PLAN_MAX_TOKENS;
    let mut active_list: Option<&str> = None;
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
        if let Some(list_kind) = active_list {
            if is_list_item || !is_top_level {
                if let Some(item_raw) = trimmed.strip_prefix('-') {
                    let item = decode_scalar(strip_inline_comment(item_raw).trim());
                    match item.and_then(|item| {
                        if item.trim().is_empty() {
                            Err(())
                        } else {
                            Ok(item)
                        }
                    }) {
                        Ok(item) => match list_kind {
                            "protected_paths" => {
                                if let Some(list) = custom_protected.as_mut() {
                                    list.push(item);
                                }
                            }
                            "trusted_users" => trusted_users.push(item),
                            "stage_approvers" => stage_approvers.push(item),
                            _ => {}
                        },
                        Err(()) if list_kind == "protected_paths" => {
                            violations.push(GateViolation::new(
                                "invalid_protected_paths",
                                "WORKFLOW.md protected_paths contains an empty entry.",
                                Some("WORKFLOW.md"),
                            ));
                        }
                        Err(()) => {}
                    }
                } else if list_kind == "protected_paths" {
                    violations.push(GateViolation::new(
                        "invalid_protected_paths",
                        format!(
                            "Malformed protected_paths list item in WORKFLOW.md: \"{trimmed}\"."
                        ),
                        Some("WORKFLOW.md"),
                    ));
                }
                continue;
            }
        }
        if is_top_level {
            active_list = None;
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
                "code_space" => "invalid_code_space",
                "max_concurrent" => "invalid_max_concurrent",
                "draft_pr_only" => "invalid_draft_pr_only",
                "max_repair_rounds" => "invalid_max_repair_rounds",
                "max_turns" => "invalid_max_turns",
                "max_cost_usd" => "invalid_max_cost_usd",
                "timeout_minutes" => "invalid_timeout_minutes",
                "product_plan_max_tokens" => "invalid_product_plan_budget",
                "protected_paths" => "invalid_protected_paths",
                "trusted_users" => "invalid_workflow_frontmatter",
                "stage_approvers" => "invalid_workflow_frontmatter",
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
                env_indent = None;
                continue;
            }
            let cleaned = strip_inline_comment(rest).trim();
            match key.as_str() {
                "mode" => {
                    let val = unquote_yaml_scalar(cleaned);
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
                }
                "code_space" => {
                    let val = unquote_yaml_scalar(cleaned);
                    if val == "on_demand" || val == "auto" {
                        code_space = val;
                    } else {
                        violations.push(GateViolation::new(
                            "invalid_code_space",
                            format!(
                                "WORKFLOW.md code_space \"{val}\" is invalid; expected \"on_demand\" or \"auto\"."
                            ),
                            Some("WORKFLOW.md"),
                        ));
                    }
                }
                "max_concurrent" => {
                    let val = unquote_yaml_scalar(cleaned);
                    if val == "auto" {
                        max_concurrent = Value::String("auto".to_string());
                    } else if !val.is_empty() && val.bytes().all(|b| b.is_ascii_digit()) {
                        match val.parse::<usize>() {
                            Ok(n) if (1..=16).contains(&n) => {
                                max_concurrent = Value::Number(n.into());
                            }
                            _ => {
                                violations.push(GateViolation::new(
                                    "invalid_max_concurrent",
                                    format!(
                                        "WORKFLOW.md max_concurrent \"{val}\" must be \"auto\" or an integer from 1 to 16."
                                    ),
                                    Some("WORKFLOW.md"),
                                ));
                            }
                        }
                    } else {
                        violations.push(GateViolation::new(
                            "invalid_max_concurrent",
                            format!(
                                "WORKFLOW.md max_concurrent \"{val}\" must be \"auto\" or an integer from 1 to 16."
                            ),
                            Some("WORKFLOW.md"),
                        ));
                    }
                }
                "draft_pr_only" => {
                    let val = unquote_yaml_scalar(cleaned);
                    match val.as_str() {
                        "true" => draft_pr_only = true,
                        "false" => draft_pr_only = false,
                        _ => {
                            violations.push(GateViolation::new(
                                "invalid_draft_pr_only",
                                format!(
                                    "WORKFLOW.md draft_pr_only \"{val}\" must be true or false."
                                ),
                                Some("WORKFLOW.md"),
                            ));
                        }
                    }
                }
                "max_repair_rounds" => {
                    let val = unquote_yaml_scalar(cleaned);
                    if !val.is_empty() && val.bytes().all(|b| b.is_ascii_digit()) {
                        match val.parse::<usize>() {
                            Ok(n) if n <= 5 => max_repair_rounds = n,
                            _ => violations.push(GateViolation::new(
                                "invalid_max_repair_rounds",
                                format!(
                                    "WORKFLOW.md max_repair_rounds \"{val}\" must be an integer from 0 to 5."
                                ),
                                Some("WORKFLOW.md"),
                            )),
                        }
                    } else {
                        violations.push(GateViolation::new(
                            "invalid_max_repair_rounds",
                            format!(
                                "WORKFLOW.md max_repair_rounds \"{val}\" must be an integer from 0 to 5."
                            ),
                            Some("WORKFLOW.md"),
                        ));
                    }
                }
                "max_turns" => {
                    let val = unquote_yaml_scalar(cleaned);
                    if !val.is_empty() && val.bytes().all(|b| b.is_ascii_digit()) {
                        match val.parse::<usize>() {
                            Ok(n) if n >= 1 => max_turns = Some(n),
                            _ => violations.push(GateViolation::new(
                                "invalid_max_turns",
                                format!(
                                    "WORKFLOW.md max_turns \"{val}\" must be a positive integer."
                                ),
                                Some("WORKFLOW.md"),
                            )),
                        }
                    } else {
                        violations.push(GateViolation::new(
                            "invalid_max_turns",
                            format!("WORKFLOW.md max_turns \"{val}\" must be a positive integer."),
                            Some("WORKFLOW.md"),
                        ));
                    }
                }
                "max_cost_usd" => {
                    let val = unquote_yaml_scalar(cleaned);
                    match val.parse::<f64>() {
                        Ok(n) if n.is_finite() && n > 0.0 => max_cost_usd = Some(n),
                        _ => violations.push(GateViolation::new(
                            "invalid_max_cost_usd",
                            format!(
                                "WORKFLOW.md max_cost_usd \"{val}\" must be a positive number."
                            ),
                            Some("WORKFLOW.md"),
                        )),
                    }
                }
                "timeout_minutes" => {
                    let val = unquote_yaml_scalar(cleaned);
                    if !val.is_empty() && val.bytes().all(|b| b.is_ascii_digit()) {
                        match val.parse::<usize>() {
                            Ok(n) if n >= 1 => timeout_minutes = Some(n),
                            _ => violations.push(GateViolation::new(
                                "invalid_timeout_minutes",
                                format!(
                                    "WORKFLOW.md timeout_minutes \"{val}\" must be a positive integer."
                                ),
                                Some("WORKFLOW.md"),
                            )),
                        }
                    } else {
                        violations.push(GateViolation::new(
                            "invalid_timeout_minutes",
                            format!(
                                "WORKFLOW.md timeout_minutes \"{val}\" must be a positive integer."
                            ),
                            Some("WORKFLOW.md"),
                        ));
                    }
                }
                "product_plan_max_tokens" => {
                    let val = unquote_yaml_scalar(cleaned);
                    let is_unsigned_digits =
                        !val.is_empty() && val.bytes().all(|b| b.is_ascii_digit());
                    match (is_unsigned_digits, val.parse::<usize>()) {
                        (true, Ok(n)) if n >= 1 => product_plan_max_tokens = n,
                        _ => violations.push(GateViolation::new(
                            "invalid_product_plan_budget",
                            format!(
                                "WORKFLOW.md product_plan_max_tokens \"{val}\" must be a positive integer."
                            ),
                            Some("WORKFLOW.md"),
                        )),
                    }
                }
                "trusted_users" | "stage_approvers" => {
                    if cleaned.is_empty() {
                        active_list = Some(if key == "trusted_users" {
                            "trusted_users"
                        } else {
                            "stage_approvers"
                        });
                    } else if let Ok(items) = parse_inline_yaml_list(cleaned) {
                        if key == "trusted_users" {
                            trusted_users = items;
                        } else {
                            stage_approvers = items;
                        }
                    }
                }
                "protected_paths" => {
                    if cleaned.is_empty() {
                        custom_protected = Some(Vec::new());
                        active_list = Some("protected_paths");
                    } else if cleaned.starts_with('[') {
                        match parse_inline_yaml_list(cleaned) {
                            Ok(items) => custom_protected = Some(items),
                            Err(()) => violations.push(GateViolation::new(
                                "invalid_protected_paths",
                                format!("WORKFLOW.md protected_paths inline list is invalid: \"{cleaned}\"."),
                                Some("WORKFLOW.md"),
                            )),
                        }
                    } else {
                        violations.push(GateViolation::new(
                            "invalid_protected_paths",
                            format!("WORKFLOW.md protected_paths must be a YAML list, got \"{cleaned}\"."),
                            Some("WORKFLOW.md"),
                        ));
                    }
                }
                _ => {}
            }
        }
    }

    let mut effective_protected = Vec::new();
    let mut seen = BTreeSet::new();
    for mandatory in MANDATORY_PROTECTED_PATHS {
        if seen.insert((*mandatory).to_string()) {
            effective_protected.push((*mandatory).to_string());
        }
    }
    if let Some(custom) = custom_protected {
        for raw_pat in custom {
            let trimmed = raw_pat
                .trim()
                .trim_start_matches("./")
                .trim_start_matches('/');
            if trimmed.is_empty()
                || trimmed.starts_with('!')
                || trimmed.contains('{')
                || trimmed.contains('}')
            {
                violations.push(GateViolation::new(
                    "invalid_protected_paths",
                    format!("Invalid protected_paths glob \"{raw_pat}\" in WORKFLOW.md."),
                    Some("WORKFLOW.md"),
                ));
                continue;
            }
            let normalized = if trimmed.ends_with('/') {
                format!("{trimmed}**")
            } else {
                trimmed.to_string()
            };
            if compile_glob_matcher_with_ascii_case_pairs(&normalized).is_none() {
                violations.push(GateViolation::new(
                    "invalid_protected_paths",
                    format!("Invalid protected_paths glob \"{raw_pat}\" in WORKFLOW.md."),
                    Some("WORKFLOW.md"),
                ));
                continue;
            }
            if seen.insert(normalized.clone()) {
                effective_protected.push(normalized);
            }
        }
    }

    ParsedWorkflow {
        mode,
        code_space,
        max_concurrent,
        draft_pr_only,
        max_repair_rounds,
        max_turns,
        max_cost_usd,
        timeout_minutes,
        trusted_users,
        stage_approvers,
        protected_paths: effective_protected,
        product_plan_max_tokens,
        env,
        violations,
    }
}

fn estimate_tokens(text: &str) -> usize {
    text.chars().count().div_ceil(4)
}

fn check_prd_budget(
    label: &str,
    content: &str,
    violations: &mut Vec<GateViolation>,
    warnings: &mut Vec<GateViolation>,
) -> usize {
    let tokens = estimate_tokens(content);
    if content.trim().is_empty() {
        violations.push(GateViolation::new(
            "empty_prd",
            format!("{label} {PRD_PATH} is empty."),
            Some(PRD_PATH),
        ));
    } else if tokens > PRD_HARD_MAX_TOKENS {
        violations.push(GateViolation::new(
            "prd_over_hard_budget",
            format!(
                "{label} {PRD_PATH} is {tokens} estimated tokens, exceeding hard limit of {PRD_HARD_MAX_TOKENS}."
            ),
            Some(PRD_PATH),
        ));
    } else if tokens > PRD_SOFT_MAX_TOKENS {
        warnings.push(GateViolation::new(
            "prd_over_soft_budget",
            format!(
                "{label} {PRD_PATH} is {tokens} estimated tokens, above recommended {PRD_SOFT_MAX_TOKENS}-token budget."
            ),
            Some(PRD_PATH),
        ));
    }
    tokens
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
    let mut warnings = Vec::new();
    let parsed = match input.workflow_md {
        Some(raw) => {
            let p = parse_workflow_frontmatter(raw);
            violations.extend(p.violations.clone());
            p
        }
        None => ParsedWorkflow::defaults_with_violations(Vec::new()),
    };

    if input
        .triage_md
        .is_some_and(|triage| contains_whole_token_ci(triage, "needs-beef"))
    {
        let diagnostic = GateViolation::new(
            "retired_triage_label",
            "Base .pdd/autopilot/triage.md references retired label `needs-beef`.",
            Some(".pdd/autopilot/triage.md"),
        );
        if parsed.mode == "observe" {
            warnings.push(diagnostic);
        } else {
            violations.push(diagnostic);
        }
    }

    let mut prd_tokens = None;
    let prd_changed = input.changed_files.iter().any(|f| {
        f.trim()
            .trim_start_matches("./")
            .trim_start_matches('/')
            .eq_ignore_ascii_case(PRD_PATH)
    });
    if let Some(diff_prd) = input.diff_prd_md {
        prd_tokens = Some(check_prd_budget(
            "Diff",
            diff_prd,
            &mut violations,
            &mut warnings,
        ));
    } else if let Some(base_prd) = input.prd_md {
        prd_tokens = Some(check_prd_budget(
            "Base",
            base_prd,
            &mut violations,
            &mut warnings,
        ));
        if prd_changed {
            violations.push(GateViolation::new(
                "prd_deleted",
                format!("Diff deletes {PRD_PATH}; North-Star PRD cannot be removed by a PR."),
                Some(PRD_PATH),
            ));
        }
    }

    let mut product_plan_tokens = None;
    if let Some(base_plan) = input.product_plan_md {
        let base_tokens = check_product_plan_budget(
            "Base",
            base_plan,
            parsed.product_plan_max_tokens,
            &mut violations,
        );
        product_plan_tokens = Some(base_tokens);
    }
    let plan_changed = input
        .changed_files
        .iter()
        .any(|f| f.trim().trim_start_matches("./").trim_start_matches('/') == PRODUCT_PLAN_PATH);
    if let Some(diff_plan) = input.diff_product_plan_md {
        let diff_tokens = check_product_plan_budget(
            "Diff",
            diff_plan,
            parsed.product_plan_max_tokens,
            &mut violations,
        );
        product_plan_tokens = Some(diff_tokens);
    } else if input.product_plan_md.is_some() && plan_changed {
        violations.push(GateViolation::new(
            "product_plan_deleted",
            format!("Diff deletes {PRODUCT_PLAN_PATH}; product plan cannot be removed by a PR."),
            Some(PRODUCT_PLAN_PATH),
        ));
    }

    let mandatory_matchers: Vec<(String, _)> = MANDATORY_PROTECTED_PATHS
        .iter()
        .filter_map(|pat| {
            let lower = pat.to_ascii_lowercase();
            compile_glob_matcher(&lower).map(|re| ((*pat).to_string(), re))
        })
        .collect();
    let custom_matchers: Vec<(String, _)> = parsed
        .protected_paths
        .iter()
        .filter(|pat| !MANDATORY_PROTECTED_PATHS.contains(&pat.as_str()))
        .filter_map(|pat| {
            compile_glob_matcher_with_ascii_case_pairs(pat).map(|re| (pat.clone(), re))
        })
        .collect();

    for raw_file in input.changed_files {
        let file = raw_file
            .trim()
            .trim_start_matches("./")
            .trim_start_matches('/');
        if file.is_empty() {
            continue;
        }
        let lower = file.to_ascii_lowercase();
        let matched_mandatory = mandatory_matchers
            .iter()
            .find(|(_, re)| re.matches(&lower))
            .map(|(pat, _)| pat.as_str());
        let matched_custom = custom_matchers
            .iter()
            .find(|(_, re)| re.matches(file))
            .map(|(pat, _)| pat.as_str());
        if let Some(pat) = matched_mandatory.or(matched_custom) {
            violations.push(GateViolation::new(
                "protected_path_modified",
                format!("Changed file \"{file}\" matches protected path \"{pat}\"."),
                Some(file),
            ));
        } else if is_builtin_protected(file) {
            violations.push(GateViolation::new(
                "protected_path_modified",
                format!("Changed file \"{file}\" matches a built-in protected path category."),
                Some(file),
            ));
        }
    }

    PolicyResult {
        ok: violations.is_empty(),
        mode: parsed.mode,
        code_space: parsed.code_space,
        max_concurrent: parsed.max_concurrent,
        draft_pr_only: parsed.draft_pr_only,
        max_repair_rounds: parsed.max_repair_rounds,
        max_turns: parsed.max_turns,
        max_cost_usd: parsed.max_cost_usd,
        timeout_minutes: parsed.timeout_minutes,
        trusted_users: parsed.trusted_users,
        stage_approvers: parsed.stage_approvers,
        base_ref: input.base_ref.to_string(),
        diff_ref: input.diff_ref.to_string(),
        protected_paths: parsed.protected_paths,
        product_plan_max_tokens: parsed.product_plan_max_tokens,
        env: parsed.env,
        prd_tokens,
        product_plan_tokens,
        violations,
        warnings,
    }
}

pub(super) fn non_empty_str<'a>(
    obj: &'a serde_json::Map<String, Value>,
    key: &str,
) -> Option<&'a str> {
    obj.get(key)
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
}

pub(super) fn is_valid_hex_sha(s: &str) -> bool {
    (7..=40).contains(&s.len()) && s.bytes().all(|b| b.is_ascii_hexdigit())
}

pub fn verify_receipt(receipt: &Value, expected_head_sha: &str) -> ReceiptResult {
    let mut violations = Vec::new();
    let expected = expected_head_sha.trim();
    if expected.is_empty() {
        violations.push(GateViolation::new(
            "missing_head_sha",
            "Expected head_sha is required to verify a proof receipt.",
            None,
        ));
    } else if !is_valid_hex_sha(expected) {
        violations.push(GateViolation::new(
            "invalid_head_sha",
            format!("Expected head_sha \"{expected}\" must be 7..=40 hex characters."),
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

    let schema = non_empty_str(root, "schema");
    let is_v2 = schema == Some(RECEIPT_SCHEMA_V2);
    if schema != Some(RECEIPT_SCHEMA_V1) && !is_v2 {
        violations.push(GateViolation::new(
            "invalid_schema",
            format!(
                "Receipt schema must be \"{RECEIPT_SCHEMA_V1}\" or \"{RECEIPT_SCHEMA_V2}\", got {:?}.",
                schema
            ),
            None,
        ));
    }

    match non_empty_str(root, "head_sha") {
        None => {
            violations.push(GateViolation::new(
                "missing_head_sha",
                "Receipt is missing non-empty \"head_sha\".",
                None,
            ));
        }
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

    if is_v2 {
        let code_space_auto = root
            .get("code_space_auto")
            .and_then(Value::as_bool)
            .unwrap_or(false);
        if code_space_auto || root.contains_key("prompt_space") {
            verify_prompt_space_section(root.get("prompt_space"), &mut violations);
        }
    }

    verify_repro_before(root.get("repro_before"), &mut violations);
    verify_live_after(root.get("live_after"), &mut violations);
    if is_v2 {
        verify_coverage_audit(root.get("coverage_audit"), &mut violations);
    }
    let review_summary =
        verify_blind_review(root.get("blind_review"), expected, is_v2, &mut violations);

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

fn verify_prompt_space_section(val: Option<&Value>, violations: &mut Vec<GateViolation>) {
    let Some(obj) = val.and_then(Value::as_object) else {
        violations.push(GateViolation::new(
            "invalid_prompt_space_receipt",
            "v2 receipt with code_space_auto requires prompt_space { sha, lint: \"passed\", test_record }.",
            None,
        ));
        return;
    };
    let sha_ok = non_empty_str(obj, "sha").is_some_and(is_valid_hex_sha);
    let lint_ok = non_empty_str(obj, "lint") == Some("passed");
    let test_ok = non_empty_str(obj, "test_record").is_some();
    if !(sha_ok && lint_ok && test_ok) {
        violations.push(GateViolation::new(
            "invalid_prompt_space_receipt",
            "prompt_space must specify a 7..=40 hex sha, lint: \"passed\", and non-empty test_record.",
            None,
        ));
    }
}

fn verify_coverage_audit(val: Option<&Value>, violations: &mut Vec<GateViolation>) {
    let Some(obj) = val.and_then(Value::as_object) else {
        violations.push(GateViolation::new(
            "invalid_coverage_audit",
            "pdd.autopilot.receipt.v2 requires coverage_audit with issue_summary, solution_summary, affected_surfaces, missed_places: 0, and full_flow_live: true.",
            None,
        ));
        return;
    };
    let issue_ok = non_empty_str(obj, "issue_summary").is_some();
    let sol_ok = non_empty_str(obj, "solution_summary").is_some();
    let surfaces = obj.get("affected_surfaces").and_then(Value::as_array);
    let surfaces_valid = surfaces.is_some_and(|arr| {
        !arr.is_empty()
            && arr.iter().all(|item| {
                item.as_object().is_some_and(|m| {
                    non_empty_str(m, "surface").is_some()
                        && m.get("exercised_live").and_then(Value::as_bool).is_some()
                        && non_empty_str(m, "evidence").is_some()
                })
            })
    });
    if !(issue_ok && sol_ok && surfaces_valid) {
        violations.push(GateViolation::new(
            "invalid_coverage_audit",
            "coverage_audit requires non-empty issue_summary, solution_summary, and affected_surfaces entries ({ surface, exercised_live, evidence }).",
            None,
        ));
    }

    match obj.get("missed_places").and_then(Value::as_u64) {
        Some(0) => {}
        _ => violations.push(GateViolation::new(
            "missed_places_remaining",
            "coverage_audit.missed_places must be 0 before marking a PR ready.",
            None,
        )),
    }

    if obj.get("full_flow_live").and_then(Value::as_bool) != Some(true) {
        violations.push(GateViolation::new(
            "missing_full_flow_live",
            "coverage_audit.full_flow_live must be true (real end-to-end user flow exercised live).",
            None,
        ));
    }

    if let Some(arr) = surfaces {
        let unproved: BTreeMap<String, String> = obj
            .get("unproved_edges")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .filter_map(|item| {
                let m = item.as_object()?;
                let edge = non_empty_str(m, "edge")?;
                let reason = non_empty_str(m, "reason")?;
                Some((edge.to_string(), reason.to_string()))
            })
            .collect();
        for item in arr {
            if let Some(m) = item.as_object() {
                if m.get("exercised_live").and_then(Value::as_bool) == Some(false) {
                    let surface = non_empty_str(m, "surface").unwrap_or("<unknown>");
                    if !unproved.contains_key(surface) {
                        violations.push(GateViolation::new(
                            "uncovered_surface",
                            format!(
                                "Affected surface \"{surface}\" was not exercised live and lacks a valid unproved_edges reason."
                            ),
                            Some(surface),
                        ));
                    }
                }
            }
        }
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
    is_v2: bool,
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

    if is_v2 {
        if obj.get("zero_missed_places").and_then(Value::as_bool) != Some(true) {
            violations.push(GateViolation::new(
                "review_missed_places_unverified",
                "v2 blind_review must explicitly verify zero_missed_places: true.",
                None,
            ));
        }
        if obj.get("live_flows_verified").and_then(Value::as_bool) != Some(true) {
            violations.push(GateViolation::new(
                "review_live_flows_unverified",
                "v2 blind_review must explicitly verify live_flows_verified: true.",
                None,
            ));
        }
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

pub(crate) fn ship_check_with_surfaces(
    policy: &PolicyResult,
    receipt: &ReceiptResult,
    ci_green: bool,
    profile_mode: ProfileMode,
    draft_pr_only: bool,
    declared_surface_delta: &[String],
    observed_surface_delta: &[String],
) -> ShipCheckResult {
    let mut violations = Vec::new();
    violations.extend(policy.violations.iter().cloned());
    violations.extend(receipt.violations.iter().cloned());

    let declared_set: BTreeSet<&str> = declared_surface_delta
        .iter()
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .collect();
    for observed in observed_surface_delta {
        let item = observed.trim();
        if !item.is_empty() && !declared_set.contains(item) {
            violations.push(GateViolation::new(
                "undeclared_surface",
                format!(
                    "Observed surface addition \"{item}\" was not declared in decision surface_delta."
                ),
                Some(item),
            ));
        }
    }

    let effective_draft_only = draft_pr_only || policy.draft_pr_only;
    let mode =
        if !effective_draft_only && policy.mode == "auto" && profile_mode == ProfileMode::Auto {
            "auto"
        } else {
            "observe"
        };

    if !policy.ok
        || !receipt.ok
        || !violations.is_empty()
        || violations
            .iter()
            .any(|violation| violation.code == "protected_path_modified")
    {
        return ShipCheckResult {
            ok: false,
            decision: "blocked".to_string(),
            code: "gate_failed".to_string(),
            mode: mode.to_string(),
            violations,
            inbox_card: None,
        };
    }

    if matches!(policy.mode.as_str(), "observe" | "auto") && mode == "observe" {
        return ShipCheckResult {
            ok: false,
            decision: "inbox_only".to_string(),
            code: "observe_mode_inbox_only".to_string(),
            mode: mode.to_string(),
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
            mode: mode.to_string(),
            violations,
            inbox_card: None,
        };
    }

    ShipCheckResult {
        ok: true,
        decision: "ship".to_string(),
        code: "ship_approved".to_string(),
        mode: mode.to_string(),
        violations,
        inbox_card: None,
    }
}

#[cfg(test)]
pub(super) fn ship_check(
    policy: &PolicyResult,
    receipt: &ReceiptResult,
    ci_green: bool,
    profile_mode: ProfileMode,
) -> ShipCheckResult {
    ship_check_with_surfaces(policy, receipt, ci_green, profile_mode, false, &[], &[])
}

#[path = "gates_cli.rs"]
mod cli;
pub(crate) use cli::*;

#[cfg(test)]
#[path = "gates_tests.rs"]
mod tests;

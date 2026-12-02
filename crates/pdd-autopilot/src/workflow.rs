//! Trusted `WORKFLOW.md` YAML frontmatter parser, validator, origin-base loader,
//! and playbook ejector matching `src/autopilot/workflow-loader.mjs`.

use crate::claims::is_eloop;
use pdd_infra::fs_safe::{open_options_mode, open_options_nofollow, set_unix_mode};
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::{Map, Number, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::OnceLock;

pub const PLAYBOOK_NAMES: &[&str] = &[
    "WORKFLOW.md",
    "BACKLOG-PLANNER.md",
    "ISSUE-CLASSIFIER.md",
    "ISSUE-BEEFER.md",
    "SOLVE.md",
    "BREAK-IT.md",
    "REVIEW.md",
    "LAND.md",
    "INVESTIGATE.md",
];

pub const IMMUTABLE_PROTECTED_PATHS: &[&str] = &[
    ".github/workflows/**",
    ".github/actions/**",
    "CODEOWNERS",
    ".github/CODEOWNERS",
    "docs/CODEOWNERS",
    "WORKFLOW.md",
    ".pdd/autopilot/**",
    "pdd.json",
    "package.json",
    "pyproject.toml",
    "Cargo.toml",
    "go.mod",
    "Gemfile",
    "pom.xml",
    "build.gradle",
    "build.gradle.kts",
    "Makefile",
];

const MAX_YAML_DEPTH: usize = 32;
const MAX_ENV_SPLITS: usize = 16;

const FORBIDDEN_KEYS: &[&str] = &["__proto__", "constructor", "prototype", "<<"];
const TOP_KEYS: &[&str] = &[
    "mode",
    "allow_same_family_in_observe",
    "base",
    "label",
    "max_concurrent",
    "max_turns",
    "timeout_minutes",
    "max_cost_usd",
    "max_repair_rounds",
    "verify_command",
    "merge_strategy",
    "trusted_users",
    "protected_paths",
    "hooks",
    "metrics",
    "providers",
];
const HOOK_KEYS: &[&str] = &["after_create", "before_remove"];
const METRICS_KEYS: &[&str] = &["timezone", "day_start", "window"];
const PROVIDER_KEYS: &[&str] = &[
    "family",
    "cmd",
    "read_only_cmd",
    "prompt_via",
    "model",
    "account_pool",
];

pub fn read_bundled_playbook(name: &str) -> Option<&'static str> {
    match name {
        "WORKFLOW.md" => Some(include_str!("../assets/playbooks/WORKFLOW.md")),
        "BACKLOG-PLANNER.md" => Some(include_str!("../assets/playbooks/BACKLOG-PLANNER.md")),
        "ISSUE-CLASSIFIER.md" => Some(include_str!("../assets/playbooks/ISSUE-CLASSIFIER.md")),
        "ISSUE-BEEFER.md" => Some(include_str!("../assets/playbooks/ISSUE-BEEFER.md")),
        "SOLVE.md" => Some(include_str!("../assets/playbooks/SOLVE.md")),
        "BREAK-IT.md" => Some(include_str!("../assets/playbooks/BREAK-IT.md")),
        "REVIEW.md" => Some(include_str!("../assets/playbooks/REVIEW.md")),
        "LAND.md" => Some(include_str!("../assets/playbooks/LAND.md")),
        "INVESTIGATE.md" => Some(include_str!("../assets/playbooks/INVESTIGATE.md")),
        _ => None,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WorkflowError {
    pub message: String,
    pub code: String,
    pub field: Option<String>,
}

impl WorkflowError {
    pub fn new(message: impl Into<String>, code: impl Into<String>, field: Option<&str>) -> Self {
        Self {
            message: message.into(),
            code: code.into(),
            field: field.map(str::to_string),
        }
    }
}

impl std::fmt::Display for WorkflowError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.message)
    }
}

impl std::error::Error for WorkflowError {}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct WorkflowHooks {
    pub after_create: String,
    pub before_remove: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct WorkflowMetrics {
    pub timezone: String,
    pub day_start: String,
    pub window: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct ProviderConfig {
    pub family: String,
    pub cmd: Vec<String>,
    pub read_only_cmd: Vec<String>,
    pub prompt_via: String,
    pub model: String,
    pub account_pool: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct ProvidersConfig {
    pub default: String,
    pub reviewer: String,
    pub entries: BTreeMap<String, ProviderConfig>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct WorkflowConfig {
    pub mode: String,
    pub allow_same_family_in_observe: bool,
    pub base: String,
    pub label: String,
    pub max_concurrent: i64,
    pub max_turns: i64,
    pub timeout_minutes: i64,
    pub max_cost_usd: f64,
    pub max_repair_rounds: i64,
    pub verify_command: String,
    pub merge_strategy: String,
    pub trusted_users: Vec<String>,
    pub protected_paths: Vec<String>,
    pub hooks: WorkflowHooks,
    pub metrics: WorkflowMetrics,
    pub providers: ProvidersConfig,
}

#[derive(Debug, Clone)]
pub struct LoadedWorkflow {
    pub config: WorkflowConfig,
    pub body: String,
    pub source: String,
    pub source_ref: String,
    pub raw: String,
}

#[derive(Debug, Clone)]
pub struct LoadedPlaybook {
    pub name: String,
    pub content: String,
    pub source: String,
    pub source_ref: String,
}

#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct EjectedPlaybook {
    pub written_path: String,
    pub overwritten: bool,
}

#[derive(Debug, Clone)]
pub struct UnwrappedArgv {
    pub exe: String,
    pub effective_argv: Vec<String>,
    pub cmd_start: usize,
}

fn has_ctrl(s: &str) -> bool {
    s.chars().any(|c| (c as u32) < 0x20 || (c as u32) == 0x7f)
}

fn is_seq_line(s: &str) -> bool {
    s == "-" || s.starts_with("- ")
}

fn read_quoted(s: &str, start: usize, line_no: usize) -> Result<(String, usize), WorkflowError> {
    let bytes = s.as_bytes();
    let q = bytes[start];
    let mut out = String::new();
    let mut i = start + 1;
    while i < bytes.len() {
        let ch = s[i..].chars().next().unwrap();
        let ch_len = ch.len_utf8();
        if q == b'"' {
            if ch == '"' {
                return Ok((out, i + 1));
            }
            if ch == '\\' {
                i += 1;
                if i >= bytes.len() {
                    return Err(WorkflowError::new(
                        format!("Line {line_no}: unclosed escape"),
                        "yaml_syntax",
                        None,
                    ));
                }
                let esc = s[i..].chars().next().unwrap();
                match esc {
                    '\\' => out.push('\\'),
                    '"' => out.push('"'),
                    '/' => out.push('/'),
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    't' => out.push('\t'),
                    'b' => out.push('\u{0008}'),
                    'f' => out.push('\u{000c}'),
                    '0' => out.push('\0'),
                    'u' if i + 5 <= bytes.len() => {
                        let hex = &s[i + 1..i + 5];
                        if let Ok(code) = u32::from_str_radix(hex, 16) {
                            if let Some(uc) = char::from_u32(code) {
                                out.push(uc);
                                i += 4;
                            } else {
                                return Err(WorkflowError::new(
                                    format!("Line {line_no}: invalid unicode escape"),
                                    "yaml_syntax",
                                    None,
                                ));
                            }
                        } else {
                            return Err(WorkflowError::new(
                                format!("Line {line_no}: invalid escape \"\\u\""),
                                "yaml_syntax",
                                None,
                            ));
                        }
                    }
                    other => {
                        return Err(WorkflowError::new(
                            format!("Line {line_no}: invalid escape \"\\{other}\""),
                            "yaml_syntax",
                            None,
                        ));
                    }
                }
                i += esc.len_utf8();
                continue;
            }
            out.push(ch);
            i += ch_len;
        } else if ch == '\'' {
            if i + 1 < bytes.len() && bytes[i + 1] == b'\'' {
                out.push('\'');
                i += 2;
            } else {
                return Ok((out, i + 1));
            }
        } else {
            out.push(ch);
            i += ch_len;
        }
    }
    Err(WorkflowError::new(
        format!("Line {line_no}: unclosed quote"),
        "yaml_syntax",
        None,
    ))
}

fn strip_inline_comment(line: &str, line_no: usize) -> Result<String, WorkflowError> {
    let bytes = line.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if (b == b'"' || b == b'\'')
            && (i == 0
                || matches!(
                    bytes[i - 1],
                    b' ' | b'\t' | b':' | b'[' | b']' | b'{' | b'}' | b',' | b'-'
                ))
        {
            let (_, end) = read_quoted(line, i, line_no)?;
            i = end;
            continue;
        }
        if b == b'#' && (i == 0 || bytes[i - 1] == b' ' || bytes[i - 1] == b'\t') {
            return Ok(line[..i].to_string());
        }
        i += 1;
    }
    Ok(line.to_string())
}

fn split_key_value(content: &str, line_no: usize) -> Result<(String, String), WorkflowError> {
    static KEY_RE: OnceLock<Regex> = OnceLock::new();
    let (key, rest) = if content.starts_with('"') || content.starts_with('\'') {
        let (k, end) = read_quoted(content, 0, line_no)?;
        let tail = &content[end..];
        if !tail.starts_with(':')
            || (tail.len() > 1 && !tail[1..].starts_with(' ') && !tail[1..].starts_with('\t'))
        {
            return Err(WorkflowError::new(
                format!("Line {line_no}: expected \":\" after quoted key"),
                "yaml_syntax",
                None,
            ));
        }
        (k, tail[1..].trim().to_string())
    } else {
        let re = KEY_RE
            .get_or_init(|| Regex::new(r"^([A-Za-z0-9_.-]+):(?:([ \t]+.*)|$)").expect("valid re"));
        let Some(caps) = re.captures(content) else {
            return Err(WorkflowError::new(
                format!("Line {line_no}: invalid YAML mapping entry"),
                "yaml_syntax",
                None,
            ));
        };
        let k = caps.get(1).map(|m| m.as_str()).unwrap_or("").to_string();
        let r = caps
            .get(2)
            .map(|m| m.as_str().trim())
            .unwrap_or("")
            .to_string();
        (k, r)
    };
    if key.is_empty() || FORBIDDEN_KEYS.contains(&key.as_str()) {
        return Err(WorkflowError::new(
            format!("Line {line_no}: forbidden YAML key \"{key}\""),
            "yaml_syntax",
            (!key.is_empty()).then_some(key.as_str()),
        ));
    }
    Ok((key, rest))
}

fn scan_flow(
    s: &str,
    open_ch: u8,
    close_ch: u8,
    line_no: usize,
    depth: usize,
) -> Result<Vec<String>, WorkflowError> {
    if depth > MAX_YAML_DEPTH {
        return Err(WorkflowError::new(
            format!("Line {line_no}: maximum YAML nesting depth exceeded"),
            "yaml_syntax",
            None,
        ));
    }
    let bytes = s.as_bytes();
    let mut b_depth = 0i32;
    let mut c_depth = 0i32;
    let mut start = 1usize;
    let mut parts = Vec::new();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' || b == b'\'' {
            let (_, end) = read_quoted(s, i, line_no)?;
            i = end;
            continue;
        }
        match b {
            b'[' => b_depth += 1,
            b']' => b_depth -= 1,
            b'{' => c_depth += 1,
            b'}' => c_depth -= 1,
            _ => {}
        }
        if b_depth < 0 || c_depth < 0 {
            return Err(WorkflowError::new(
                format!("Line {line_no}: unmatched \"{}\"", b as char),
                "yaml_syntax",
                None,
            ));
        }
        if (b_depth + c_depth) as usize + depth > MAX_YAML_DEPTH {
            return Err(WorkflowError::new(
                format!("Line {line_no}: maximum YAML nesting depth exceeded"),
                "yaml_syntax",
                None,
            ));
        }
        if i > 0 && b == close_ch && b_depth == 0 && c_depth == 0 {
            if !s[i + 1..].trim().is_empty() {
                return Err(WorkflowError::new(
                    format!(
                        "Line {line_no}: trailing text after \"{}\"",
                        close_ch as char
                    ),
                    "yaml_syntax",
                    None,
                ));
            }
            let tail = s[start..i].trim();
            if !parts.is_empty() && tail.is_empty() {
                return Err(WorkflowError::new(
                    format!("Line {line_no}: trailing comma in flow collection"),
                    "yaml_syntax",
                    None,
                ));
            }
            if !tail.is_empty() {
                parts.push(tail.to_string());
            }
            return Ok(parts);
        }
        if b == b','
            && ((open_ch == b'[' && b_depth == 1 && c_depth == 0)
                || (open_ch == b'{' && c_depth == 1 && b_depth == 0))
        {
            let seg = s[start..i].trim();
            if seg.is_empty() {
                return Err(WorkflowError::new(
                    format!("Line {line_no}: empty flow collection element"),
                    "yaml_syntax",
                    None,
                ));
            }
            parts.push(seg.to_string());
            start = i + 1;
        }
        i += 1;
    }
    Err(WorkflowError::new(
        format!("Line {line_no}: unclosed \"{}\"", open_ch as char),
        "yaml_syntax",
        None,
    ))
}

fn parse_yaml_value(raw: &str, line_no: usize, depth: usize) -> Result<Value, WorkflowError> {
    static NUM_RE: OnceLock<Regex> = OnceLock::new();
    if depth > MAX_YAML_DEPTH {
        return Err(WorkflowError::new(
            format!("Line {line_no}: maximum YAML nesting depth exceeded"),
            "yaml_syntax",
            None,
        ));
    }
    let s = raw.trim();
    if s.is_empty() {
        return Err(WorkflowError::new(
            format!("Line {line_no}: empty YAML value"),
            "yaml_syntax",
            None,
        ));
    }
    let first = s.as_bytes()[0];
    if matches!(first, b'&' | b'*' | b'!' | b'%' | b'@' | b'`' | b'|' | b'>')
        || ((first == b'-' || first == b'?')
            && (s.len() == 1 || s.as_bytes()[1].is_ascii_whitespace()))
    {
        return Err(WorkflowError::new(
            format!(
                "Line {line_no}: unsupported YAML syntax \"{}\"",
                first as char
            ),
            "yaml_syntax",
            None,
        ));
    }
    if first == b'"' || first == b'\'' {
        let (val, end) = read_quoted(s, 0, line_no)?;
        if !s[end..].trim().is_empty() {
            return Err(WorkflowError::new(
                format!("Line {line_no}: trailing text after quoted string"),
                "yaml_syntax",
                None,
            ));
        }
        return Ok(Value::String(val));
    }
    if first == b'[' {
        let items = scan_flow(s, b'[', b']', line_no, depth)?;
        let mut out = Vec::with_capacity(items.len());
        for el in items {
            out.push(parse_yaml_value(&el, line_no, depth + 1)?);
        }
        return Ok(Value::Array(out));
    }
    if first == b'{' {
        let items = scan_flow(s, b'{', b'}', line_no, depth)?;
        let mut map = Map::new();
        for item in items {
            let (key, rest) = split_key_value(&item, line_no)?;
            if rest.is_empty() {
                return Err(WorkflowError::new(
                    format!("Line {line_no}: missing value for \"{key}\""),
                    "yaml_syntax",
                    Some(&key),
                ));
            }
            if map.contains_key(&key) {
                return Err(WorkflowError::new(
                    format!("Line {line_no}: duplicate YAML key \"{key}\""),
                    "yaml_syntax",
                    Some(&key),
                ));
            }
            map.insert(key, parse_yaml_value(&rest, line_no, depth + 1)?);
        }
        return Ok(Value::Object(map));
    }
    let has_colon_ws = s.ends_with(':') || s.contains(": ") || s.contains(":\t");
    if first == b']' || first == b'}' || has_colon_ws || s.contains('"') || s.contains('\'') {
        return Err(WorkflowError::new(
            format!("Line {line_no}: malformed unquoted scalar"),
            "yaml_syntax",
            None,
        ));
    }
    if s == "true" {
        return Ok(Value::Bool(true));
    }
    if s == "false" {
        return Ok(Value::Bool(false));
    }
    if s == "null" || s == "~" {
        return Ok(Value::Null);
    }
    let num_re = NUM_RE.get_or_init(|| Regex::new(r"^-?(?:0|[1-9]\d*)(?:\.\d+)?$").expect("re"));
    if num_re.is_match(s) {
        if !s.contains('.') {
            if let Ok(iv) = s.parse::<i64>() {
                return Ok(Value::Number(Number::from(iv)));
            }
        }
        if let Ok(fv) = s.parse::<f64>() {
            if let Some(n) = Number::from_f64(if fv == 0.0 { 0.0 } else { fv }) {
                return Ok(Value::Number(n));
            }
        }
    }
    Ok(Value::String(s.to_string()))
}

struct YamlLine {
    line_no: usize,
    indent: usize,
    content: String,
}

fn parse_yaml_block(
    entries: &[YamlLine],
    start_idx: usize,
    indent: usize,
    is_arr: bool,
    allow_sibling_map: bool,
    depth: usize,
) -> Result<(Value, usize), WorkflowError> {
    if depth > MAX_YAML_DEPTH {
        let ln = entries.get(start_idx).map(|e| e.line_no).unwrap_or(1);
        return Err(WorkflowError::new(
            format!("Line {ln}: maximum YAML nesting depth exceeded"),
            "yaml_syntax",
            None,
        ));
    }
    let mut arr = Vec::new();
    let mut map = Map::new();
    let mut idx = start_idx;
    while idx < entries.len() {
        let cur = &entries[idx];
        if cur.indent < indent {
            break;
        }
        if cur.indent > indent {
            return Err(WorkflowError::new(
                format!("Line {}: unexpected indentation", cur.line_no),
                "yaml_syntax",
                None,
            ));
        }
        if is_arr && !is_seq_line(&cur.content) {
            if allow_sibling_map {
                break;
            }
            return Err(WorkflowError::new(
                format!("Line {}: expected \"- \"", cur.line_no),
                "yaml_syntax",
                None,
            ));
        }
        if !is_arr && is_seq_line(&cur.content) {
            return Err(WorkflowError::new(
                format!(
                    "Line {}: unexpected sequence item inside mapping",
                    cur.line_no
                ),
                "yaml_syntax",
                None,
            ));
        }
        let (key_opt, rest) = if is_arr {
            (None, cur.content[1..].trim().to_string())
        } else {
            let (k, r) = split_key_value(&cur.content, cur.line_no)?;
            if map.contains_key(&k) {
                return Err(WorkflowError::new(
                    format!("Line {}: duplicate YAML key \"{k}\"", cur.line_no),
                    "yaml_syntax",
                    Some(&k),
                ));
            }
            (Some(k), r)
        };
        let cur_line_no = cur.line_no;
        idx += 1;
        let val = if !rest.is_empty() {
            let v = parse_yaml_value(&rest, cur_line_no, depth + 1)?;
            if idx < entries.len() && entries[idx].indent > indent {
                return Err(WorkflowError::new(
                    format!(
                        "Line {}: unexpected indentation after value",
                        entries[idx].line_no
                    ),
                    "yaml_syntax",
                    None,
                ));
            }
            v
        } else if idx < entries.len() && entries[idx].indent > indent {
            let child_indent = entries[idx].indent;
            let child_arr = is_seq_line(&entries[idx].content);
            let (v, next_i) =
                parse_yaml_block(entries, idx, child_indent, child_arr, false, depth + 1)?;
            idx = next_i;
            v
        } else if !is_arr
            && idx < entries.len()
            && entries[idx].indent == indent
            && is_seq_line(&entries[idx].content)
        {
            let (v, next_i) = parse_yaml_block(entries, idx, indent, true, true, depth + 1)?;
            idx = next_i;
            v
        } else if is_arr {
            return Err(WorkflowError::new(
                format!("Line {cur_line_no}: empty sequence item is not allowed"),
                "yaml_syntax",
                None,
            ));
        } else {
            Value::Null
        };
        if is_arr {
            arr.push(val);
        } else if let Some(k) = key_opt {
            map.insert(k, val);
        }
    }
    Ok((
        if is_arr {
            Value::Array(arr)
        } else {
            Value::Object(map)
        },
        idx,
    ))
}

pub fn parse_yaml_frontmatter(
    markdown_text: &str,
) -> Result<(Map<String, Value>, String), WorkflowError> {
    let normalized = markdown_text.replace("\r\n", "\n").replace('\r', "\n");
    let lines: Vec<&str> = normalized.split('\n').collect();
    if lines.first().copied() != Some("---") {
        return Err(WorkflowError::new(
            "Missing opening \"---\" YAML frontmatter delimiter on line 1",
            "yaml_syntax",
            None,
        ));
    }
    let close_idx = lines
        .iter()
        .enumerate()
        .skip(1)
        .find(|(_, line)| **line == "---" || line.trim() == "...")
        .map(|(i, _)| i);
    let Some(close_idx) = close_idx else {
        return Err(WorkflowError::new(
            "Missing closing \"---\" or disallowed \"...\" marker",
            "yaml_syntax",
            None,
        ));
    };
    if lines[close_idx] != "---" {
        return Err(WorkflowError::new(
            "Missing closing \"---\" or disallowed \"...\" marker",
            "yaml_syntax",
            None,
        ));
    }
    let mut entries = Vec::new();
    for (i, raw) in lines.iter().enumerate().take(close_idx).skip(1) {
        let line_no = i + 1;
        if raw.trim_start_matches(' ').starts_with('\t') {
            return Err(WorkflowError::new(
                format!("Line {line_no}: tabs are not allowed for indentation"),
                "yaml_syntax",
                None,
            ));
        }
        let stripped = strip_inline_comment(raw, line_no)?;
        let content = stripped.trim();
        if content.is_empty() {
            continue;
        }
        if content == "..." {
            return Err(WorkflowError::new(
                format!("Line {line_no}: YAML document marker \"...\" is not allowed"),
                "yaml_syntax",
                None,
            ));
        }
        let indent = stripped.len() - stripped.trim_start().len();
        entries.push(YamlLine {
            line_no,
            indent,
            content: content.to_string(),
        });
    }
    let body = lines[close_idx + 1..].join("\n");
    if entries.is_empty() {
        return Ok((Map::new(), body));
    }
    if entries[0].indent != 0 || is_seq_line(&entries[0].content) {
        return Err(WorkflowError::new(
            format!(
                "Line {}: YAML root must be a column-0 mapping",
                entries[0].line_no
            ),
            "yaml_syntax",
            None,
        ));
    }
    let (val, next_idx) = parse_yaml_block(&entries, 0, 0, false, false, 0)?;
    if next_idx != entries.len() {
        return Err(WorkflowError::new(
            format!(
                "Line {}: unexpected trailing YAML content",
                entries[next_idx].line_no
            ),
            "yaml_syntax",
            None,
        ));
    }
    let Value::Object(map) = val else {
        return Err(WorkflowError::new(
            "YAML root must be a mapping",
            "yaml_syntax",
            None,
        ));
    };
    Ok((map, body))
}

pub fn is_valid_branch_ref(branch: &str) -> bool {
    static BRANCH_RE: OnceLock<Regex> = OnceLock::new();
    let re =
        BRANCH_RE.get_or_init(|| Regex::new(r"^[A-Za-z0-9_][A-Za-z0-9._/+-]{0,199}$").expect("re"));
    if !re.is_match(branch)
        || branch == "HEAD"
        || branch.starts_with("refs/")
        || branch.ends_with('/')
        || branch.ends_with('.')
        || branch.contains("//")
        || branch.contains("..")
    {
        return false;
    }
    branch
        .split('/')
        .all(|seg| !seg.is_empty() && !seg.starts_with('.') && !seg.ends_with(".lock"))
}

pub fn normalize_exe(arg: &str) -> String {
    let norm = arg.replace('\\', "/");
    let base = norm
        .rsplit('/')
        .next()
        .unwrap_or(&norm)
        .to_ascii_lowercase();
    for ext in [".exe", ".cmd", ".bat"] {
        if let Some(stripped) = base.strip_suffix(ext) {
            return stripped.to_string();
        }
    }
    base
}

fn split_env_string(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut in_tok = false;
    let mut quote = '\0';
    let chars: Vec<char> = s.chars().collect();
    let mut i = 0usize;
    while i < chars.len() {
        let ch = chars[i];
        let next = chars.get(i + 1).copied();
        if quote != '\0' {
            if ch == quote {
                quote = '\0';
            } else if ch == '\\' && (next == Some(quote) || next == Some('\\')) {
                i += 1;
                cur.push(chars[i]);
            } else {
                cur.push(ch);
            }
        } else if (!in_tok && ch == '#') || (ch == '\\' && next == Some('c')) {
            break;
        } else if ch == '\\' && next == Some('_') {
            if in_tok {
                out.push(std::mem::take(&mut cur));
                in_tok = false;
            }
            i += 1;
        } else if ch == '\\' && matches!(next, Some('"' | '\'' | '\\' | '#' | ' ')) {
            i += 1;
            cur.push(chars[i]);
            in_tok = true;
        } else if ch == '"' || ch == '\'' {
            quote = ch;
            in_tok = true;
        } else if ch.is_whitespace() {
            if in_tok {
                out.push(std::mem::take(&mut cur));
                in_tok = false;
            }
        } else {
            cur.push(ch);
            in_tok = true;
        }
        i += 1;
    }
    if in_tok {
        out.push(cur);
    }
    out
}

pub fn unwrap_env_argv(
    argv: &[String],
    field: Option<&str>,
) -> Result<UnwrappedArgv, WorkflowError> {
    static ENV_LONG_1: OnceLock<Regex> = OnceLock::new();
    static ENV_LONG_VAL: OnceLock<Regex> = OnceLock::new();
    static ENV_SHORT: OnceLock<Regex> = OnceLock::new();
    let long_1 = ENV_LONG_1.get_or_init(|| {
        Regex::new(r"^--(?:ignore-environment|null|debug|list-signal-handling|(?:default|ignore|block)-signal(?:=.*)?|(?:unset|chdir|argv0)=.*)$")
            .expect("re")
    });
    let long_val =
        ENV_LONG_VAL.get_or_init(|| Regex::new(r"^--(?:unset|chdir|argv0)$").expect("re"));
    let short_re =
        ENV_SHORT.get_or_init(|| Regex::new(r"^-[i0v]*(?:([uCPUaS])(.*))?$").expect("re"));

    let mut queue = argv.to_vec();
    let mut idx = 0usize;
    let mut splits = 0usize;

    while idx < queue.len() {
        let exe = normalize_exe(&queue[idx]);
        if exe != "env" {
            let effective_argv = if idx == 0 {
                queue
            } else {
                queue[idx..].to_vec()
            };
            return Ok(UnwrappedArgv {
                exe,
                effective_argv,
                cmd_start: if splits == 0 { idx } else { 0 },
            });
        }
        idx += 1;
        let mut past_opts = false;
        let mut saw_var = false;
        while idx < queue.len() {
            let tok = queue[idx].clone();
            if !past_opts && tok == "--" {
                past_opts = true;
                idx += 1;
                continue;
            }
            if !past_opts && !saw_var {
                if tok == "-" || long_1.is_match(&tok) {
                    idx += 1;
                    continue;
                }
                if long_val.is_match(&tok) {
                    idx += 2;
                    continue;
                }
                if tok == "--split-string" || tok.starts_with("--split-string=") {
                    idx += 1;
                    let split_val = if tok.len() > 14 {
                        Some(tok[15..].to_string())
                    } else if idx < queue.len() {
                        let v = queue[idx].clone();
                        idx += 1;
                        Some(v)
                    } else {
                        None
                    };
                    splits += 1;
                    if splits > MAX_ENV_SPLITS {
                        return Err(WorkflowError::new(
                            format!(
                                "{} exceeds env split-string limit",
                                field.unwrap_or("provider command")
                            ),
                            "invalid_field",
                            field,
                        ));
                    }
                    if let Some(s) = split_val {
                        let mut next_q = split_env_string(&s);
                        next_q.extend_from_slice(&queue[idx..]);
                        queue = next_q;
                        idx = 0;
                    }
                    continue;
                }
                if tok.len() > 1 {
                    if let Some(caps) = short_re.captures(&tok) {
                        idx += 1;
                        let opt = caps.get(1).map(|m| m.as_str());
                        let rest = caps.get(2).map(|m| m.as_str()).unwrap_or("");
                        if opt == Some("S") {
                            let split_val = if !rest.is_empty() {
                                Some(rest.to_string())
                            } else if idx < queue.len() {
                                let v = queue[idx].clone();
                                idx += 1;
                                Some(v)
                            } else {
                                None
                            };
                            splits += 1;
                            if splits > MAX_ENV_SPLITS {
                                return Err(WorkflowError::new(
                                    format!(
                                        "{} exceeds env split-string limit",
                                        field.unwrap_or("provider command")
                                    ),
                                    "invalid_field",
                                    field,
                                ));
                            }
                            if let Some(s) = split_val {
                                let mut next_q = split_env_string(&s);
                                next_q.extend_from_slice(&queue[idx..]);
                                queue = next_q;
                                idx = 0;
                            }
                        } else if opt.is_some() && rest.is_empty() {
                            idx += 1;
                        }
                        continue;
                    }
                }
            }
            if tok.find('=').is_some_and(|p| p > 0)
                && (past_opts || saw_var || !tok.starts_with('-'))
            {
                saw_var = true;
                idx += 1;
                continue;
            }
            break;
        }
    }
    Ok(UnwrappedArgv {
        exe: String::new(),
        effective_argv: Vec::new(),
        cmd_start: 0,
    })
}

fn check_keys(
    obj: &Map<String, Value>,
    allowed: &[&str],
    prefix: &str,
) -> Result<(), WorkflowError> {
    for k in obj.keys() {
        if !allowed.contains(&k.as_str()) {
            let full = format!("{prefix}{k}");
            return Err(WorkflowError::new(
                format!("Unknown key \"{full}\""),
                "unknown_key",
                Some(&full),
            ));
        }
    }
    Ok(())
}

fn req_int(val: Option<&Value>, min: i64, max: i64, field: &str) -> Result<i64, WorkflowError> {
    let Some(v) = val.and_then(Value::as_i64) else {
        return Err(WorkflowError::new(
            format!("{field} must be int {min}..{max}"),
            "invalid_field",
            Some(field),
        ));
    };
    if v < min || v > max {
        return Err(WorkflowError::new(
            format!("{field} must be int {min}..{max}"),
            "invalid_field",
            Some(field),
        ));
    }
    Ok(v)
}

fn validate_argv(val: Option<&Value>, field: &str) -> Result<Vec<String>, WorkflowError> {
    let Some(arr) = val.and_then(Value::as_array) else {
        return Err(WorkflowError::new(
            format!("{field} must be a non-empty string array"),
            "invalid_field",
            Some(field),
        ));
    };
    if arr.is_empty() {
        return Err(WorkflowError::new(
            format!("{field} must be a non-empty string array"),
            "invalid_field",
            Some(field),
        ));
    }
    let mut out = Vec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        let Some(s) = item.as_str() else {
            return Err(WorkflowError::new(
                format!("{field}[{i}] is invalid"),
                "invalid_field",
                Some(field),
            ));
        };
        if has_ctrl(s) || (i == 0 && (s.is_empty() || s.chars().any(char::is_whitespace))) {
            return Err(WorkflowError::new(
                format!("{field}[{i}] is invalid"),
                "invalid_field",
                Some(field),
            ));
        }
        out.push(s.to_string());
    }
    Ok(out)
}

fn validate_provider(name: &str, raw: &Value) -> Result<ProviderConfig, WorkflowError> {
    static IDENT_RE: OnceLock<Regex> = OnceLock::new();
    let ident_re =
        IDENT_RE.get_or_init(|| Regex::new(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$").expect("re"));
    let f = format!("providers.{name}");
    let Some(obj) = raw.as_object() else {
        return Err(WorkflowError::new(
            format!("{f} must be a valid provider mapping"),
            "invalid_field",
            Some(&f),
        ));
    };
    if !ident_re.is_match(name) || FORBIDDEN_KEYS.contains(&name) {
        return Err(WorkflowError::new(
            format!("{f} must be a valid provider mapping"),
            "invalid_field",
            Some(&f),
        ));
    }
    check_keys(obj, PROVIDER_KEYS, &format!("{f}."))?;
    let family = obj.get("family").and_then(Value::as_str).unwrap_or("");
    if !ident_re.is_match(family) {
        return Err(WorkflowError::new(
            format!("{f}.family is invalid"),
            "invalid_field",
            Some(&format!("{f}.family")),
        ));
    }
    let cmd = validate_argv(obj.get("cmd"), &format!("{f}.cmd"))?;
    let read_only_cmd = validate_argv(obj.get("read_only_cmd"), &format!("{f}.read_only_cmd"))?;
    let prompt_via = obj.get("prompt_via").and_then(Value::as_str).unwrap_or("");
    if prompt_via != "stdin" && prompt_via != "file" {
        return Err(WorkflowError::new(
            format!("{f}.prompt_via must be \"stdin\" or \"file\""),
            "invalid_field",
            Some(&format!("{f}.prompt_via")),
        ));
    }
    if prompt_via == "file" {
        for (argv, sub) in [(&cmd, "cmd"), (&read_only_cmd, "read_only_cmd")] {
            if argv[0].contains("{prompt_file}")
                || !argv[1..].iter().any(|a| a.contains("{prompt_file}"))
            {
                return Err(WorkflowError::new(
                    format!("{f}.{sub} with prompt_via \"file\" requires \"{{prompt_file}}\" in argv[1..]"),
                    "invalid_field",
                    Some(&format!("{f}.{sub}")),
                ));
            }
        }
    }
    for argv in [&cmd, &read_only_cmd] {
        let unwrapped = unwrap_env_argv(argv, Some(&f))?;
        if unwrapped.exe.trim().is_empty()
            || unwrapped
                .effective_argv
                .first()
                .is_some_and(|a| a.contains("{prompt_file}"))
        {
            return Err(WorkflowError::new(
                format!("{f} missing valid executable"),
                "invalid_field",
                Some(&f),
            ));
        }
        let lower: Vec<String> = unwrapped
            .effective_argv
            .iter()
            .map(|a| a.to_ascii_lowercase())
            .collect();
        let is_agy = name.eq_ignore_ascii_case("agy") || unwrapped.exe == "agy";
        let has_plan = lower.iter().enumerate().any(|(i, a)| {
            a == "--mode=plan"
                || (a == "--mode" && lower.get(i + 1).map(String::as_str) == Some("plan"))
        });
        let has_disable = lower
            .iter()
            .any(|a| a == "--disable-slash-commands" || a.starts_with("--disable-slash-commands="));
        if is_agy && has_plan && has_disable {
            return Err(WorkflowError::new(
                format!("{f} must never combine \"--mode plan\" with \"--disable-slash-commands\""),
                "forbidden_agy_flags",
                Some(&f),
            ));
        }
    }
    let model = match obj.get("model") {
        None => String::new(),
        Some(Value::String(s))
            if !has_ctrl(s) && !s.chars().any(char::is_whitespace) && !s.starts_with('-') =>
        {
            s.clone()
        }
        _ => {
            return Err(WorkflowError::new(
                format!("{f}.model is invalid"),
                "invalid_field",
                Some(&format!("{f}.model")),
            ));
        }
    };
    let account_pool = match obj.get("account_pool") {
        None => String::new(),
        Some(Value::String(s)) if s.is_empty() || ident_re.is_match(s) => s.clone(),
        _ => {
            return Err(WorkflowError::new(
                format!("{f}.account_pool is invalid"),
                "invalid_field",
                Some(&format!("{f}.account_pool")),
            ));
        }
    };
    Ok(ProviderConfig {
        family: family.to_string(),
        cmd,
        read_only_cmd,
        prompt_via: prompt_via.to_string(),
        model,
        account_pool,
    })
}

pub fn validate_workflow_config(raw: &Map<String, Value>) -> Result<WorkflowConfig, WorkflowError> {
    static LOGIN_RE: OnceLock<Regex> = OnceLock::new();
    static DAY_START_RE: OnceLock<Regex> = OnceLock::new();
    static WINDOW_RE: OnceLock<Regex> = OnceLock::new();
    let login_re = LOGIN_RE.get_or_init(|| {
        Regex::new(r"^[A-Za-z0-9](?:[A-Za-z0-9-]{0,37}[A-Za-z0-9])?$").expect("re")
    });
    let day_re = DAY_START_RE.get_or_init(|| Regex::new(r"^([01]\d|2[0-3]):[0-5]\d$").expect("re"));
    let win_re = WINDOW_RE
        .get_or_init(|| Regex::new(r"(?i)^(?:today|yesterday|([1-9]\d{0,3})([hd]))$").expect("re"));

    check_keys(raw, TOP_KEYS, "")?;
    let mode = match raw.get("mode") {
        None => "observe".to_string(),
        Some(Value::String(s)) if s == "observe" || s == "auto" => s.clone(),
        _ => {
            return Err(WorkflowError::new(
                "mode must be \"observe\" or \"auto\"",
                "invalid_field",
                Some("mode"),
            ));
        }
    };
    let allow_same = match raw.get("allow_same_family_in_observe") {
        None => false,
        Some(Value::Bool(b)) => *b,
        _ => {
            return Err(WorkflowError::new(
                "allow_same_family_in_observe must be boolean",
                "invalid_field",
                Some("allow_same_family_in_observe"),
            ));
        }
    };
    let base = raw.get("base").and_then(Value::as_str).unwrap_or("");
    if !is_valid_branch_ref(base) || base.starts_with("origin/") {
        return Err(WorkflowError::new(
            "base must be a valid git branch name",
            "invalid_field",
            Some("base"),
        ));
    }
    let label = raw.get("label").and_then(Value::as_str).unwrap_or("");
    if label.is_empty() || label != label.trim() || has_ctrl(label) {
        return Err(WorkflowError::new(
            "label is invalid",
            "invalid_field",
            Some("label"),
        ));
    }
    let max_cost = raw
        .get("max_cost_usd")
        .and_then(Value::as_f64)
        .unwrap_or(f64::NAN);
    if !max_cost.is_finite() || max_cost <= 0.0 || max_cost > 500.0 {
        return Err(WorkflowError::new(
            "max_cost_usd must be in (0, 500]",
            "invalid_field",
            Some("max_cost_usd"),
        ));
    }
    let verify_command = match raw.get("verify_command") {
        None => String::new(),
        Some(Value::String(s)) if !s.contains('\0') && !s.contains('\r') && !s.contains('\n') => {
            s.clone()
        }
        _ => {
            return Err(WorkflowError::new(
                "verify_command must be a single-line string",
                "invalid_field",
                Some("verify_command"),
            ));
        }
    };
    let merge_strategy = raw
        .get("merge_strategy")
        .and_then(Value::as_str)
        .unwrap_or("");
    if !matches!(merge_strategy, "merge-queue" | "squash" | "merge") {
        return Err(WorkflowError::new(
            "merge_strategy is invalid",
            "invalid_field",
            Some("merge_strategy"),
        ));
    }
    let mut trusted_users = Vec::new();
    let mut seen_users = BTreeSet::new();
    if let Some(uv) = raw.get("trusted_users") {
        let Some(arr) = uv.as_array() else {
            return Err(WorkflowError::new(
                "trusted_users contains invalid username",
                "invalid_field",
                Some("trusted_users"),
            ));
        };
        for item in arr {
            let Some(u) = item.as_str() else {
                return Err(WorkflowError::new(
                    "trusted_users contains invalid username",
                    "invalid_field",
                    Some("trusted_users"),
                ));
            };
            if !login_re.is_match(u) || u.contains("--") {
                return Err(WorkflowError::new(
                    "trusted_users contains invalid username",
                    "invalid_field",
                    Some("trusted_users"),
                ));
            }
            if seen_users.insert(u.to_string()) {
                trusted_users.push(u.to_string());
            }
        }
    }
    let Some(raw_prot) = raw.get("protected_paths").and_then(Value::as_array) else {
        return Err(WorkflowError::new(
            "protected_paths must be a non-empty array of repo-relative globs",
            "invalid_field",
            Some("protected_paths"),
        ));
    };
    if raw_prot.is_empty() {
        return Err(WorkflowError::new(
            "protected_paths must be a non-empty array of repo-relative globs",
            "invalid_field",
            Some("protected_paths"),
        ));
    }
    let mut prot_set = BTreeSet::new();
    let mut protected_paths: Vec<String> = IMMUTABLE_PROTECTED_PATHS
        .iter()
        .map(|s| {
            prot_set.insert((*s).to_string());
            (*s).to_string()
        })
        .collect();
    for item in raw_prot {
        let Some(p) = item.as_str() else {
            return Err(WorkflowError::new(
                "protected_paths must be a non-empty array of repo-relative globs",
                "invalid_field",
                Some("protected_paths"),
            ));
        };
        if p.is_empty()
            || p != p.trim()
            || p.starts_with('/')
            || p.contains('\\')
            || has_ctrl(p)
            || p.split('/').any(|s| s.is_empty() || s == "." || s == "..")
        {
            return Err(WorkflowError::new(
                "protected_paths must be a non-empty array of repo-relative globs",
                "invalid_field",
                Some("protected_paths"),
            ));
        }
        if prot_set.insert(p.to_string()) {
            protected_paths.push(p.to_string());
        }
    }
    let hooks = match raw.get("hooks") {
        None => WorkflowHooks {
            after_create: String::new(),
            before_remove: String::new(),
        },
        Some(Value::Object(hobj)) => {
            check_keys(hobj, HOOK_KEYS, "hooks.")?;
            let after_create = match hobj.get("after_create") {
                None => String::new(),
                Some(Value::String(s)) if !s.contains('\0') => s.clone(),
                _ => {
                    return Err(WorkflowError::new(
                        "hooks values must be NUL-free strings",
                        "invalid_field",
                        Some("hooks"),
                    ));
                }
            };
            let before_remove = match hobj.get("before_remove") {
                None => String::new(),
                Some(Value::String(s)) if !s.contains('\0') => s.clone(),
                _ => {
                    return Err(WorkflowError::new(
                        "hooks values must be NUL-free strings",
                        "invalid_field",
                        Some("hooks"),
                    ));
                }
            };
            WorkflowHooks {
                after_create,
                before_remove,
            }
        }
        _ => {
            return Err(WorkflowError::new(
                "hooks must be a mapping",
                "invalid_field",
                Some("hooks"),
            ));
        }
    };
    let metrics = match raw.get("metrics") {
        None => WorkflowMetrics {
            timezone: String::new(),
            day_start: String::new(),
            window: String::new(),
        },
        Some(Value::Object(mobj)) => {
            check_keys(mobj, METRICS_KEYS, "metrics.")?;
            let timezone = match mobj.get("timezone") {
                None => String::new(),
                Some(Value::String(s)) if !has_ctrl(s) => s.clone(),
                _ => {
                    return Err(WorkflowError::new(
                        "metrics.timezone must be a string",
                        "invalid_field",
                        Some("metrics.timezone"),
                    ));
                }
            };
            let day_start = match mobj.get("day_start") {
                None => String::new(),
                Some(Value::String(s)) if s.is_empty() || day_re.is_match(s) => s.clone(),
                _ => {
                    return Err(WorkflowError::new(
                        "metrics.day_start must be HH:MM",
                        "invalid_field",
                        Some("metrics.day_start"),
                    ));
                }
            };
            let window = match mobj.get("window") {
                None => String::new(),
                Some(Value::String(s)) if s.is_empty() => String::new(),
                Some(Value::String(s)) => {
                    let Some(caps) = win_re.captures(s) else {
                        return Err(WorkflowError::new(
                            "metrics.window is invalid",
                            "invalid_field",
                            Some("metrics.window"),
                        ));
                    };
                    if let (Some(n_m), Some(u_m)) = (caps.get(1), caps.get(2)) {
                        let n: u64 = n_m.as_str().parse().unwrap_or(u64::MAX);
                        let cap = if u_m.as_str().eq_ignore_ascii_case("h") {
                            8760
                        } else {
                            365
                        };
                        if n > cap {
                            return Err(WorkflowError::new(
                                "metrics.window is invalid",
                                "invalid_field",
                                Some("metrics.window"),
                            ));
                        }
                    }
                    s.clone()
                }
                _ => {
                    return Err(WorkflowError::new(
                        "metrics.window is invalid",
                        "invalid_field",
                        Some("metrics.window"),
                    ));
                }
            };
            WorkflowMetrics {
                timezone,
                day_start,
                window,
            }
        }
        _ => {
            return Err(WorkflowError::new(
                "metrics must be a mapping",
                "invalid_field",
                Some("metrics"),
            ));
        }
    };
    let Some(pobj) = raw.get("providers").and_then(Value::as_object) else {
        return Err(WorkflowError::new(
            "providers.default is required",
            "invalid_field",
            Some("providers.default"),
        ));
    };
    let default_prov = pobj.get("default").and_then(Value::as_str).unwrap_or("");
    if default_prov.is_empty() {
        return Err(WorkflowError::new(
            "providers.default is required",
            "invalid_field",
            Some("providers.default"),
        ));
    }
    let reviewer_prov = match pobj.get("reviewer") {
        None => String::new(),
        Some(Value::String(s)) => s.clone(),
        _ => {
            return Err(WorkflowError::new(
                "providers.reviewer must be a string",
                "invalid_field",
                Some("providers.reviewer"),
            ));
        }
    };
    let mut entries = BTreeMap::new();
    for (k, v) in pobj {
        if k == "default" || k == "reviewer" {
            continue;
        }
        entries.insert(k.clone(), validate_provider(k, v)?);
    }
    if !entries.contains_key(default_prov) {
        return Err(WorkflowError::new(
            format!("providers.default \"{default_prov}\" is not defined"),
            "invalid_field",
            Some("providers.default"),
        ));
    }
    if !reviewer_prov.is_empty() && !entries.contains_key(&reviewer_prov) {
        return Err(WorkflowError::new(
            format!("providers.reviewer \"{reviewer_prov}\" is not defined"),
            "invalid_field",
            Some("providers.reviewer"),
        ));
    }
    Ok(WorkflowConfig {
        mode,
        allow_same_family_in_observe: allow_same,
        base: base.to_string(),
        label: label.to_string(),
        max_concurrent: req_int(raw.get("max_concurrent"), 1, 16, "max_concurrent")?,
        max_turns: req_int(raw.get("max_turns"), 1, 100, "max_turns")?,
        timeout_minutes: req_int(raw.get("timeout_minutes"), 1, 240, "timeout_minutes")?,
        max_cost_usd: max_cost,
        max_repair_rounds: req_int(raw.get("max_repair_rounds"), 0, 5, "max_repair_rounds")?,
        verify_command,
        merge_strategy: merge_strategy.to_string(),
        trusted_users,
        protected_paths,
        hooks,
        metrics,
        providers: ProvidersConfig {
            default: default_prov.to_string(),
            reviewer: reviewer_prov,
            entries,
        },
    })
}

pub fn normalize_base_ref(base_ref: &str) -> Result<String, WorkflowError> {
    let branch = base_ref.strip_prefix("origin/").unwrap_or(base_ref);
    if !is_valid_branch_ref(branch) {
        return Err(WorkflowError::new(
            format!("Invalid baseRef \"{base_ref}\""),
            "invalid_base_ref",
            Some("baseRef"),
        ));
    }
    Ok(format!("origin/{branch}"))
}

fn run_git_sync(cwd: &Path, args: &[&str]) -> Result<String, (bool, String)> {
    let output = Command::new("git")
        .args(args)
        .current_dir(cwd)
        .env("GIT_TERMINAL_PROMPT", "0")
        .stdin(Stdio::null())
        .output()
        .map_err(|e| (false, e.to_string()))?;
    if output.status.success() {
        Ok(String::from_utf8_lossy(&output.stdout).into_owned())
    } else {
        let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
        let lower = stderr.to_ascii_lowercase();
        let not_found = lower.contains("does not exist in")
            || lower.contains("exists on disk, but not in")
            || lower.contains("not a valid object name")
            || lower.contains("invalid object name")
            || lower.contains("unknown revision")
            || lower.contains("not a git repository");
        Err((not_found, stderr))
    }
}

pub fn detect_origin_branch(cwd: &Path) -> String {
    if let Ok(sym) = run_git_sync(
        cwd,
        &["symbolic-ref", "--short", "refs/remotes/origin/HEAD"],
    ) {
        if let Some(br) = sym.trim().strip_prefix("origin/") {
            if is_valid_branch_ref(br) {
                return br.to_string();
            }
        }
    }
    for cand in ["main", "master"] {
        let rev = format!("origin/{cand}^{{commit}}");
        if run_git_sync(cwd, &["rev-parse", "--verify", "--quiet", &rev]).is_ok() {
            return cand.to_string();
        }
    }
    "main".to_string()
}

fn verify_and_read_origin_blob(
    cwd: &Path,
    trusted_ref: &str,
    repo_path: &str,
) -> Result<Option<String>, WorkflowError> {
    static LS_TREE_RE: OnceLock<Regex> = OnceLock::new();
    let ls_re = LS_TREE_RE.get_or_init(|| {
        Regex::new(r"^(\d{6}) (blob|tree|commit) ([0-9a-f]{4,64})\t(.+)$").expect("re")
    });
    let segs: Vec<&str> = repo_path.split('/').collect();
    let mut oid = None;
    for i in 0..segs.len() {
        let sub = segs[..=i].join("/");
        let is_leaf = i == segs.len() - 1;
        let raw = match run_git_sync(
            cwd,
            &["ls-tree", "--full-tree", "-z", trusted_ref, "--", &sub],
        ) {
            Ok(s) => s,
            Err((true, _)) => return Ok(None),
            Err((false, msg)) => {
                return Err(WorkflowError::new(
                    format!("Failed to read trusted {trusted_ref}:{repo_path}: {msg}"),
                    "untrusted_load_error",
                    None,
                ));
            }
        };
        let entries: Vec<&str> = raw.split('\0').filter(|s| !s.is_empty()).collect();
        if entries.is_empty() {
            return Ok(None);
        }
        let Some(caps) = (entries.len() == 1)
            .then(|| ls_re.captures(entries[0]))
            .flatten()
        else {
            return Err(WorkflowError::new(
                format!("Malformed git ls-tree output for {trusted_ref}:{sub}"),
                "untrusted_load_error",
                None,
            ));
        };
        let mode = caps.get(1).map(|m| m.as_str()).unwrap_or("");
        let kind = caps.get(2).map(|m| m.as_str()).unwrap_or("");
        let obj_id = caps.get(3).map(|m| m.as_str()).unwrap_or("");
        let name = caps.get(4).map(|m| m.as_str()).unwrap_or("");
        if name != sub {
            return Err(WorkflowError::new(
                format!("Malformed git ls-tree output for {trusted_ref}:{sub}"),
                "untrusted_load_error",
                None,
            ));
        }
        if mode == "120000" {
            return Err(WorkflowError::new(
                format!("Refusing git symlink \"{sub}\" on {trusted_ref}"),
                "symlink_rejected",
                Some("name"),
            ));
        }
        if !is_leaf {
            if mode != "040000" || kind != "tree" {
                return Ok(None);
            }
        } else if kind != "blob" || (mode != "100644" && mode != "100755") {
            return Err(WorkflowError::new(
                format!("Refusing non-regular git entry \"{sub}\" ({mode}) on {trusted_ref}"),
                "untrusted_load_error",
                Some("name"),
            ));
        } else {
            oid = Some(obj_id.to_string());
        }
    }
    let Some(blob_oid) = oid else {
        return Ok(None);
    };
    match run_git_sync(cwd, &["cat-file", "blob", &blob_oid]) {
        Ok(content) => Ok(Some(content)),
        Err((true, _)) => Ok(None),
        Err((false, msg)) => Err(WorkflowError::new(
            format!("Failed to read trusted {trusted_ref}:{repo_path}: {msg}"),
            "untrusted_load_error",
            None,
        )),
    }
}

pub fn load_workflow(cwd: &Path, base_ref: Option<&str>) -> Result<LoadedWorkflow, WorkflowError> {
    let detected = base_ref
        .map(str::to_string)
        .unwrap_or_else(|| detect_origin_branch(cwd));
    let trusted_ref = normalize_base_ref(&detected)?;
    let from_origin = verify_and_read_origin_blob(cwd, &trusted_ref, "WORKFLOW.md")?;
    let (raw, source, source_ref) = match from_origin {
        Some(content) => (
            content,
            "origin-base".to_string(),
            format!("{trusted_ref}:WORKFLOW.md"),
        ),
        None => (
            read_bundled_playbook("WORKFLOW.md")
                .expect("bundled WORKFLOW.md")
                .to_string(),
            "bundled".to_string(),
            "bundled:WORKFLOW.md".to_string(),
        ),
    };
    let (mut frontmatter, body) = parse_yaml_frontmatter(&raw)?;
    if source == "bundled"
        && base_ref.is_none()
        && frontmatter.get("base").and_then(Value::as_str) == Some("main")
    {
        let branch = trusted_ref.strip_prefix("origin/").unwrap_or("main");
        frontmatter.insert("base".to_string(), Value::String(branch.to_string()));
    }
    let config = validate_workflow_config(&frontmatter)?;
    Ok(LoadedWorkflow {
        config,
        body,
        source,
        source_ref,
        raw,
    })
}

pub fn load_workflow_bundled_fallback(
    cwd: &Path,
    base_ref: Option<&str>,
) -> Result<LoadedWorkflow, WorkflowError> {
    match load_workflow(cwd, base_ref) {
        Ok(wf) => Ok(wf),
        Err(err) if err.code == "untrusted_load_error" => {
            let raw = read_bundled_playbook("WORKFLOW.md")
                .expect("bundled WORKFLOW.md")
                .to_string();
            let (frontmatter, body) = parse_yaml_frontmatter(&raw)?;
            let config = validate_workflow_config(&frontmatter)?;
            Ok(LoadedWorkflow {
                config,
                body,
                source: "bundled".to_string(),
                source_ref: "bundled:WORKFLOW.md".to_string(),
                raw,
            })
        }
        Err(err) => Err(err),
    }
}

pub fn load_playbook(
    name: &str,
    cwd: &Path,
    base_ref: Option<&str>,
) -> Result<LoadedPlaybook, WorkflowError> {
    let Some(bundled) = read_bundled_playbook(name) else {
        return Err(WorkflowError::new(
            format!("Unknown playbook \"{name}\""),
            "invalid_playbook_name",
            Some("name"),
        ));
    };
    let detected = base_ref
        .map(str::to_string)
        .unwrap_or_else(|| detect_origin_branch(cwd));
    let trusted_ref = normalize_base_ref(&detected)?;
    let repo_path = if name == "WORKFLOW.md" {
        "WORKFLOW.md".to_string()
    } else {
        format!(".pdd/autopilot/{name}")
    };
    match verify_and_read_origin_blob(cwd, &trusted_ref, &repo_path)? {
        Some(content) => Ok(LoadedPlaybook {
            name: name.to_string(),
            content,
            source: "origin-base".to_string(),
            source_ref: format!("{trusted_ref}:{repo_path}"),
        }),
        None => Ok(LoadedPlaybook {
            name: name.to_string(),
            content: bundled.to_string(),
            source: "bundled".to_string(),
            source_ref: format!("bundled:{name}"),
        }),
    }
}

pub fn eject_playbook(
    name: &str,
    cwd: &Path,
    force: bool,
) -> Result<EjectedPlaybook, WorkflowError> {
    let Some(content) = read_bundled_playbook(name) else {
        return Err(WorkflowError::new(
            format!("Unknown playbook \"{name}\""),
            "invalid_playbook_name",
            Some("name"),
        ));
    };
    let rel: Vec<&str> = if name == "WORKFLOW.md" {
        vec!["WORKFLOW.md"]
    } else {
        vec![".pdd", "autopilot", name]
    };
    let mut cur = fs::canonicalize(cwd).map_err(|e| {
        WorkflowError::new(format!("Invalid cwd: {e}"), "invalid_target", Some("cwd"))
    })?;
    for seg in &rel[..rel.len() - 1] {
        cur = cur.join(seg);
        match fs::symlink_metadata(&cur) {
            Ok(st) => {
                if st.file_type().is_symlink() {
                    return Err(WorkflowError::new(
                        format!("Refusing symlink directory \"{seg}\""),
                        "symlink_rejected",
                        Some("cwd"),
                    ));
                }
                if !st.is_dir() {
                    return Err(WorkflowError::new(
                        format!("Target parent \"{seg}\" is not a directory"),
                        "invalid_target",
                        Some("cwd"),
                    ));
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                fs::create_dir(&cur).map_err(|ce| {
                    WorkflowError::new(
                        format!("mkdir {}: {ce}", cur.display()),
                        "io_error",
                        Some("cwd"),
                    )
                })?;
                let _ = set_unix_mode(&cur, 0o755);
            }
            Err(e) => {
                return Err(WorkflowError::new(
                    format!("inspect {}: {e}", cur.display()),
                    "io_error",
                    Some("cwd"),
                ));
            }
        }
    }
    let target = cur.join(rel.last().copied().unwrap_or(name));
    let mut existed = false;
    match fs::symlink_metadata(&target) {
        Ok(st) => {
            if st.file_type().is_symlink() {
                return Err(WorkflowError::new(
                    format!("Refusing symlink target \"{name}\""),
                    "symlink_rejected",
                    Some("name"),
                ));
            }
            if !st.is_file() {
                return Err(WorkflowError::new(
                    format!("Target \"{name}\" is not a regular file"),
                    "invalid_target",
                    Some("name"),
                ));
            }
            if !force {
                return Err(WorkflowError::new(
                    format!("Target \"{name}\" already exists; pass force: true to overwrite"),
                    "file_exists",
                    Some("name"),
                ));
            }
            existed = true;
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => {
            return Err(WorkflowError::new(
                format!("inspect {}: {e}", target.display()),
                "io_error",
                Some("name"),
            ));
        }
    }

    let mut opts = OpenOptions::new();
    opts.write(true);
    open_options_mode(&mut opts, 0o644);
    open_options_nofollow(&mut opts);
    if existed {
        opts.truncate(true);
    } else {
        opts.create_new(true);
    }
    let mut file = opts.open(&target).map_err(|e| {
        if is_eloop(&e) {
            WorkflowError::new(
                format!("Refusing symlink target \"{name}\""),
                "symlink_rejected",
                Some("name"),
            )
        } else if e.kind() == std::io::ErrorKind::AlreadyExists {
            WorkflowError::new(
                format!("Target \"{name}\" already exists"),
                "file_exists",
                Some("name"),
            )
        } else {
            WorkflowError::new(
                format!("open {}: {e}", target.display()),
                "io_error",
                Some("name"),
            )
        }
    })?;
    let fmeta = file.metadata().map_err(|e| {
        WorkflowError::new(
            format!("fstat {}: {e}", target.display()),
            "io_error",
            Some("name"),
        )
    })?;
    if !fmeta.is_file() {
        return Err(WorkflowError::new(
            format!("Target \"{name}\" is not a regular file"),
            "invalid_target",
            Some("name"),
        ));
    }
    file.write_all(content.as_bytes()).map_err(|e| {
        WorkflowError::new(
            format!("write {}: {e}", target.display()),
            "io_error",
            Some("name"),
        )
    })?;
    let mut display_path = PathBuf::from(cwd);
    for seg in rel {
        display_path = display_path.join(seg);
    }
    Ok(EjectedPlaybook {
        written_path: display_path.to_string_lossy().into_owned(),
        overwritten: existed,
    })
}

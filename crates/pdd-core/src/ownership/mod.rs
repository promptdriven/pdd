// Prompt: prompts/cli/file-owner.prompt.md

pub mod changed_map;
pub mod git_diff;

use crate::prompt_meta::interface_blocks;
use pdd_infra::fs_safe::{read_regular_bytes, ReadStatus};
use pdd_infra::git::{git_files, git_root};
use pdd_infra::glob_regex::sha256_hex;
use pdd_infra::path::{
    is_canonical_repo_path, is_secret_path, join_posix, posix_basename, posix_dirname, rel_posix,
};
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use regex::Regex;
use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

pub const HEAD_LIMIT: usize = 4096;
pub const PROMPT_BINDINGS_LIMIT: usize = 1024 * 1024;
const PROMPT_CLAIMS_HEAD_LIMIT: usize = 65_536;
const LINE_LIMIT: usize = 1100;
const WHOLE_LIMIT: usize = 10 * 1024 * 1024;

pub(crate) fn is_blocked_secret_path(file_path: &str) -> bool {
    if is_secret_path(file_path) {
        return true;
    }
    let base_lower = posix_basename(file_path).to_ascii_lowercase();
    base_lower == ".env"
        || base_lower.starts_with(".env.")
        || base_lower == "credentials"
        || base_lower.starts_with("credentials.")
        || base_lower == ".aws-credentials"
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct HeaderEntry {
    prompt: String,
    sha256: Option<String>,
    #[serde(skip)]
    line: usize,
}

impl HeaderEntry {
    pub fn prompt(&self) -> &str {
        &self.prompt
    }

    pub fn sha256(&self) -> Option<&str> {
        self.sha256.as_deref()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct HeaderHashState {
    expected: Option<String>,
    state: String,
    legacy: bool,
}

impl HeaderHashState {
    pub fn expected(&self) -> Option<&str> {
        self.expected.as_deref()
    }

    pub fn state(&self) -> &str {
        &self.state
    }

    pub fn legacy(&self) -> bool {
        self.legacy
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct HeaderReport {
    prompt: String,
    sha256: Option<String>,
    expected: Option<String>,
    state: String,
    legacy: bool,
}

impl HeaderReport {
    pub fn prompt(&self) -> &str {
        &self.prompt
    }

    pub fn sha256(&self) -> Option<&str> {
        self.sha256.as_deref()
    }

    pub fn expected(&self) -> Option<&str> {
        self.expected.as_deref()
    }

    pub fn state(&self) -> &str {
        &self.state
    }

    pub fn legacy(&self) -> bool {
        self.legacy
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct FileOwnerRow {
    path: String,
    owner: Option<String>,
    owners: Vec<String>,
    source: Option<String>,
    certain: bool,
    note: String,
    headers: Vec<HeaderReport>,
}

impl FileOwnerRow {
    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn owner(&self) -> Option<&str> {
        self.owner.as_deref()
    }

    pub fn owners(&self) -> &[String] {
        &self.owners
    }

    pub fn source(&self) -> Option<&str> {
        self.source.as_deref()
    }

    pub fn is_certain(&self) -> bool {
        self.certain
    }

    pub fn note(&self) -> &str {
        &self.note
    }

    pub fn headers(&self) -> &[HeaderReport] {
        &self.headers
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct OwnerReport {
    schema_version: &'static str,
    files: Vec<FileOwnerRow>,
}

impl OwnerReport {
    pub fn files(&self) -> &[FileOwnerRow] {
        &self.files
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TestPromptViolation {
    kind: String,
    prompt: String,
    targets: Vec<String>,
    message: String,
    claims: Vec<TestPromptClaim>,
}

impl TestPromptViolation {
    pub fn kind(&self) -> &str {
        &self.kind
    }

    pub fn prompt(&self) -> &str {
        &self.prompt
    }

    pub fn targets(&self) -> &[String] {
        &self.targets
    }

    pub fn message(&self) -> &str {
        &self.message
    }

    pub fn claims(&self) -> &[TestPromptClaim] {
        &self.claims
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TestPromptClaim {
    test_path: String,
    source: TestPromptClaimSource,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum TestPromptClaimSource {
    Header(usize),
    Binding,
    Prose,
}

impl TestPromptClaim {
    pub fn test_path(&self) -> &str {
        &self.test_path
    }

    pub fn declaration(&self) -> Option<(&str, usize)> {
        match self.source {
            TestPromptClaimSource::Header(line) => Some((&self.test_path, line)),
            TestPromptClaimSource::Binding => Some(("pdd-bindings.json", 1)),
            TestPromptClaimSource::Prose => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TestPromptCheckResult {
    ok: bool,
    violations: Vec<TestPromptViolation>,
}

impl TestPromptCheckResult {
    pub fn ok(&self) -> bool {
        self.ok
    }

    pub fn violations(&self) -> &[TestPromptViolation] {
        &self.violations
    }
}

#[derive(Debug, Clone)]
pub enum ReadContent {
    Text(Vec<u8>),
    Absent,
    Unreadable,
}

fn header_parts_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(
            r#"^(\s*(?:Generated from |(?://+|#+|--|;+|/\*+|\*+|<!--|\{/\*|"""|''')\s*(?:Generated from |Prompt: )))(\S+\.prompt\.md)(?:( \(sha256: )([a-f0-9]{64})(\))|( sha256=)([a-f0-9]{64}))?(\.?\s*(?:(?:\*/\}|\*/|-->|"""|''')\s*)?)$"#,
        )
        .expect("valid header regex")
    })
}

fn is_hex64(value: &str) -> bool {
    value.len() == 64
        && value
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn split_lines_with_eol(text: &str) -> Vec<(&str, &str)> {
    let mut out = Vec::new();
    let bytes = text.as_bytes();
    let mut start = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'\r' {
            if i + 1 < bytes.len() && bytes[i + 1] == b'\n' {
                out.push((&text[start..i], "\r\n"));
                i += 2;
            } else {
                out.push((&text[start..i], "\r"));
                i += 1;
            }
            start = i;
        } else if bytes[i] == b'\n' {
            out.push((&text[start..i], "\n"));
            i += 1;
            start = i;
        } else {
            i += 1;
        }
    }
    if start < text.len() {
        out.push((&text[start..], ""));
    }
    out
}

pub fn header_entries_bytes(bytes: &[u8]) -> Vec<HeaderEntry> {
    if bytes.is_empty() {
        return Vec::new();
    }
    let slice = if bytes.len() > HEAD_LIMIT {
        &bytes[..HEAD_LIMIT]
    } else {
        bytes
    };
    let head_raw = String::from_utf8_lossy(slice);
    let head_str = head_raw.strip_prefix('\u{FEFF}').unwrap_or(&head_raw);
    let mut lines: Vec<&str> = head_str
        .split('\n')
        .map(|l| l.strip_suffix('\r').unwrap_or(l))
        .collect();
    if bytes.len() > HEAD_LIMIT {
        lines.pop();
    }

    static FM_RE: OnceLock<Regex> = OnceLock::new();
    static FENCE_RE: OnceLock<Regex> = OnceLock::new();
    let fm_re =
        FM_RE.get_or_init(|| Regex::new(r"^prompt:\s*(\S+\.prompt\.md)\s*$").expect("valid regex"));
    let fence_re =
        FENCE_RE.get_or_init(|| Regex::new(r"^\s*(`{3,}|~{3,})(.*)$").expect("valid regex"));
    let h_re = header_parts_re();

    let mut rows: Vec<HeaderEntry> = Vec::new();
    let mut seen: HashSet<String> = HashSet::new();

    if lines.first().copied() == Some("---") {
        for (index, &line) in lines.iter().enumerate().skip(1) {
            if line == "---" {
                break;
            }
            if line.chars().count() > LINE_LIMIT {
                continue;
            }
            if let Some(cap) = fm_re.captures(line) {
                let p = &cap[1];
                if is_canonical_repo_path(p) && seen.insert(p.to_string()) {
                    rows.push(HeaderEntry {
                        prompt: p.to_string(),
                        sha256: None,
                        line: index + 1,
                    });
                }
            }
        }
    }

    let mut fence: Option<(char, usize)> = None;
    for (index, &line) in lines.iter().enumerate() {
        if let Some(cap) = fence_re.captures(line) {
            let marker = &cap[1];
            let rest = &cap[2];
            let fch = marker.chars().next().unwrap_or('`');
            let flen = marker.len();
            if let Some((och, olen)) = fence {
                if fch == och && flen >= olen && rest.trim().is_empty() {
                    fence = None;
                    continue;
                }
            } else {
                fence = Some((fch, flen));
                continue;
            }
        }
        if fence.is_some() || line.chars().count() > LINE_LIMIT || !line.contains(".prompt.md") {
            continue;
        }
        if let Some(cap) = h_re.captures(line) {
            let p = &cap[2];
            if is_canonical_repo_path(p) && seen.insert(p.to_string()) {
                let hash = cap
                    .get(4)
                    .or_else(|| cap.get(7))
                    .map(|m| m.as_str().to_string());
                rows.push(HeaderEntry {
                    prompt: p.to_string(),
                    sha256: hash,
                    line: index + 1,
                });
            }
        }
    }
    rows
}

pub fn header_entries(content: &str) -> Vec<HeaderEntry> {
    header_entries_bytes(content.as_bytes())
}

pub fn header_prompts(content: &str) -> Vec<String> {
    header_entries(content)
        .into_iter()
        .map(|row| row.prompt)
        .collect()
}

pub fn module_content_hash(content: &str) -> String {
    let without_bom = content.strip_prefix('\u{FEFF}').unwrap_or(content);
    let normalized = without_bom.replace("\r\n", "\n").replace('\r', "\n");
    let total_bytes = normalized.len();
    let rows = split_lines_with_eol(&normalized);
    let h_re = header_parts_re();
    let mut byte_offset = 0usize;
    let mut out = String::with_capacity(total_bytes);
    for (line, eol) in rows {
        let step_bytes = line.len() + eol.len();
        let within_window = total_bytes <= HEAD_LIMIT || byte_offset + step_bytes <= HEAD_LIMIT;
        if within_window && line.contains(".prompt.md") && line.chars().count() <= LINE_LIMIT {
            if let Some(cap) = h_re.captures(line) {
                let p = &cap[2];
                if is_canonical_repo_path(p) {
                    out.push_str(&cap[1]);
                    out.push_str(p);
                    out.push_str(&cap[8]);
                    out.push_str(eol);
                    byte_offset += step_bytes;
                    continue;
                }
            }
        }
        out.push_str(line);
        out.push_str(eol);
        byte_offset += step_bytes;
    }
    sha256_hex(out.as_bytes())
}

pub fn update_header_hash(code_text: &str, prompt_path: &str, hash: &str) -> (String, bool) {
    if !is_canonical_repo_path(prompt_path) || !is_hex64(hash) {
        return (code_text.to_string(), false);
    }
    let total_bytes = code_text.len();
    let rows = split_lines_with_eol(code_text);
    let h_re = header_parts_re();
    let mut byte_offset = 0usize;
    let mut out = String::with_capacity(total_bytes + 80);
    let mut changed = false;

    for (line, eol) in rows {
        let step_bytes = line.len() + eol.len();
        let cut_by_window = total_bytes > HEAD_LIMIT && byte_offset + step_bytes > HEAD_LIMIT;
        if byte_offset < HEAD_LIMIT
            && !cut_by_window
            && line.contains(".prompt.md")
            && line.chars().count() <= LINE_LIMIT
        {
            if let Some(cap) = h_re.captures(line) {
                let p = &cap[2];
                if is_canonical_repo_path(p) && p == prompt_path {
                    let next_line = if let Some(eq_prefix) = cap.get(6) {
                        format!("{}{}{}{}{}", &cap[1], p, eq_prefix.as_str(), hash, &cap[8])
                    } else {
                        format!("{}{} (sha256: {}){}", &cap[1], p, hash, &cap[8])
                    };
                    if next_line != line {
                        changed = true;
                    }
                    out.push_str(&next_line);
                    out.push_str(eol);
                    byte_offset += step_bytes;
                    continue;
                }
            }
        }
        out.push_str(line);
        out.push_str(eol);
        byte_offset += step_bytes;
    }
    (out, changed)
}

/// Compact JSON serializer preserving original key order while omitting top-level
/// `"status"` and `"prose_sha256"` keys, matching JS `JSON.stringify(declarations)`.
fn compact_interface_declarations(json_text: &str) -> Option<String> {
    // Validate JSON strictly first.
    let parsed: Value = serde_json::from_str(json_text).ok()?;
    if !parsed.is_object() {
        return None;
    }
    let bytes = json_text.as_bytes();
    let mut idx = 0usize;
    let skip_ws = |pos: &mut usize| {
        while *pos < bytes.len() && matches!(bytes[*pos], b' ' | b'\t' | b'\r' | b'\n') {
            *pos += 1;
        }
    };
    fn parse_string_raw(s: &str, bytes: &[u8], pos: &mut usize) -> Option<String> {
        if *pos >= bytes.len() || bytes[*pos] != b'"' {
            return None;
        }
        let start = *pos;
        *pos += 1;
        while *pos < bytes.len() {
            match bytes[*pos] {
                b'\\' => *pos += 2,
                b'"' => {
                    *pos += 1;
                    let raw = &s[start..*pos];
                    let val: String = serde_json::from_str(raw).ok()?;
                    return serde_json::to_string(&val).ok();
                }
                _ => *pos += 1,
            }
        }
        None
    }
    fn compact_value(s: &str, bytes: &[u8], pos: &mut usize, top_object: bool) -> Option<String> {
        while *pos < bytes.len() && matches!(bytes[*pos], b' ' | b'\t' | b'\r' | b'\n') {
            *pos += 1;
        }
        let ch = *bytes.get(*pos)?;
        match ch {
            b'"' => parse_string_raw(s, bytes, pos),
            b'{' => {
                *pos += 1;
                let mut entries = Vec::new();
                loop {
                    while *pos < bytes.len() && matches!(bytes[*pos], b' ' | b'\t' | b'\r' | b'\n')
                    {
                        *pos += 1;
                    }
                    if *bytes.get(*pos)? == b'}' {
                        *pos += 1;
                        break;
                    }
                    let key_json = parse_string_raw(s, bytes, pos)?;
                    let key_str: String = serde_json::from_str(&key_json).ok()?;
                    while *pos < bytes.len() && matches!(bytes[*pos], b' ' | b'\t' | b'\r' | b'\n')
                    {
                        *pos += 1;
                    }
                    if *bytes.get(*pos)? != b':' {
                        return None;
                    }
                    *pos += 1;
                    let val_json = compact_value(s, bytes, pos, false)?;
                    if !(top_object && (key_str == "status" || key_str == "prose_sha256")) {
                        entries.push(format!("{key_json}:{val_json}"));
                    }
                    while *pos < bytes.len() && matches!(bytes[*pos], b' ' | b'\t' | b'\r' | b'\n')
                    {
                        *pos += 1;
                    }
                    match *bytes.get(*pos)? {
                        b',' => *pos += 1,
                        b'}' => {
                            *pos += 1;
                            break;
                        }
                        _ => return None,
                    }
                }
                Some(format!("{{{}}}", entries.join(",")))
            }
            b'[' => {
                *pos += 1;
                let mut items = Vec::new();
                loop {
                    while *pos < bytes.len() && matches!(bytes[*pos], b' ' | b'\t' | b'\r' | b'\n')
                    {
                        *pos += 1;
                    }
                    if *bytes.get(*pos)? == b']' {
                        *pos += 1;
                        break;
                    }
                    items.push(compact_value(s, bytes, pos, false)?);
                    while *pos < bytes.len() && matches!(bytes[*pos], b' ' | b'\t' | b'\r' | b'\n')
                    {
                        *pos += 1;
                    }
                    match *bytes.get(*pos)? {
                        b',' => *pos += 1,
                        b']' => {
                            *pos += 1;
                            break;
                        }
                        _ => return None,
                    }
                }
                Some(format!("[{}]", items.join(",")))
            }
            _ => {
                let start = *pos;
                while *pos < bytes.len()
                    && !matches!(
                        bytes[*pos],
                        b',' | b'}' | b']' | b' ' | b'\t' | b'\r' | b'\n'
                    )
                {
                    *pos += 1;
                }
                let raw = &s[start..*pos];
                let val: Value = serde_json::from_str(raw).ok()?;
                serde_json::to_string(&val).ok()
            }
        }
    }
    skip_ws(&mut idx);
    compact_value(json_text, bytes, &mut idx, true)
}

pub fn prompt_header_hash(content: &str) -> String {
    let text = content;
    let mut behavior = String::with_capacity(text.len());
    let mut at = 0usize;
    for blk in interface_blocks(text) {
        let raw_json = &text[blk.json_start()..blk.json_end()];
        let Some(compact) = compact_interface_declarations(raw_json) else {
            continue;
        };
        behavior.push_str(&text[at..blk.json_start()]);
        behavior.push_str(&compact);
        at = blk.json_end();
    }
    behavior.push_str(&text[at..]);
    sha256_hex(behavior.as_bytes())
}

pub fn header_hash_state(hash: Option<&str>, prompt_content: Option<&[u8]>) -> HeaderHashState {
    let Some(bytes) = prompt_content else {
        return HeaderHashState {
            expected: None,
            state: "unknown".to_string(),
            legacy: false,
        };
    };
    let text = String::from_utf8_lossy(bytes);
    let expected = prompt_header_hash(&text);
    let Some(actual) = hash else {
        return HeaderHashState {
            expected: Some(expected),
            state: "none".to_string(),
            legacy: false,
        };
    };
    if actual == expected {
        return HeaderHashState {
            expected: Some(expected),
            state: "current".to_string(),
            legacy: false,
        };
    }
    if actual == sha256_hex(bytes) {
        HeaderHashState {
            expected: Some(expected),
            state: "current".to_string(),
            legacy: true,
        }
    } else {
        HeaderHashState {
            expected: Some(expected),
            state: "stale".to_string(),
            legacy: false,
        }
    }
}

fn opening_sentence(text: &str) -> String {
    static FM_STRIP_RE: OnceLock<Regex> = OnceLock::new();
    let fm_re = FM_STRIP_RE
        .get_or_init(|| Regex::new(r"(?s)^---\r?\n.*?\r?\n---(?:\r?\n|$)").expect("valid regex"));
    let body = fm_re.replace(text, "");
    let lines: Vec<&str> = body
        .split('\n')
        .map(|l| l.strip_suffix('\r').unwrap_or(l))
        .collect();
    let mut at = 0usize;
    while at < lines.len() && lines[at].trim().is_empty() {
        at += 1;
    }
    if lines.get(at).is_some_and(|l| l.starts_with("# ")) {
        at += 1;
        while at < lines.len() && lines[at].trim().is_empty() {
            at += 1;
        }
    }
    let mut paragraph = Vec::new();
    while at < lines.len() {
        let trimmed = lines[at].trim();
        if trimmed.is_empty()
            || trimmed.starts_with('#')
            || trimmed.starts_with("```")
            || trimmed.starts_with("~~~")
        {
            break;
        }
        paragraph.push(trimmed);
        at += 1;
    }
    let joined = paragraph.join(" ");
    let chars: Vec<(usize, char)> = joined.char_indices().collect();
    let mut in_code = false;
    for idx in 0..chars.len() {
        let (byte_pos, ch) = chars[idx];
        if ch == '`' {
            in_code = !in_code;
        } else if !in_code && matches!(ch, '.' | '!' | '?') {
            let next_is_end_or_ws = chars
                .get(idx + 1)
                .is_none_or(|&(_, next_ch)| next_ch.is_whitespace());
            if next_is_end_or_ws {
                return joined[..byte_pos + ch.len_utf8()].to_string();
            }
        }
    }
    joined
}

pub fn prompt_claims(prompt_path: &str, content: &str) -> Vec<String> {
    if content.is_empty() {
        return Vec::new();
    }
    static LINK_RE: OnceLock<Regex> = OnceLock::new();
    static SCHEME_RE: OnceLock<Regex> = OnceLock::new();
    static TOKEN_RE: OnceLock<Regex> = OnceLock::new();
    let link_re = LINK_RE.get_or_init(|| Regex::new(r"\]\(([^)\s]+)\)").expect("valid regex"));
    let scheme_re =
        SCHEME_RE.get_or_init(|| Regex::new(r"(?i)^[a-z][a-z0-9+.-]*:").expect("valid regex"));
    let token_re =
        TOKEN_RE.get_or_init(|| Regex::new(r"[A-Za-z0-9_@+~./-]+").expect("valid regex"));

    let folder = posix_dirname(prompt_path);
    let head = if content.len() > PROMPT_CLAIMS_HEAD_LIMIT {
        String::from_utf8_lossy(&content.as_bytes()[..PROMPT_CLAIMS_HEAD_LIMIT]).into_owned()
    } else {
        content.to_string()
    };
    let sentence = opening_sentence(&head);
    let mut claims: BTreeSet<String> = BTreeSet::new();

    let stripped = link_re
        .replace_all(&sentence, |cap: &regex::Captures| {
            let target = &cap[1];
            let file = target.split('#').next().unwrap_or("");
            if !file.is_empty() && !scheme_re.is_match(file) {
                let resolved = join_posix(folder, file);
                if is_canonical_repo_path(&resolved) && !resolved.ends_with(".prompt.md") {
                    claims.insert(resolved);
                }
            }
            "]".to_string()
        })
        .into_owned();

    for m in token_re.find_iter(&stripped) {
        let run = m.as_str().trim_end_matches('.');
        if run.contains('/') || run.contains('.') {
            let candidate = if run.starts_with("./") || run.starts_with("../") {
                join_posix(folder, run)
            } else {
                run.to_string()
            };
            if is_canonical_repo_path(&candidate) && !candidate.ends_with(".prompt.md") {
                claims.insert(candidate);
            }
        }
    }
    claims.into_iter().collect()
}

pub fn is_test_owned_path(path: &str) -> bool {
    is_canonical_repo_path(path)
        && !path.ends_with(".prompt.md")
        && pdd_infra::test_paths::is_test_owned_path_match(path)
}

pub fn is_test_prompt_path(path: &str) -> bool {
    is_canonical_repo_path(path)
        && path.ends_with(".prompt.md")
        && pdd_infra::test_paths::is_test_prompt_path_match(path)
}

fn parse_binding_table(bindings: &ReadContent) -> Option<HashMap<String, Vec<String>>> {
    match bindings {
        ReadContent::Absent => Some(HashMap::new()),
        ReadContent::Unreadable => None,
        ReadContent::Text(bytes) => {
            let text = String::from_utf8_lossy(bytes);
            let doc: Value = serde_json::from_str(&text).ok()?;
            let obj = doc.as_object()?;
            if obj.get("schema_version").and_then(Value::as_str) != Some("pdd.bindings.v1") {
                return None;
            }
            let modules = obj.get("modules").and_then(Value::as_array)?;
            let mut table: HashMap<String, Vec<String>> = HashMap::new();
            for item in modules {
                let Some(m_obj) = item.as_object() else {
                    continue;
                };
                let Some(module_path) = m_obj.get("module").and_then(Value::as_str) else {
                    continue;
                };
                let entry = table.entry(module_path.to_string()).or_default();
                if let Some(prompt_path) = m_obj.get("prompt").and_then(Value::as_str) {
                    entry.push(prompt_path.to_string());
                }
            }
            Some(table)
        }
    }
}

fn file_ext(path: &str) -> &str {
    let base = posix_basename(path);
    match base.rfind('.') {
        Some(idx) if idx > 0 && idx + 1 < base.len() => &base[idx..],
        _ => "",
    }
}

fn parent_dir_name(path: &str) -> &str {
    let dir = posix_dirname(path);
    if dir == "." {
        ""
    } else {
        posix_basename(dir)
    }
}

fn is_excluded_advisory_path(path: &str) -> bool {
    static NON_CODE_DIR: OnceLock<Regex> = OnceLock::new();
    static FIXTURE_DIR: OnceLock<Regex> = OnceLock::new();
    static DOTFILE: OnceLock<Regex> = OnceLock::new();
    static CONFIG_FILE: OnceLock<Regex> = OnceLock::new();
    static NON_CODE_EXT: OnceLock<Regex> = OnceLock::new();

    if !is_canonical_repo_path(path)
        || is_test_owned_path(path)
        || path.to_ascii_lowercase().ends_with(".prompt.md")
    {
        return true;
    }
    let ncd = NON_CODE_DIR
        .get_or_init(|| Regex::new(r"(?i)^(?:user_stories|docs?|\.github)/").expect("valid regex"));
    let fxd = FIXTURE_DIR
        .get_or_init(|| Regex::new(r"(?i)(?:^|/)(?:fixtures|examples)/").expect("valid regex"));
    let dot = DOTFILE.get_or_init(|| Regex::new(r"(?:^|/)\.[^/]+$").expect("valid regex"));
    let cfg = CONFIG_FILE.get_or_init(|| {
        Regex::new(r"(?i)(?:^|/)(?:package(?:-lock)?\.json|pdd(?:-bindings)?\.json|tsconfig[^/]*\.json|jsconfig\.json|Makefile|GNUmakefile|Dockerfile|Containerfile|Procfile|Justfile|Vagrantfile|Rakefile|Gemfile)$").expect("valid regex")
    });
    let ext = NON_CODE_EXT.get_or_init(|| {
        Regex::new(r"(?i)\.(?:mdx?|rst|txt|json|jsonl|ndjson|ya?ml|toml|ini|cfg|conf|lock|csv|tsv|xml|svg|png|jpe?g|gif|webp|ico|pdf|woff2?)$").expect("valid regex")
    });
    ncd.is_match(path)
        || fxd.is_match(path)
        || dot.is_match(path)
        || cfg.is_match(path)
        || ext.is_match(path)
}

fn is_eligible_prompt_path(path: &str) -> bool {
    static FIXTURE_DIR: OnceLock<Regex> = OnceLock::new();
    let fxd = FIXTURE_DIR
        .get_or_init(|| Regex::new(r"(?i)(?:^|/)(?:fixtures|examples)/").expect("valid regex"));
    if !is_canonical_repo_path(path) || !path.ends_with(".prompt.md") || fxd.is_match(path) {
        return false;
    }
    let stripped = &path[..path.len() - ".prompt.md".len()];
    is_canonical_repo_path(stripped) && !is_test_owned_path(stripped)
}

struct AdvisoryMatcher {
    all_canonical: HashSet<String>,
    code_by_no_ext: HashMap<String, Vec<String>>,
    code_by_base: HashMap<String, Vec<String>>,
    code_by_parent_base: HashMap<String, Vec<String>>,
    code_by_stem: HashMap<String, Vec<String>>,
    code_by_parent_stem: HashMap<String, Vec<String>>,
    prompt_by_exact_rel: HashMap<String, Vec<String>>,
    prompt_by_extless_rel: HashMap<String, Vec<String>>,
    prompt_by_base: HashMap<String, Vec<String>>,
    prompt_by_parent_base: HashMap<String, Vec<String>>,
    prompt_by_stem: HashMap<String, Vec<String>>,
    prompt_by_parent_stem: HashMap<String, Vec<String>>,
}

impl AdvisoryMatcher {
    fn build(prompt_paths: &[String], pool_paths: &[String]) -> Self {
        let valid_prompts: BTreeSet<String> = prompt_paths
            .iter()
            .filter(|p| is_eligible_prompt_path(p))
            .cloned()
            .collect();
        let all_canonical: HashSet<String> = pool_paths
            .iter()
            .filter(|p| is_canonical_repo_path(p))
            .cloned()
            .collect();
        let code_files: BTreeSet<String> = pool_paths
            .iter()
            .filter(|p| !is_excluded_advisory_path(p) && !file_ext(p).is_empty())
            .cloned()
            .collect();

        let mut m = Self {
            all_canonical,
            code_by_no_ext: HashMap::new(),
            code_by_base: HashMap::new(),
            code_by_parent_base: HashMap::new(),
            code_by_stem: HashMap::new(),
            code_by_parent_stem: HashMap::new(),
            prompt_by_exact_rel: HashMap::new(),
            prompt_by_extless_rel: HashMap::new(),
            prompt_by_base: HashMap::new(),
            prompt_by_parent_base: HashMap::new(),
            prompt_by_stem: HashMap::new(),
            prompt_by_parent_stem: HashMap::new(),
        };

        for file in code_files {
            let base = posix_basename(&file).to_string();
            let ext = file_ext(&file);
            let stem = base[..base.len() - ext.len()].to_string();
            let no_ext = file[..file.len() - ext.len()].to_string();
            let parent = parent_dir_name(&file);
            m.code_by_no_ext
                .entry(no_ext)
                .or_default()
                .push(file.clone());
            m.code_by_base
                .entry(base.clone())
                .or_default()
                .push(file.clone());
            m.code_by_stem
                .entry(stem.clone())
                .or_default()
                .push(file.clone());
            if !parent.is_empty() {
                m.code_by_parent_base
                    .entry(format!("{parent}/{base}"))
                    .or_default()
                    .push(file.clone());
                m.code_by_parent_stem
                    .entry(format!("{parent}/{stem}"))
                    .or_default()
                    .push(file);
            }
        }

        for prompt in valid_prompts {
            let trimmed = &prompt[..prompt.len() - ".prompt.md".len()];
            let rel = trimmed
                .strip_prefix("prompts/modules/")
                .or_else(|| trimmed.strip_prefix("prompts/"))
                .unwrap_or(trimmed);
            let base = posix_basename(rel).to_string();
            let ext = file_ext(rel);
            let parent = parent_dir_name(rel);
            if !ext.is_empty() || rel.contains('/') {
                m.prompt_by_exact_rel
                    .entry(rel.to_string())
                    .or_default()
                    .push(prompt.clone());
            }
            if ext.is_empty() {
                m.prompt_by_extless_rel
                    .entry(rel.to_string())
                    .or_default()
                    .push(prompt.clone());
            } else {
                m.prompt_by_base
                    .entry(base.clone())
                    .or_default()
                    .push(prompt.clone());
                if !parent.is_empty() {
                    m.prompt_by_parent_base
                        .entry(format!("{parent}/{base}"))
                        .or_default()
                        .push(prompt.clone());
                }
            }
            m.prompt_by_stem
                .entry(base.clone())
                .or_default()
                .push(prompt.clone());
            if !parent.is_empty() {
                m.prompt_by_parent_stem
                    .entry(format!("{parent}/{base}"))
                    .or_default()
                    .push(prompt);
            }
        }
        m
    }

    fn match_path(&self, path: &str) -> Option<(&'static str, Vec<String>)> {
        if is_excluded_advisory_path(path) {
            return None;
        }
        if let Some(exact) = self.prompt_by_exact_rel.get(path) {
            if !exact.is_empty() {
                return Some(("path", exact.clone()));
            }
        }
        let ext = file_ext(path);
        if ext.is_empty() {
            return None;
        }
        let no_ext = &path[..path.len() - ext.len()];
        if let Some(extless) = self.prompt_by_extless_rel.get(no_ext) {
            if !extless.is_empty()
                && !self.all_canonical.contains(no_ext)
                && self
                    .code_by_no_ext
                    .get(no_ext)
                    .is_some_and(|v| v.len() == 1)
            {
                return Some(("path", extless.clone()));
            }
        }
        let base = posix_basename(path);
        let stem = &base[..base.len() - ext.len()];
        let parent = parent_dir_name(path);
        if let Some(by_base) = self.prompt_by_base.get(base) {
            if !by_base.is_empty() {
                if self.code_by_base.get(base).is_some_and(|v| v.len() == 1) && by_base.len() == 1 {
                    return Some(("file name", by_base.clone()));
                }
                if !parent.is_empty() {
                    let key = format!("{parent}/{base}");
                    if self
                        .code_by_parent_base
                        .get(&key)
                        .is_some_and(|v| v.len() == 1)
                    {
                        if let Some(pb) = self.prompt_by_parent_base.get(&key) {
                            if pb.len() == 1 {
                                return Some(("file name", pb.clone()));
                            }
                        }
                    }
                }
            }
        }
        if let Some(by_stem) = self.prompt_by_stem.get(stem) {
            if !by_stem.is_empty() {
                if self.code_by_stem.get(stem).is_some_and(|v| v.len() == 1) && by_stem.len() == 1 {
                    return Some(("file name", by_stem.clone()));
                }
                if !parent.is_empty() {
                    let key = format!("{parent}/{stem}");
                    if self
                        .code_by_parent_stem
                        .get(&key)
                        .is_some_and(|v| v.len() == 1)
                    {
                        if let Some(ps) = self.prompt_by_parent_stem.get(&key) {
                            if ps.len() == 1 {
                                return Some(("file name", ps.clone()));
                            }
                        }
                    }
                }
            }
        }
        None
    }
}

pub fn resolve_owners(
    paths: &[String],
    all_paths: &[String],
    bindings: &ReadContent,
    heads: &HashMap<String, ReadContent>,
    prompts: &[(String, ReadContent)],
) -> OwnerReport {
    let table = parse_binding_table(bindings);
    let visible: HashSet<&str> = prompts.iter().map(|(p, _)| p.as_str()).collect();
    let whole: HashMap<&str, Option<&[u8]>> = prompts
        .iter()
        .map(|(p, c)| {
            let bytes = match c {
                ReadContent::Text(b) => Some(b.as_slice()),
                _ => None,
            };
            (p.as_str(), bytes)
        })
        .collect();
    let mut claims_cache: Option<Vec<(&str, HashSet<String>)>> = None;
    let mut advisory_cache: Option<Option<AdvisoryMatcher>> = None;
    let mut prompt_hash_cache: HashMap<&str, (String, String)> = HashMap::new();

    let mut seen_paths = HashSet::new();
    let mut files = Vec::new();
    for path in paths {
        if !seen_paths.insert(path.clone()) {
            continue;
        }
        let bound = table.as_ref().and_then(|t| t.get(path));
        let head = heads.get(path).unwrap_or(&ReadContent::Absent);
        let head_entries = match head {
            ReadContent::Text(b) => header_entries_bytes(b),
            _ => Vec::new(),
        };

        let mut owners = Vec::new();
        let mut seen_owners = HashSet::new();
        if let Some(b_owners) = bound {
            for o in b_owners {
                if seen_owners.insert(o.clone()) {
                    owners.push(o.clone());
                }
            }
        }
        for entry in &head_entries {
            if seen_owners.insert(entry.prompt.clone()) {
                owners.push(entry.prompt.clone());
            }
        }

        let mut notes = Vec::new();
        let missing: Vec<&String> = owners
            .iter()
            .filter(|p| !visible.contains(p.as_str()))
            .collect();

        if owners.is_empty()
            && bound.is_none()
            && !matches!(head, ReadContent::Unreadable)
            && table.is_some()
        {
            let claims = claims_cache.get_or_insert_with(|| {
                prompts
                    .iter()
                    .map(|(p, c)| {
                        let set = match c {
                            ReadContent::Text(b) => prompt_claims(p, &String::from_utf8_lossy(b))
                                .into_iter()
                                .collect(),
                            _ => HashSet::new(),
                        };
                        (p.as_str(), set)
                    })
                    .collect()
            });
            let mut prose: Vec<&str> = claims
                .iter()
                .filter(|(_, set)| set.contains(path))
                .map(|(p, _)| *p)
                .collect();
            prose.sort_unstable();
            if !prose.is_empty() {
                notes.push(format!(
                    "named only in the opening sentence of {}; add a // Prompt: header or a pdd-bindings.json entry",
                    prose.join(", ")
                ));
            } else {
                let advisory_matcher = advisory_cache.get_or_insert_with(|| {
                    let mut pool = Vec::with_capacity(all_paths.len() + paths.len());
                    pool.extend_from_slice(all_paths);
                    pool.extend_from_slice(paths);
                    let prompt_list: Vec<String> = prompts.iter().map(|(p, _)| p.clone()).collect();
                    table
                        .as_ref()
                        .map(|_| AdvisoryMatcher::build(&prompt_list, &pool))
                });
                if let Some(matcher) = advisory_matcher {
                    if let Some((kind, matched_owners)) = matcher.match_path(path) {
                        notes.push(format!(
                            "matched by {} to {}; add a // Prompt: header or a pdd-bindings.json entry",
                            kind,
                            matched_owners.join(", ")
                        ));
                    }
                }
            }
        }

        for prompt in &missing {
            notes.push(format!("names {prompt}, which is not a Git-visible prompt"));
        }
        if owners.is_empty() && table.is_none() {
            notes.push(
                "pdd-bindings.json could not be read, so a binding may be missing".to_string(),
            );
        }
        let bound_nonempty = bound.is_some_and(|b| !b.is_empty());
        if !bound_nonempty && matches!(head, ReadContent::Unreadable) {
            notes.push("the file could not be read, so a header may be missing".to_string());
        }
        if bound.is_some_and(Vec::is_empty) {
            notes.push("pdd-bindings.json declares it with no prompt".to_string());
        }

        let certain = if !owners.is_empty() {
            missing.is_empty()
        } else {
            table.is_some() && !matches!(head, ReadContent::Unreadable)
        };
        let source = if !owners.is_empty() {
            if bound.is_some_and(|b| b.contains(&owners[0])) {
                Some("binding".to_string())
            } else {
                Some("header".to_string())
            }
        } else if bound.is_some() {
            Some("binding".to_string())
        } else {
            None
        };

        let headers = head_entries
            .into_iter()
            .map(|entry| {
                let st = match whole.get(entry.prompt.as_str()).copied().flatten() {
                    None => HeaderHashState {
                        expected: None,
                        state: "unknown".to_string(),
                        legacy: false,
                    },
                    Some(bytes) => {
                        let (expected, raw_sha) = prompt_hash_cache
                            .entry(
                                prompts
                                    .iter()
                                    .find(|(p, _)| p == &entry.prompt)
                                    .map(|(p, _)| p.as_str())
                                    .unwrap_or(""),
                            )
                            .or_insert_with(|| {
                                let text = String::from_utf8_lossy(bytes);
                                (prompt_header_hash(&text), sha256_hex(bytes))
                            });
                        match entry.sha256.as_deref() {
                            None => HeaderHashState {
                                expected: Some(expected.clone()),
                                state: "none".to_string(),
                                legacy: false,
                            },
                            Some(actual) if actual == expected.as_str() => HeaderHashState {
                                expected: Some(expected.clone()),
                                state: "current".to_string(),
                                legacy: false,
                            },
                            Some(actual) if actual == raw_sha.as_str() => HeaderHashState {
                                expected: Some(expected.clone()),
                                state: "current".to_string(),
                                legacy: true,
                            },
                            Some(_) => HeaderHashState {
                                expected: Some(expected.clone()),
                                state: "stale".to_string(),
                                legacy: false,
                            },
                        }
                    }
                };
                HeaderReport {
                    prompt: entry.prompt,
                    sha256: entry.sha256,
                    expected: st.expected,
                    state: st.state,
                    legacy: st.legacy,
                }
            })
            .collect();

        files.push(FileOwnerRow {
            path: path.clone(),
            owner: owners.first().cloned(),
            owners,
            source,
            certain,
            note: notes.join("; "),
            headers,
        });
    }

    OwnerReport {
        schema_version: "pdd.owner.v1",
        files,
    }
}

struct OwnerContext {
    visible: Vec<String>,
    visible_set: HashSet<String>,
    root: PathBuf,
    bindings: ReadContent,
    table: Option<HashMap<String, Vec<String>>>,
    prompts: Vec<(String, ReadContent)>,
    prompt_map: HashMap<String, ReadContent>,
}

struct ExplicitOwners {
    path: String,
    prompts: Vec<String>,
    source: Option<&'static str>,
    headers: Vec<HeaderEntry>,
}

impl OwnerContext {
    fn read_head(&self, rel_path: &str, limit: usize) -> ReadContent {
        match read_regular_bytes(&self.root, rel_path, limit, true) {
            ReadStatus::Ok(bytes) => ReadContent::Text(bytes),
            ReadStatus::Missing => ReadContent::Absent,
            ReadStatus::Symlink
            | ReadStatus::NonFile
            | ReadStatus::TooLarge
            | ReadStatus::IoError(_) => ReadContent::Unreadable,
        }
    }

    fn read_visible(&self, rel_path: &str, limit: usize) -> ReadContent {
        if !self.visible_set.contains(rel_path) {
            return ReadContent::Absent;
        }
        self.read_head(rel_path, limit)
    }

    fn load_with_prompt_filter(
        root: &Path,
        explicit_files: Option<Vec<String>>,
        prompt_filter: Option<&HashSet<&str>>,
    ) -> Self {
        let visible = explicit_files.unwrap_or_else(|| git_files(root).unwrap_or_default());
        let visible_set: HashSet<String> = visible.iter().cloned().collect();
        let mut ctx = Self {
            visible,
            visible_set,
            root: root.to_path_buf(),
            bindings: ReadContent::Absent,
            table: None,
            prompts: Vec::new(),
            prompt_map: HashMap::new(),
        };

        let raw_bindings = ctx.read_visible("pdd-bindings.json", PROMPT_BINDINGS_LIMIT + 1);
        ctx.bindings = match raw_bindings {
            ReadContent::Text(bytes) if bytes.len() > PROMPT_BINDINGS_LIMIT => {
                ReadContent::Unreadable
            }
            other => other,
        };
        ctx.table = parse_binding_table(&ctx.bindings);

        let prompt_paths: Vec<String> = ctx
            .visible
            .iter()
            .filter(|p| {
                p.ends_with(".prompt.md") && prompt_filter.is_none_or(|f| f.contains(p.as_str()))
            })
            .cloned()
            .collect();
        for p in prompt_paths {
            let content = match ctx.read_visible(&p, WHOLE_LIMIT + 1) {
                ReadContent::Text(bytes) if bytes.len() > WHOLE_LIMIT => ReadContent::Unreadable,
                other => other,
            };
            ctx.prompt_map.insert(p.clone(), content.clone());
            ctx.prompts.push((p, content));
        }
        ctx
    }

    fn load(root: &Path, explicit_files: Option<Vec<String>>) -> Self {
        Self::load_with_prompt_filter(root, explicit_files, None)
    }

    fn resolve_paths(&self, paths: &[String], visible_only: bool) -> OwnerReport {
        let heads: HashMap<String, ReadContent> = paths
            .iter()
            .map(|p| {
                let c = if visible_only {
                    match self.read_visible(p, HEAD_LIMIT + 1) {
                        ReadContent::Text(b) => ReadContent::Text(b),
                        _ => ReadContent::Absent,
                    }
                } else {
                    self.read_head(p, HEAD_LIMIT + 1)
                };
                (p.clone(), c)
            })
            .collect();
        resolve_owners(paths, &self.visible, &self.bindings, &heads, &self.prompts)
    }

    fn resolve_explicit_owners_only(
        &self,
        paths: &[String],
        visible_only: bool,
    ) -> Vec<ExplicitOwners> {
        let mut seen_paths = HashSet::new();
        let mut out = Vec::with_capacity(paths.len());
        for path in paths {
            if !seen_paths.insert(path.as_str()) {
                continue;
            }
            let bound = self.table.as_ref().and_then(|t| t.get(path));
            let head = if visible_only {
                match self.read_visible(path, HEAD_LIMIT + 1) {
                    ReadContent::Text(b) => ReadContent::Text(b),
                    _ => ReadContent::Absent,
                }
            } else {
                self.read_head(path, HEAD_LIMIT + 1)
            };
            let head_entries = match &head {
                ReadContent::Text(b) => header_entries_bytes(b),
                _ => Vec::new(),
            };
            let mut owners = Vec::new();
            let mut seen_owners = HashSet::new();
            if let Some(b_owners) = bound {
                for o in b_owners {
                    if seen_owners.insert(o.clone()) {
                        owners.push(o.clone());
                    }
                }
            }
            for entry in &head_entries {
                if seen_owners.insert(entry.prompt.clone()) {
                    owners.push(entry.prompt.clone());
                }
            }
            let source = if !owners.is_empty() {
                if bound.is_some_and(|b| b.contains(&owners[0])) {
                    Some("binding")
                } else {
                    Some("header")
                }
            } else if bound.is_some() {
                Some("binding")
            } else {
                None
            };
            out.push(ExplicitOwners {
                path: path.clone(),
                prompts: owners,
                source,
                headers: head_entries,
            });
        }
        out
    }

    fn collect_prompt_test_claims(
        &self,
        queried_prompts: &[String],
        skip_targets: &HashSet<String>,
        include_prose: bool,
    ) -> BTreeMap<String, Vec<TestPromptClaim>> {
        let mut claims_by_prompt = BTreeMap::new();
        if queried_prompts.is_empty() {
            return claims_by_prompt;
        }
        let mut extra: BTreeSet<String> = BTreeSet::new();
        let mut prose_by_prompt: HashMap<String, HashSet<String>> = HashMap::new();
        if include_prose {
            for prompt_path in queried_prompts {
                let mut prose_set = HashSet::new();
                if let Some(ReadContent::Text(bytes)) = self.prompt_map.get(prompt_path) {
                    for claim in prompt_claims(prompt_path, &String::from_utf8_lossy(bytes)) {
                        if is_test_owned_path(&claim) {
                            extra.insert(claim.clone());
                            prose_set.insert(claim);
                        }
                    }
                }
                prose_by_prompt.insert(prompt_path.clone(), prose_set);
            }
        }
        if let Some(ref tbl) = self.table {
            for (module, owners) in tbl {
                if is_test_owned_path(module) && owners.iter().any(|o| queried_prompts.contains(o))
                {
                    extra.insert(module.clone());
                }
            }
        }
        let mut test_candidates: BTreeSet<String> = self
            .visible
            .iter()
            .filter(|p| is_test_owned_path(p))
            .cloned()
            .collect();
        test_candidates.extend(extra);
        let candidates: Vec<String> = test_candidates
            .into_iter()
            .filter(|p| !skip_targets.contains(p))
            .collect();
        if candidates.is_empty() {
            return claims_by_prompt;
        }
        let checked = self.resolve_explicit_owners_only(&candidates, true);
        for prompt_path in queried_prompts {
            let prose_set = prose_by_prompt.get(prompt_path);
            let claimed: Vec<TestPromptClaim> = checked
                .iter()
                .filter_map(|row| {
                    let source = if let Some(header) = row
                        .headers
                        .iter()
                        .find(|header| &header.prompt == prompt_path)
                    {
                        TestPromptClaimSource::Header(header.line)
                    } else if row.prompts.contains(prompt_path) {
                        TestPromptClaimSource::Binding
                    } else if prose_set.is_some_and(|paths| paths.contains(&row.path)) {
                        TestPromptClaimSource::Prose
                    } else {
                        return None;
                    };
                    Some(TestPromptClaim {
                        test_path: row.path.clone(),
                        source,
                    })
                })
                .collect();
            if !claimed.is_empty() {
                claims_by_prompt.insert(prompt_path.clone(), claimed);
            }
        }
        claims_by_prompt
    }
}

pub fn find_owners(
    root: &Path,
    paths: &[String],
    explicit_files: Option<Vec<String>>,
) -> OwnerReport {
    let ctx = OwnerContext::load(root, explicit_files);
    ctx.resolve_paths(paths, false)
}

pub(crate) fn explicit_code_owners(
    root: &Path,
    visible: &[String],
    candidates: &[String],
) -> impl Iterator<Item = (String, Vec<String>)> {
    let no_prompts = HashSet::new();
    let ctx =
        OwnerContext::load_with_prompt_filter(root, Some(visible.to_vec()), Some(&no_prompts));
    ctx.resolve_explicit_owners_only(candidates, true)
        .into_iter()
        .filter(|row| !row.prompts.is_empty())
        .map(|row| (row.path, row.prompts))
}

pub fn find_test_prompt_violations(
    root: &Path,
    prompt_paths: &[String],
    check_paths: &[String],
    include_prose: bool,
) -> TestPromptCheckResult {
    find_test_prompt_violations_with_files(root, prompt_paths, check_paths, include_prose, None)
}

pub fn find_test_prompt_violations_with_files(
    root: &Path,
    prompt_paths: &[String],
    check_paths: &[String],
    include_prose: bool,
    explicit_files: Option<Vec<String>>,
) -> TestPromptCheckResult {
    let checked_prompts: Vec<String> = prompt_paths
        .iter()
        .filter(|p| is_canonical_repo_path(p) && p.ends_with(".prompt.md"))
        .cloned()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let checked_tests: Vec<String> = check_paths
        .iter()
        .filter(|p| is_canonical_repo_path(p) && is_test_owned_path(p))
        .cloned()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();

    let mut violations = Vec::new();
    let mut reported_targets = HashSet::new();

    for prompt in &checked_prompts {
        if is_test_prompt_path(prompt) {
            violations.push(TestPromptViolation {
                kind: "test-prompt-path".to_string(),
                prompt: prompt.clone(),
                targets: Vec::new(),
                claims: Vec::new(),
                message: format!(
                    "Error: misplaced test prompt: {prompt}. Prompts own production modules, not test files; delete {prompt} and keep tests in test/."
                ),
            });
        }
    }

    let ordinary_prompts: Vec<String> = checked_prompts
        .iter()
        .filter(|p| !is_test_prompt_path(p))
        .cloned()
        .collect();
    if checked_prompts.is_empty() && checked_tests.is_empty() {
        return TestPromptCheckResult {
            ok: violations.is_empty(),
            violations,
        };
    }

    let prompt_filter_set: HashSet<&str> = if include_prose {
        ordinary_prompts.iter().map(String::as_str).collect()
    } else {
        HashSet::new()
    };
    let ctx = OwnerContext::load_with_prompt_filter(root, explicit_files, Some(&prompt_filter_set));
    if !checked_tests.is_empty() {
        let resolved = ctx.resolve_explicit_owners_only(&checked_tests, true);
        for ExplicitOwners {
            path: row_path,
            prompts: row_owners,
            source: row_source,
            ..
        } in resolved
        {
            let source = row_source.unwrap_or("");
            if row_owners.is_empty() || (source != "binding" && source != "header") {
                continue;
            }
            reported_targets.insert(row_path.clone());
            let test_owners: Vec<&String> = row_owners
                .iter()
                .filter(|o| is_test_prompt_path(o))
                .collect();
            let prod_owners: Vec<&String> = row_owners
                .iter()
                .filter(|o| !is_test_prompt_path(o))
                .collect();
            for owner in test_owners {
                violations.push(TestPromptViolation {
                    kind: "test-file-owned".to_string(),
                    prompt: owner.clone(),
                    targets: vec![row_path.clone()],
                    claims: Vec::new(),
                    message: format!(
                        "Error: misplaced test prompt: {} is claimed by {} ({}). Prompts own production modules, not test files; delete {} and keep tests in test/.",
                        row_path, owner, source, owner
                    ),
                });
            }
            if !prod_owners.is_empty() {
                let joined: Vec<&str> = prod_owners.iter().map(|s| s.as_str()).collect();
                violations.push(TestPromptViolation {
                    kind: "test-file-owned".to_string(),
                    prompt: prod_owners[0].clone(),
                    targets: vec![row_path.clone()],
                    claims: Vec::new(),
                    message: format!(
                        "Error: misplaced prompt owner: {} is claimed by {} ({}). Prompts own production modules, not test files; remove test ownership before continuing.",
                        row_path,
                        joined.join(", "),
                        source
                    ),
                });
            }
        }
    }

    let mut claims =
        ctx.collect_prompt_test_claims(&checked_prompts, &reported_targets, include_prose);
    for violation in &mut violations {
        if violation.kind == "test-prompt-path" {
            violation.claims = claims.remove(&violation.prompt).unwrap_or_default();
        }
    }
    for (prompt_path, claimed) in claims {
        let targets: Vec<String> = claimed
            .iter()
            .map(|claim| claim.test_path.clone())
            .collect();
        violations.push(TestPromptViolation {
            kind: "test-file-claim".to_string(),
            prompt: prompt_path.clone(),
            message: format!(
                "Error: misplaced prompt owner: {} claims {}. Prompts own production modules, not test files; remove test ownership before continuing.",
                prompt_path,
                targets.join(", ")
            ),
            targets,
            claims: claimed,
        });
    }

    TestPromptCheckResult {
        ok: violations.is_empty(),
        violations,
    }
}

pub fn format_owner_text(report: &OwnerReport) -> String {
    let mut out = String::new();
    for row in &report.files {
        let doubt = if row.certain {
            ""
        } else {
            "not certain: treat as owned"
        };
        let line = if !row.owners.is_empty() {
            let mut tags = Vec::new();
            if let Some(ref src) = row.source {
                tags.push(src.as_str());
            }
            if !doubt.is_empty() {
                tags.push(doubt);
            }
            format!(
                "{}: {} ({})",
                row.path,
                row.owners.join(", "),
                tags.join(", ")
            )
        } else if !doubt.is_empty() {
            format!("{}: no owner ({doubt})", row.path)
        } else {
            format!("{}: no owner", row.path)
        };
        let mut lines = vec![line];
        if !row.note.is_empty() {
            lines.push(row.note.clone());
        }
        for hdr in &row.headers {
            if hdr.state == "stale" {
                lines.push(format!(
                    "{} header hash is stale ({}); current is {}",
                    hdr.prompt,
                    hdr.sha256.as_deref().unwrap_or(""),
                    hdr.expected.as_deref().unwrap_or("")
                ));
            } else if hdr.legacy {
                lines.push(format!(
                    "{} header uses the whole-file hash; current is {}",
                    hdr.prompt,
                    hdr.expected.as_deref().unwrap_or("")
                ));
            }
        }
        for (idx, text) in lines.into_iter().enumerate() {
            if idx > 0 {
                out.push_str("  ");
            }
            out.push_str(&text);
            out.push('\n');
        }
    }
    out
}

pub fn run_owner(cwd: &Path, paths: &[String], json: bool) -> i32 {
    let Some(root) = git_root(cwd) else {
        write_stderr_safe("pdd owner needs a Git repository.\nFix: run it inside your project, or run `git init`.\n");
        return 2;
    };
    let base = fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf());
    let mut named = Vec::with_capacity(paths.len());
    for typed in paths {
        let candidate = base.join(typed);
        let rel = normalize_candidate_rel(&root, &candidate);
        match rel {
            Some(r) if is_canonical_repo_path(&r) => named.push(r),
            _ => {
                write_stderr_safe(&format!(
                    "{typed} is not a file path inside this repository.\n"
                ));
                return 2;
            }
        }
    }

    let ctx = OwnerContext::load(&root, None);
    let result = ctx.resolve_paths(&named, false);

    let mut errors = Vec::new();
    let mut warnings = Vec::new();
    let mut warned_targets = HashSet::new();
    let mut reported_test_prompts = HashSet::new();

    let mut unique_named = Vec::new();
    let mut seen_named = HashSet::new();
    for p in &named {
        if seen_named.insert(p.clone()) {
            unique_named.push(p.clone());
        }
    }

    for p in &unique_named {
        if is_test_prompt_path(p) {
            reported_test_prompts.insert(p.clone());
            errors.push(format!(
                "Error: misplaced test prompt: {p}. Prompts own production modules, not test files; delete {p} and keep tests in test/."
            ));
        }
    }

    for row in &result.files {
        let test_owners: Vec<&String> = row
            .owners
            .iter()
            .filter(|o| is_test_prompt_path(o))
            .collect();
        let prod_owners: Vec<&String> = row
            .owners
            .iter()
            .filter(|o| !is_test_prompt_path(o))
            .collect();
        let src = row.source.as_deref().unwrap_or("");
        if !test_owners.is_empty() {
            warned_targets.insert(row.path.clone());
            for owner in test_owners {
                if !reported_test_prompts.contains(owner) {
                    errors.push(format!(
                        "Error: misplaced test prompt: {} is claimed by {} ({}). Prompts own production modules, not test files; delete {} and keep tests in test/.",
                        row.path, owner, src, owner
                    ));
                }
            }
        }
        if !prod_owners.is_empty() && is_test_owned_path(&row.path) {
            warned_targets.insert(row.path.clone());
            let joined: Vec<&str> = prod_owners.iter().map(|s| s.as_str()).collect();
            warnings.push(format!(
                "Warning: misplaced prompt owner: {} is claimed by {} ({}). Prompts own production modules, not test files.",
                row.path,
                joined.join(", "),
                src
            ));
        }
    }

    let queried_prompts: Vec<String> = unique_named
        .iter()
        .filter(|p| p.ends_with(".prompt.md") && !is_test_prompt_path(p))
        .cloned()
        .collect();
    for (prompt_path, claimed) in
        ctx.collect_prompt_test_claims(&queried_prompts, &warned_targets, true)
    {
        warnings.push(format!(
            "Warning: misplaced prompt owner: {} claims {}. Prompts own production modules, not test files.",
            prompt_path,
            claimed.iter().map(TestPromptClaim::test_path).collect::<Vec<_>>().join(", ")
        ));
    }

    for err in &errors {
        write_stderr_safe(&format!("{err}\n"));
    }
    for warn in &warnings {
        write_stderr_safe(&format!("{warn}\n"));
    }

    let exit_code = if errors.is_empty() { 0 } else { 1 };
    let output = if json {
        format!(
            "{}\n",
            serde_json::to_string(&result).unwrap_or_else(|_| "{}".to_string())
        )
    } else {
        format_owner_text(&result)
    };
    let _ = write_stdout_epipe_safe(&output);
    exit_code
}

pub fn normalize_candidate_rel(root: &Path, candidate: &Path) -> Option<String> {
    let mut normalized = PathBuf::new();
    for comp in candidate.components() {
        match comp {
            std::path::Component::ParentDir => {
                normalized.pop();
            }
            std::path::Component::CurDir => {}
            other => normalized.push(other.as_os_str()),
        }
    }
    rel_posix(root, &normalized)
}

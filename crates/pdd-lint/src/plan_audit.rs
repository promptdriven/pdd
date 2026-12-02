use pdd_core::markdown::{
    clean, csv, find_section_lines, has_prompt_filename_stem, is_ident_char, is_separator_row,
    normalize_repo_path, resolve_plan_relative_prompt, scan_markdown_links_linear,
    strip_markdown_link_targets_linear, strip_urls_linear, table_cells, PROMPT_PATH_COLS,
};
use regex::Regex;
use serde_json::Value;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::OnceLock;

const NON_OP_EXTENSIONS: &[&str] = &[
    "md",
    "mdx",
    "json",
    "jsonc",
    "jsonl",
    "mjs",
    "cjs",
    "js",
    "jsx",
    "ts",
    "tsx",
    "mts",
    "cts",
    "py",
    "pyi",
    "go",
    "rs",
    "rb",
    "java",
    "kt",
    "cs",
    "swift",
    "php",
    "lua",
    "sh",
    "bash",
    "zsh",
    "sql",
    "ddl",
    "db",
    "sqlite",
    "sqlite3",
    "yaml",
    "yml",
    "toml",
    "ini",
    "cfg",
    "conf",
    "env",
    "xml",
    "xsd",
    "html",
    "htm",
    "css",
    "scss",
    "svg",
    "png",
    "jpg",
    "jpeg",
    "gif",
    "webp",
    "ico",
    "pdf",
    "csv",
    "tsv",
    "txt",
    "rst",
    "log",
    "lock",
    "proto",
    "graphql",
    "gql",
    "prisma",
    "prompt",
    "test",
    "spec",
    "com",
    "org",
    "net",
    "io",
    "dev",
    "app",
    "ai",
    "gov",
    "edu",
    "local",
    "localhost",
    "example",
    "invalid",
];

const BOUNDARY_FROM_COLS: &[&str] = &["from", "consumer"];
const BOUNDARY_TO_COLS: &[&str] = &["to", "provider"];
const BOUNDARY_OP_COLS: &[&str] = &[
    "what crosses",
    "operations",
    "operation",
    "ops",
    "interface",
    "boundary",
    "contract",
];
const MAP_PART_COLS: &[&str] = &["part", "service", "app", "component", "module"];
const MAP_FOLDER_COLS: &[&str] = &["folder", "path", "dir", "directory", "root"];

fn example_dir_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)(?:^|/)examples(?:/|$)").expect("valid regex"))
}

fn simple_id_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[a-z][a-zA-Z0-9_-]*$").expect("valid regex"))
}

fn version_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)^v?\d+$").expect("valid regex"))
}

#[derive(Debug, Clone)]
pub struct PlanPart {
    part: String,
    folder: String,
}

impl PlanPart {
    pub fn new(part: impl Into<String>, folder: impl Into<String>) -> Self {
        Self {
            part: part.into(),
            folder: folder.into(),
        }
    }

    pub fn part(&self) -> &str {
        &self.part
    }

    pub fn folder(&self) -> &str {
        &self.folder
    }
}

#[derive(Debug, Clone)]
pub struct PlanPromptRef {
    path: String,
    part: String,
    line: usize,
}

impl PlanPromptRef {
    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn part(&self) -> &str {
        &self.part
    }

    pub fn line(&self) -> usize {
        self.line
    }
}

#[derive(Debug, Clone)]
pub struct ParsedPlanPrompts {
    has_section: bool,
    prompts: Vec<PlanPromptRef>,
}

impl ParsedPlanPrompts {
    pub fn has_section(&self) -> bool {
        self.has_section
    }

    pub fn prompts(&self) -> &[PlanPromptRef] {
        &self.prompts
    }
}

#[derive(Debug, Clone)]
pub struct PlanBoundaryOp {
    raw: String,
    explicit_part: String,
    part: String,
    target: String,
    op: String,
    short_name: String,
    from: String,
    to: String,
    line: usize,
}

impl PlanBoundaryOp {
    pub fn raw(&self) -> &str {
        &self.raw
    }

    pub fn part(&self) -> &str {
        &self.part
    }

    pub fn short_name(&self) -> &str {
        &self.short_name
    }

    pub fn line(&self) -> usize {
        self.line
    }
}

#[derive(Debug, Clone)]
pub struct UnparseableBoundaryTable {
    line: usize,
    headers: Vec<String>,
}

impl UnparseableBoundaryTable {
    pub fn line(&self) -> usize {
        self.line
    }

    pub fn headers(&self) -> &[String] {
        &self.headers
    }
}

#[derive(Debug, Clone)]
pub struct ParsedPlanBoundaries {
    has_section: bool,
    operations: Vec<PlanBoundaryOp>,
    unparseable_tables: Vec<UnparseableBoundaryTable>,
}

impl ParsedPlanBoundaries {
    pub fn has_section(&self) -> bool {
        self.has_section
    }

    pub fn operations(&self) -> &[PlanBoundaryOp] {
        &self.operations
    }

    pub fn unparseable_tables(&self) -> &[UnparseableBoundaryTable] {
        &self.unparseable_tables
    }
}

#[derive(Debug, Clone)]
pub struct PlanAuditFinding {
    file_path: String,
    line: usize,
    order: usize,
    code: String,
    category: String,
    related_prompts: Vec<String>,
    detail: String,
    status_warning: String,
}

impl PlanAuditFinding {
    pub fn file_path(&self) -> &str {
        &self.file_path
    }

    pub fn line(&self) -> usize {
        self.line
    }

    pub fn order(&self) -> usize {
        self.order
    }

    pub fn code(&self) -> &str {
        &self.code
    }

    pub fn category(&self) -> &str {
        &self.category
    }

    pub fn related_prompts(&self) -> &[String] {
        &self.related_prompts
    }

    pub fn detail(&self) -> &str {
        &self.detail
    }

    pub fn status_warning(&self) -> &str {
        &self.status_warning
    }
}

#[derive(Debug, Clone, Default)]
pub struct PlanAuditReport {
    findings: Vec<PlanAuditFinding>,
    warnings: Vec<String>,
}

impl PlanAuditReport {
    pub fn findings(&self) -> &[PlanAuditFinding] {
        &self.findings
    }

    pub fn warnings(&self) -> &[String] {
        &self.warnings
    }
}

struct PartLookups {
    folder_by_part: HashMap<String, String>,
    parts_by_folder_desc: Vec<(String, String)>,
}

impl PartLookups {
    fn folder_for_part(&self, part: &str) -> Option<&str> {
        self.folder_by_part.get(part).map(String::as_str)
    }

    fn build(parts: &[PlanPart]) -> Self {
        let mut folder_by_part = HashMap::new();
        let mut parts_by_folder_desc = Vec::new();
        for p in parts {
            if p.part.is_empty() {
                continue;
            }
            if let Some(folder) = normalize_repo_path(&p.folder) {
                folder_by_part.insert(p.part.clone(), folder.clone());
                parts_by_folder_desc.push((p.part.clone(), folder));
            }
        }
        parts_by_folder_desc.sort_by(|a, b| b.1.len().cmp(&a.1.len()).then_with(|| a.0.cmp(&b.0)));
        Self {
            folder_by_part,
            parts_by_folder_desc,
        }
    }

    fn infer_part(&self, path: &str, hint: &str) -> String {
        for (part, folder) in &self.parts_by_folder_desc {
            if path == folder
                || (path.starts_with(folder.as_str())
                    && path.as_bytes().get(folder.len()) == Some(&b'/'))
            {
                return part.clone();
            }
        }
        hint.to_string()
    }

    fn has_example_folder(&self) -> bool {
        self.folder_by_part
            .values()
            .any(|f| example_dir_re().is_match(f))
    }

    fn unique_folders(&self) -> HashSet<String> {
        self.folder_by_part.values().cloned().collect()
    }

    fn match_heading(&self, text: &str) -> Option<(String, String)> {
        let cleaned = clean(text);
        let raw_first = cleaned.split_whitespace().next().unwrap_or("");
        let unwrapped = unwrap_heading_token(raw_first);
        let first_seg = unwrapped
            .split([':', '(', '—', '–', ','])
            .next()
            .unwrap_or("");
        let first_word = unwrap_heading_token(first_seg);
        if !first_word.is_empty() {
            if let Some(folder) = self.folder_by_part.get(&first_word) {
                return Some((first_word, folder.clone()));
            }
        }
        for (part, folder) in &self.parts_by_folder_desc {
            if contains_folder_path(&cleaned, folder) {
                return Some((part.clone(), folder.clone()));
            }
        }
        None
    }
}

fn unwrap_heading_token(raw: &str) -> String {
    let mut s = raw.trim().to_string();
    for _ in 0..3 {
        let prev = s.clone();
        if let Some(inner) = s.strip_prefix("**").and_then(|v| v.strip_suffix("**")) {
            if !inner.is_empty() && !inner.contains('*') {
                s = inner.trim().to_string();
            }
        }
        if let Some(inner) = s.strip_prefix('`').and_then(|v| v.strip_suffix('`')) {
            if !inner.contains('`') {
                s = inner.trim().to_string();
            }
        }
        while s.ends_with(':') || s.ends_with('—') || s.ends_with('–') || s.ends_with(',') {
            s.pop();
            s = s.trim().to_string();
        }
        if s == prev {
            break;
        }
    }
    s
}

fn is_path_word_char(ch: char) -> bool {
    is_ident_char(ch) || ch == '.'
}

fn contains_folder_path(text: &str, folder: &str) -> bool {
    if folder.is_empty() || folder.len() > text.len() {
        return false;
    }
    let mut from = 0usize;
    while from <= text.len() - folder.len() {
        let Some(rel) = text[from..].find(folder) else {
            return false;
        };
        let idx = from + rel;
        from = idx + 1;
        let after_slice = &text[idx + folder.len()..];
        let after = after_slice.chars().next();
        if after.is_some_and(is_path_word_char) {
            continue;
        }
        if after == Some('/') {
            let after_next = after_slice[1..].chars().next();
            if after_next.is_some_and(is_path_word_char) {
                continue;
            }
        }
        let before = text[..idx].chars().next_back();
        if before.is_some_and(is_path_word_char) {
            continue;
        }
        if before == Some('/') {
            let prefix = &text[..idx];
            let is_dot_slash = prefix.ends_with("./")
                && (idx == 2
                    || prefix[..idx - 2]
                        .chars()
                        .next_back()
                        .is_none_or(|c| !is_path_word_char(c) && c != '/'));
            let is_dot_dot = prefix.ends_with("../")
                && (idx == 3
                    || prefix[..idx - 3]
                        .chars()
                        .next_back()
                        .is_none_or(|c| !is_path_word_char(c) && c != '/'));
            if !is_dot_slash && !is_dot_dot {
                continue;
            }
        }
        return true;
    }
    false
}

fn is_token_delim(ch: char) -> bool {
    matches!(
        ch,
        ' ' | '\t'
            | ','
            | ';'
            | '('
            | ')'
            | '['
            | ']'
            | '{'
            | '}'
            | '"'
            | '\''
            | '`'
            | '<'
            | '>'
            | '|'
    )
}

fn extract_prompt_refs_from_line(line: &str, fallback_folder: &str) -> Vec<String> {
    let mut raw_refs = Vec::new();
    let mut non_link = String::new();
    let mut cursor = 0usize;

    scan_markdown_links_linear(line, |start, end, _label, raw_target| {
        non_link.push_str(&line[cursor..start]);
        non_link.push(' ');
        cursor = end;
        let mut target = raw_target.trim();
        if let Some(inner) = target.strip_prefix('<').and_then(|s| s.strip_suffix('>')) {
            target = inner.trim();
        }
        if let Some(sp) = target.find(char::is_whitespace) {
            target = &target[..sp];
        }
        if target.contains("://")
            || target
                .get(..7)
                .is_some_and(|p| p.eq_ignore_ascii_case("mailto:"))
        {
            return;
        }
        if let Some(hash) = target.find('#') {
            target = &target[..hash];
        }
        if has_prompt_filename_stem(target) {
            raw_refs.push(target.to_string());
        }
    });
    non_link.push_str(&line[cursor..]);

    let text = strip_urls_linear(&non_link);
    let mut tok_start: Option<usize> = None;
    let flush = |start_opt: &mut Option<usize>, end: usize, refs: &mut Vec<String>| {
        let Some(s) = start_opt.take() else { return };
        let mut tok = &text[s..end];
        while !tok.is_empty() && (tok.ends_with('.') || tok.ends_with(':') || tok.ends_with('*')) {
            if tok.ends_with(".prompt.md") {
                break;
            }
            tok = &tok[..tok.len() - 1];
        }
        tok = tok.trim_start_matches('*');
        if let Some(hash) = tok.find('#') {
            tok = &tok[..hash];
        }
        if has_prompt_filename_stem(tok) {
            refs.push(tok.to_string());
        }
    };
    for (idx, ch) in text.char_indices() {
        if is_token_delim(ch) {
            flush(&mut tok_start, idx, &mut raw_refs);
        } else if tok_start.is_none() {
            tok_start = Some(idx);
        }
    }
    flush(&mut tok_start, text.len(), &mut raw_refs);

    let mut normalized = Vec::new();
    for r in raw_refs {
        if let Some(norm) = resolve_plan_relative_prompt(&r, fallback_folder) {
            normalized.push(norm);
        }
    }
    normalized
}

pub fn parse_plan_prompts(plan_text: &str, parts: &[PlanPart]) -> ParsedPlanPrompts {
    static SUB_RE: OnceLock<Regex> = OnceLock::new();
    static BULLET_LEAD_RE: OnceLock<Regex> = OnceLock::new();
    static BOLD_LEAD_RE: OnceLock<Regex> = OnceLock::new();
    let sub_re = SUB_RE.get_or_init(|| Regex::new(r"^#{3,6}[ \t]+(.+)$").expect("valid regex"));
    let bullet_lead_re =
        BULLET_LEAD_RE.get_or_init(|| Regex::new(r"^(?:[-*+]|\d+[.)])\s+").expect("valid regex"));
    let bold_lead_re =
        BOLD_LEAD_RE.get_or_init(|| Regex::new(r"^\*\*([^*\r\n]+)\*\*").expect("valid regex"));

    let Some(sec) = find_section_lines(plan_text, "Prompts", true) else {
        return ParsedPlanPrompts {
            has_section: false,
            prompts: Vec::new(),
        };
    };
    let lookups = PartLookups::build(parts);
    let mut seen_order: Vec<String> = Vec::new();
    let mut seen: HashMap<String, PlanPromptRef> = HashMap::new();
    let mut current_part = String::new();
    let mut current_folder = String::new();
    let mut table_header: Option<Vec<String>> = None;
    let mut part_col: Option<usize> = None;
    let mut prompt_cols: Vec<usize> = Vec::new();

    let mut record = |path: String, hint_part: &str, line: usize| {
        if !seen.contains_key(&path) {
            let inferred = lookups.infer_part(&path, hint_part);
            seen_order.push(path.clone());
            seen.insert(
                path.clone(),
                PlanPromptRef {
                    path,
                    part: inferred,
                    line,
                },
            );
        }
    };

    for item in sec.lines() {
        let trimmed = item.text().trim();
        if trimmed.is_empty() {
            table_header = None;
            part_col = None;
            prompt_cols.clear();
            continue;
        }
        if let Some(cap) = sub_re.captures(trimmed) {
            table_header = None;
            part_col = None;
            prompt_cols.clear();
            if let Some((p, f)) = lookups.match_heading(&cap[1]) {
                current_part = p;
                current_folder = f;
            } else {
                current_part.clear();
                current_folder.clear();
            }
            continue;
        }
        if item.text().trim_start().starts_with('|') {
            let cells = table_cells(item.text());
            if table_header.is_none() {
                part_col = cells
                    .iter()
                    .position(|c| matches!(c.to_ascii_lowercase().as_str(), "part" | "owner"));
                prompt_cols = cells
                    .iter()
                    .enumerate()
                    .filter(|(_, c)| PROMPT_PATH_COLS.contains(&c.to_ascii_lowercase().as_str()))
                    .map(|(i, _)| i)
                    .collect();
                table_header = Some(cells);
                continue;
            }
            if is_separator_row(&cells) {
                continue;
            }
            let row_part = part_col
                .and_then(|idx| cells.get(idx))
                .map(|c| clean(c))
                .unwrap_or_default();
            let row_folder = if !row_part.is_empty() {
                lookups
                    .folder_for_part(&row_part)
                    .unwrap_or(&current_folder)
            } else {
                &current_folder
            };
            let hint = if !row_part.is_empty() {
                row_part.as_str()
            } else {
                current_part.as_str()
            };
            if prompt_cols.is_empty() {
                for cell in &cells {
                    for path in extract_prompt_refs_from_line(cell, row_folder) {
                        record(path, hint, item.line_no());
                    }
                }
            } else {
                for &idx in &prompt_cols {
                    let cell = cells.get(idx).map(String::as_str).unwrap_or("");
                    for path in extract_prompt_refs_from_line(cell, row_folder) {
                        record(path, hint, item.line_no());
                    }
                }
            }
            continue;
        }
        table_header = None;
        part_col = None;
        prompt_cols.clear();
        let mut line_part = current_part.clone();
        let mut line_folder = current_folder.clone();
        let without_bullet = bullet_lead_re.replace(trimmed, "");
        let lead_text = bold_lead_re.replace(&without_bullet, "$1");
        let lead_prefix = if let Some(ext_idx) = lead_text.find(".prompt.md") {
            let mut cut = ext_idx;
            while cut > 0 {
                let prev_ch = lead_text[..cut].chars().next_back().unwrap_or(' ');
                if prev_ch.is_whitespace() {
                    break;
                }
                cut -= prev_ch.len_utf8();
            }
            lead_text[..cut].trim()
        } else {
            lead_text.trim()
        };
        if !lead_prefix.is_empty() {
            if let Some((p, f)) = lookups.match_heading(lead_prefix) {
                line_part = p;
                line_folder = f;
            }
        }
        for path in extract_prompt_refs_from_line(trimmed, &line_folder) {
            record(path, &line_part, item.line_no());
        }
    }

    let prompts = seen_order
        .into_iter()
        .filter_map(|k| seen.remove(&k))
        .collect();
    ParsedPlanPrompts {
        has_section: true,
        prompts,
    }
}

fn extract_boundary_ops_from_text(
    text: &str,
    require_part_prefix: bool,
    from: &str,
    to: &str,
    line: usize,
    known_parts: &HashSet<String>,
) -> Vec<PlanBoundaryOp> {
    let without_urls = strip_markdown_link_targets_linear(&strip_urls_linear(text));
    let mut ops = Vec::new();
    let mut start: Option<usize> = None;

    let mut inspect = |raw_tok: &str| {
        let mut tok = raw_tok;
        while !tok.is_empty() && (tok.ends_with('.') || tok.ends_with(':') || tok.ends_with('*')) {
            tok = &tok[..tok.len() - 1];
        }
        while !tok.is_empty() && (tok.starts_with('*') || tok.starts_with('.')) {
            tok = &tok[1..];
        }
        if !tok.contains('.') {
            return;
        }
        let mut segs: Vec<&str> = tok.split('/').collect();
        if segs.len() == 3 && segs[0] == "prompts" {
            segs.remove(0);
        }
        if segs.len() != 1 && segs.len() != 2 {
            return;
        }
        if require_part_prefix && segs.len() != 2 {
            return;
        }
        let explicit_part = if segs.len() == 2 { segs[0] } else { "" };
        let pair = segs[segs.len() - 1];
        if !explicit_part.is_empty()
            && (!simple_id_re().is_match(explicit_part) || version_re().is_match(explicit_part))
        {
            return;
        }
        let Some(dot) = pair.find('.') else { return };
        if dot == 0 || Some(dot) != pair.rfind('.') {
            return;
        }
        let target = &pair[..dot];
        let op = &pair[dot + 1..];
        if target.len() < 2
            || op.len() < 2
            || !simple_id_re().is_match(target)
            || !simple_id_re().is_match(op)
        {
            return;
        }
        if version_re().is_match(target)
            || version_re().is_match(op)
            || NON_OP_EXTENSIONS.contains(&op.to_ascii_lowercase().as_str())
        {
            return;
        }
        let to_parts = csv(to);
        let inferred_to = if to_parts.len() == 1
            && (known_parts.is_empty() || known_parts.contains(&to_parts[0]))
            && !matches!(to_parts[0].to_ascii_lowercase().as_str(), "*" | "all")
        {
            to_parts[0].as_str()
        } else {
            ""
        };
        let part = if !explicit_part.is_empty() {
            explicit_part
        } else {
            inferred_to
        };
        let raw = if !explicit_part.is_empty() {
            format!("{explicit_part}/{target}.{op}")
        } else {
            format!("{target}.{op}")
        };
        ops.push(PlanBoundaryOp {
            raw,
            explicit_part: explicit_part.to_string(),
            part: part.to_string(),
            target: target.to_string(),
            op: op.to_string(),
            short_name: format!("{target}.{op}"),
            from: from.to_string(),
            to: to.to_string(),
            line,
        });
    };

    for (idx, ch) in without_urls.char_indices() {
        if is_token_delim(ch) {
            if let Some(s) = start.take() {
                inspect(&without_urls[s..idx]);
            }
        } else if start.is_none() {
            start = Some(idx);
        }
    }
    if let Some(s) = start {
        inspect(&without_urls[s..]);
    }
    ops
}

pub fn parse_plan_boundary_operations(plan_text: &str, parts: &[PlanPart]) -> ParsedPlanBoundaries {
    static SUB_RE: OnceLock<Regex> = OnceLock::new();
    static NEVER_RE: OnceLock<Regex> = OnceLock::new();
    let sub_re = SUB_RE.get_or_init(|| Regex::new(r"^#{3,6}[ \t]+").expect("valid regex"));
    let never_re = NEVER_RE.get_or_init(|| {
        Regex::new(r"(?i)^(?:#{3,6}[ \t]+|(?:[-*+]|\d+[.)])[ \t]+)?(?:\*\*)?never[ \t]+crosses\b")
            .expect("valid regex")
    });

    let Some(sec) = find_section_lines(plan_text, "Boundaries", true) else {
        return ParsedPlanBoundaries {
            has_section: false,
            operations: Vec::new(),
            unparseable_tables: Vec::new(),
        };
    };
    let known_parts: HashSet<String> = parts
        .iter()
        .filter(|p| !p.part.is_empty())
        .map(|p| p.part.clone())
        .collect();
    let mut seen_order: Vec<String> = Vec::new();
    let mut seen: HashMap<String, PlanBoundaryOp> = HashMap::new();
    let mut unparseable_tables = Vec::new();

    let mut add_op = |item: PlanBoundaryOp| {
        let key = format!("{}\0{}", item.part, item.short_name);
        if let Some(existing) = seen.get_mut(&key) {
            if (existing.explicit_part.is_empty() && !item.explicit_part.is_empty())
                || (existing.from.is_empty() && !item.from.is_empty())
            {
                let merged_explicit = if !existing.explicit_part.is_empty() {
                    existing.explicit_part.clone()
                } else {
                    item.explicit_part.clone()
                };
                let merged_from = if !existing.from.is_empty() {
                    existing.from.clone()
                } else {
                    item.from.clone()
                };
                let merged_to = if !existing.to.is_empty() {
                    existing.to.clone()
                } else {
                    item.to.clone()
                };
                *existing = PlanBoundaryOp {
                    explicit_part: merged_explicit,
                    from: merged_from,
                    to: merged_to,
                    ..item
                };
            }
        } else {
            seen_order.push(key.clone());
            seen.insert(key, item);
        }
    };

    let mut heading: Option<Vec<String>> = None;
    let mut heading_line = 1usize;
    let mut heading_unparseable = false;
    let mut heading_has_data = false;
    let mut in_never_crosses = false;
    let mut never_saw_body = false;

    let flush_table = |heading: &mut Option<Vec<String>>,
                       heading_line: usize,
                       heading_unparseable: &mut bool,
                       heading_has_data: &mut bool,
                       out: &mut Vec<UnparseableBoundaryTable>| {
        if let Some(hdr) = heading.take() {
            if *heading_unparseable && *heading_has_data {
                out.push(UnparseableBoundaryTable {
                    line: heading_line,
                    headers: hdr,
                });
            }
        }
        *heading_unparseable = false;
        *heading_has_data = false;
    };

    for item in sec.lines() {
        let trimmed = item.text().trim();
        if trimmed.is_empty() {
            flush_table(
                &mut heading,
                heading_line,
                &mut heading_unparseable,
                &mut heading_has_data,
                &mut unparseable_tables,
            );
            if in_never_crosses && never_saw_body {
                in_never_crosses = false;
                never_saw_body = false;
            }
            continue;
        }
        if item.text().trim_start().starts_with('|') {
            in_never_crosses = false;
            never_saw_body = false;
            let cells = table_cells(item.text());
            if heading.is_none() {
                heading_line = item.line_no();
                heading_has_data = false;
                heading_unparseable = !cells
                    .iter()
                    .any(|c| BOUNDARY_OP_COLS.contains(&c.to_ascii_lowercase().as_str()));
                heading = Some(cells);
                continue;
            }
            if is_separator_row(&cells) {
                continue;
            }
            heading_has_data = true;
            if let Some(ref hdr) = heading {
                let from_idx = hdr
                    .iter()
                    .position(|c| BOUNDARY_FROM_COLS.contains(&c.to_ascii_lowercase().as_str()));
                let to_idx = hdr
                    .iter()
                    .position(|c| BOUNDARY_TO_COLS.contains(&c.to_ascii_lowercase().as_str()));
                let from = from_idx
                    .and_then(|i| cells.get(i))
                    .map(String::as_str)
                    .unwrap_or("");
                let to = to_idx
                    .and_then(|i| cells.get(i))
                    .map(String::as_str)
                    .unwrap_or("");
                for (idx, col) in hdr.iter().enumerate() {
                    if BOUNDARY_OP_COLS.contains(&col.to_ascii_lowercase().as_str()) {
                        if let Some(cell) = cells.get(idx).filter(|c| !c.is_empty()) {
                            for op in extract_boundary_ops_from_text(
                                cell,
                                false,
                                from,
                                to,
                                item.line_no(),
                                &known_parts,
                            ) {
                                add_op(op);
                            }
                        }
                    }
                }
            }
            continue;
        }
        flush_table(
            &mut heading,
            heading_line,
            &mut heading_unparseable,
            &mut heading_has_data,
            &mut unparseable_tables,
        );
        if let Some(m) = never_re.find(trimmed) {
            let rest = trimmed[m.end()..]
                .strip_prefix("**")
                .unwrap_or(&trimmed[m.end()..])
                .trim()
                .strip_prefix(':')
                .unwrap_or(
                    trimmed[m.end()..]
                        .strip_prefix("**")
                        .unwrap_or(&trimmed[m.end()..])
                        .trim(),
                )
                .trim();
            let rest = rest.strip_prefix("**").unwrap_or(rest).trim();
            in_never_crosses = true;
            never_saw_body = !rest.is_empty();
            continue;
        }
        if sub_re.is_match(trimmed) {
            in_never_crosses = false;
            never_saw_body = false;
        }
        if in_never_crosses {
            never_saw_body = true;
            continue;
        }
        for op in
            extract_boundary_ops_from_text(trimmed, true, "", "", item.line_no(), &known_parts)
        {
            add_op(op);
        }
    }
    flush_table(
        &mut heading,
        heading_line,
        &mut heading_unparseable,
        &mut heading_has_data,
        &mut unparseable_tables,
    );

    let operations = seen_order
        .into_iter()
        .filter_map(|k| seen.remove(&k))
        .collect();
    ParsedPlanBoundaries {
        has_section: true,
        operations,
        unparseable_tables,
    }
}

fn parse_lenient_map_parts(map_text: &str) -> Vec<PlanPart> {
    static BULLET_RE: OnceLock<Regex> = OnceLock::new();
    static LEAD_RE: OnceLock<Regex> = OnceLock::new();
    static FOLDER_RE: OnceLock<Regex> = OnceLock::new();
    let bullet_re = BULLET_RE
        .get_or_init(|| Regex::new(r"^[ \t]*(?:[-*+]|\d+[.)])[ \t]+(.+)$").expect("valid regex"));
    let lead_re = LEAD_RE.get_or_init(|| {
        Regex::new(r"^(?:\*\*`?([a-zA-Z0-9][a-zA-Z0-9_-]*)`?\*\*|`([a-zA-Z0-9][a-zA-Z0-9_-]*)`)")
            .expect("valid regex")
    });
    let folder_re =
        FOLDER_RE.get_or_init(|| Regex::new(r"^\s*\(\s*`?([^)`\r\n]+?)`?\s*\)").expect("regex"));

    if map_text.is_empty() {
        return Vec::new();
    }
    let Some(sec) = find_section_lines(map_text, "Parts", true) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    let mut seen = HashSet::new();
    let mut push = |part: &str, folder: &str| {
        let p = clean(part);
        let f = clean(folder);
        if p.is_empty() || !seen.insert(p.clone()) {
            return;
        }
        out.push(PlanPart { part: p, folder: f });
    };

    let mut table_lines: Vec<Vec<String>> = sec
        .lines()
        .iter()
        .filter(|item| item.text().trim_start().starts_with('|'))
        .map(|item| table_cells(item.text()))
        .collect();
    if !table_lines.is_empty() {
        let heading = table_lines.remove(0);
        let p_idx = heading
            .iter()
            .position(|c| MAP_PART_COLS.contains(&c.to_ascii_lowercase().as_str()));
        let f_idx = heading
            .iter()
            .position(|c| MAP_FOLDER_COLS.contains(&c.to_ascii_lowercase().as_str()));
        if let (Some(pi), Some(fi)) = (p_idx, f_idx) {
            for cells in table_lines {
                if is_separator_row(&cells) {
                    continue;
                }
                if let (Some(pv), Some(fv)) = (cells.get(pi), cells.get(fi)) {
                    if !pv.is_empty() && !fv.is_empty() {
                        push(pv, fv);
                    }
                }
            }
        }
    }
    for item in sec.lines() {
        let Some(bm) = bullet_re.captures(item.text()) else {
            continue;
        };
        let body = bm[1].trim();
        let Some(lead) = lead_re.captures(body) else {
            continue;
        };
        let part_name = lead
            .get(1)
            .or_else(|| lead.get(2))
            .map(|m| m.as_str())
            .unwrap_or("");
        let rest = &body[lead[0].len()..];
        let folder = folder_re
            .captures(rest)
            .and_then(|c| c.get(1))
            .map(|m| m.as_str())
            .unwrap_or("");
        push(part_name, folder);
    }
    out.into_iter()
        .filter(|p| !p.part.is_empty() && !p.folder.is_empty())
        .collect()
}

fn strip_frontmatter_and_comments(raw: &str) -> String {
    let mut text = raw;
    if text.starts_with("---\n") || text.starts_with("---\r\n") {
        let mut pos = if text.starts_with("---\r\n") { 5 } else { 4 };
        while pos <= text.len() {
            let nl = text[pos..].find('\n').map(|i| pos + i);
            let end = nl.unwrap_or(text.len());
            if text[pos..end].strip_suffix('\r').unwrap_or(&text[pos..end]) == "---" {
                text = nl.map_or("", |n| &text[n + 1..]);
                break;
            }
            match nl {
                Some(n) => pos = n + 1,
                None => break,
            }
        }
    }
    let mut out = String::with_capacity(text.len());
    let mut cursor = 0usize;
    while cursor < text.len() {
        let Some(rel_open) = text[cursor..].find("<!--") else {
            out.push_str(&text[cursor..]);
            break;
        };
        let open = cursor + rel_open;
        out.push_str(&text[cursor..open]);
        out.push(' ');
        let Some(rel_close) = text[open + 4..].find("-->") else {
            break;
        };
        cursor = open + 4 + rel_close + 3;
    }
    out
}

fn extract_runtime_interfaces_linear(raw: &str) -> Vec<serde_json::Map<String, Value>> {
    static RT_RE: OnceLock<Regex> = OnceLock::new();
    let rt_re = RT_RE.get_or_init(|| Regex::new(r"(?i)runtime\s+interface").expect("regex"));

    let lower: String = raw.chars().map(|c| c.to_ascii_lowercase()).collect();
    let mut out = Vec::new();
    let mut pos = 0usize;
    while pos < lower.len() {
        let Some(rel_det) = lower[pos..].find("<details") else {
            break;
        };
        let det = pos + rel_det;
        let Some(rel_close) = lower[det + 8..].find("</details>") else {
            break;
        };
        let det_close = det + 8 + rel_close;
        let inner_lower = &lower[det + 8..det_close];
        if let Some(rel_sum) = inner_lower.find("<summary") {
            if let Some(rel_sum_close) = inner_lower[rel_sum + 8..].find("</summary>") {
                let sum_close = rel_sum + 8 + rel_sum_close;
                if rt_re.is_match(&raw[det + 8 + rel_sum..det + 8 + sum_close]) {
                    let inner = &raw[det + 8 + sum_close + 10..det_close];
                    if let Some(fence_start) = inner.find("```") {
                        if let Some(rel_nl) = inner[fence_start + 3..].find('\n') {
                            let body_start = fence_start + 3 + rel_nl + 1;
                            if let Some(rel_end) = inner[body_start..].find("```") {
                                if let Ok(Value::Object(obj)) = serde_json::from_str::<Value>(
                                    &inner[body_start..body_start + rel_end],
                                ) {
                                    out.push(obj);
                                }
                            }
                        }
                    }
                }
            }
        }
        pos = det_close + 10;
    }
    out
}

fn preceding_segment_before_slash(text: &str, slash_idx: usize) -> &str {
    let mut start = slash_idx;
    while start > 0 {
        let ch = text[..start].chars().next_back().unwrap_or(' ');
        if !is_ident_char(ch) {
            break;
        }
        start -= ch.len_utf8();
    }
    &text[start..slash_idx]
}

fn contains_boundary_op_token(text: &str, needle: &str, required_part_prefix: &str) -> bool {
    if needle.is_empty() || needle.len() > text.len() {
        return false;
    }
    let mut from = 0usize;
    while from <= text.len() - needle.len() {
        let Some(rel) = text[from..].find(needle) else {
            return false;
        };
        let idx = from + rel;
        from = idx + 1;
        let after_slice = &text[idx + needle.len()..];
        let after = after_slice.chars().next();
        if after.is_some_and(is_ident_char) {
            continue;
        }
        if after == Some('.') && after_slice[1..].chars().next().is_some_and(is_ident_char) {
            continue;
        }
        let before = text[..idx].chars().next_back();
        if before.is_some_and(|c| is_ident_char(c) || c == '.') {
            continue;
        }
        if before == Some('/') {
            let seg = preceding_segment_before_slash(text, idx - 1);
            if needle.contains('/') {
                if !seg.is_empty() && seg != "prompts" {
                    continue;
                }
            } else if !required_part_prefix.is_empty() && seg != required_part_prefix {
                continue;
            }
        }
        return true;
    }
    false
}

fn contains_brace_boundary_op(
    text: &str,
    target: &str,
    op: &str,
    required_part_prefix: &str,
) -> bool {
    let prefix = format!("{target}.{{");
    let mut from = 0usize;
    while from < text.len() {
        let Some(rel) = text[from..].find(&prefix) else {
            return false;
        };
        let idx = from + rel;
        let body_start = idx + prefix.len();
        let before = text[..idx].chars().next_back();
        if before.is_some_and(|c| is_ident_char(c) || c == '.')
            || (before == Some('/')
                && !required_part_prefix.is_empty()
                && preceding_segment_before_slash(text, idx - 1) != required_part_prefix)
        {
            from = body_start;
            continue;
        }
        let mut stop = body_start;
        while stop < text.len() {
            let b = text.as_bytes()[stop];
            if matches!(b, b'}' | b'{' | b'\n') {
                break;
            }
            stop += 1;
        }
        if stop >= text.len() {
            return false;
        }
        if text.as_bytes()[stop] != b'}' {
            from = if text.as_bytes()[stop] == b'\n' {
                stop + 1
            } else {
                body_start.max(stop.saturating_sub(prefix.len()) + 1)
            };
            continue;
        }
        if text[body_start..stop]
            .split(',')
            .any(|item| item.trim() == op)
        {
            return true;
        }
        from = stop + 1;
    }
    false
}

fn prompt_stem_normalized(path: &str) -> String {
    let base = path.rsplit('/').next().unwrap_or(path);
    let stem = base
        .strip_suffix(".prompt.md")
        .or_else(|| {
            if base.len() >= 10 && base[base.len() - 10..].eq_ignore_ascii_case(".prompt.md") {
                Some(&base[..base.len() - 10])
            } else {
                None
            }
        })
        .unwrap_or(base);
    stem.to_ascii_lowercase().replace('_', "-")
}

fn runtime_interface_wires_op(
    ifaces: &[serde_json::Map<String, Value>],
    op: &PlanBoundaryOp,
) -> bool {
    let norm_target = op.target.to_ascii_lowercase().replace('_', "-");
    for iface in ifaces {
        if let Some(calls) = iface.get("calls").and_then(Value::as_array) {
            for call in calls {
                if call.get("target_operation").and_then(Value::as_str) != Some(op.op.as_str()) {
                    continue;
                }
                let Some(target) = call.get("target").and_then(Value::as_str) else {
                    continue;
                };
                if prompt_stem_normalized(target) != norm_target {
                    continue;
                }
                if !op.explicit_part.is_empty() && !target.split('/').any(|s| s == op.explicit_part)
                {
                    continue;
                }
                return true;
            }
        }
        if let Some(resources) = iface.get("resources").and_then(Value::as_array) {
            for res in resources {
                let Some(name) = res.get("name").and_then(Value::as_str) else {
                    continue;
                };
                let Some(ops_arr) = res.get("operations").and_then(Value::as_array) else {
                    continue;
                };
                let r_name = name.to_ascii_lowercase().replace('_', "-");
                let names_match = r_name == norm_target
                    || (!op.part.is_empty()
                        && (r_name == format!("{}-{norm_target}", op.part.to_ascii_lowercase())
                            || r_name
                                == format!("{}/{norm_target}", op.part.to_ascii_lowercase())));
                if names_match
                    && ops_arr.iter().any(|item| {
                        item.get("name").and_then(Value::as_str) == Some(op.op.as_str())
                    })
                {
                    return true;
                }
            }
        }
    }
    false
}

pub fn audit_product_plan(
    map_text: &str,
    plan_text: &str,
    prompt_files: &[(String, String)],
) -> PlanAuditReport {
    if plan_text.trim().is_empty() {
        return PlanAuditReport::default();
    }
    let parts = parse_lenient_map_parts(map_text);
    let lookups = PartLookups::build(&parts);
    let known_parts: HashSet<String> = parts
        .iter()
        .filter(|p| !p.part.is_empty())
        .map(|p| p.part.clone())
        .collect();
    let prompts_info = parse_plan_prompts(plan_text, &parts);
    let boundaries_info = parse_plan_boundary_operations(plan_text, &parts);
    let allow_examples = lookups.has_example_folder()
        || prompts_info
            .prompts
            .iter()
            .any(|item| example_dir_re().is_match(&item.path));

    let mut normalized_prompts: BTreeMap<String, String> = BTreeMap::new();
    for (raw_path, content) in prompt_files {
        let Some(path) = normalize_repo_path(raw_path) else {
            continue;
        };
        if !path.ends_with(".prompt.md") {
            continue;
        }
        if !allow_examples && example_dir_re().is_match(&path) {
            continue;
        }
        normalized_prompts
            .entry(path)
            .or_insert_with(|| content.clone());
    }

    let mut findings = Vec::new();

    if prompts_info.has_section && !prompts_info.prompts.is_empty() {
        let declared_set: HashSet<&str> = prompts_info
            .prompts
            .iter()
            .map(|p| p.path.as_str())
            .collect();
        let mut folder_set: HashSet<String> = lookups.unique_folders();
        for item in &prompts_info.prompts {
            if let Some(slash) = item.path.rfind('/') {
                if slash > 0 {
                    folder_set.insert(item.path[..slash].to_string());
                }
            }
        }
        let mut tracked_folders: Vec<String> = folder_set.into_iter().collect();
        tracked_folders.sort_by(|a, b| b.len().cmp(&a.len()).then_with(|| a.cmp(b)));

        for item in &prompts_info.prompts {
            if normalized_prompts.contains_key(&item.path) {
                continue;
            }
            findings.push(PlanAuditFinding {
                file_path: "product/plan.md".to_string(),
                line: item.line,
                order: 20,
                code: "product-prompt-inventory-drift".to_string(),
                category: "product plan".to_string(),
                related_prompts: vec![item.path.clone()],
                detail: format!(
                    "Declared prompt `{}` in product/plan.md ## Prompts is missing on disk.",
                    item.path
                ),
                status_warning: format!(
                    "Warning: Prompt inventory drift: {} is declared in product/plan.md ## Prompts but missing on disk.",
                    item.path
                ),
            });
        }
        for path in normalized_prompts.keys() {
            if declared_set.contains(path.as_str()) {
                continue;
            }
            let Some(folder) = tracked_folders
                .iter()
                .find(|dir| path.starts_with(&format!("{dir}/")))
            else {
                continue;
            };
            findings.push(PlanAuditFinding {
                file_path: path.clone(),
                line: 1,
                order: 21,
                code: "product-prompt-inventory-drift".to_string(),
                category: "product plan".to_string(),
                related_prompts: vec![path.clone()],
                detail: format!(
                    "Prompt file exists on disk under tracked folder `{folder}` but is not listed in product/plan.md ## Prompts."
                ),
                status_warning: format!(
                    "Warning: Prompt inventory drift: {path} exists under {folder} but is not declared in product/plan.md ## Prompts."
                ),
            });
        }
    }

    for tbl in &boundaries_info.unparseable_tables {
        let joined = tbl.headers.join(" | ");
        findings.push(PlanAuditFinding {
            file_path: "product/plan.md".to_string(),
            line: tbl.line,
            order: 24,
            code: "product-boundaries-unparseable".to_string(),
            category: "product plan".to_string(),
            related_prompts: Vec::new(),
            detail: format!(
                "Table in product/plan.md ## Boundaries has unrecognized headers ({joined}); use canonical columns \"From | To | What crosses | Contract\" (or Consumer/Provider + Interface/Boundary/Operations)."
            ),
            status_warning: format!(
                "Warning: Unparseable boundaries table: product/plan.md:{} ## Boundaries headers ({joined}) do not match recognized boundary columns.",
                tbl.line
            ),
        });
    }

    if boundaries_info.has_section && !boundaries_info.operations.is_empty() {
        struct IndexedPrompt {
            path: String,
            norm_stem: String,
            cleaned: String,
            ifaces: Vec<serde_json::Map<String, Value>>,
        }
        let indexed: Vec<IndexedPrompt> = normalized_prompts
            .iter()
            .map(|(path, content)| IndexedPrompt {
                path: path.clone(),
                norm_stem: prompt_stem_normalized(path),
                cleaned: strip_frontmatter_and_comments(content),
                ifaces: extract_runtime_interfaces_linear(content),
            })
            .collect();

        for b in &boundaries_info.operations {
            let owner_part = if !b.explicit_part.is_empty() {
                b.explicit_part.as_str()
            } else {
                b.part.as_str()
            };
            let owner_folder = if !owner_part.is_empty() {
                lookups
                    .folder_for_part(owner_part)
                    .map(String::from)
                    .unwrap_or_else(|| format!("prompts/{owner_part}"))
            } else {
                String::new()
            };
            let norm_target = b.target.to_ascii_lowercase().replace('_', "-");
            let is_in_owner_part = |path: &str| -> bool {
                if owner_part.is_empty() {
                    return false;
                }
                let p_part = lookups.infer_part(path, "");
                if !p_part.is_empty() {
                    p_part == owner_part
                } else {
                    path.starts_with(&format!("{owner_folder}/"))
                        || path.split('/').any(|s| s == owner_part)
                }
            };
            let has_entry = |p: &IndexedPrompt, op_name: &str| -> bool {
                p.ifaces.iter().any(|iface| {
                    iface
                        .get("entries")
                        .and_then(Value::as_array)
                        .is_some_and(|entries| {
                            entries.iter().any(|e| {
                                e.get("operation").and_then(Value::as_str) == Some(op_name)
                            })
                        })
                })
            };

            let mut defining_paths: HashSet<String> = HashSet::new();
            let mut matched_by_stem = false;
            for p in &indexed {
                if p.norm_stem == norm_target
                    && (owner_part.is_empty() || is_in_owner_part(&p.path))
                {
                    defining_paths.insert(p.path.clone());
                    matched_by_stem = true;
                }
                if has_entry(p, &b.short_name) {
                    defining_paths.insert(p.path.clone());
                }
                if has_entry(p, &b.op)
                    && p.norm_stem == norm_target
                    && (owner_part.is_empty() || is_in_owner_part(&p.path))
                {
                    defining_paths.insert(p.path.clone());
                    matched_by_stem = true;
                }
            }
            if !matched_by_stem && !owner_part.is_empty() {
                for p in &indexed {
                    if is_in_owner_part(&p.path) && has_entry(p, &b.op) {
                        defining_paths.insert(p.path.clone());
                    }
                }
            }
            if defining_paths.is_empty() && b.explicit_part.is_empty() {
                for p in &indexed {
                    if p.norm_stem == norm_target {
                        defining_paths.insert(p.path.clone());
                    }
                }
            }

            let from_parts = csv(&b.from);
            let is_cross_part = !owner_part.is_empty()
                && known_parts.contains(owner_part)
                && !from_parts.is_empty()
                && from_parts.iter().any(|fp| known_parts.contains(fp))
                && !from_parts.iter().any(|fp| fp == owner_part);

            let wired = indexed.iter().any(|p| {
                if defining_paths.contains(&p.path) {
                    return false;
                }
                if is_cross_part && is_in_owner_part(&p.path) {
                    return false;
                }
                if b.raw.contains('/') && contains_boundary_op_token(&p.cleaned, &b.raw, "") {
                    return true;
                }
                if contains_boundary_op_token(&p.cleaned, &b.short_name, owner_part) {
                    return true;
                }
                if contains_brace_boundary_op(&p.cleaned, &b.target, &b.op, owner_part) {
                    return true;
                }
                runtime_interface_wires_op(&p.ifaces, b)
            });

            if !wired {
                let mut related: Vec<String> = defining_paths.into_iter().collect();
                related.sort();
                findings.push(PlanAuditFinding {
                    file_path: "product/plan.md".to_string(),
                    line: b.line,
                    order: 25,
                    code: "product-boundary-unwired".to_string(),
                    category: "product plan".to_string(),
                    related_prompts: related,
                    detail: format!(
                        "Declared boundary operation `{}` in product/plan.md ## Boundaries is not referenced by any consumer prompt.",
                        b.raw
                    ),
                    status_warning: format!(
                        "Warning: Unwired boundary operation: {} declared in product/plan.md ## Boundaries is not referenced by any consumer prompt.",
                        b.raw
                    ),
                });
            }
        }
    }

    let warnings = findings.iter().map(|f| f.status_warning.clone()).collect();
    PlanAuditReport { findings, warnings }
}

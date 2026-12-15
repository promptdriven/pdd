// Prompt: prompts/cli/repo-hygiene-lint.prompt.md

use pdd_infra::path::{join_posix, normalize_posix_path};
use regex::Regex;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

pub const SHARED_SURFACE_COLS: &[&str] = &[
    "shared surfaces",
    "shared surface",
    "updates",
    "also updates",
];

pub const PROMPT_PATH_COLS: &[&str] = &[
    "prompt",
    "prompts",
    "file",
    "path",
    "prompt file",
    "prompt path",
];

#[derive(Debug, Clone)]
pub struct SectionLine {
    line_no: usize,
    text: String,
}

impl SectionLine {
    pub fn line_no(&self) -> usize {
        self.line_no
    }

    pub fn text(&self) -> &str {
        &self.text
    }
}

#[derive(Debug, Clone)]
pub struct SectionBlock {
    heading_line: usize,
    lines: Vec<SectionLine>,
}

impl SectionBlock {
    pub fn heading_line(&self) -> usize {
        self.heading_line
    }

    pub fn lines(&self) -> &[SectionLine] {
        &self.lines
    }
}

pub fn clean(value: &str) -> String {
    let trimmed = value.trim();
    if let Some(inner) = trimmed.strip_prefix('`').and_then(|s| s.strip_suffix('`')) {
        if !inner.contains('`') {
            return inner.trim().to_string();
        }
    }
    trimmed.to_string()
}

pub fn csv(value: &str) -> Vec<String> {
    let s = clean(value);
    if s.is_empty() || s == "-" {
        return Vec::new();
    }
    s.split(',')
        .map(clean)
        .filter(|item| !item.is_empty())
        .collect()
}

fn count_trailing_backslashes(s: &str) -> usize {
    s.bytes().rev().take_while(|&b| b == b'\\').count()
}

pub fn table_cells(line: &str) -> Vec<String> {
    let text = line.trim();
    let mut cells = vec![String::new()];
    for ch in text.chars() {
        if ch != '|' {
            cells.last_mut().expect("non-empty").push(ch);
        } else {
            let last = cells.last_mut().expect("non-empty");
            if count_trailing_backslashes(last) % 2 == 1 {
                last.pop();
                last.push('|');
            } else {
                cells.push(String::new());
            }
        }
    }
    if text.starts_with('|') && !cells.is_empty() {
        cells.remove(0);
    }
    if cells.last().is_some_and(String::is_empty) {
        cells.pop();
    }
    cells.into_iter().map(|c| clean(&c)).collect()
}

pub fn is_separator_row(cells: &[String]) -> bool {
    static SEP_RE: OnceLock<Regex> = OnceLock::new();
    let re = SEP_RE.get_or_init(|| Regex::new(r"^:?-+:?$").expect("valid regex"));
    !cells.is_empty() && cells.iter().all(|c| re.is_match(c))
}

pub fn find_section_lines(
    text: &str,
    section: &str,
    case_insensitive: bool,
) -> Option<SectionBlock> {
    static FENCE_RE: OnceLock<Regex> = OnceLock::new();
    static FENCE_CLOSE_RE: OnceLock<Regex> = OnceLock::new();
    static H2_RE: OnceLock<Regex> = OnceLock::new();
    let fence_re =
        FENCE_RE.get_or_init(|| Regex::new(r"^ {0,3}(`{3,}|~{3,})(.*)$").expect("valid regex"));
    let close_re = FENCE_CLOSE_RE
        .get_or_init(|| Regex::new(r"^ {0,3}(`{3,}|~{3,})\s*$").expect("valid regex"));
    let h2_re = H2_RE.get_or_init(|| Regex::new(r"^##[ \t]+(.+)$").expect("valid regex"));

    let target = if case_insensitive {
        section.to_ascii_lowercase()
    } else {
        section.to_string()
    };
    let mut fence: Option<(char, usize)> = None;
    let mut active: Option<SectionBlock> = None;

    for (idx, raw_line) in text.split('\n').enumerate() {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        let line_no = idx + 1;
        if let Some(cap) = fence_re.captures(line) {
            let marker = &cap[1];
            let rest = &cap[2];
            let fch = marker.chars().next().unwrap_or('`');
            let flen = marker.len();
            if let Some((open_ch, open_len)) = fence {
                if close_re.is_match(line) && fch == open_ch && flen >= open_len {
                    fence = None;
                }
            } else if !(fch == '`' && rest.contains('`')) {
                fence = Some((fch, flen));
            }
            continue;
        }
        if fence.is_some() {
            continue;
        }
        if let Some(cap) = h2_re.captures(line) {
            if active.is_some() {
                return active;
            }
            let title = cap[1].trim();
            let matched = if case_insensitive {
                title.to_ascii_lowercase() == target
            } else {
                title == target
            };
            if matched {
                active = Some(SectionBlock {
                    heading_line: line_no,
                    lines: Vec::new(),
                });
            }
            continue;
        }
        if let Some(ref mut sec) = active {
            sec.lines.push(SectionLine {
                line_no,
                text: line.to_string(),
            });
        }
    }
    active
}

pub fn normalize_repo_path(raw: &str) -> Option<String> {
    let mut s = clean(raw);
    if let Some(hash) = s.find('#') {
        s.truncate(hash);
    }
    let mut trimmed = s.trim();
    while let Some(rest) = trimmed.strip_prefix("./") {
        trimmed = rest;
    }
    trimmed = trimmed.trim_end_matches('/');
    if trimmed.is_empty()
        || trimmed.len() > 1000
        || trimmed.starts_with('/')
        || trimmed
            .bytes()
            .any(|b| b == b'\\' || b <= 0x1f || b == 0x7f)
    {
        return None;
    }
    if trimmed
        .split('/')
        .any(|seg| seg.is_empty() || seg == "." || seg == ".." || seg.eq_ignore_ascii_case(".git"))
    {
        return None;
    }
    Some(trimmed.to_string())
}

/// Resolve a contract destination from a product plan, retaining its section fragment.
pub(crate) fn normalize_boundary_contract_path(
    raw: &str,
    from_dir: Option<&str>,
) -> Option<String> {
    let cleaned = clean(raw);
    let target = cleaned.trim().trim_start_matches('<').trim_end_matches('>');
    let (file, anchor) = target.split_once('#').unwrap_or((target, ""));
    if file.starts_with('/')
        || file.contains(':')
        || file
            .split('/')
            .any(|part| part.eq_ignore_ascii_case(".git"))
    {
        return None;
    }
    let resolved = from_dir.map_or_else(
        || file.to_owned(),
        |dir| normalize_posix_path(&join_posix(dir, file)),
    );
    let path = normalize_repo_path(&resolved)?;
    if !path.ends_with(".md") && !path.ends_with(".json") {
        return None;
    }
    Some(if anchor.is_empty() {
        path
    } else {
        format!("{path}#{anchor}")
    })
}

pub fn is_ident_char(ch: char) -> bool {
    ch.is_ascii_alphanumeric() || ch == '_' || ch == '-'
}

pub fn strip_urls_linear(line: &str) -> String {
    if !line.contains("://") {
        return line.to_string();
    }
    let bytes = line.as_bytes();
    let mut out = String::with_capacity(line.len());
    let mut pos = 0usize;
    while pos < line.len() {
        let Some(rel_idx) = line[pos..].find("://") else {
            out.push_str(&line[pos..]);
            break;
        };
        let idx = pos + rel_idx;
        let min_start = pos.max(idx.saturating_sub(33));
        let mut scheme_start = idx;
        while scheme_start > min_start
            && matches!(bytes[scheme_start - 1], b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'+' | b'.' | b'-')
        {
            scheme_start -= 1;
        }
        let has_prior = scheme_start > pos
            && matches!(bytes[scheme_start - 1], b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'+' | b'.' | b'-');
        let scheme = &line[scheme_start..idx];
        let valid_scheme = !has_prior
            && !scheme.is_empty()
            && scheme.len() <= 32
            && scheme.as_bytes()[0].is_ascii_alphabetic();
        if valid_scheme {
            out.push_str(&line[pos..scheme_start]);
            out.push(' ');
            let mut url_end = idx + 3;
            while url_end < line.len() && !line[url_end..].starts_with(char::is_whitespace) {
                let ch = line[url_end..].chars().next().expect("char");
                url_end += ch.len_utf8();
            }
            pos = url_end;
        } else {
            out.push_str(&line[pos..idx + 3]);
            pos = idx + 3;
        }
    }
    out
}

pub fn scan_markdown_links_linear<F>(text: &str, mut on_link: F)
where
    F: FnMut(usize, usize, &str, &str),
{
    let bytes = text.as_bytes();
    let mut pos = 0usize;
    while pos < bytes.len() {
        let Some(rel_mid) = text[pos..].find("](") else {
            break;
        };
        let mid = pos + rel_mid;
        let mut open = mid;
        let mut found_open = None;
        while open > pos {
            open -= 1;
            match bytes[open] {
                b'[' => {
                    found_open = Some(open);
                    break;
                }
                b']' | b'\n' | b'\r' => break,
                _ => {}
            }
        }
        let Some(open_idx) = found_open else {
            pos = mid + 2;
            continue;
        };
        let mut close = mid + 2;
        while close < bytes.len() && !matches!(bytes[close], b')' | b'(' | b'\n' | b'\r') {
            close += 1;
        }
        if close >= bytes.len() || bytes[close] != b')' {
            pos = mid + 2;
            continue;
        }
        on_link(
            open_idx,
            close + 1,
            &text[open_idx + 1..mid],
            &text[mid + 2..close],
        );
        pos = close + 1;
    }
}

pub fn strip_markdown_link_targets_linear(text: &str) -> String {
    if !text.contains("](") {
        return text.to_string();
    }
    let mut out = String::with_capacity(text.len());
    let mut cursor = 0usize;
    scan_markdown_links_linear(text, |start, end, label, _| {
        out.push_str(&text[cursor..start]);
        out.push(' ');
        out.push_str(label);
        out.push(' ');
        cursor = end;
    });
    if cursor == 0 {
        return text.to_string();
    }
    out.push_str(&text[cursor..]);
    out
}

pub fn has_prompt_filename_stem(raw: &str) -> bool {
    let Some(without) = raw.strip_suffix(".prompt.md") else {
        return false;
    };
    let stem = match without.rfind('/') {
        Some(idx) => &without[idx + 1..],
        None => without,
    };
    !stem.is_empty() && stem.chars().any(|c| c.is_ascii_alphanumeric())
}

pub fn resolve_plan_relative_prompt(raw: &str, fallback_folder: &str) -> Option<String> {
    let mut candidate = raw.trim();
    while let Some(rest) = candidate.strip_prefix("./") {
        candidate = rest;
    }
    if !has_prompt_filename_stem(candidate) {
        return None;
    }
    let resolved = if candidate.starts_with("../")
        && !candidate
            .bytes()
            .any(|b| b == b'\\' || b <= 0x1f || b == 0x7f)
    {
        normalize_posix_path(&join_posix("product", candidate))
    } else if !candidate.contains('/') && !fallback_folder.is_empty() {
        format!("{fallback_folder}/{candidate}")
    } else {
        candidate.to_string()
    };
    let norm = normalize_repo_path(&resolved)?;
    if has_prompt_filename_stem(&norm) {
        Some(norm)
    } else {
        None
    }
}

pub fn unique_sorted(items: impl IntoIterator<Item = String>) -> Vec<String> {
    let set: BTreeSet<String> = items.into_iter().collect();
    set.into_iter().collect()
}

pub fn parse_section_table_rows(
    text: &str,
    section_name: &str,
    case_insensitive: bool,
) -> (Option<Vec<String>>, Vec<Vec<String>>, Option<SectionBlock>) {
    let Some(sec) = find_section_lines(text, section_name, case_insensitive) else {
        return (None, Vec::new(), None);
    };
    let mut table_lines: Vec<Vec<String>> = sec
        .lines()
        .iter()
        .filter(|item| item.text().trim_start().starts_with('|'))
        .map(|item| table_cells(item.text()))
        .collect();
    if table_lines.is_empty() {
        return (None, Vec::new(), Some(sec));
    }
    let heading = table_lines.remove(0);
    let rows = table_lines
        .into_iter()
        .filter(|cells| !is_separator_row(cells))
        .collect();
    (Some(heading), rows, Some(sec))
}

pub fn map_table_rows(heading: &[String], rows: &[Vec<String>]) -> Vec<BTreeMap<String, String>> {
    rows.iter()
        .map(|cells| {
            heading
                .iter()
                .enumerate()
                .map(|(i, k)| (k.clone(), cells.get(i).cloned().unwrap_or_default()))
                .collect()
        })
        .collect()
}

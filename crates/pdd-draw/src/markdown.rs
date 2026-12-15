// Prompt: prompts/cli/prompt-draw.prompt.md

//! Markdown parsing helpers matching `render_prompt_svg_v52.py` §1.

use regex::Regex;
use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;

pub const TAKES_COLS: &[&str] = &["takes", "inputs"];
pub const RETURNS_COLS: &[&str] = &["returns", "outputs"];
pub const ERROR_COLS: &[&str] = &["errors"];
pub const EXIT_COLS: &[&str] = &["exit codes"];
pub const TAG_COLS: &[&str] = &["tag#id"];
pub const CALLS_COLS: &[&str] = &["calls"];
pub const SUMMARY_COLS: &[&str] = &["summary", "description", "purpose"];
pub const EMPTY_CELLS: &[&str] = &["", "-", "—", "–", "none", "n/a"];

pub fn uniq<T: Eq + std::hash::Hash + Clone>(iter: impl IntoIterator<Item = T>) -> Vec<T> {
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    for item in iter {
        if seen.insert(item.clone()) {
            out.push(item);
        }
    }
    out
}

/// Find non-image Markdown links `[label](target)` (`(?<!!)\[([^\]]+)\]\(([^)\s]+)\)`).
pub fn find_links(s: &str) -> Vec<(String, String)> {
    let bytes = s.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'[' && (i == 0 || bytes[i - 1] != b'!') {
            if let Some(rel_close) = s[i + 1..].find(']') {
                let close = i + 1 + rel_close;
                if close > i + 1 && bytes.get(close + 1) == Some(&b'(') {
                    let target_start = close + 2;
                    let mut j = target_start;
                    while j < bytes.len() {
                        let ch = s[j..].chars().next().unwrap();
                        if ch == ')' || ch.is_whitespace() {
                            break;
                        }
                        j += ch.len_utf8();
                    }
                    if j > target_start && bytes.get(j) == Some(&b')') {
                        out.push((s[i + 1..close].to_string(), s[target_start..j].to_string()));
                        i = j + 1;
                        continue;
                    }
                }
            }
        }
        i += 1;
    }
    out
}

fn replace_images_with_alt(s: &str) -> String {
    static IMG_RE: OnceLock<Regex> = OnceLock::new();
    let re = IMG_RE.get_or_init(|| Regex::new(r"!\[([^\]]*)\]\([^)]*\)").expect("re"));
    re.replace_all(s, "$1").into_owned()
}

fn replace_links_with_label(s: &str) -> String {
    let bytes = s.as_bytes();
    let mut out = String::with_capacity(s.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'[' && (i == 0 || bytes[i - 1] != b'!') {
            if let Some(rel_close) = s[i + 1..].find(']') {
                let close = i + 1 + rel_close;
                if close > i + 1 && bytes.get(close + 1) == Some(&b'(') {
                    let target_start = close + 2;
                    let mut j = target_start;
                    while j < bytes.len() {
                        let ch = s[j..].chars().next().unwrap();
                        if ch == ')' || ch.is_whitespace() {
                            break;
                        }
                        j += ch.len_utf8();
                    }
                    if j > target_start && bytes.get(j) == Some(&b')') {
                        out.push_str(&s[i + 1..close]);
                        i = j + 1;
                        continue;
                    }
                }
            }
        }
        let ch = s[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

/// Markdown inline text -> plain text.
pub fn plain(s: &str) -> String {
    let s = replace_images_with_alt(s);
    let s = replace_links_with_label(&s);
    s.replace("**", "")
        .replace('`', "")
        .replace("\\|", "|")
        .trim()
        .to_string()
}

/// Split one Markdown table row on unescaped `|`.
pub fn split_row(line: &str) -> Vec<String> {
    let mut s = line.trim();
    if let Some(rest) = s.strip_prefix('|') {
        s = rest;
    }
    if s.ends_with('|') && !s.ends_with("\\|") {
        s = &s[..s.len() - 1];
    }
    let bytes = s.as_bytes();
    let mut parts = Vec::new();
    let mut start = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'|' && (i == 0 || bytes[i - 1] != b'\\') {
            parts.push(s[start..i].trim().to_string());
            start = i + 1;
        }
        i += 1;
    }
    parts.push(s[start..].trim().to_string());
    parts
}

pub fn strip_fences<'a>(lines: &[&'a str]) -> Vec<&'a str> {
    let mut out = Vec::with_capacity(lines.len());
    let mut fence = false;
    for &ln in lines {
        if ln.trim_start().starts_with("```") {
            fence = !fence;
            continue;
        }
        if !fence {
            out.push(ln);
        }
    }
    out
}

/// Return `(preamble, [(heading, body_lines)])`. Fenced code is ignored.
pub fn split_sections<'a>(
    lines: &[&'a str],
    marker: &str,
) -> (Vec<&'a str>, Vec<(String, Vec<&'a str>)>) {
    let prefix = format!("{marker} ");
    let mut pre = Vec::new();
    let mut out: Vec<(String, Vec<&'a str>)> = Vec::new();
    let mut fence = false;
    for &ln in lines {
        if ln.trim_start().starts_with("```") {
            fence = !fence;
        }
        if !fence && ln.starts_with(&prefix) {
            out.push((ln[prefix.len()..].trim().to_string(), Vec::new()));
        } else if let Some(cur) = out.last_mut() {
            cur.1.push(ln);
        } else {
            pre.push(ln);
        }
    }
    (pre, out)
}

pub type Table = (Vec<String>, Vec<HashMap<String, String>>);

/// Every table as `(headers, rows)`. A row maps lowercase header -> raw cell.
/// `<details>` and `<summary>` lines are not table lines, so a folded table reads identically.
pub fn tables(lines: &[&str]) -> Vec<Table> {
    let mut stripped = strip_fences(lines);
    stripped.push("");
    let mut out = Vec::new();
    let mut block: Vec<&str> = Vec::new();
    for ln in stripped {
        if ln.trim().starts_with('|') {
            block.push(ln);
            continue;
        }
        if block.len() >= 3 {
            let head: Vec<String> = split_row(block[0]).into_iter().map(|c| plain(&c)).collect();
            let keys: Vec<String> = head.iter().map(|h| h.to_lowercase()).collect();
            let mut rows = Vec::new();
            for &r in &block[2..] {
                let cells = split_row(r);
                let mut map = HashMap::new();
                for (k, v) in keys.iter().zip(cells) {
                    map.insert(k.clone(), v);
                }
                rows.push(map);
            }
            out.push((head, rows));
        }
        block.clear();
    }
    out
}

/// Top-level bullets with wrapped lines joined.
pub fn bullets(lines: &[&str]) -> Vec<String> {
    static BULLET_RE: OnceLock<Regex> = OnceLock::new();
    let re = BULLET_RE.get_or_init(|| Regex::new(r"^(\s*)(?:[-*+]|\d+[.)])\s+(.*)").expect("re"));
    let mut out: Vec<String> = Vec::new();
    let mut open = false;
    for ln in strip_fences(lines) {
        if let Some(cap) = re.captures(ln) {
            open = cap[1].is_empty();
            if open {
                out.push(cap[2].trim().to_string());
            }
        } else if !ln.trim().is_empty() && open && !ln.trim_start().starts_with(['|', '#', '<']) {
            if let Some(last) = out.last_mut() {
                last.push(' ');
                last.push_str(ln.trim());
            }
        } else {
            open = false;
        }
    }
    out
}

/// Leading `--- key: value ---` block -> `(map, rest of text)`.
pub fn parse_front(text: &str) -> (HashMap<String, String>, String) {
    let lines: Vec<&str> = text.lines().collect();
    if lines.first().is_some_and(|l| l.trim() == "---") {
        for i in 1..lines.len() {
            if lines[i].trim() == "---" {
                let mut front = HashMap::new();
                for &ln in &lines[1..i] {
                    if let Some((k, v)) = ln.split_once(':') {
                        if !ln.starts_with([' ', '#', '-']) {
                            let val = v.trim().trim_matches(|c| c == '"' || c == '\'').to_string();
                            front.insert(k.trim().to_string(), val);
                        }
                    }
                }
                return (front, lines[i + 1..].join("\n"));
            }
        }
    }
    (HashMap::new(), text.to_string())
}

pub fn find_code_spans(raw: &str) -> Vec<String> {
    static CODE_RE: OnceLock<Regex> = OnceLock::new();
    let re = CODE_RE.get_or_init(|| Regex::new(r"`([^`\n]+)`").expect("re"));
    re.captures_iter(raw).map(|c| c[1].to_string()).collect()
}

pub fn cell_codes(raw: Option<&str>) -> Vec<String> {
    find_code_spans(raw.unwrap_or(""))
        .into_iter()
        .map(|c| c.trim().to_string())
        .collect()
}

pub fn find_main_signature(body_text: &str) -> String {
    static MAIN_RE: OnceLock<Regex> = OnceLock::new();
    static WS_RE: OnceLock<Regex> = OnceLock::new();
    let re =
        MAIN_RE.get_or_init(|| Regex::new(r"`(main\s*\(\s*(?:\{\s*)?argv\b[^`]*)`").expect("re"));
    let ws = WS_RE.get_or_init(|| Regex::new(r"\s+").expect("re"));
    match re.captures(body_text) {
        Some(cap) => ws.replace_all(&cap[1], " ").into_owned(),
        None => String::new(),
    }
}

/// Extract the body lines strictly inside the authoritative
/// `<details><summary>Inputs, outputs &amp; dependencies</summary> ... </details>` block.
///
/// Ignores fenced code blocks and unrelated `<details>` blocks. Returns:
/// - `Ok(Some(lines))` when found and cleanly closed,
/// - `Ok(None)` when no authoritative `<details>` block exists,
/// - `Err(msg)` when the authoritative block is unclosed or duplicated.
pub fn extract_authoritative_details<'a>(
    lines: &[&'a str],
) -> Result<Option<Vec<&'a str>>, String> {
    Ok(authoritative_details(lines)?.map(|(_, body)| body))
}

pub(crate) fn authoritative_details<'a>(
    lines: &[&'a str],
) -> Result<Option<(usize, Vec<&'a str>)>, String> {
    static OPEN_RE: OnceLock<Regex> = OnceLock::new();
    static CLOSE_RE: OnceLock<Regex> = OnceLock::new();
    static SUMMARY_RE: OnceLock<Regex> = OnceLock::new();
    static TAG_RE: OnceLock<Regex> = OnceLock::new();

    let open_re = OPEN_RE.get_or_init(|| Regex::new(r"(?i)^ {0,3}<details\b[^>]*>").expect("re"));
    let close_re = CLOSE_RE.get_or_init(|| Regex::new(r"(?i)^ {0,3}</details\s*>").expect("re"));
    let summary_re = SUMMARY_RE
        .get_or_init(|| Regex::new(r"(?i)<summary\b[^>]*>([\s\S]*?)</summary\s*>").expect("re"));
    let tag_re =
        TAG_RE.get_or_init(|| Regex::new(r"(?i)</?(?:b|strong|em|i)(?:\s[^>]*)?>").expect("re"));

    let normalize_summary = |raw: &str| -> String {
        let stripped = tag_re.replace_all(raw, "");
        let decoded = stripped
            .replace("&amp;", "&")
            .replace("&AMP;", "&")
            .replace("&#38;", "&");
        decoded
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" ")
            .to_lowercase()
    };

    let mut found = None;
    let mut fence: Option<(char, usize)> = None;
    let mut i = 0usize;

    while i < lines.len() {
        let ln = lines[i];
        if update_fence(ln, &mut fence) || fence.is_some() {
            i += 1;
            continue;
        }
        let Some(open_m) = open_re.find(ln) else {
            i += 1;
            continue;
        };

        // Check for `<summary>...</summary>` on the same line or the next non-empty line.
        let same_rest = &ln[open_m.end()..];
        let mut summary_text: Option<String> = None;
        let mut body_start = i + 1;
        let mut first_inline_tail: Option<&'a str> = None;

        if let Some(cap) = summary_re.captures(same_rest) {
            summary_text = Some(normalize_summary(&cap[1]));
            let after = same_rest[cap.get(0).unwrap().end()..].trim();
            if !after.is_empty() {
                first_inline_tail = Some(after);
            }
        } else {
            let mut j = i + 1;
            while j < lines.len() && lines[j].trim().is_empty() {
                j += 1;
            }
            if j < lines.len() {
                if let Some(cap) = summary_re.captures(lines[j]) {
                    summary_text = Some(normalize_summary(&cap[1]));
                    body_start = j + 1;
                    let after = lines[j][cap.get(0).unwrap().end()..].trim();
                    if !after.is_empty() {
                        first_inline_tail = Some(after);
                    }
                }
            }
        }

        let is_authoritative = summary_text.as_deref() == Some("inputs, outputs & dependencies");
        if !is_authoritative {
            i += 1;
            continue;
        }

        if found.is_some() {
            return Err("multiple Inputs, outputs & dependencies <details> blocks".to_string());
        }

        let mut inner: Vec<&'a str> = Vec::new();
        let mut closed = false;
        let mut depth = 1usize;

        if let Some(tail) = first_inline_tail {
            if close_re.is_match(tail) {
                closed = true;
            } else {
                inner.push(tail);
            }
        }

        let mut k = body_start;
        while !closed && k < lines.len() {
            let cur = lines[k];
            if update_fence(cur, &mut fence) || fence.is_some() {
                inner.push(cur);
                k += 1;
                continue;
            }
            if open_re.is_match(cur) {
                depth += 1;
                inner.push(cur);
                k += 1;
                continue;
            }
            if close_re.is_match(cur) {
                depth -= 1;
                if depth == 0 {
                    closed = true;
                    k += 1;
                    break;
                }
            }
            inner.push(cur);
            k += 1;
        }

        if !closed {
            return Err("unclosed <details> block for Inputs, outputs & dependencies".to_string());
        }
        found = Some((i, inner));
        i = k;
    }

    Ok(found)
}

pub(crate) fn update_fence(ln: &str, fence: &mut Option<(char, usize)>) -> bool {
    let trimmed = ln.trim_start_matches(' ');
    let leading = ln.len() - trimmed.len();
    if leading > 3 {
        return false;
    }
    if let Some((fch, flen)) = *fence {
        let run = trimmed.chars().take_while(|&c| c == fch).count();
        if run >= flen && trimmed[run..].trim().is_empty() {
            *fence = None;
            return true;
        }
        return false;
    }
    if trimmed.starts_with("```") || trimmed.starts_with("~~~") {
        let fch = trimmed.chars().next().unwrap();
        let run = trimmed.chars().take_while(|&c| c == fch).count();
        let rest = &trimmed[run..];
        if !(fch == '`' && rest.contains('`')) {
            *fence = Some((fch, run));
            return true;
        }
    }
    false
}

/// Numbers first, in number order (`400 401 403`, `0 done` `1 data problem`); then A to Z.
pub fn sort_codes(codes: impl IntoIterator<Item = String>) -> Vec<String> {
    static NUM_RE: OnceLock<Regex> = OnceLock::new();
    let re = NUM_RE.get_or_init(|| Regex::new(r"^\d+").expect("re"));
    let mut items = uniq(codes);
    items.sort_by(|a, b| {
        let key = |c: &String| -> (u8, i64, String) {
            if let Some(m) = re.find(c) {
                let num = m.as_str().parse::<i64>().unwrap_or(0);
                (0, num, c.clone())
            } else {
                (1, 0, c.to_lowercase())
            }
        };
        key(a).cmp(&key(b))
    });
    items
}

/// Extract optional first-sentence descriptions from `### <op>` body sections outside
/// fenced code blocks and outside `<details>...</details>` blocks.
pub fn extract_op_subtitles(all_lines: &[&str]) -> HashMap<String, String> {
    static OPEN_DETAILS: OnceLock<Regex> = OnceLock::new();
    static CLOSE_DETAILS: OnceLock<Regex> = OnceLock::new();
    let open_d = OPEN_DETAILS.get_or_init(|| Regex::new(r"(?i)^ {0,3}<details\b").expect("re"));
    let close_d =
        CLOSE_DETAILS.get_or_init(|| Regex::new(r"(?i)^ {0,3}</details\s*>").expect("re"));

    let mut out = HashMap::new();
    let mut fence = false;
    let mut details_depth = 0usize;
    let mut i = 0usize;

    while i < all_lines.len() {
        let ln = all_lines[i];
        let trimmed = ln.trim();
        if trimmed.starts_with("```") || trimmed.starts_with("~~~") {
            fence = !fence;
            i += 1;
            continue;
        }
        if fence {
            i += 1;
            continue;
        }
        if open_d.is_match(ln) {
            details_depth += 1;
            if close_d.is_match(ln) {
                details_depth = details_depth.saturating_sub(1);
            }
            i += 1;
            continue;
        }
        if details_depth > 0 {
            if close_d.is_match(ln) {
                details_depth -= 1;
            }
            i += 1;
            continue;
        }
        if let Some(raw_h) = ln.strip_prefix("### ") {
            let key = plain(raw_h);
            i += 1;
            if key.is_empty() || out.contains_key(&key) {
                continue;
            }
            // Skip blank lines immediately after heading
            while i < all_lines.len() && all_lines[i].trim().is_empty() {
                i += 1;
            }
            // Collect first plain paragraph lines (stop at heading, list, table, blockquote, HTML, fence)
            let mut para_parts: Vec<&str> = Vec::new();
            while i < all_lines.len() {
                let p = all_lines[i].trim();
                if p.is_empty()
                    || p.starts_with('#')
                    || p.starts_with('|')
                    || p.starts_with('>')
                    || p.starts_with('<')
                    || p.starts_with("```")
                    || p.starts_with("~~~")
                    || p.starts_with("- ")
                    || p.starts_with("* ")
                    || p.starts_with("+ ")
                {
                    break;
                }
                para_parts.push(p);
                i += 1;
            }
            if !para_parts.is_empty() {
                let joined = plain(&para_parts.join(" "));
                let sentence = first_sentence(&joined);
                if !sentence.is_empty() {
                    out.insert(key, sentence);
                }
            }
            continue;
        }
        i += 1;
    }
    out
}

fn first_sentence(s: &str) -> String {
    let normalized = s.split_whitespace().collect::<Vec<_>>().join(" ");
    let bytes = normalized.as_bytes();
    for (idx, &b) in bytes.iter().enumerate() {
        if b == b'.' {
            let next_is_boundary = idx + 1 == bytes.len() || bytes[idx + 1].is_ascii_whitespace();
            if next_is_boundary {
                return normalized[..idx].trim().to_string();
            }
        }
    }
    normalized.trim_end_matches('.').trim().to_string()
}

/// Raw depth-aware parsed field from a `{ field: type, ... }` Markdown cell.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedObjectField {
    pub name: String,
    pub optional: bool,
    pub raw_type: Option<String>,
    pub nested_kind: Option<NestedObjectKind>,
    pub children: Vec<ParsedObjectField>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NestedObjectKind {
    Object { nullable: bool },
    ArrayOfObjects { nullable: bool },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedObjectCell {
    pub source: Option<String>,
    pub union_suffix: Option<String>,
    pub fields: Vec<ParsedObjectField>,
}

/// Find the byte index of the closing delimiter matching `s[open_idx]`, respecting nested
/// `{}`, `[]`, `()`, `<>`, and single/double quoted strings with backslash escapes.
fn find_matching_close(s: &str, open_idx: usize) -> Option<usize> {
    let bytes = s.as_bytes();
    let open = *bytes.get(open_idx)?;
    let target_close = match open {
        b'{' => b'}',
        b'[' => b']',
        b'(' => b')',
        b'<' => b'>',
        _ => return None,
    };
    let mut stack: Vec<u8> = vec![target_close];
    let mut quote: Option<u8> = None;
    let mut escaped = false;
    let mut i = open_idx + 1;
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = quote {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == q {
                quote = None;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' | b'\'' => quote = Some(b),
            b'{' => stack.push(b'}'),
            b'[' => stack.push(b']'),
            b'(' => stack.push(b')'),
            b'<' => stack.push(b'>'),
            b'}' | b']' | b')' => {
                if stack.last().copied() != Some(b) {
                    return None;
                }
                stack.pop();
                if stack.is_empty() {
                    return Some(i);
                }
            }
            b'>' if stack.last().copied() == Some(b'>') => {
                stack.pop();
                if stack.is_empty() {
                    return Some(i);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// Split `s` on depth-0 commas, respecting quotes and nested `{}`, `[]`, `()`, `<>`.
fn split_top_level_commas(s: &str) -> Option<Vec<&str>> {
    let bytes = s.as_bytes();
    let mut parts = Vec::new();
    let mut stack: Vec<u8> = Vec::new();
    let mut quote: Option<u8> = None;
    let mut escaped = false;
    let mut start = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = quote {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == q {
                quote = None;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' | b'\'' => quote = Some(b),
            b'{' => stack.push(b'}'),
            b'[' => stack.push(b']'),
            b'(' => stack.push(b')'),
            b'<' => stack.push(b'>'),
            b'}' | b']' | b')' => {
                if stack.last().copied() != Some(b) {
                    return None;
                }
                stack.pop();
            }
            b'>' => {
                if stack.last().copied() == Some(b'>') {
                    stack.pop();
                }
            }
            b',' if stack.is_empty() => {
                parts.push(s[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    if quote.is_some() || !stack.is_empty() {
        return None;
    }
    let tail = s[start..].trim();
    if !tail.is_empty() {
        parts.push(tail);
    }
    Some(parts)
}

/// Split one entry on the first depth-0 `:`.
fn split_first_top_level_colon(s: &str) -> Option<(&str, Option<&str>)> {
    let bytes = s.as_bytes();
    let mut stack: Vec<u8> = Vec::new();
    let mut quote: Option<u8> = None;
    let mut escaped = false;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = quote {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == q {
                quote = None;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' | b'\'' => quote = Some(b),
            b'{' => stack.push(b'}'),
            b'[' => stack.push(b']'),
            b'(' => stack.push(b')'),
            b'<' => stack.push(b'>'),
            b'}' | b']' | b')' => {
                if stack.last().copied() != Some(b) {
                    return None;
                }
                stack.pop();
            }
            b'>' => {
                if stack.last().copied() == Some(b'>') {
                    stack.pop();
                }
            }
            b':' if stack.is_empty() => {
                return Some((s[..i].trim(), Some(s[i + 1..].trim())));
            }
            _ => {}
        }
        i += 1;
    }
    if quote.is_some() || !stack.is_empty() {
        return None;
    }
    Some((s.trim(), None))
}

/// Check if a string contains a depth-0 union separator (`|` or ` or `).
pub fn has_top_level_union(s: &str) -> bool {
    let bytes = s.as_bytes();
    let mut stack: Vec<u8> = Vec::new();
    let mut quote: Option<u8> = None;
    let mut escaped = false;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = quote {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == q {
                quote = None;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' | b'\'' => quote = Some(b),
            b'{' => stack.push(b'}'),
            b'[' => stack.push(b']'),
            b'(' => stack.push(b')'),
            b'<' => stack.push(b'>'),
            b'}' | b']' | b')' => {
                if stack.last().copied() == Some(b) {
                    stack.pop();
                }
            }
            b'>' => {
                if stack.last().copied() == Some(b'>') {
                    stack.pop();
                }
            }
            b'|' if stack.is_empty() => return true,
            _ if stack.is_empty()
                && bytes.len() - i >= 4
                && bytes[i..i + 4].eq_ignore_ascii_case(b" or ") =>
            {
                return true;
            }
            _ => {}
        }
        i += 1;
    }
    false
}

/// Strip a single trailing `| null`, `or null`, or shorthand `?` (or leading `null |` /
/// `null or`) if the remaining core has no other depth-0 union separators.
pub fn strip_nullable_suffix(raw: &str) -> (&str, bool) {
    let t = raw.trim();
    let lower = t.to_ascii_lowercase();
    for suffix in [" or null", "| null", "|null", "?"] {
        if lower.ends_with(suffix) {
            let core = t[..t.len() - suffix.len()].trim();
            if !core.is_empty() && !has_top_level_union(core) {
                return (core, true);
            }
        }
    }
    for prefix in ["null or ", "null | ", "null|"] {
        if lower.starts_with(prefix) {
            let core = t[prefix.len()..].trim();
            if !core.is_empty() && !has_top_level_union(core) {
                return (core, true);
            }
        }
    }
    (t, false)
}

fn is_valid_field_name(name: &str) -> bool {
    if name.is_empty() {
        return false;
    }
    if (name.starts_with('"') && name.ends_with('"') && name.len() >= 2)
        || (name.starts_with('\'') && name.ends_with('\'') && name.len() >= 2)
    {
        return !name[1..name.len() - 1].trim().is_empty();
    }
    // Unquoted names need 1 letter or digit, so placeholders like `{ ... }` stay plain text.
    name.chars().any(char::is_alphanumeric)
        && name
            .chars()
            .all(|c| c.is_alphanumeric() || matches!(c, '_' | '-' | '.' | '$'))
}

fn parse_nested_type(
    raw_type: &str,
    depth: usize,
) -> Option<(NestedObjectKind, Vec<ParsedObjectField>)> {
    if depth >= 2 {
        return None;
    }
    let (core, nullable) = strip_nullable_suffix(raw_type);
    let core = core.trim();

    // Case 1: `{ ... }`
    if core.starts_with('{') && find_matching_close(core, 0) == Some(core.len() - 1) {
        let inner = core[1..core.len() - 1].trim();
        let children = parse_object_fields(inner, depth + 1)?;
        return Some((NestedObjectKind::Object { nullable }, children));
    }
    // Case 2: `[{ ... }]`
    if core.starts_with('[') && find_matching_close(core, 0) == Some(core.len() - 1) {
        let inside_arr = core[1..core.len() - 1].trim();
        if inside_arr.starts_with('{')
            && find_matching_close(inside_arr, 0) == Some(inside_arr.len() - 1)
        {
            let inner = inside_arr[1..inside_arr.len() - 1].trim();
            let children = parse_object_fields(inner, depth + 1)?;
            return Some((NestedObjectKind::ArrayOfObjects { nullable }, children));
        }
    }
    // Case 3: `{ ... }[]`
    if let Some(before_arr) = core.strip_suffix("[]") {
        let before_arr = before_arr.trim();
        if before_arr.starts_with('{')
            && find_matching_close(before_arr, 0) == Some(before_arr.len() - 1)
        {
            let inner = before_arr[1..before_arr.len() - 1].trim();
            let children = parse_object_fields(inner, depth + 1)?;
            return Some((NestedObjectKind::ArrayOfObjects { nullable }, children));
        }
    }
    // Case 4: `array<{ ... }>` or `list<{ ... }>`
    let lower = core.to_ascii_lowercase();
    for prefix in ["array<", "list<"] {
        if lower.starts_with(prefix) && core.ends_with('>') {
            let open_angle = prefix.len() - 1;
            if find_matching_close(core, open_angle) == Some(core.len() - 1) {
                let inside = core[prefix.len()..core.len() - 1].trim();
                if inside.starts_with('{')
                    && find_matching_close(inside, 0) == Some(inside.len() - 1)
                {
                    let inner = inside[1..inside.len() - 1].trim();
                    let children = parse_object_fields(inner, depth + 1)?;
                    return Some((NestedObjectKind::ArrayOfObjects { nullable }, children));
                }
            }
        }
    }
    None
}

/// Parse the entries of one `{ ... }` body. Entries without `:` are untyped fields.
fn parse_object_fields(inner: &str, depth: usize) -> Option<Vec<ParsedObjectField>> {
    if inner.is_empty() {
        return None;
    }
    let entries = split_top_level_commas(inner)?;
    if entries.is_empty() {
        return None;
    }
    let mut fields = Vec::with_capacity(entries.len());
    for entry in entries {
        if entry.is_empty() {
            return None;
        }
        let (raw_name, raw_type) = split_first_top_level_colon(entry)?;
        let (base_name, optional) = if let Some(stripped) = raw_name.strip_suffix('?') {
            (stripped.trim(), true)
        } else {
            (raw_name.trim(), false)
        };
        if !is_valid_field_name(base_name) {
            return None;
        }
        let (raw_type_owned, nested_kind, children) = match raw_type {
            Some(rt) => {
                let rt = rt.trim();
                if rt.is_empty() {
                    return None;
                }
                if let Some((nk, kids)) = parse_nested_type(rt, depth) {
                    (Some(rt.to_string()), Some(nk), kids)
                } else {
                    (Some(rt.to_string()), None, Vec::new())
                }
            }
            None => (None, None, Vec::new()),
        };
        fields.push(ParsedObjectField {
            name: base_name.to_string(),
            optional,
            raw_type: raw_type_owned,
            nested_kind,
            children,
        });
    }
    Some(fields)
}

/// Parse trailing qualifiers after the closing `}` of a typed object cell.
/// Accepts optional `(from ...)` parenthetical note and/or trailing union suffix like `| null`
/// or `or null`. Rejects any tail containing another `{ ... }` object or unexpected prose.
fn parse_trailing_qualifiers(tail: &str) -> Option<(Option<String>, Option<String>)> {
    let mut rest = tail.trim();
    if rest.is_empty() {
        return Some((None, None));
    }
    if rest.contains('{') || rest.contains('}') {
        return None;
    }
    let mut source: Option<String> = None;
    let mut union_suffix: Option<String> = None;

    while !rest.is_empty() {
        if rest.starts_with('(') {
            let close = find_matching_close(rest, 0)?;
            let inner = rest[1..close].trim();
            if inner.is_empty() {
                return None;
            }
            if source.is_some() {
                return None;
            }
            source = Some(inner.to_string());
            rest = rest[close + 1..].trim();
        } else if rest.starts_with('|') || rest.to_ascii_lowercase().starts_with("or ") {
            if union_suffix.is_some() {
                return None;
            }
            // Capture union tokens up to any following `(` parenthetical note
            let end = rest.find('(').unwrap_or(rest.len());
            let chunk = rest[..end].trim();
            if chunk.len() <= 1 {
                return None;
            }
            union_suffix = Some(chunk.to_string());
            rest = rest[end..].trim();
        } else {
            return None;
        }
    }
    Some((source, union_suffix))
}

/// Depth-aware parser for object cells `{ field: type, field, ... } (from ...) | null`.
/// Any object with 1 or more valid fields parses, typed or not; untyped fields keep `raw_type: None`.
/// Returns `None` for non-objects, empty `{}`, top-level object unions, or malformed syntax so the
/// caller falls back cleanly to a plain text or contract-pill box.
pub fn parse_object_cell(plain_text: &str) -> Option<ParsedObjectCell> {
    let t = plain_text.trim();
    if !t.starts_with('{') {
        return None;
    }
    let close = find_matching_close(t, 0)?;
    let inner = t[1..close].trim();
    let tail = t[close + 1..].trim();
    let (source, union_suffix) = parse_trailing_qualifiers(tail)?;
    let fields = parse_object_fields(inner, 0)?;
    Some(ParsedObjectCell {
        source,
        union_suffix,
        fields,
    })
}

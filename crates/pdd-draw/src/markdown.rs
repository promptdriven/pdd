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

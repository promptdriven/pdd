//! Deterministic Markdown prompt clause extractor and interpreter citation validator.
//! Exact pure-Rust port of `@promptdriven/runtime-client@1.1.4/src/runtime/prompt-clauses.mjs`.

use crate::client::auth::sha256_hex;
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PromptClause {
    pub id: String,
    pub path: String,
    pub line: usize,
    pub text: String,
}

#[derive(Debug, Clone, Default)]
pub struct ValidatedStepClauses {
    pub present: bool,
    pub valid: Vec<PromptClause>,
    pub dropped: usize,
}

fn atx_heading_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^ {0,3}(#{1,6})(?:[ \t]+(.*?))?[ \t]*#*[ \t]*$").expect("re"))
}

fn setext_underline_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^ {0,3}(=+|-+)[ \t]*$").expect("re"))
}

fn fence_open_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^ {0,3}(`{3,}|~{3,})(.*)$").expect("re"))
}

fn fence_close_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^ {0,3}(`{3,}|~{3,})[ \t]*$").expect("re"))
}

fn thematic_break_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"^ {0,3}(?:(?:\*[ \t]*){3,}|(?:-[ \t]*){3,}|(?:_[ \t]*){3,})$").expect("re")
    })
}

fn list_item_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^([ \t]*)(?:[-+*]|[0-9]{1,9}[.)])[ \t]+(.*)$").expect("re"))
}

fn blockquote_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^ {0,3}(?:>[ \t]?)+").expect("re"))
}

fn table_delim_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(
            r"^\s*\|?\s*:?-{3,}:?\s*(?:\|\s*:?-{3,}:?\s*)+\|?\s*$|^\s*\|\s*:?-{3,}:?\s*\|\s*$",
        )
        .expect("re")
    })
}

fn link_def_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^ {0,3}\[[^\]]+\]:[ \t]*\S").expect("re"))
}

fn bare_html_tag_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)^ {0,3}</?(?:details|summary|div|section|br|hr)\b[^>]*>[ \t]*$")
            .expect("re")
    })
}

fn html_comment_start_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^ {0,3}<!--").expect("re"))
}

fn frontmatter_open_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^---[ \t]*$").expect("re"))
}

fn frontmatter_close_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^(?:---|\.\.\.)[ \t]*$").expect("re"))
}

fn normalize_prose(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut in_ws = true;
    for ch in text.chars() {
        if ch.is_whitespace() {
            if !in_ws {
                out.push(' ');
                in_ws = true;
            }
        } else {
            out.push(ch);
            in_ws = false;
        }
    }
    if out.ends_with(' ') {
        out.pop();
    }
    out
}

fn split_table_cells(line: &str) -> Vec<String> {
    let mut trimmed = line.trim();
    if let Some(rest) = trimmed.strip_prefix('|') {
        trimmed = rest;
    }
    if trimmed.ends_with('|') && !trimmed.ends_with("\\|") {
        trimmed = &trimmed[..trimmed.len() - 1];
    }
    let chars: Vec<char> = trimmed.chars().collect();
    let mut cells = Vec::new();
    let mut current = String::new();
    let mut i = 0usize;
    while i < chars.len() {
        let ch = chars[i];
        if ch == '\\' && i + 1 < chars.len() && chars[i + 1] == '|' {
            current.push('|');
            i += 2;
            continue;
        }
        if ch == '|' {
            cells.push(normalize_prose(&current));
            current.clear();
            i += 1;
            continue;
        }
        current.push(ch);
        i += 1;
    }
    cells.push(normalize_prose(&current));
    cells
}

fn is_table_row_candidate(line: &str) -> bool {
    let trimmed = line.trim();
    if trimmed.is_empty() || !trimmed.contains('|') {
        return false;
    }
    if atx_heading_re().is_match(line)
        || fence_open_re().is_match(line)
        || thematic_break_re().is_match(line)
    {
        return false;
    }
    true
}

fn format_table_row(line: &str) -> String {
    let cells = split_table_cells(line);
    if cells.iter().all(String::is_empty) {
        return String::new();
    }
    cells.join(" | ")
}

fn frontmatter_end_index(lines: &[&str]) -> Option<usize> {
    if lines.len() < 2 || !frontmatter_open_re().is_match(lines[0]) {
        return None;
    }
    for (idx, line) in lines.iter().enumerate().skip(1) {
        if frontmatter_close_re().is_match(line) {
            return Some(idx);
        }
    }
    None
}

struct OpenBlock {
    is_paragraph: bool,
    line: usize,
    parts: Vec<String>,
    in_quote: bool,
}

/// Deterministically split one Markdown prompt's prose into clauses
/// (paragraphs, list items, table data rows, anchored by heading path)
/// with stable `cl-sha256-<16hex>` IDs and 1-based line numbers.
pub fn extract_prompt_clauses(path: &str, text: &str) -> Vec<PromptClause> {
    if path.is_empty() {
        return Vec::new();
    }
    let lines: Vec<&str> = text
        .split('\n')
        .map(|l| l.strip_suffix('\r').unwrap_or(l))
        .collect();
    let mut clauses: Vec<PromptClause> = Vec::new();
    let mut used_ids: HashSet<String> = HashSet::new();
    let mut heading_stack: Vec<(usize, String)> = Vec::new();

    let push_heading = |stack: &mut Vec<(usize, String)>, level: usize, raw_title: &str| {
        let title = normalize_prose(raw_title);
        while let Some((top_level, _)) = stack.last() {
            if *top_level >= level {
                stack.pop();
            } else {
                break;
            }
        }
        if !title.is_empty() {
            stack.push((level, title));
        }
    };

    let emit_clause = |clauses: &mut Vec<PromptClause>,
                       used_ids: &mut HashSet<String>,
                       stack: &[(usize, String)],
                       line_number: usize,
                       raw_text: &str| {
        let normalized = normalize_prose(raw_text);
        if normalized.is_empty() {
            return;
        }
        let anchor = stack
            .iter()
            .map(|(_, t)| t.as_str())
            .collect::<Vec<_>>()
            .join(" > ");
        let payload = format!("{path}\0{anchor}\0{normalized}");
        let digest = sha256_hex(payload.as_bytes());
        let base = format!("cl-sha256-{}", &digest[..16]);
        let mut id = base.clone();
        let mut n = 2usize;
        while used_ids.contains(&id) {
            id = format!("{base}-{n}");
            n += 1;
        }
        used_ids.insert(id.clone());
        clauses.push(PromptClause {
            id,
            path: path.to_string(),
            line: line_number,
            text: normalized,
        });
    };

    let mut block: Option<OpenBlock> = None;
    let flush_block = |block: &mut Option<OpenBlock>,
                       clauses: &mut Vec<PromptClause>,
                       used_ids: &mut HashSet<String>,
                       stack: &[(usize, String)]| {
        if let Some(b) = block.take() {
            emit_clause(clauses, used_ids, stack, b.line, &b.parts.join(" "));
        }
    };

    let mut i = frontmatter_end_index(&lines)
        .map(|idx| idx + 1)
        .unwrap_or(0);
    let mut fence: Option<(char, usize)> = None;
    let mut in_comment = false;

    while i < lines.len() {
        let raw_line = lines[i];
        let line_number = i + 1;

        if let Some((f_char, f_len)) = fence {
            if let Some(caps) = fence_close_re().captures(raw_line) {
                let marker = &caps[1];
                if marker.starts_with(f_char) && marker.len() >= f_len {
                    fence = None;
                }
            }
            i += 1;
            continue;
        }

        if in_comment {
            if raw_line.contains("-->") {
                in_comment = false;
            }
            i += 1;
            continue;
        }

        if raw_line.trim().is_empty() {
            flush_block(&mut block, &mut clauses, &mut used_ids, &heading_stack);
            i += 1;
            continue;
        }

        if html_comment_start_re().is_match(raw_line) {
            flush_block(&mut block, &mut clauses, &mut used_ids, &heading_stack);
            if let Some(open_pos) = raw_line.find("<!--") {
                if !raw_line[open_pos + 4..].contains("-->") {
                    in_comment = true;
                }
            }
            i += 1;
            continue;
        }

        if let Some(caps) = fence_open_re().captures(raw_line) {
            let marker = &caps[1];
            let info = &caps[2];
            if !(marker.starts_with('`') && info.contains('`')) {
                flush_block(&mut block, &mut clauses, &mut used_ids, &heading_stack);
                if let Some(ch) = marker.chars().next() {
                    fence = Some((ch, marker.len()));
                }
                i += 1;
                continue;
            }
        }

        if let Some(ref b) = block {
            if b.is_paragraph && !b.in_quote && setext_underline_re().is_match(raw_line) {
                let level = if raw_line.trim().starts_with('=') {
                    1
                } else {
                    2
                };
                let title = b.parts.join(" ");
                push_heading(&mut heading_stack, level, &title);
                block = None;
                i += 1;
                continue;
            }
        }

        if thematic_break_re().is_match(raw_line) {
            flush_block(&mut block, &mut clauses, &mut used_ids, &heading_stack);
            i += 1;
            continue;
        }

        if let Some(caps) = atx_heading_re().captures(raw_line) {
            flush_block(&mut block, &mut clauses, &mut used_ids, &heading_stack);
            let level = caps[1].len();
            let title = caps.get(2).map(|m| m.as_str()).unwrap_or("");
            push_heading(&mut heading_stack, level, title);
            i += 1;
            continue;
        }

        if bare_html_tag_re().is_match(raw_line)
            || (block.is_none() && link_def_re().is_match(raw_line))
        {
            flush_block(&mut block, &mut clauses, &mut used_ids, &heading_stack);
            i += 1;
            continue;
        }

        if is_table_row_candidate(raw_line)
            && i + 1 < lines.len()
            && table_delim_re().is_match(lines[i + 1])
        {
            flush_block(&mut block, &mut clauses, &mut used_ids, &heading_stack);
            i += 2;
            while i < lines.len() {
                let row_line = lines[i];
                if !is_table_row_candidate(row_line) || table_delim_re().is_match(row_line) {
                    break;
                }
                let formatted = format_table_row(row_line);
                if !formatted.is_empty() {
                    emit_clause(
                        &mut clauses,
                        &mut used_ids,
                        &heading_stack,
                        i + 1,
                        &formatted,
                    );
                }
                i += 1;
            }
            continue;
        }

        let (in_quote, line) = if let Some(m) = blockquote_re().find(raw_line) {
            (true, &raw_line[m.end()..])
        } else {
            (false, raw_line)
        };

        if line.trim().is_empty() {
            flush_block(&mut block, &mut clauses, &mut used_ids, &heading_stack);
            i += 1;
            continue;
        }

        if in_quote {
            if let Some(caps) = atx_heading_re().captures(line) {
                flush_block(&mut block, &mut clauses, &mut used_ids, &heading_stack);
                let level = caps[1].len();
                let title = caps.get(2).map(|m| m.as_str()).unwrap_or("");
                push_heading(&mut heading_stack, level, title);
                i += 1;
                continue;
            }
        }

        if let Some(caps) = list_item_re().captures(line) {
            flush_block(&mut block, &mut clauses, &mut used_ids, &heading_stack);
            block = Some(OpenBlock {
                is_paragraph: false,
                line: line_number,
                parts: vec![caps[2].to_string()],
                in_quote,
            });
            i += 1;
            continue;
        }

        if let Some(ref mut b) = block {
            if b.in_quote != in_quote {
                flush_block(&mut block, &mut clauses, &mut used_ids, &heading_stack);
                block = Some(OpenBlock {
                    is_paragraph: true,
                    line: line_number,
                    parts: vec![line.to_string()],
                    in_quote,
                });
            } else {
                b.parts.push(line.to_string());
            }
        } else {
            block = Some(OpenBlock {
                is_paragraph: true,
                line: line_number,
                parts: vec![line.to_string()],
                in_quote,
            });
        }
        i += 1;
    }

    flush_block(&mut block, &mut clauses, &mut used_ids, &heading_stack);
    clauses
}

/// Build a deterministic flat clause table across all uploaded `.prompt.md` sources,
/// ordered by prompt path then 1-based line number.
pub fn build_clause_table<'a, I>(prompt_sources: I) -> Vec<PromptClause>
where
    I: IntoIterator<Item = (&'a str, &'a str)>,
{
    let mut sorted: Vec<(&'a str, &'a str)> = prompt_sources
        .into_iter()
        .filter(|(path, _)| path.ends_with(".prompt.md"))
        .collect();
    sorted.sort_by(|a, b| a.0.cmp(b.0));
    let mut out = Vec::new();
    for (path, text) in sorted {
        out.extend(extract_prompt_clauses(path, text));
    }
    out
}

pub fn index_clause_table(clauses: &[PromptClause]) -> HashMap<String, PromptClause> {
    let mut index = HashMap::new();
    for entry in clauses {
        if !entry.id.is_empty()
            && !entry.path.is_empty()
            && entry.line >= 1
            && !entry.text.is_empty()
        {
            index
                .entry(entry.id.clone())
                .or_insert_with(|| entry.clone());
        }
    }
    index
}

pub fn validate_step_clauses(
    raw_clauses: Option<&Value>,
    clause_index: &HashMap<String, PromptClause>,
) -> ValidatedStepClauses {
    let Some(arr) = raw_clauses.and_then(Value::as_array) else {
        return ValidatedStepClauses::default();
    };
    let mut valid = Vec::new();
    let mut seen = HashSet::new();
    let mut dropped = 0usize;
    for item in arr {
        if let Some(id) = item.as_str() {
            if let Some(entry) = clause_index.get(id) {
                if seen.insert(id.to_string()) {
                    valid.push(entry.clone());
                }
            } else {
                dropped += 1;
            }
        } else {
            dropped += 1;
        }
    }
    ValidatedStepClauses {
        present: true,
        valid,
        dropped,
    }
}

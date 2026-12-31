// Prompt: prompts/cli/test-selection.prompt.md

pub use crate::discovery::operations::parse_plain_markdown_operations;
use crate::discovery::preflight::schema::show_str;
use crate::prompt_meta::interface_blocks;
use regex::Regex;
use std::collections::HashSet;
use std::sync::OnceLock;

pub(crate) const BUILTIN_STDLIB_PORTS: &[&str] = &[
    "calc.eval",
    "bytes.measure",
    "hash.sha256",
    "json.query",
    "text.template",
    "json.pick",
    "json.merge",
    "regex.extract",
    "csv.parse",
    "crypto.sha256_canonical_json",
    "id.random",
];

pub(crate) const DEFAULT_STATE_PORTS: &[&str] = &["kv.get", "kv.put", "world.read", "world.write"];

#[derive(Debug, Clone)]
pub struct PlainMarkdownCall {
    pub valid: bool,
    pub raw: String,
    pub module: String,
    pub operation: String,
    pub full: String,
    pub reason: String,
    pub line: usize,
    pub(crate) source_operation: Option<String>,
    pub(crate) explicit_peer: bool,
    pub(crate) operation_section: bool,
}

impl PlainMarkdownCall {
    pub fn source_operation(&self) -> Option<&str> {
        self.source_operation.as_deref()
    }
}

fn contains_ascii_ci(haystack: &[u8], needle_lower: &[u8]) -> bool {
    if needle_lower.is_empty() {
        return true;
    }
    if haystack.len() < needle_lower.len() {
        return false;
    }
    let first_lo = needle_lower[0];
    let first_hi = first_lo.to_ascii_uppercase();
    let end = haystack.len() - needle_lower.len();
    let mut i = 0usize;
    while i <= end {
        let b = haystack[i];
        if (b == first_lo || b == first_hi)
            && haystack[i..i + needle_lower.len()].eq_ignore_ascii_case(needle_lower)
        {
            return true;
        }
        i += 1;
    }
    false
}

fn strip_interface_blocks(text: &str) -> String {
    let blocks = interface_blocks(text);
    if blocks.is_empty() {
        return text.to_string();
    }
    let mut out = String::with_capacity(text.len());
    let mut cursor = 0usize;
    for blk in blocks {
        if blk.full_start() >= cursor {
            out.push_str(&text[cursor..blk.full_start()]);
            cursor = blk.full_end();
        }
    }
    out.push_str(&text[cursor..]);
    out
}

fn strip_fences_and_comments(text: &str) -> Vec<String> {
    let without_iface = strip_interface_blocks(text);
    static CLOSE_FENCE_RE: OnceLock<Regex> = OnceLock::new();
    static OPEN_FENCE_RE: OnceLock<Regex> = OnceLock::new();
    static INLINE_COMMENT_RE: OnceLock<Regex> = OnceLock::new();
    let close_re =
        CLOSE_FENCE_RE.get_or_init(|| Regex::new(r"^ {0,3}(`{3,}|~{3,})[ \t]*$").expect("re"));
    let open_re = OPEN_FENCE_RE.get_or_init(|| Regex::new(r"^ {0,3}(`{3,}|~{3,})").expect("re"));
    let comment_re =
        INLINE_COMMENT_RE.get_or_init(|| Regex::new(r"(?s)<!--[\s\S]*?-->").expect("re"));

    let mut out = Vec::new();
    let mut fence: Option<(u8, usize)> = None;
    let mut in_comment = false;

    for raw_line in without_iface.split('\n') {
        let mut line = raw_line.strip_suffix('\r').unwrap_or(raw_line).to_string();
        if let Some((fch, flen)) = fence {
            out.push(String::new());
            if let Some(cap) = close_re.captures(&line) {
                let marker = &cap[1];
                if marker.as_bytes()[0] == fch && marker.len() >= flen {
                    fence = None;
                }
            }
            continue;
        }
        if in_comment {
            if let Some(end_idx) = line.find("-->") {
                line = line[end_idx + 3..].to_string();
                in_comment = false;
            } else {
                out.push(String::new());
                continue;
            }
        }
        if line.contains("<!--") {
            line = comment_re.replace_all(&line, "").into_owned();
            if let Some(open_idx) = line.find("<!--") {
                line.truncate(open_idx);
                in_comment = true;
            }
        }
        if let Some(cap) = open_re.captures(&line) {
            let marker = &cap[1];
            fence = Some((marker.as_bytes()[0], marker.len()));
            out.push(String::new());
            continue;
        }
        out.push(line);
    }
    out
}

fn split_calls_list(raw: &str) -> Vec<String> {
    let mut items = Vec::new();
    let mut current = String::new();
    let mut paren_depth = 0usize;
    let mut bracket_depth = 0usize;
    let mut in_tick = false;
    for ch in raw.chars() {
        if ch == '`' {
            in_tick = !in_tick;
            current.push(ch);
            continue;
        }
        if !in_tick {
            if ch == '(' {
                paren_depth += 1;
            } else if ch == ')' && paren_depth > 0 {
                paren_depth -= 1;
            } else if ch == '[' {
                bracket_depth += 1;
            } else if ch == ']' && bracket_depth > 0 {
                bracket_depth -= 1;
            } else if (ch == ',' || ch == ';') && paren_depth == 0 && bracket_depth == 0 {
                let trimmed = current.trim();
                if !trimmed.is_empty() {
                    items.push(trimmed.to_string());
                }
                current.clear();
                continue;
            }
        }
        current.push(ch);
    }
    let trimmed = current.trim();
    if !trimmed.is_empty() {
        items.push(trimmed.to_string());
    }
    items
}

fn is_none_sentinel(s: &str) -> bool {
    let lower = s.to_ascii_lowercase();
    matches!(
        lower.as_str(),
        "none" | "none." | "n/a" | "n/a." | "(none)" | "—" | "-"
    )
}

fn parse_single_call_token(raw_item: &str, line_no: usize) -> Option<PlainMarkdownCall> {
    let item = raw_item.trim();
    if item.is_empty() || is_none_sentinel(item) {
        return None;
    }
    let candidate = if item.ends_with('.') && !item.ends_with("..") {
        item[..item.len() - 1].trim()
    } else {
        item
    };
    if candidate.is_empty() || is_none_sentinel(candidate) {
        return None;
    }
    let unwrapped = if candidate.len() >= 2
        && candidate.starts_with('`')
        && candidate.ends_with('`')
        && !candidate[1..candidate.len() - 1].contains('`')
    {
        Some(&candidate[1..candidate.len() - 1])
    } else {
        None
    };
    let token = unwrapped.unwrap_or(candidate);
    static STRICT_RE: OnceLock<Regex> = OnceLock::new();
    let strict_re = STRICT_RE.get_or_init(|| {
        Regex::new(r"^([A-Za-z_][A-Za-z0-9_/-]*)\.([A-Za-z_][A-Za-z0-9_-]*)$").expect("re")
    });
    if let Some(cap) = strict_re.captures(token) {
        if !candidate.contains('(')
            && !candidate.contains(')')
            && (unwrapped.is_some() || !candidate.contains('`'))
        {
            let module = cap[1].to_string();
            let operation = cap[2].to_string();
            let full = format!("{module}.{operation}");
            return Some(PlainMarkdownCall {
                valid: true,
                raw: item.to_string(),
                module,
                operation,
                full,
                reason: String::new(),
                line: line_no,
                source_operation: None,
                explicit_peer: false,
                operation_section: false,
            });
        }
    }
    let has_paren = candidate.contains('(') || candidate.contains(')');
    let reason = if has_paren {
        format!(
            "Calls entry {} contains parenthetical prose or malformed syntax; write strictly <module>.<op> without inline annotations.",
            show_str(item)
        )
    } else {
        format!(
            "Calls entry {} is malformed; write strictly <module>.<op>.",
            show_str(item)
        )
    };
    Some(PlainMarkdownCall {
        valid: false,
        raw: item.to_string(),
        module: String::new(),
        operation: String::new(),
        full: String::new(),
        reason,
        line: line_no,
        source_operation: None,
        explicit_peer: false,
        operation_section: false,
    })
}

fn split_table_cells(line: &str) -> Vec<String> {
    let trimmed = line.trim();
    let inner = trimmed.strip_prefix('|').unwrap_or(trimmed);
    let inner = if inner.ends_with('|') && !inner.ends_with("\\|") {
        &inner[..inner.len() - 1]
    } else {
        inner
    };
    let mut cells = Vec::new();
    let mut cur = String::new();
    let mut in_tick = false;
    let mut escaped = false;
    for ch in inner.chars() {
        if escaped {
            cur.push(ch);
            escaped = false;
            continue;
        }
        if ch == '\\' && !in_tick {
            escaped = true;
            cur.push(ch);
            continue;
        }
        if ch == '`' {
            in_tick = !in_tick;
            cur.push(ch);
            continue;
        }
        if ch == '|' && !in_tick {
            cells.push(cur.trim().to_string());
            cur.clear();
            continue;
        }
        cur.push(ch);
    }
    cells.push(cur.trim().to_string());
    cells
}

fn is_table_separator_line(line: &str) -> bool {
    let trimmed = line.trim();
    if !trimmed.contains('-') || !trimmed.contains('|') {
        return false;
    }
    static SEP_RE: OnceLock<Regex> = OnceLock::new();
    let sep_re = SEP_RE.get_or_init(|| Regex::new(r"^[ \t]*:?-{1,}:?[ \t]*$").expect("re"));
    split_table_cells(trimmed)
        .iter()
        .all(|cell| sep_re.is_match(cell))
}

fn parse_calls_table_cell(cell: &str, line_no: usize, entries: &mut Vec<PlainMarkdownCall>) {
    let trimmed = cell.trim();
    if trimmed.is_empty() || is_none_sentinel(trimmed) {
        return;
    }
    if trimmed.contains('`') {
        static TICK_RE: OnceLock<Regex> = OnceLock::new();
        let tick_re = TICK_RE.get_or_init(|| Regex::new(r"`([^`\r\n]+)`").expect("re"));
        for cap in tick_re.captures_iter(trimmed) {
            let span = cap[1].trim();
            if span.is_empty() || is_none_sentinel(span) {
                continue;
            }
            if let Some(parsed) = parse_single_call_token(&format!("`{span}`"), line_no) {
                entries.push(parsed);
            }
        }
        return;
    }
    for piece in split_calls_list(trimmed) {
        if let Some(parsed) = parse_single_call_token(&piece, line_no) {
            entries.push(parsed);
        }
    }
}

pub fn parse_plain_markdown_calls(text: &str) -> Vec<PlainMarkdownCall> {
    if !contains_ascii_ci(text.as_bytes(), b"calls") {
        return Vec::new();
    }
    static HEADING_RE: OnceLock<Regex> = OnceLock::new();
    static DETAILS_CLOSE_RE: OnceLock<Regex> = OnceLock::new();
    static CALLS_SECTION_RE: OnceLock<Regex> = OnceLock::new();
    static OPS_TITLE_RE: OnceLock<Regex> = OnceLock::new();
    static CALLS_FROM_RE: OnceLock<Regex> = OnceLock::new();
    static BULLET_RE: OnceLock<Regex> = OnceLock::new();
    static CALLS_LINE_RE: OnceLock<Regex> = OnceLock::new();
    let heading_re =
        HEADING_RE.get_or_init(|| Regex::new(r"^(#{1,6})[ \t]+(.+?)[ \t]*#*$").expect("re"));
    let details_close_re =
        DETAILS_CLOSE_RE.get_or_init(|| Regex::new(r"(?i)^ {0,3}</details\s*>$").expect("re"));
    let calls_section_re = CALLS_SECTION_RE
        .get_or_init(|| Regex::new(r"(?i)^(?:(?:peer|child|prompt)\s+)?calls$").expect("re"));
    let calls_from_re = CALLS_FROM_RE.get_or_init(|| {
        Regex::new(r"(?i)^(?:(?:peer|child|prompt)[ \t]+)?calls[ \t]+from[ \t]+`?([A-Za-z_][A-Za-z0-9_-]*)`?$").expect("re")
    });
    let ops_title_re = OPS_TITLE_RE.get_or_init(|| {
        Regex::new(
            r"^(?:public\s+)?(?:operations(?:\s+(?:and|&)\s+ports)?|ports|interface|api|commands|controls|routes|triggers|handlers|functions|methods)$",
        )
        .expect("re")
    });
    let bullet_re = BULLET_RE.get_or_init(|| Regex::new(r"^[ \t]*[-*+][ \t]+(.+)$").expect("re"));
    let calls_line_re = CALLS_LINE_RE.get_or_init(|| {
        Regex::new(
            r"(?i)^([ \t]*)(?:[-*+][ \t]+)?(?:\*\*(?:(?:peer|child|prompt)\s+)?calls:\*\*|\*\*(?:(?:peer|child|prompt)\s+)?calls\*\*[ \t]*:|(?:(?:peer|child|prompt)\s+)?calls[ \t]*:)[ \t]*(.*)$",
        )
        .expect("re")
    });

    let lines = strip_fences_and_comments(text);
    let mut entries = Vec::new();
    let mut section_kind: Option<&'static str> = None;
    let mut section_level = 0usize;
    let mut in_calls_list_indent: Option<usize> = None;
    let mut calls_table_col: Option<usize> = None;
    let mut calls_source = None;
    let mut table_operation_col = None;
    let mut explicit_peer = false;
    let local_operations = OnceLock::new();

    let mut idx = 0usize;
    while idx < lines.len() {
        let line = &lines[idx];
        let line_no = idx + 1;
        if details_close_re.is_match(line.trim_end()) {
            section_kind = None;
            section_level = 0;
            in_calls_list_indent = None;
            calls_table_col = None;
            idx += 1;
            continue;
        }
        if let Some(cap) = heading_re.captures(line) {
            let level = cap[1].len();
            let title = cap[2].trim().to_ascii_lowercase();
            in_calls_list_indent = None;
            calls_table_col = None;
            if calls_section_re.is_match(&title) || calls_from_re.is_match(&title) {
                section_kind = Some("calls");
                section_level = level;
                explicit_peer = !title.starts_with("calls");
                calls_source = calls_from_re
                    .captures(cap[2].trim())
                    .map(|m| m[1].to_owned());
            } else if level == 2 && ops_title_re.is_match(&title) {
                section_kind = Some("ops");
                section_level = level;
            } else if section_kind.is_some() && level <= section_level {
                section_kind = None;
                section_level = 0;
            }
            idx += 1;
            continue;
        }
        if section_kind == Some("calls") {
            let trimmed = line.trim();
            if trimmed.is_empty() {
                idx += 1;
                continue;
            }
            if let Some(cap) = bullet_re.captures(line) {
                for piece in split_calls_list(&cap[1]) {
                    if let Some(mut parsed) = parse_single_call_token(&piece, line_no) {
                        parsed.source_operation.clone_from(&calls_source);
                        parsed.explicit_peer = explicit_peer;
                        parsed.operation_section = calls_source.is_some();
                        entries.push(parsed);
                    }
                }
            } else if !is_none_sentinel(trimmed) {
                for piece in split_calls_list(trimmed) {
                    if let Some(mut parsed) = parse_single_call_token(&piece, line_no) {
                        parsed.source_operation.clone_from(&calls_source);
                        parsed.explicit_peer = explicit_peer;
                        parsed.operation_section = calls_source.is_some();
                        entries.push(parsed);
                    }
                }
            }
            idx += 1;
            continue;
        }
        if section_kind == Some("ops") {
            let trimmed = line.trim();
            if trimmed.is_empty() {
                in_calls_list_indent = None;
                calls_table_col = None;
                idx += 1;
                continue;
            }
            if calls_table_col.is_none()
                && trimmed.contains('|')
                && lines
                    .get(idx + 1)
                    .is_some_and(|next| is_table_separator_line(next))
            {
                let headers = split_table_cells(trimmed);
                let col = headers.iter().position(|h| {
                    let clean = h.replace(['`', '*', '_'], "").trim().to_ascii_lowercase();
                    calls_section_re.is_match(&clean)
                });
                calls_table_col = col;
                table_operation_col = headers.iter().position(|header| {
                    matches!(
                        header
                            .trim_matches(['`', '*'])
                            .to_ascii_lowercase()
                            .as_str(),
                        "operation" | "function" | "command" | "method" | "trigger" | "port"
                    )
                });
                idx += 2;
                continue;
            }
            if let Some(col_idx) = calls_table_col {
                if trimmed.contains('|') {
                    if !is_table_separator_line(trimmed) {
                        let cells = split_table_cells(trimmed);
                        if let Some(cell) = cells.get(col_idx) {
                            let previous = entries.len();
                            parse_calls_table_cell(cell, line_no, &mut entries);
                            let source = table_operation_col.and_then(|col| cells.get(col));
                            for call in &mut entries[previous..] {
                                call.source_operation = source.map(|op| {
                                    let op = op
                                        .strip_prefix("**")
                                        .and_then(|s| s.strip_suffix("**"))
                                        .or_else(|| {
                                            op.strip_prefix("__").and_then(|s| s.strip_suffix("__"))
                                        })
                                        .unwrap_or(op);
                                    op.trim().trim_matches('`').to_owned()
                                });
                                if !call.valid {
                                    let operation = call.raw.trim_matches('`');
                                    if local_operations
                                        .get_or_init(|| {
                                            crate::discovery::operations::extract_prose_operations(
                                                text,
                                            )
                                        })
                                        .contains(operation)
                                    {
                                        call.valid = true;
                                        call.operation = operation.to_owned();
                                    }
                                }
                            }
                        }
                    }
                    idx += 1;
                    continue;
                }
                calls_table_col = None;
            }
            if let Some(base_indent) = in_calls_list_indent {
                let indent = line
                    .bytes()
                    .take_while(|&b| b == b' ' || b == b'\t')
                    .count();
                if let Some(cap) = bullet_re.captures(line) {
                    if indent > base_indent {
                        for piece in split_calls_list(&cap[1]) {
                            if let Some(parsed) = parse_single_call_token(&piece, line_no) {
                                entries.push(parsed);
                            }
                        }
                        idx += 1;
                        continue;
                    }
                }
                in_calls_list_indent = None;
            }
            if let Some(cap) = calls_line_re.captures(line) {
                let rest = cap[2].trim();
                if !rest.is_empty() {
                    for piece in split_calls_list(rest) {
                        if let Some(parsed) = parse_single_call_token(&piece, line_no) {
                            entries.push(parsed);
                        }
                    }
                }
                in_calls_list_indent = Some(cap[1].len());
            }
        }
        idx += 1;
    }
    entries
}

pub(crate) fn parse_plain_markdown_ports(text: &str) -> HashSet<String> {
    static HEADING_RE: OnceLock<Regex> = OnceLock::new();
    static DETAILS_CLOSE_RE: OnceLock<Regex> = OnceLock::new();
    static PORTS_TITLE_RE: OnceLock<Regex> = OnceLock::new();
    static BULLET_RE: OnceLock<Regex> = OnceLock::new();
    static PORTS_LINE_RE: OnceLock<Regex> = OnceLock::new();
    static TOKEN_RE: OnceLock<Regex> = OnceLock::new();
    let heading_re =
        HEADING_RE.get_or_init(|| Regex::new(r"^(#{1,6})[ \t]+(.+?)[ \t]*#*$").expect("re"));
    let details_close_re =
        DETAILS_CLOSE_RE.get_or_init(|| Regex::new(r"(?i)^ {0,3}</details\s*>$").expect("re"));
    let ports_title_re = PORTS_TITLE_RE.get_or_init(|| {
        Regex::new(r"(?i)^(?:ports|resources|external\s+ports|port\s+bindings)$").expect("re")
    });
    let bullet_re = BULLET_RE.get_or_init(|| Regex::new(r"^[ \t]*[-*+][ \t]+(.+)$").expect("re"));
    let ports_line_re = PORTS_LINE_RE.get_or_init(|| {
        Regex::new(r"(?i)^([ \t]*)(?:[-*+][ \t]+)?(?:\*\*(?:ports|resources):\*\*|\*\*(?:ports|resources)\*\*[ \t]*:|(?:ports|resources)[ \t]*:)[ \t]*(.*)$")
            .expect("re")
    });
    let token_re = TOKEN_RE.get_or_init(|| {
        Regex::new(r"^([A-Za-z_][A-Za-z0-9_-]*)(?:\.([A-Za-z_][A-Za-z0-9_-]*))?").expect("re")
    });

    let lines = strip_fences_and_comments(text);
    let mut ports = HashSet::new();
    fn unwrap_port_token(raw_piece: &str) -> &str {
        let mut s = raw_piece.trim();
        loop {
            if let Some(rest) = s.strip_prefix("**") {
                if let Some(end) = rest.find("**") {
                    s = rest[..end].trim();
                    continue;
                }
            }
            if let Some(rest) = s.strip_prefix("__") {
                if let Some(end) = rest.find("__") {
                    s = rest[..end].trim();
                    continue;
                }
            }
            if let Some(rest) = s.strip_prefix('`') {
                if let Some(end) = rest.find('`') {
                    s = rest[..end].trim();
                    continue;
                }
            }
            break;
        }
        s.trim_end_matches(':').trim()
    }
    let add_token = |raw_tok: &str, ports: &mut HashSet<String>| {
        let cleaned = raw_tok.strip_suffix('.').unwrap_or(raw_tok).trim();
        if cleaned.is_empty() || is_none_sentinel(cleaned) {
            return;
        }
        if let Some(cap) = token_re.captures(cleaned) {
            ports.insert(cap[1].to_string());
            if let Some(sub) = cap.get(2) {
                ports.insert(format!("{}.{}", &cap[1], sub.as_str()));
            }
        }
    };
    let add_tokens = |raw: &str, ports: &mut HashSet<String>| {
        // Strip prose descriptions after an em-dash, en-dash, spaced hyphen, or colon
        // (e.g. "`code_gen.next_code` — takes `{}`, returns `{ code }`" or "**port.op**: takes `{}`").
        let before_dash = raw
            .split(" — ")
            .next()
            .and_then(|s| s.split(" – ").next())
            .and_then(|s| s.split(" - ").next())
            .unwrap_or(raw);
        let head = if let Some(idx) = before_dash.find(": ") {
            &before_dash[..idx]
        } else if let Some(idx) = before_dash.find(":** ") {
            &before_dash[..idx + 3]
        } else {
            before_dash
        };
        for piece in split_calls_list(head) {
            add_token(unwrap_port_token(&piece), ports);
        }
    };

    let mut in_ports_section = false;
    let mut in_ports_list_indent: Option<usize> = None;
    let mut ports_table_col: Option<usize> = None;
    let mut idx = 0usize;
    while idx < lines.len() {
        let line = &lines[idx];
        if details_close_re.is_match(line.trim_end()) {
            in_ports_section = false;
            in_ports_list_indent = None;
            ports_table_col = None;
            idx += 1;
            continue;
        }
        if let Some(cap) = heading_re.captures(line) {
            in_ports_section = ports_title_re.is_match(cap[2].trim());
            in_ports_list_indent = None;
            ports_table_col = None;
            idx += 1;
            continue;
        }
        if in_ports_section {
            let trimmed = line.trim();
            if trimmed.is_empty() {
                ports_table_col = None;
                idx += 1;
                continue;
            }
            if ports_table_col.is_none()
                && trimmed.contains('|')
                && lines
                    .get(idx + 1)
                    .is_some_and(|next| is_table_separator_line(next))
            {
                let headers = split_table_cells(trimmed);
                let col = headers
                    .iter()
                    .position(|h| {
                        let clean = h.replace(['`', '*', '_'], "").trim().to_ascii_lowercase();
                        matches!(
                            clean.as_str(),
                            "port"
                                | "ports"
                                | "resource"
                                | "resources"
                                | "binding"
                                | "bindings"
                                | "port binding"
                                | "port bindings"
                                | "name"
                        )
                    })
                    .unwrap_or(0);
                ports_table_col = Some(col);
                idx += 2;
                continue;
            }
            if let Some(col_idx) = ports_table_col {
                if trimmed.contains('|') {
                    if !is_table_separator_line(trimmed) {
                        let cells = split_table_cells(trimmed);
                        if let Some(cell) = cells.get(col_idx) {
                            add_tokens(cell, &mut ports);
                        }
                    }
                    idx += 1;
                    continue;
                }
                ports_table_col = None;
            }
            if let Some(cap) = bullet_re.captures(line) {
                add_tokens(&cap[1], &mut ports);
            }
            idx += 1;
            continue;
        }
        if let Some(base_indent) = in_ports_list_indent {
            let indent = line
                .bytes()
                .take_while(|&b| b == b' ' || b == b'\t')
                .count();
            if let Some(cap) = bullet_re.captures(line) {
                if indent > base_indent {
                    add_tokens(&cap[1], &mut ports);
                    idx += 1;
                    continue;
                }
            }
            in_ports_list_indent = None;
        }
        if let Some(cap) = ports_line_re.captures(line) {
            if !cap[2].trim().is_empty() {
                add_tokens(&cap[2], &mut ports);
            }
            in_ports_list_indent = Some(cap[1].len());
        }
        idx += 1;
    }
    ports
}

#[cfg(test)]
mod ports_tests {
    use super::parse_plain_markdown_ports;

    #[test]
    fn parse_plain_markdown_ports_handles_tables_and_bold_bullets() {
        let md = r#"# Service

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## External ports

- **billing.charge** — charges a card
- **mailer.send**: sends transactional email, logs outcome
- **audit.record:** appends a row, ignores duplicates
- **`cache.lookup`** — fetches cached entry
- None.

## Port bindings

| Port | Takes | Returns |
|---|---|---|
| `world_store.get` | `key` | `value` |
| **world_store.put** | `{ key, value }` | `ok` |
| **`clock.now`** | `{}` | `{ now }` |
| — | — | — |

## Resources

| Service | Port | Notes |
|---|---|---|
| Queue | `jobs.enqueue`, `jobs.ack` | Background work |

</details>
"#;
        let ports = parse_plain_markdown_ports(md);
        for expected in [
            "billing",
            "billing.charge",
            "mailer",
            "mailer.send",
            "audit",
            "audit.record",
            "cache",
            "cache.lookup",
            "world_store",
            "world_store.get",
            "world_store.put",
            "clock",
            "clock.now",
            "jobs",
            "jobs.enqueue",
            "jobs.ack",
        ] {
            assert!(
                ports.contains(expected),
                "missing expected port {expected:?} in {ports:?}"
            );
        }
        for unexpected in ["None", "Port", "Service", "logs", "ignores", "Queue"] {
            assert!(
                !ports.contains(unexpected),
                "unexpected non-port entry {unexpected:?} in {ports:?}"
            );
        }
    }
}

use crate::discovery::preflight::schema::show_str;
use crate::discovery::PromptRead;
use crate::prompt_meta::interface_blocks;
use regex::Regex;
use serde_json::Value;
use std::collections::{BTreeSet, HashSet};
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

const GENERIC_SECTION_HEADINGS: &[&str] = &[
    "operations",
    "ports",
    "calls",
    "dependencies",
    "behavior",
    "rules",
    "errors",
    "state",
    "examples",
    "notes",
    "overview",
    "summary",
    "context",
    "constraints",
    "inputs",
    "outputs",
    "interface",
    "contract",
    "contracts",
    "appearance",
];

#[derive(Debug, Clone)]
pub struct PlainMarkdownCall {
    pub valid: bool,
    pub raw: String,
    pub module: String,
    pub operation: String,
    pub full: String,
    pub reason: String,
    pub line: usize,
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
    })
}

pub fn parse_plain_markdown_calls(text: &str) -> Vec<PlainMarkdownCall> {
    if !contains_ascii_ci(text.as_bytes(), b"calls") {
        return Vec::new();
    }
    static HEADING_RE: OnceLock<Regex> = OnceLock::new();
    static OPS_TITLE_RE: OnceLock<Regex> = OnceLock::new();
    static BULLET_RE: OnceLock<Regex> = OnceLock::new();
    static CALLS_LINE_RE: OnceLock<Regex> = OnceLock::new();
    let heading_re =
        HEADING_RE.get_or_init(|| Regex::new(r"^(#{1,6})[ \t]+(.+?)[ \t]*#*$").expect("re"));
    let ops_title_re = OPS_TITLE_RE.get_or_init(|| {
        Regex::new(r"^(?:public\s+)?(?:operations(?:\s+(?:and|&)\s+ports)?|ports)$").expect("re")
    });
    let bullet_re = BULLET_RE.get_or_init(|| Regex::new(r"^[ \t]*[-*+][ \t]+(.+)$").expect("re"));
    let calls_line_re = CALLS_LINE_RE.get_or_init(|| {
        Regex::new(r"(?i)^([ \t]*)(?:[-*+][ \t]+)?(?:\*\*calls:\*\*|\*\*calls\*\*[ \t]*:|calls[ \t]*:)[ \t]*(.*)$")
            .expect("re")
    });

    let lines = strip_fences_and_comments(text);
    let mut entries = Vec::new();
    let mut section_kind: Option<&'static str> = None;
    let mut section_level = 0usize;
    let mut in_calls_list_indent: Option<usize> = None;

    for (idx, line) in lines.iter().enumerate() {
        let line_no = idx + 1;
        if let Some(cap) = heading_re.captures(line) {
            let level = cap[1].len();
            let title = cap[2].trim().to_ascii_lowercase();
            in_calls_list_indent = None;
            if title == "calls" {
                section_kind = Some("calls");
                section_level = level;
            } else if level == 2 && ops_title_re.is_match(&title) {
                section_kind = Some("ops");
                section_level = level;
            } else if section_kind.is_some() && level <= section_level {
                section_kind = None;
                section_level = 0;
            }
            continue;
        }
        if section_kind == Some("calls") {
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }
            if let Some(cap) = bullet_re.captures(line) {
                for piece in split_calls_list(&cap[1]) {
                    if let Some(parsed) = parse_single_call_token(&piece, line_no) {
                        entries.push(parsed);
                    }
                }
            } else if !is_none_sentinel(trimmed) {
                for piece in split_calls_list(trimmed) {
                    if let Some(parsed) = parse_single_call_token(&piece, line_no) {
                        entries.push(parsed);
                    }
                }
            }
            continue;
        }
        if section_kind == Some("ops") {
            if let Some(base_indent) = in_calls_list_indent {
                if line.trim().is_empty() {
                    in_calls_list_indent = None;
                    continue;
                }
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
    }
    entries
}

pub(crate) fn parse_plain_markdown_ports(text: &str) -> HashSet<String> {
    static HEADING_RE: OnceLock<Regex> = OnceLock::new();
    static PORTS_TITLE_RE: OnceLock<Regex> = OnceLock::new();
    static BULLET_RE: OnceLock<Regex> = OnceLock::new();
    static PORTS_LINE_RE: OnceLock<Regex> = OnceLock::new();
    static TOKEN_RE: OnceLock<Regex> = OnceLock::new();
    let heading_re =
        HEADING_RE.get_or_init(|| Regex::new(r"^(#{1,6})[ \t]+(.+?)[ \t]*#*$").expect("re"));
    let ports_title_re = PORTS_TITLE_RE
        .get_or_init(|| Regex::new(r"(?i)^(?:ports|resources|external\s+ports)$").expect("re"));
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
    let add_tokens = |raw: &str, ports: &mut HashSet<String>| {
        for piece in split_calls_list(raw) {
            let unwrapped = if piece.len() >= 2
                && piece.starts_with('`')
                && piece.ends_with('`')
                && !piece[1..piece.len() - 1].contains('`')
            {
                &piece[1..piece.len() - 1]
            } else {
                piece.as_str()
            };
            let cleaned = unwrapped.strip_suffix('.').unwrap_or(unwrapped).trim();
            if let Some(cap) = token_re.captures(cleaned) {
                ports.insert(cap[1].to_string());
                if let Some(sub) = cap.get(2) {
                    ports.insert(format!("{}.{}", &cap[1], sub.as_str()));
                }
            }
        }
    };

    let mut in_ports_section = false;
    let mut in_ports_list_indent: Option<usize> = None;
    for line in &lines {
        if let Some(cap) = heading_re.captures(line) {
            in_ports_section = ports_title_re.is_match(cap[2].trim());
            in_ports_list_indent = None;
            continue;
        }
        if in_ports_section {
            if let Some(cap) = bullet_re.captures(line) {
                add_tokens(&cap[1], &mut ports);
            }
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
    }
    ports
}

pub fn parse_plain_markdown_operations(prompt: &PromptRead) -> BTreeSet<String> {
    if let Some(entries) = prompt
        .interface_obj()
        .and_then(|o| o.get("entries"))
        .and_then(Value::as_array)
    {
        if !entries.is_empty() {
            let mut ops = BTreeSet::new();
            for e in entries {
                if let Some(op) = e.get("operation").and_then(Value::as_str) {
                    if !op.is_empty() {
                        ops.insert(op.to_string());
                    }
                }
            }
            return ops;
        }
    }
    parse_plain_markdown_operations_text(prompt.text())
}

fn parse_plain_markdown_operations_text(text: &str) -> BTreeSet<String> {
    static HEADING_RE: OnceLock<Regex> = OnceLock::new();
    static OPS_SEC_RE: OnceLock<Regex> = OnceLock::new();
    static OP_HEAD_RE: OnceLock<Regex> = OnceLock::new();
    static EXPORT_OP_RE: OnceLock<Regex> = OnceLock::new();
    static SKIP_META_RE: OnceLock<Regex> = OnceLock::new();
    static SIG_BULLET_RE: OnceLock<Regex> = OnceLock::new();
    static CODE_BULLET_RE: OnceLock<Regex> = OnceLock::new();

    let heading_re =
        HEADING_RE.get_or_init(|| Regex::new(r"^(#{2,4})[ \t]+(.+?)[ \t]*#*$").expect("re"));
    let ops_sec_re = OPS_SEC_RE.get_or_init(|| {
        Regex::new(r"(?i)^(?:public\s+)?operations(?:\s+(?:and|&)\s+ports)?$").expect("re")
    });
    let op_head_re = OP_HEAD_RE.get_or_init(|| {
        Regex::new(r"^`?([A-Za-z_][A-Za-z0-9_-]*)`?(?:[ \t]*\([^)]*\))?$").expect("re")
    });
    let export_op_re = EXPORT_OP_RE.get_or_init(|| {
        Regex::new(r"(?i)\b(?:export|operation)[ \t]+`?([A-Za-z_$][\w$]*)`?").expect("re")
    });
    let skip_meta_re = SKIP_META_RE.get_or_init(|| {
        Regex::new(r"(?i)^[ \t]*(?:[-*+][ \t]+)?(?:\*\*(?:calls|ports|resources):?\*\*|(?:calls|ports|resources)[ \t]*:)")
            .expect("re")
    });
    let sig_bullet_re = SIG_BULLET_RE.get_or_init(|| {
        Regex::new(r"^[ \t]*[-*+][ \t]+`?([A-Za-z_][A-Za-z0-9_-]*)`?[ \t]*\(").expect("re")
    });
    let code_bullet_re = CODE_BULLET_RE.get_or_init(|| {
        Regex::new(r"^[ \t]*[-*+][ \t]+`([A-Za-z_][A-Za-z0-9_-]*)`(?:[ \t]*(?:—|--|-|:|->|=>|\())")
            .expect("re")
    });

    let lines = strip_fences_and_comments(text);
    let mut ops = BTreeSet::new();
    let mut in_ops_section = false;
    for line in &lines {
        if let Some(cap) = heading_re.captures(line) {
            let level = cap[1].len();
            let raw_title = cap[2].trim();
            if level == 2 {
                in_ops_section = ops_sec_re.is_match(raw_title);
            }
            if let Some(op_cap) = op_head_re.captures(raw_title) {
                let name = &op_cap[1];
                if !GENERIC_SECTION_HEADINGS.contains(&name.to_ascii_lowercase().as_str()) {
                    ops.insert(name.to_string());
                }
            }
            continue;
        }
        for cap in export_op_re.captures_iter(line) {
            ops.insert(cap[1].to_string());
        }
        if in_ops_section {
            if skip_meta_re.is_match(line) {
                continue;
            }
            if let Some(cap) = sig_bullet_re.captures(line) {
                let name = &cap[1];
                if !GENERIC_SECTION_HEADINGS.contains(&name.to_ascii_lowercase().as_str()) {
                    ops.insert(name.to_string());
                    continue;
                }
            }
            if let Some(cap) = code_bullet_re.captures(line) {
                let name = &cap[1];
                if !GENERIC_SECTION_HEADINGS.contains(&name.to_ascii_lowercase().as_str()) {
                    ops.insert(name.to_string());
                }
            }
        }
    }
    ops
}

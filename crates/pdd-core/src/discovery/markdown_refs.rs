// Prompt: prompts/cli/test-selection.prompt.md

use crate::ownership::is_blocked_secret_path;
use crate::prompt_meta::{interface_blocks, strip_prompt_metadata_preserving_lines};
use pdd_infra::path::{is_canonical_repo_path, join_posix, posix_basename, posix_dirname};
use regex::Regex;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::OnceLock;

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

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FrontmatterOwnedPath {
    pub path: String,
    pub line: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PromptFrontmatter {
    pub has_frontmatter: bool,
    pub kind: Option<String>,
    pub reason: Option<String>,
    pub prompt_svg: Option<bool>,
    pub terminal_screen: Option<bool>,
    pub owns: Vec<FrontmatterOwnedPath>,
    pub error: Option<&'static str>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlainProseCall {
    pub operation: String,
    pub target: String,
    pub target_operation: Option<String>,
    pub from_dependencies: bool,
}

fn strip_unquoted_yaml_comment(raw: &str) -> &str {
    let bytes = raw.as_bytes();
    let mut in_single = false;
    let mut in_double = false;
    let mut escaped = false;
    for (idx, &b) in bytes.iter().enumerate() {
        if in_double {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                in_double = false;
            }
            continue;
        }
        if in_single {
            if b == b'\'' {
                in_single = false;
            }
            continue;
        }
        match b {
            b'"' => in_double = true,
            b'\'' => in_single = true,
            b'#' if idx == 0 || bytes[idx - 1].is_ascii_whitespace() => {
                return raw[..idx].trim_end();
            }
            _ => {}
        }
    }
    raw.trim_end()
}

fn unquote_frontmatter_scalar(raw: &str) -> String {
    let trimmed = raw.trim();
    if trimmed.len() >= 2 {
        if trimmed.starts_with('"') && trimmed.ends_with('"') {
            if let Ok(parsed) = serde_json::from_str::<String>(trimmed) {
                return parsed;
            }
            return trimmed[1..trimmed.len() - 1].to_string();
        }
        if trimmed.starts_with('\'') && trimmed.ends_with('\'') {
            return trimmed[1..trimmed.len() - 1].replace("''", "'");
        }
    }
    trimmed.to_string()
}

fn unquote_owns_entry(raw: &str) -> String {
    unquote_frontmatter_scalar(strip_unquoted_yaml_comment(raw))
}

fn parse_yaml_flow_list(inner: &str) -> Option<Vec<String>> {
    let trimmed = inner.trim();
    if trimmed.is_empty() {
        return Some(Vec::new());
    }
    let mut items = Vec::new();
    let mut start = 0usize;
    let bytes = trimmed.as_bytes();
    let mut in_single = false;
    let mut in_double = false;
    let mut escaped = false;
    for (idx, &b) in bytes.iter().enumerate() {
        if in_double {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                in_double = false;
            }
            continue;
        }
        if in_single {
            if b == b'\'' {
                in_single = false;
            }
            continue;
        }
        match b {
            b'"' => in_double = true,
            b'\'' => in_single = true,
            b',' => {
                let item = unquote_frontmatter_scalar(&trimmed[start..idx]);
                if item.trim().is_empty() {
                    return None;
                }
                items.push(item);
                start = idx + 1;
            }
            _ => {}
        }
    }
    if in_single || in_double {
        return None;
    }
    let tail = unquote_frontmatter_scalar(&trimmed[start..]);
    if tail.trim().is_empty() {
        return None;
    }
    items.push(tail);
    Some(items)
}

impl PromptFrontmatter {
    fn absent() -> Self {
        Self {
            has_frontmatter: false,
            kind: None,
            reason: None,
            prompt_svg: None,
            terminal_screen: None,
            owns: Vec::new(),
            error: None,
        }
    }

    fn fail(mut self, code: &'static str) -> Self {
        self.error = Some(code);
        self
    }
}

fn parse_owns_inline(
    raw_val: &str,
    line_no: usize,
    out: &mut Vec<FrontmatterOwnedPath>,
) -> Option<bool> {
    let cleaned = strip_unquoted_yaml_comment(raw_val).trim();
    if cleaned.is_empty() {
        return Some(true);
    }
    if let Some(after_open) = cleaned.strip_prefix('[') {
        let inner = after_open.strip_suffix(']')?;
        for path in parse_yaml_flow_list(inner)? {
            out.push(FrontmatterOwnedPath {
                path,
                line: line_no,
            });
        }
        return Some(false);
    }
    let scalar = unquote_frontmatter_scalar(cleaned);
    if scalar.trim().is_empty() {
        return None;
    }
    out.push(FrontmatterOwnedPath {
        path: scalar,
        line: line_no,
    });
    Some(false)
}

/// Parse leading prompt frontmatter for native adapters, screen metadata, and card preferences.
pub fn parse_prompt_frontmatter(text: &str) -> PromptFrontmatter {
    let stripped = text.strip_prefix('\u{feff}').unwrap_or(text);
    if !stripped.starts_with("---") {
        return PromptFrontmatter::absent();
    }
    static START_RE: OnceLock<Regex> = OnceLock::new();
    let start_re = START_RE.get_or_init(|| Regex::new(r"^---[ \t]*\r?\n").expect("re"));
    let Some(start_m) = start_re.find(stripped) else {
        return PromptFrontmatter::absent();
    };
    let rest = &stripped[start_m.end()..];
    static CLOSE_RE: OnceLock<Regex> = OnceLock::new();
    let close_re = CLOSE_RE.get_or_init(|| Regex::new(r"(?m)^---[ \t]*(?:\r?\n|$)").expect("re"));
    let mut fm = PromptFrontmatter {
        has_frontmatter: true,
        ..PromptFrontmatter::absent()
    };
    let Some(close_m) = close_re.find(rest) else {
        return fm.fail("frontmatter-invalid");
    };
    let body = &rest[..close_m.start()];
    static KV_RE: OnceLock<Regex> = OnceLock::new();
    let kv_re =
        KV_RE.get_or_init(|| Regex::new(r"^([A-Za-z_][A-Za-z0-9_-]*)\s*:\s*(.*)$").expect("re"));
    static LIST_ITEM_RE: OnceLock<Regex> = OnceLock::new();
    let list_item_re =
        LIST_ITEM_RE.get_or_init(|| Regex::new(r"^[ \t]*-(?:[ \t]+(.*)|[ \t]*)$").expect("re"));

    let mut seen_owns = false;
    let mut in_owns_block = false;
    let mut owns_block_has_item = false;

    for (idx, raw_line) in body.split('\n').enumerate() {
        let line_no = idx + 2;
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        if in_owns_block {
            if let Some(item_cap) = list_item_re.captures(line) {
                let raw_item = item_cap.get(1).map(|m| m.as_str()).unwrap_or("");
                let item = unquote_owns_entry(raw_item);
                if item.trim().is_empty() {
                    return fm.fail("frontmatter-invalid");
                }
                fm.owns.push(FrontmatterOwnedPath {
                    path: item,
                    line: line_no,
                });
                owns_block_has_item = true;
                continue;
            }
            if !owns_block_has_item {
                return fm.fail("frontmatter-invalid");
            }
            in_owns_block = false;
        }
        let Some(cap) = kv_re.captures(line) else {
            return fm.fail("frontmatter-invalid");
        };
        let key = &cap[1];
        let raw_val = &cap[2];
        match key {
            "kind" if fm.kind.is_none() => fm.kind = Some(unquote_frontmatter_scalar(raw_val)),
            "reason" if fm.reason.is_none() => {
                fm.reason = Some(unquote_frontmatter_scalar(raw_val))
            }
            "prompt_svg" if fm.prompt_svg.is_none() => {
                let val = unquote_frontmatter_scalar(raw_val);
                if val.eq_ignore_ascii_case("true") {
                    fm.prompt_svg = Some(true);
                } else if val.eq_ignore_ascii_case("false") {
                    fm.prompt_svg = Some(false);
                } else {
                    return fm.fail("frontmatter-invalid");
                }
            }
            "terminal" | "terminal-screen" if fm.terminal_screen.is_none() => {
                let val = unquote_frontmatter_scalar(raw_val);
                if val.eq_ignore_ascii_case("true") {
                    fm.terminal_screen = Some(true);
                } else if val.eq_ignore_ascii_case("false") {
                    fm.terminal_screen = Some(false);
                } else {
                    return fm.fail("frontmatter-invalid");
                }
            }
            "owns" if !seen_owns => {
                seen_owns = true;
                let Some(starts_block) = parse_owns_inline(raw_val, line_no, &mut fm.owns) else {
                    return fm.fail("frontmatter-invalid");
                };
                in_owns_block = starts_block;
                owns_block_has_item = false;
            }
            _ => return fm.fail("frontmatter-invalid"),
        }
    }
    if in_owns_block && !owns_block_has_item {
        return fm.fail("frontmatter-invalid");
    }
    if fm.reason.is_none()
        && !seen_owns
        && (fm.kind.as_deref() == Some("screen")
            || (fm.kind.is_none() && (fm.prompt_svg.is_some() || fm.terminal_screen.is_some())))
    {
        return fm;
    }
    if fm.kind.as_deref() != Some("native-only") || fm.terminal_screen.is_some() {
        return fm.fail("frontmatter-invalid");
    }
    let clean_reason = fm
        .reason
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(String::from);
    if clean_reason.is_none() {
        return fm.fail("native-reason-missing");
    }
    fm.reason = clean_reason;
    fm
}

fn strip_frontmatter_and_interfaces_cow(text: &str) -> Cow<'_, str> {
    let stripped = text.strip_prefix('\u{feff}').unwrap_or(text);
    let after_fm = if stripped.starts_with("---") {
        static FM_RE: OnceLock<Regex> = OnceLock::new();
        let fm_re = FM_RE.get_or_init(|| {
            Regex::new(r"(?s)^---[ \t]*\r?\n.*?\r?\n---[ \t]*(?:\r?\n|$)").expect("re")
        });
        match fm_re.find(stripped) {
            Some(m) => &stripped[m.end()..],
            None => text,
        }
    } else {
        text
    };
    let blocks = interface_blocks(after_fm);
    if blocks.is_empty() {
        return Cow::Borrowed(after_fm);
    }
    let mut out = String::with_capacity(after_fm.len());
    let mut cursor = 0usize;
    for blk in blocks {
        if blk.full_start() >= cursor {
            out.push_str(&after_fm[cursor..blk.full_start()]);
            cursor = blk.full_end();
        }
    }
    out.push_str(&after_fm[cursor..]);
    Cow::Owned(out)
}

pub fn strip_frontmatter_and_interfaces(text: &str) -> String {
    strip_frontmatter_and_interfaces_cow(text).into_owned()
}

/// Mask fenced code blocks, HTML comments, and inline backtick code spans with spaces,
/// preserving exact byte length and newline positions.
pub fn mask_markdown_prose(text: &str) -> String {
    mask_markdown_prose_with_code(text, |_, _| {})
}

fn mask_markdown_prose_with_code(text: &str, mut on_code: impl FnMut(usize, &str)) -> String {
    let bytes = text.as_bytes();
    let mut masked = bytes.to_vec();
    let len = bytes.len();

    let mut pos = 0usize;
    let mut fence: Option<(u8, usize)> = None;
    let mut in_comment = false;

    while pos < len {
        let mut end = pos;
        while end < len && bytes[end] != b'\n' && bytes[end] != b'\r' {
            end += 1;
        }
        let line = &text[pos..end];
        let trimmed_start = line.trim_start_matches(' ');
        let leading_spaces = line.len() - trimmed_start.len();

        if let Some((fch, flen)) = fence {
            for b in &mut masked[pos..end] {
                *b = b' ';
            }
            if leading_spaces <= 3 {
                let run = trimmed_start.bytes().take_while(|&b| b == fch).count();
                if run >= flen && trimmed_start[run..].trim().is_empty() {
                    fence = None;
                }
            }
        } else if in_comment {
            if let Some(close_rel) = line.find("-->") {
                for b in &mut masked[pos..pos + close_rel + 3] {
                    *b = b' ';
                }
                in_comment = false;
                mask_inline_spans(text, pos + close_rel + 3, end, &mut masked, &mut on_code);
            } else {
                for b in &mut masked[pos..end] {
                    *b = b' ';
                }
            }
        } else if leading_spaces <= 3
            && (trimmed_start.starts_with("```") || trimmed_start.starts_with("~~~"))
        {
            let fch = trimmed_start.as_bytes()[0];
            let run = trimmed_start.bytes().take_while(|&b| b == fch).count();
            let info = &trimmed_start[run..];
            if !(fch == b'`' && info.contains('`')) {
                fence = Some((fch, run));
                for b in &mut masked[pos..end] {
                    *b = b' ';
                }
            } else {
                mask_inline_spans(text, pos, end, &mut masked, &mut on_code);
            }
        } else if leading_spaces <= 3 && trimmed_start.starts_with("<!--") {
            if let Some(close_rel) = line.find("-->") {
                for b in &mut masked[pos..pos + close_rel + 3] {
                    *b = b' ';
                }
                mask_inline_spans(text, pos + close_rel + 3, end, &mut masked, &mut on_code);
            } else {
                in_comment = true;
                for b in &mut masked[pos..end] {
                    *b = b' ';
                }
            }
        } else {
            mask_inline_spans(text, pos, end, &mut masked, &mut on_code);
        }

        if end < len {
            pos = if bytes[end] == b'\r' && end + 1 < len && bytes[end + 1] == b'\n' {
                end + 2
            } else {
                end + 1
            };
        } else {
            pos = len;
        }
    }

    String::from_utf8(masked).unwrap_or_else(|_| text.to_string())
}

fn mask_inline_spans(
    text: &str,
    start: usize,
    end: usize,
    masked: &mut [u8],
    on_code: &mut impl FnMut(usize, &str),
) {
    let bytes = text.as_bytes();
    let mut i = start;
    let mut unclosed_tick_mask: u64 = 0;
    while i < end {
        if bytes[i] == b'\\' && i + 1 < end {
            i += 2;
            continue;
        }
        if bytes[i] == b'<' && i + 4 <= end && &bytes[i..i + 4] == b"<!--" {
            if let Some(rel) = text[i + 4..end].find("-->") {
                let close = i + 4 + rel + 3;
                for b in &mut masked[i..close] {
                    *b = b' ';
                }
                i = close;
                continue;
            }
        }
        if bytes[i] == b'`' {
            let mut run_end = i + 1;
            while run_end < end && bytes[run_end] == b'`' {
                run_end += 1;
            }
            let tick_len = run_end - i;
            if tick_len <= 64 && (unclosed_tick_mask & (1u64 << (tick_len - 1))) != 0 {
                i = run_end;
                continue;
            }
            let mut j = run_end;
            let mut closed = None;
            while j < end {
                if bytes[j] == b'`' {
                    let mut c_end = j + 1;
                    while c_end < end && bytes[c_end] == b'`' {
                        c_end += 1;
                    }
                    if c_end - j == tick_len {
                        closed = Some(c_end);
                        break;
                    }
                    j = c_end;
                } else {
                    j += 1;
                }
            }
            if let Some(close) = closed {
                on_code(i, &text[run_end..close - tick_len]);
                for b in &mut masked[i..close] {
                    *b = b' ';
                }
                i = close;
                continue;
            }
            if tick_len <= 64 {
                unclosed_tick_mask |= 1u64 << (tick_len - 1);
            }
            i = run_end;
            continue;
        }
        i += 1;
    }
}

fn markdown_definitions(masked: &str) -> HashMap<String, String> {
    if !masked.contains("]:") {
        return HashMap::new();
    }
    static DEF_RE: OnceLock<Regex> = OnceLock::new();
    let re = DEF_RE.get_or_init(|| {
        Regex::new(r"(?m)^ {0,3}\[([^\]\n]+)\]:[ \t]*(?:<([^>\n]+)>|(\S+))").expect("re")
    });
    let mut defs = HashMap::new();
    for cap in re.captures_iter(masked) {
        let id = cap[1]
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" ")
            .to_ascii_lowercase();
        let target = cap
            .get(2)
            .or_else(|| cap.get(3))
            .map(|m| m.as_str().to_string())
            .unwrap_or_default();
        defs.entry(id).or_insert(target);
    }
    defs
}

fn is_escaped(bytes: &[u8], idx: usize) -> bool {
    let mut start = idx;
    while start > 0 && bytes[start - 1] == b'\\' {
        start -= 1;
    }
    (idx - start) % 2 == 1
}

fn markdown_links(text: &str, defs: &HashMap<String, String>, images_only: bool) -> Vec<String> {
    static REF_RE: OnceLock<Regex> = OnceLock::new();

    let bytes = text.as_bytes();
    let mut paths = Vec::new();
    let has_bang_bracket = !images_only || text.contains("![");

    if has_bang_bracket && text.contains("](") {
        let mut search_from = 0usize;
        let mut scan_pos = 0usize;
        while let Some(rel) = text[scan_pos..].find("](") {
            let close_bracket = scan_pos + rel;
            let mut seg_start = search_from;
            for idx in (search_from..close_bracket).rev() {
                let b = bytes[idx];
                if b == b']' || b == b'\n' {
                    seg_start = idx + 1;
                    break;
                }
            }
            let Some(open_rel) = bytes[seg_start..close_bracket]
                .iter()
                .position(|&b| b == b'[')
            else {
                scan_pos = close_bracket + 2;
                continue;
            };
            let open = seg_start + open_rel;
            let (m_start, bang_len) = if open > seg_start && bytes[open - 1] == b'!' {
                (open - 1, 1)
            } else {
                (open, 0)
            };
            let mut m_end = close_bracket + 2;
            while m_end < bytes.len() && (bytes[m_end] == b' ' || bytes[m_end] == b'\t') {
                m_end += 1;
            }
            search_from = m_end;
            scan_pos = m_end;

            if is_escaped(bytes, m_start + bang_len) {
                continue;
            }
            if images_only && (bang_len == 0 || is_escaped(bytes, m_start)) {
                continue;
            }
            let mut idx = m_end;
            if idx >= bytes.len() {
                continue;
            }
            if bytes[idx] == b'<' {
                if let Some(rel_end) = text[idx + 1..].find('>') {
                    let p = &text[idx + 1..idx + 1 + rel_end];
                    if !p.is_empty() {
                        paths.push(p.to_string());
                    }
                }
                continue;
            }
            let mut path = String::new();
            let mut depth = 0i32;
            while idx < bytes.len() {
                let ch = text[idx..].chars().next().unwrap_or('\0');
                if ch == '\\' && idx + 1 < bytes.len() {
                    idx += 1;
                    let next = text[idx..].chars().next().unwrap_or('\0');
                    path.push(next);
                    idx += next.len_utf8();
                    continue;
                }
                if ch.is_whitespace() || (ch == ')' && depth == 0) {
                    break;
                }
                if ch == '(' {
                    depth += 1;
                } else if ch == ')' {
                    depth -= 1;
                }
                path.push(ch);
                idx += ch.len_utf8();
            }
            if !path.is_empty() {
                paths.push(path);
            }
        }
    }

    if !defs.is_empty() && has_bang_bracket {
        let ref_re = REF_RE
            .get_or_init(|| Regex::new(r"(!?)\[([^\]\n]+)\](?:\[([^\]\n]*)\])?").expect("re"));
        for cap in ref_re.captures_iter(text) {
            let m = cap.get(0).expect("m");
            let bang_len = cap.get(1).map_or(0, |b| b.as_str().len());
            if is_escaped(bytes, m.start() + bang_len) {
                continue;
            }
            if images_only && (bang_len == 0 || is_escaped(bytes, m.start())) {
                continue;
            }
            if let Some(&next) = bytes.get(m.end()) {
                if next == b'(' || next == b':' {
                    continue;
                }
            }
            let key_raw = cap
                .get(3)
                .filter(|x| !x.as_str().is_empty())
                .or_else(|| cap.get(2))
                .map_or("", |x| x.as_str());
            let key = key_raw
                .split_whitespace()
                .collect::<Vec<_>>()
                .join(" ")
                .to_ascii_lowercase();
            if let Some(target) = defs.get(&key) {
                paths.push(target.clone());
            }
        }
    }

    paths
}

fn slice_h2_section<'a>(
    prose: &'a str,
    masked: &'a str,
    heading_re: &Regex,
) -> Option<(&'a str, &'a str)> {
    let m = heading_re.find(masked)?;
    let rest_raw = &prose[m.end()..];
    let rest_masked = &masked[m.end()..];
    static NEXT_HEADING_RE: OnceLock<Regex> = OnceLock::new();
    let next_re = NEXT_HEADING_RE
        .get_or_init(|| Regex::new(r"(?im)^#{1,2}[ \t]+|^ {0,3}</details\s*>").expect("re"));
    if let Some(end_m) = next_re.find(rest_masked) {
        Some((&rest_raw[..end_m.start()], &rest_masked[..end_m.start()]))
    } else {
        Some((rest_raw, rest_masked))
    }
}

fn trim_legacy_details_sections<'a>(raw: &'a str, masked: &'a str) -> (&'a str, &'a str) {
    if !contains_ascii_ci(masked.as_bytes(), b"<details") {
        return (raw, masked);
    }
    static DETAILS_RE: OnceLock<Regex> = OnceLock::new();
    let re = DETAILS_RE.get_or_init(|| {
        Regex::new(r"(?ims)^ {0,3}<details\b[^>]*>\s*<summary\b[^>]*>([\s\S]*?)</summary\s*>")
            .expect("re")
    });
    static TAG_STRIP_RE: OnceLock<Regex> = OnceLock::new();
    let tag_re = TAG_STRIP_RE
        .get_or_init(|| Regex::new(r"(?i)</?(?:strong|em|b|i)(?:\s[^>]*)?>").expect("re"));
    static TITLE_RE: OnceLock<Regex> = OnceLock::new();
    let title_re = TITLE_RE.get_or_init(|| {
        Regex::new(r"(?i)^(?:(?:required )?(?:module )?rules|(?:required )?interface reference|decision path)(?:\s*:|$)")
            .expect("re")
    });
    for cap in re.captures_iter(masked) {
        let inner = &cap[1];
        let cleaned = tag_re.replace_all(inner, "");
        if cleaned.contains('<') || cleaned.contains('>') {
            continue;
        }
        let title = cleaned.split_whitespace().collect::<Vec<_>>().join(" ");
        if title_re.is_match(&title) {
            let idx = cap.get(0).expect("m").start();
            return (&raw[..idx], &masked[..idx]);
        }
    }
    (raw, masked)
}

fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

pub(super) fn percent_decode_uri(input: &str) -> Option<String> {
    let bytes = input.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'%' {
            if i + 2 >= bytes.len() {
                return None;
            }
            let hi = hex_val(bytes[i + 1])?;
            let lo = hex_val(bytes[i + 2])?;
            out.push((hi << 4) | lo);
            i += 3;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    String::from_utf8(out).ok()
}

fn has_uri_scheme(s: &str) -> bool {
    let bytes = s.as_bytes();
    if bytes.is_empty() || !bytes[0].is_ascii_alphabetic() {
        return false;
    }
    for &b in &bytes[1..] {
        if b == b':' {
            return true;
        }
        if !(b.is_ascii_alphanumeric() || matches!(b, b'+' | b'.' | b'-')) {
            return false;
        }
    }
    false
}

pub fn resolve_context_path(
    raw: &str,
    from_path: &str,
    visible_set: &HashSet<String>,
) -> Option<String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() || trimmed.starts_with('#') || trimmed.starts_with("//") {
        return None;
    }
    if has_uri_scheme(trimmed) {
        return None;
    }
    let no_frag = trimmed.split('#').next().unwrap_or("");
    let decoded = percent_decode_uri(no_frag)?;
    if decoded.is_empty() || decoded.starts_with('/') || decoded.contains('\\') {
        return None;
    }
    let rel = join_posix(posix_dirname(from_path), &decoded);
    let root_rel = decoded.strip_prefix("./").unwrap_or(&decoded);
    let candidate = if visible_set.contains(&rel) {
        rel
    } else if visible_set.contains(root_rel) {
        root_rel.to_string()
    } else {
        rel
    };
    if is_canonical_repo_path(&candidate) && visible_set.contains(&candidate) {
        Some(candidate)
    } else {
        None
    }
}

fn has_file_extension(base: &str) -> bool {
    let Some(dot) = base.rfind('.') else {
        return false;
    };
    let ext = &base.as_bytes()[dot + 1..];
    !ext.is_empty()
        && ext[0].is_ascii_alphabetic()
        && ext[1..]
            .iter()
            .all(|&b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
}

fn has_common_file_extension(path: &str) -> bool {
    let Some(dot) = path.rfind('.') else {
        return false;
    };
    let ext = &path[dot + 1..];
    ext.len() <= 6
        && matches!(
            ext.to_ascii_lowercase().as_str(),
            "md" | "prompt"
                | "txt"
                | "json"
                | "svg"
                | "css"
                | "csv"
                | "yml"
                | "yaml"
                | "toml"
                | "xml"
                | "htm"
                | "html"
                | "js"
                | "cjs"
                | "mjs"
                | "ts"
                | "cts"
                | "mts"
                | "jsx"
                | "tsx"
                | "py"
                | "sh"
                | "sql"
                | "ini"
                | "conf"
        )
}

fn is_bullet_file_path(path: &str) -> bool {
    if path.starts_with(['~', '/', '%', '$']) {
        return false;
    }
    if path.chars().any(|c| {
        c.is_whitespace()
            || matches!(
                c,
                '\\' | ':'
                    | '$'
                    | '%'
                    | '~'
                    | '<'
                    | '>'
                    | '*'
                    | '?'
                    | '|'
                    | '['
                    | ']'
                    | '{'
                    | '}'
                    | '('
                    | ')'
            )
    }) {
        return false;
    }
    (path.contains('/') && has_file_extension(posix_basename(path)))
        || has_common_file_extension(path)
}

/// Returns true for generated visual card SVGs (`*.prompt.svg`, `*.arch.svg`) that are
/// human-facing diagrams only and must never be uploaded to the Prompt Interpreter
/// (only `*.ui.svg` appearance drawings are uploaded).
pub fn is_excluded_prompt_svg_target(raw: &str) -> bool {
    let trimmed = raw.trim();
    let without_frag = trimmed.split(['#', '?']).next().unwrap_or("");
    let decoded = percent_decode_uri(without_frag).unwrap_or_else(|| without_frag.to_string());
    let lower = posix_basename(&decoded).to_ascii_lowercase();
    lower.ends_with(".prompt.svg") || lower.ends_with(".arch.svg")
}

fn markdown_context_raw_parts(
    prose: &str,
    masked: &str,
    defs: &HashMap<String, String>,
) -> Vec<String> {
    static DEPS_RE: OnceLock<Regex> = OnceLock::new();
    let deps_re =
        DEPS_RE.get_or_init(|| Regex::new(r"(?im)^##[ \t]+Dependencies[ \t]*\r?$").expect("re"));

    let (deps_raw, deps_masked) = match slice_h2_section(prose, masked, deps_re) {
        Some((r, m)) => trim_legacy_details_sections(r, m),
        None => ("", ""),
    };

    let mut paths = markdown_links(deps_masked, defs, false);
    paths.extend(markdown_links(masked, defs, true));
    paths.retain(|p| !is_excluded_prompt_svg_target(p));

    if deps_raw.contains('`') {
        static BULLET_CODE_RE: OnceLock<Regex> = OnceLock::new();
        let bullet_re = BULLET_CODE_RE.get_or_init(|| {
            Regex::new(r"(?m)^ {0,3}(?:[-+*]|[0-9]+[.)])[ \t]+`([^`\n]+)`(?:[ \t:]|$)").expect("re")
        });
        for cap in bullet_re.captures_iter(deps_raw) {
            let m = cap.get(0).expect("m");
            let tick_pos = m.as_str().find('`').unwrap_or(0);
            let prefix = &m.as_str()[..tick_pos];
            if deps_masked
                .get(m.start()..)
                .is_some_and(|s| s.starts_with(prefix))
            {
                let p = &cap[1];
                if is_bullet_file_path(p) && !is_excluded_prompt_svg_target(p) {
                    paths.push(p.to_string());
                }
            }
        }
    }
    paths
}

/// Extract raw local context targets from `## Dependencies` (plus image links anywhere and
/// bullet-leading backtick file paths inside `## Dependencies`), matching `markdownContext`.
pub fn markdown_context_raw(text: &str) -> Vec<String> {
    let prose = strip_frontmatter_and_interfaces_cow(text);
    let masked = mask_markdown_prose(&prose);
    let defs = markdown_definitions(&masked);
    markdown_context_raw_parts(&prose, &masked, &defs)
}

/// Decode a local appearance asset destination, leaving it relative to the source.
pub fn appearance_target(raw: &str) -> Option<String> {
    let raw = raw.trim().split(['#', '?']).next()?;
    if has_uri_scheme(raw) {
        return None;
    }
    let path = percent_decode_uri(raw)?;
    let name = posix_basename(&path).to_ascii_lowercase();
    if path.starts_with('/') || path.contains(['\\', '<', '>', '*']) || has_uri_scheme(&path) {
        return None;
    }
    (name
        .strip_suffix(".ui.svg")
        .or_else(|| name.strip_suffix(".css"))
        .is_some_and(|stem| !stem.is_empty()))
    .then_some(path)
}

/// Local appearance destinations and their first source line, independent of heading or link form.
pub fn appearance_references(text: &str) -> BTreeMap<String, usize> {
    let mut refs = BTreeMap::new();
    // Most prompts have no appearance assets.
    if !contains_ascii_ci(text.as_bytes(), b".svg")
        && !contains_ascii_ci(text.as_bytes(), b".css")
        && !text.contains('%')
    {
        return refs;
    }
    let prose = strip_prompt_metadata_preserving_lines(text);
    let line_ends: Vec<_> = prose.match_indices('\n').map(|(i, _)| i).collect();
    let mut record = |offset: usize, raw: &str| {
        if let Some(path) = appearance_target(raw) {
            let line = line_ends.partition_point(|&end| end < offset) + 1;
            let first = refs.entry(path).or_insert(line);
            *first = (*first).min(line);
        }
    };
    let masked = mask_markdown_prose_with_code(&prose, &mut record);
    let defs = markdown_definitions(&masked);
    let mut offset = 0;
    for line in masked.split_inclusive('\n') {
        for raw in markdown_links(line, &defs, false) {
            record(offset, &raw);
        }
        offset += line.len();
    }

    static IMG_RE: OnceLock<Regex> = OnceLock::new();
    static ATTR_RE: OnceLock<Regex> = OnceLock::new();
    let img = IMG_RE
        .get_or_init(|| Regex::new(r#"(?i)<img\s+(?:[^>"']|"[^"]*"|'[^']*')*>"#).expect("re"));
    let attr = ATTR_RE.get_or_init(|| {
        Regex::new(r#"(?i)\s+([^\s=<>"']+)\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s"'=<>`]+))"#)
            .expect("re")
    });
    for tag in img.find_iter(&masked) {
        for cap in attr.captures_iter(tag.as_str()) {
            if cap[1].eq_ignore_ascii_case("src") {
                if let Some(target) = cap.get(2).or_else(|| cap.get(3)).or_else(|| cap.get(4)) {
                    record(tag.start(), target.as_str());
                }
                break;
            }
        }
    }
    refs
}

/// First Markdown drawing reference in the prompt's Appearance section.
pub fn ui_svg_appearance_line(text: &str) -> Option<usize> {
    if !contains_ascii_ci(text.as_bytes(), b".svg") && !text.contains('%') {
        return None;
    }
    let prose = strip_prompt_metadata_preserving_lines(text);
    let scan = crate::prompt_meta::scan_markdown_lines_and_fences(&prose);
    let lines = crate::prompt_meta::strip_inline_code_spans_preserving_lines(scan.prose_lines());
    let mut masked = String::with_capacity(prose.len());
    let mut next_line = 1;
    for line in lines {
        while next_line < line.line_no() {
            masked.push('\n');
            next_line += 1;
        }
        masked.push_str(line.text());
        masked.push('\n');
        next_line += 1;
    }
    let definitions = markdown_definitions(&masked);
    let mut in_appearance = false;
    for (index, line) in masked.lines().enumerate() {
        let trimmed = line.trim();
        if let Some(heading) = trimmed.strip_prefix("## ") {
            in_appearance = heading.trim().eq_ignore_ascii_case("appearance");
        } else if trimmed.starts_with("# ") || trimmed.to_ascii_lowercase().starts_with("<details")
        {
            in_appearance = false;
        } else if in_appearance
            && markdown_links(line, &definitions, false).iter().any(|raw| {
                appearance_target(raw)
                    .is_some_and(|path| path.to_ascii_lowercase().ends_with(".ui.svg"))
            })
        {
            return Some(index + 1);
        }
    }
    None
}

pub fn is_navigation_screen(text: &str) -> bool {
    !crate::prompt_meta::is_native_only_prompt(text)
        && (ui_svg_appearance_line(text).is_some() || {
            let metadata = parse_prompt_frontmatter(text);
            metadata.error.is_none() && metadata.kind.as_deref() == Some("screen")
        })
}

/// Candidate repository paths, in resolution order, for a decoded appearance destination.
pub fn appearance_path_candidates(path: &str, from: &str) -> [String; 2] {
    [join_posix(posix_dirname(from), path), join_posix("", path)]
}

/// Resolve all Git-visible context paths referenced by `markdown_context_raw`.
pub fn markdown_context_paths(
    text: &str,
    from_path: &str,
    visible_set: &HashSet<String>,
) -> Vec<String> {
    markdown_context_paths_with_skips(text, from_path, visible_set, |_| {})
}

pub fn markdown_context_paths_with_skips(
    text: &str,
    from_path: &str,
    visible_set: &HashSet<String>,
    on_secret_path: impl FnMut(&str),
) -> Vec<String> {
    markdown_context_references_with_skips(text, from_path, visible_set, on_secret_path)
        .into_iter()
        .map(|(path, _)| path)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect()
}

fn fragment(raw: &str) -> Option<String> {
    let (_, fragment) = raw.split_once('#')?;
    let fragment = fragment.trim();
    (!fragment.is_empty()).then(|| fragment.to_owned())
}

/// Context targets keep their original fragment for archive section selection.
pub fn markdown_context_references_with_skips(
    text: &str,
    from_path: &str,
    visible_set: &HashSet<String>,
    mut on_secret_path: impl FnMut(&str),
) -> Vec<(String, Option<String>)> {
    let mut allowed = |path: &str| {
        if is_blocked_secret_path(&path.to_ascii_lowercase()) {
            on_secret_path(path);
            false
        } else {
            true
        }
    };
    let mut seen = BTreeSet::new();
    for raw in markdown_context_raw(text) {
        if is_excluded_prompt_svg_target(&raw) {
            continue;
        }
        if let Some(resolved) = resolve_context_path(&raw, from_path, visible_set) {
            if !is_excluded_prompt_svg_target(&resolved) && allowed(&resolved) {
                seen.insert((resolved, fragment(&raw)));
            }
        }
    }
    for path in appearance_references(text).into_keys() {
        if let Some(candidate) = appearance_path_candidates(&path, from_path)
            .into_iter()
            .find(|p| is_canonical_repo_path(p) && visible_set.contains(p) && allowed(p))
        {
            // Explicit image references above keep their fragment. Other appearance
            // assets are discovered independently of Markdown dependencies.
            if !seen.iter().any(|(path, _)| path == &candidate) {
                seen.insert((candidate, None));
            }
        }
    }
    seen.into_iter().collect()
}

/// Collect Git-visible `contracts/**/*.md` files referenced via `contracts/foo.md#Type` or
/// Markdown anchor links outside fenced code blocks (`contractAliasContext`).
pub fn contract_alias_context(
    text: &str,
    from_path: &str,
    visible_set: &HashSet<String>,
) -> Vec<String> {
    let mut seen = HashSet::new();
    contract_alias_references(text, from_path, visible_set)
        .into_iter()
        .filter_map(|(path, _)| seen.insert(path.clone()).then_some(path))
        .collect()
}

pub fn contract_alias_references(
    text: &str,
    from_path: &str,
    visible_set: &HashSet<String>,
) -> Vec<(String, Option<String>)> {
    if !text.contains('#') || !text.contains(".md") {
        return Vec::new();
    }
    let prose = strip_frontmatter_and_interfaces(text);
    static PDD_IFACE_RE: OnceLock<Regex> = OnceLock::new();
    let pdd_re = PDD_IFACE_RE.get_or_init(|| {
        Regex::new(r"(?is)<pdd-interface\b[^>]*>[\s\S]*?</pdd-interface\s*>").expect("re")
    });
    static COMMENT_RE: OnceLock<Regex> = OnceLock::new();
    let cmt_re = COMMENT_RE.get_or_init(|| Regex::new(r"(?s)<!--[\s\S]*?-->").expect("re"));
    let no_pdd = pdd_re.replace_all(&prose, "");
    let clean = cmt_re.replace_all(&no_pdd, "");

    static FENCE_RE: OnceLock<Regex> = OnceLock::new();
    let fence_re = FENCE_RE.get_or_init(|| Regex::new(r"^ {0,3}(`{3,}|~{3,})(.*)$").expect("re"));
    static LINK_RE: OnceLock<Regex> = OnceLock::new();
    let link_re = LINK_RE.get_or_init(|| Regex::new(r"\[[^\]\n]*\]\(([^)\n]+)\)").expect("re"));
    static BARE_RE: OnceLock<Regex> = OnceLock::new();
    let bare_re = BARE_RE.get_or_init(|| {
        Regex::new(r"(?:^|[^A-Za-z0-9_./:-])(contracts/[A-Za-z0-9_./-]+\.md)#([A-Za-z0-9](?:[A-Za-z0-9_.-]*[A-Za-z0-9_-])?)")
            .expect("re")
    });

    let parent_dir = posix_dirname(from_path);
    let mut found = Vec::new();
    let mut seen = HashSet::new();
    let mut record = |target: String, fragment: &str| {
        if !target.starts_with("contracts/")
            || !target.ends_with(".md")
            || target.ends_with(".prompt.md")
            || !is_canonical_repo_path(&target)
            || !visible_set.contains(&target)
        {
            return;
        }
        let reference = (target, Some(fragment.to_owned()));
        if seen.insert(reference.clone()) {
            found.push(reference);
        }
    };

    let mut fence: Option<(char, usize)> = None;
    for raw_line in clean.split('\n') {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        if let Some(cap) = fence_re.captures(line) {
            let marker = &cap[1];
            let rest = &cap[2];
            if let Some((fch, flen)) = fence {
                if marker.starts_with(fch) && marker.len() >= flen && rest.trim().is_empty() {
                    fence = None;
                }
                continue;
            }
            if let Some(ch) = marker.chars().next() {
                fence = Some((ch, marker.len()));
                continue;
            }
        }
        if fence.is_some() || !line.contains('#') || !line.contains(".md") {
            continue;
        }
        for cap in link_re.captures_iter(line) {
            let token = cap[1].split_whitespace().next().unwrap_or("");
            if let Some(hash) = token.find('#') {
                if hash == 0 || hash + 1 >= token.len() {
                    continue;
                }
                let raw_path = &token[..hash];
                if raw_path.starts_with('/') || raw_path.contains('\\') || raw_path.contains("://")
                {
                    continue;
                }
                let rel_norm = join_posix(parent_dir, raw_path);
                if rel_norm.starts_with("contracts/") {
                    record(rel_norm, &token[hash + 1..]);
                } else {
                    record(join_posix(".", raw_path), &token[hash + 1..]);
                }
            }
        }
        for cap in bare_re.captures_iter(line) {
            record(join_posix(".", &cap[1]), &cap[2]);
        }
    }
    found
}

/// All Markdown link targets, including same-file anchors, for archive context.
pub fn markdown_section_references(
    text: &str,
    from_path: &str,
    visible_set: &HashSet<String>,
) -> Vec<(String, Option<String>)> {
    let masked = mask_markdown_prose(&strip_frontmatter_and_interfaces_cow(text));
    let defs = markdown_definitions(&masked);
    markdown_links(&masked, &defs, false)
        .into_iter()
        .filter_map(|raw| {
            let frag = fragment(&raw);
            if raw.starts_with('#') {
                return frag.map(|frag| (from_path.to_owned(), Some(frag)));
            }
            let path = resolve_context_path(&raw, from_path, visible_set)?;
            (path.ends_with(".md") && !path.ends_with(".prompt.md")).then_some((path, frag))
        })
        .collect()
}

/// Extract contract files referenced by a prompt, contract, or JSON string (`contractRefsFromText`).
pub fn contract_refs_from_text(
    text: &str,
    from_path: &str,
    visible_set: &HashSet<String>,
) -> Vec<String> {
    let bytes = text.as_bytes();
    if !contains_ascii_ci(bytes, b".md")
        && !contains_ascii_ci(bytes, b".json")
        && !bytes.contains(&b'%')
    {
        return Vec::new();
    }
    let mut targets = BTreeSet::new();
    let mut try_add = |raw: &str, require_contract_dir: bool| {
        let Some(resolved) = resolve_context_path(raw, from_path, visible_set) else {
            return;
        };
        if resolved.ends_with(".prompt.md")
            || resolved.starts_with("user_stories/")
            || resolved.starts_with("tests/")
            || resolved.starts_with("test/")
        {
            return;
        }
        let lower = resolved.to_ascii_lowercase();
        if !(lower.ends_with(".md") || lower.ends_with(".json")) {
            return;
        }
        if require_contract_dir
            && !(resolved.starts_with("contracts/") || resolved.contains("/contracts/"))
        {
            return;
        }
        targets.insert(resolved);
    };

    if text.contains("$contract") {
        static CONTRACT_JSON_RE: OnceLock<Regex> = OnceLock::new();
        let cj_re = CONTRACT_JSON_RE.get_or_init(|| {
            Regex::new(r##""\$contract"\s*:\s*"([^"#\r\n]+)(?:#[^"\r\n]*)?""##).expect("re")
        });
        for cap in cj_re.captures_iter(text) {
            try_add(&cap[1], false);
        }
    }
    if !text.contains("](") && !text.contains("]:") && !text.contains('`') {
        return targets.into_iter().collect();
    }
    let prose = strip_frontmatter_and_interfaces_cow(text);
    let masked = mask_markdown_prose(&prose);
    let defs = markdown_definitions(&masked);
    for raw in markdown_context_raw_parts(&prose, &masked, &defs) {
        try_add(&raw, false);
    }
    for raw in markdown_links(&masked, &defs, false) {
        try_add(&raw, true);
    }
    targets.into_iter().collect()
}

fn prompt_stem(path: &str) -> &str {
    let base = posix_basename(path);
    base.strip_suffix(".prompt.md").unwrap_or(base)
}

fn extract_section_prompt_calls(
    raw_section: &str,
    masked_section: &str,
    defs: &HashMap<String, String>,
    from_path: &str,
    visible_set: &HashSet<String>,
    from_dependencies: bool,
) -> Vec<PlainProseCall> {
    static OP_RE: OnceLock<Regex> = OnceLock::new();
    static BULLET_RE: OnceLock<Regex> = OnceLock::new();

    let mut calls: Vec<PlainProseCall> = Vec::new();
    let mut seen: HashSet<(String, String)> = HashSet::new();

    let mut targets_seen: HashSet<String> = HashSet::new();
    let mut record = |raw_target: &str, line_text: &str| {
        let Some(target) = resolve_context_path(raw_target, from_path, visible_set) else {
            return;
        };
        if !target.ends_with(".prompt.md") {
            return;
        }
        let target_op = if line_text.contains('`')
            && contains_ascii_ci(line_text.as_bytes(), b"operation")
        {
            let op_re = OP_RE
                .get_or_init(|| Regex::new(r"(?i)\boperation\s+`([A-Za-z0-9_.-]+)`").expect("re"));
            op_re.captures(line_text).map(|c| c[1].to_string())
        } else {
            None
        };
        let key = (target.clone(), target_op.clone().unwrap_or_default());
        if !seen.insert(key) {
            return;
        }
        targets_seen.insert(target.clone());
        calls.push(PlainProseCall {
            operation: prompt_stem(&target).to_string(),
            target,
            target_operation: target_op,
            from_dependencies,
        });
    };

    let raw_lines: Vec<&str> = raw_section
        .split('\n')
        .map(|l| l.strip_suffix('\r').unwrap_or(l))
        .collect();
    let masked_lines: Vec<&str> = masked_section
        .split('\n')
        .map(|l| l.strip_suffix('\r').unwrap_or(l))
        .collect();

    for (i, line_masked) in masked_lines.iter().enumerate() {
        let line_raw = raw_lines.get(i).copied().unwrap_or("");
        for raw_target in markdown_links(line_masked, defs, false) {
            record(&raw_target, line_raw);
        }
        if line_raw.contains('`') {
            let bullet_re = BULLET_RE.get_or_init(|| {
                Regex::new(r"^ {0,3}(?:[-+*]|[0-9]+[.)])[ \t]+`([^`\n]+)`(?:[ \t:]|$)").expect("re")
            });
            if let Some(cap) = bullet_re.captures(line_raw) {
                let m = cap.get(0).expect("m");
                let tick_pos = m.as_str().find('`').unwrap_or(0);
                let prefix = &m.as_str()[..tick_pos];
                if line_masked.starts_with(prefix) {
                    record(&cap[1], line_raw);
                }
            }
        }
    }
    drop(record);
    for raw_target in markdown_links(masked_section, defs, false) {
        if let Some(target) = resolve_context_path(&raw_target, from_path, visible_set) {
            if target.ends_with(".prompt.md") && targets_seen.insert(target.clone()) {
                calls.push(PlainProseCall {
                    operation: prompt_stem(&target).to_string(),
                    target,
                    target_operation: None,
                    from_dependencies,
                });
            }
        }
    }
    calls
}

/// Port of `@promptdriven/runtime-client` `plainProseCalls`:
/// prefers `## Calls` (if present), else falls back to `## Dependencies` with `from_dependencies = true`.
pub fn plain_prose_section_calls(
    text: &str,
    from_path: &str,
    visible_set: &HashSet<String>,
) -> Vec<PlainProseCall> {
    let bytes = text.as_bytes();
    let has_calls = contains_ascii_ci(bytes, b"calls");
    let has_deps = contains_ascii_ci(bytes, b"dependencies");
    if !has_calls && !has_deps {
        return Vec::new();
    }
    let prose = strip_frontmatter_and_interfaces_cow(text);
    let masked = mask_markdown_prose(&prose);
    let defs = markdown_definitions(&masked);

    if has_calls {
        static CALLS_RE: OnceLock<Regex> = OnceLock::new();
        let calls_re =
            CALLS_RE.get_or_init(|| Regex::new(r"(?im)^##[ \t]+Calls[ \t]*\r?$").expect("re"));
        if let Some((raw, m)) = slice_h2_section(&prose, &masked, calls_re) {
            let explicit =
                extract_section_prompt_calls(raw, m, &defs, from_path, visible_set, false);
            if !explicit.is_empty() {
                return explicit;
            }
            let stripped = raw
                .trim_matches(|c: char| c.is_whitespace() || matches!(c, '-' | '*' | '+' | '.'))
                .to_ascii_lowercase();
            if stripped == "none" || stripped == "no calls" {
                return Vec::new();
            }
        }
    }

    if has_deps {
        static DEPS_RE: OnceLock<Regex> = OnceLock::new();
        let deps_re = DEPS_RE
            .get_or_init(|| Regex::new(r"(?im)^##[ \t]+Dependencies[ \t]*\r?$").expect("re"));
        if let Some((raw, m)) = slice_h2_section(&prose, &masked, deps_re) {
            let (deps_raw, deps_masked) = trim_legacy_details_sections(raw, m);
            return extract_section_prompt_calls(
                deps_raw,
                deps_masked,
                &defs,
                from_path,
                visible_set,
                true,
            );
        }
    }
    Vec::new()
}

const STORY_STEP_LIMIT: usize = 15;
const STORY_LINE_LIMIT: usize = 1000;

/// Port of `@promptdriven/runtime-client` `promptProseLineCount`.
pub fn prompt_prose_line_count(text: &str) -> usize {
    let prose = strip_frontmatter_and_interfaces_cow(text);
    let trimmed = prose.trim_end();
    if trimmed.is_empty() {
        0
    } else {
        trimmed.split('\n').count()
    }
}

/// Port of `@promptdriven/runtime-client` `storyComplexityWarningLine`.
pub fn story_complexity_warning_line(
    test_path: &str,
    story_path: Option<&str>,
    doc: &serde_json::Value,
    raw_line_count: usize,
) -> Option<String> {
    let obj = doc.as_object()?;
    if let Some(sv) = obj.get("schema_version") {
        if sv.as_str() != Some(crate::scenario::V1_SCENARIO_SCHEMA) {
            return None;
        }
    }
    let steps = obj
        .get("steps")
        .and_then(serde_json::Value::as_array)
        .map_or(0, Vec::len);
    let mut reasons = Vec::new();
    if steps > STORY_STEP_LIMIT {
        reasons.push(format!(
            "{steps} scenario steps (limit: {STORY_STEP_LIMIT})"
        ));
    }
    if raw_line_count > STORY_LINE_LIMIT {
        reasons.push(format!(
            "{raw_line_count} lines (limit: {STORY_LINE_LIMIT})"
        ));
    }
    if reasons.is_empty() {
        return None;
    }
    let story_label = story_path
        .or_else(|| {
            obj.get("story_path")
                .and_then(serde_json::Value::as_str)
                .map(str::trim)
                .filter(|s| !s.is_empty())
        })
        .unwrap_or(test_path);
    Some(format!(
        "Warning: oversized Story: {story_label} ({test_path}) has {}. Split genuinely large multi-flow scenarios into <slug>.<variant>.json sibling files rather than dropping Prompt-Space assertions or negative probes to Code Space (never create .delta.json Prompt-PR forks); see skills/pdd/references/stories.md.",
        reasons.join(" and ")
    ))
}

// Prompt: prompts/cli/repo-hygiene-lint.prompt.md

use pdd_infra::glob_regex::sha256_hex;
use pdd_infra::path::{
    decode_uri_component_lossy, is_canonical_repo_path, join_posix, posix_dirname,
};
use regex::Regex;
use serde_json::Value;
use std::collections::{BTreeSet, HashMap};
use std::sync::OnceLock;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TextSpan {
    start: usize,
    end: usize,
    body_start: usize,
    body_end: usize,
}

impl TextSpan {
    pub fn start(&self) -> usize {
        self.start
    }

    pub fn end(&self) -> usize {
        self.end
    }

    pub fn body_start(&self) -> usize {
        self.body_start
    }

    pub fn body_end(&self) -> usize {
        self.body_end
    }
}

#[derive(Debug, Clone)]
pub struct NumberedLine {
    line_no: usize,
    text: String,
}

impl NumberedLine {
    pub fn line_no(&self) -> usize {
        self.line_no
    }

    pub fn text(&self) -> &str {
        &self.text
    }
}

#[derive(Debug, Clone)]
pub struct MarkdownFence {
    open_line: usize,
    fence_char: char,
    fence_len: usize,
    lang: String,
    closed: bool,
    body_lines: Vec<NumberedLine>,
}

impl MarkdownFence {
    pub fn open_line(&self) -> usize {
        self.open_line
    }

    pub fn fence_char(&self) -> char {
        self.fence_char
    }

    pub fn fence_len(&self) -> usize {
        self.fence_len
    }

    pub fn lang(&self) -> &str {
        &self.lang
    }

    pub fn is_closed(&self) -> bool {
        self.closed
    }

    pub fn body_lines(&self) -> &[NumberedLine] {
        &self.body_lines
    }
}

#[derive(Debug, Clone)]
pub struct MarkdownScan {
    terminal_screen: bool,
    fences: Vec<MarkdownFence>,
    prose_lines: Vec<NumberedLine>,
}

impl MarkdownScan {
    pub fn terminal_screen(&self) -> bool {
        self.terminal_screen
    }

    pub fn fences(&self) -> &[MarkdownFence] {
        &self.fences
    }

    pub fn prose_lines(&self) -> &[NumberedLine] {
        &self.prose_lines
    }
}

#[derive(Debug, Clone)]
pub struct RelativeMarkdownLink {
    raw_target: String,
    target: String,
    canonical: bool,
    image: bool,
    line: usize,
    in_dependencies: bool,
    in_caller_navigation: bool,
    anchors: Vec<String>,
}

impl RelativeMarkdownLink {
    pub fn raw_target(&self) -> &str {
        &self.raw_target
    }

    pub fn target(&self) -> &str {
        &self.target
    }

    pub fn is_canonical(&self) -> bool {
        self.canonical
    }

    pub fn is_image(&self) -> bool {
        self.image
    }

    pub fn line(&self) -> usize {
        self.line
    }

    pub fn in_dependencies(&self) -> bool {
        self.in_dependencies
    }

    pub fn in_caller_navigation(&self) -> bool {
        self.in_caller_navigation
    }

    /// The link's first `#anchor` text without the `#`, or `None` when the link has none.
    pub fn anchor(&self) -> Option<&str> {
        self.anchors.first().map(String::as_str)
    }

    /// Every distinct non-empty `#anchor` written for this target on this line, in order.
    pub fn anchors(&self) -> &[String] {
        &self.anchors
    }
}

#[derive(Debug, Clone)]
pub struct DependencyLink {
    raw_target: String,
    target: String,
    canonical: bool,
    line: usize,
    anchors: Vec<String>,
}

impl DependencyLink {
    pub fn raw_target(&self) -> &str {
        &self.raw_target
    }

    pub fn target(&self) -> &str {
        &self.target
    }

    pub fn is_canonical(&self) -> bool {
        self.canonical
    }

    pub fn line(&self) -> usize {
        self.line
    }

    /// Every distinct non-empty `#anchor` written for this target on this line, in order.
    pub fn anchors(&self) -> &[String] {
        &self.anchors
    }
}

#[derive(Debug, Clone)]
pub struct FrontmatterPort {
    port: String,
    line: usize,
}

impl FrontmatterPort {
    pub fn port(&self) -> &str {
        &self.port
    }

    pub fn line(&self) -> usize {
        self.line
    }
}

#[derive(Debug, Clone, Copy)]
pub struct InterfaceBlock {
    full_start: usize,
    full_end: usize,
    json_start: usize,
    json_end: usize,
}

impl InterfaceBlock {
    pub fn full_start(&self) -> usize {
        self.full_start
    }

    pub fn full_end(&self) -> usize {
        self.full_end
    }

    pub fn json_start(&self) -> usize {
        self.json_start
    }

    pub fn json_end(&self) -> usize {
        self.json_end
    }
}

fn is_tag_name_boundary(b: u8) -> bool {
    matches!(b, b'>' | b'/' | b' ' | b'\t' | b'\n' | b'\r')
}

fn blank_preserving_lines(segment: &str) -> String {
    segment
        .chars()
        .map(|c| if c == '\r' || c == '\n' { c } else { ' ' })
        .collect()
}

fn find_ascii_ci(haystack: &[u8], needle_lower: &[u8]) -> Option<usize> {
    if needle_lower.is_empty() {
        return Some(0);
    }
    if haystack.len() < needle_lower.len() {
        return None;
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
            return Some(i);
        }
        i += 1;
    }
    None
}

fn contains_ascii_ci(haystack: &[u8], needle_lower: &[u8]) -> bool {
    find_ascii_ci(haystack, needle_lower).is_some()
}

fn is_unicode_word_char(ch: char) -> bool {
    ch.is_alphanumeric() || ch == '_'
}

fn skip_ws(text: &str, mut idx: usize) -> usize {
    while let Some(ch) = text[idx..].chars().next() {
        if ch.is_whitespace() {
            idx += ch.len_utf8();
        } else {
            break;
        }
    }
    idx
}

fn strip_ascii_ci_prefix<'a>(s: &'a str, needle_lower: &[u8]) -> Option<&'a str> {
    let bytes = s.as_bytes();
    if bytes.len() >= needle_lower.len()
        && bytes[..needle_lower.len()].eq_ignore_ascii_case(needle_lower)
    {
        Some(&s[needle_lower.len()..])
    } else {
        None
    }
}

fn match_open_tag(text: &str, idx: usize, tag_lower: &[u8]) -> Option<usize> {
    let rest = strip_ascii_ci_prefix(&text[idx..], tag_lower)?;
    if rest.chars().next().is_some_and(is_unicode_word_char) {
        return None;
    }
    let gt = rest.find('>')?;
    Some(idx + tag_lower.len() + gt + 1)
}

fn match_close_tag(text: &str, idx: usize, close_prefix_lower: &[u8]) -> Option<usize> {
    let after_prefix = idx + close_prefix_lower.len();
    strip_ascii_ci_prefix(&text[idx..], close_prefix_lower)?;
    let next = skip_ws(text, after_prefix);
    if text.as_bytes().get(next) == Some(&b'>') {
        Some(next + 1)
    } else {
        None
    }
}

fn skip_optional_colon_title(text: &str, idx: usize) -> usize {
    let ws = skip_ws(text, idx);
    if text.as_bytes().get(ws) != Some(&b':') {
        return ws;
    }
    let after_colon = ws + 1;
    let Some(lt_rel) = text[after_colon..].find('<') else {
        return ws;
    };
    if lt_rel == 0 {
        return ws;
    }
    after_colon + lt_rel
}

fn parse_interface_block_at(text: &str, start: usize) -> Option<InterfaceBlock> {
    let mut i = match_open_tag(text, start, b"<details")?;
    i = skip_ws(text, i);
    i = match_open_tag(text, i, b"<summary")?;
    i = skip_ws(text, i);
    if let Some(after_strong) = match_open_tag(text, i, b"<strong") {
        i = skip_ws(text, after_strong);
    }
    strip_ascii_ci_prefix(&text[i..], b"runtime")?;
    i += 7;
    let ws_after_runtime = skip_ws(text, i);
    if ws_after_runtime == i {
        return None;
    }
    i = ws_after_runtime;
    strip_ascii_ci_prefix(&text[i..], b"interface")?;
    i += 9;
    i = skip_optional_colon_title(text, i);
    if let Some(after_close_strong) = match_close_tag(text, i, b"</strong") {
        i = skip_optional_colon_title(text, after_close_strong);
    }
    i = match_close_tag(text, i, b"</summary")?;
    i = skip_ws(text, i);
    let after_fence = strip_ascii_ci_prefix(&text[i..], b"```json")?;
    if after_fence.chars().next().is_some_and(is_unicode_word_char) {
        return None;
    }
    let json_start = skip_ws(text, i + 7);
    let mut scan = json_start;
    while let Some(rel) = text[scan..].find("```") {
        let fence_pos = scan + rel;
        let after_ticks = skip_ws(text, fence_pos + 3);
        if let Some(full_end) = match_close_tag(text, after_ticks, b"</details") {
            let trimmed_json = text[json_start..fence_pos].trim_end();
            let json_end = json_start + trimmed_json.len();
            return Some(InterfaceBlock {
                full_start: start,
                full_end,
                json_start,
                json_end,
            });
        }
        scan = fence_pos + 3;
    }
    None
}

pub fn interface_blocks(text: &str) -> Vec<InterfaceBlock> {
    let bytes = text.as_bytes();
    if !contains_ascii_ci(bytes, b"<details") || !contains_ascii_ci(bytes, b"runtime") {
        return Vec::new();
    }
    let mut out = Vec::new();
    let mut cursor = 0usize;
    while let Some(rel) = find_ascii_ci(&bytes[cursor..], b"<details") {
        let pos = cursor + rel;
        if let Some(blk) = parse_interface_block_at(text, pos) {
            cursor = blk.full_end;
            out.push(blk);
        } else {
            cursor = pos + 8;
        }
    }
    out
}

pub fn prose_sha256_with_blocks(text: &str, blocks: &[InterfaceBlock]) -> String {
    if blocks.is_empty() {
        return sha256_hex(text.as_bytes());
    }
    let mut stripped = String::with_capacity(text.len());
    let mut cursor = 0usize;
    for blk in blocks {
        stripped.push_str(&text[cursor..blk.full_start]);
        cursor = blk.full_end;
    }
    stripped.push_str(&text[cursor..]);
    sha256_hex(stripped.as_bytes())
}

pub fn prose_sha256(text: &str) -> String {
    let blocks = interface_blocks(text);
    prose_sha256_with_blocks(text, &blocks)
}

pub fn find_frontmatter_range(text: &str) -> Option<TextSpan> {
    let body_start = if text.starts_with("---\n") {
        4
    } else if text.starts_with("---\r\n") {
        5
    } else {
        return None;
    };
    let mut pos = body_start;
    while pos <= text.len() {
        let nl = text[pos..].find('\n').map(|i| pos + i);
        let line_end = nl.unwrap_or(text.len());
        let line = text[pos..line_end]
            .strip_suffix('\r')
            .unwrap_or(&text[pos..line_end]);
        if line == "---" {
            let end = nl.map_or(text.len(), |n| n + 1);
            return Some(TextSpan {
                start: 0,
                end,
                body_start,
                body_end: pos,
            });
        }
        match nl {
            Some(n) => pos = n + 1,
            None => break,
        }
    }
    None
}

pub fn find_runtime_interface_spans(text: &str) -> Vec<TextSpan> {
    if text.is_empty() {
        return Vec::new();
    }
    static RUNTIME_RE: OnceLock<Regex> = OnceLock::new();
    static CLOSE_FENCE_RE: OnceLock<Regex> = OnceLock::new();
    static OPEN_FENCE_RE: OnceLock<Regex> = OnceLock::new();
    static ANY_HEADING_RE: OnceLock<Regex> = OnceLock::new();
    static RI_HEADING_RE: OnceLock<Regex> = OnceLock::new();
    let runtime_re =
        RUNTIME_RE.get_or_init(|| Regex::new(r"(?i)runtime\s+interface").expect("valid regex"));
    let close_fence_re = CLOSE_FENCE_RE
        .get_or_init(|| Regex::new(r"^ {0,3}(`{3,}|~{3,})\s*$").expect("valid regex"));
    let open_fence_re = OPEN_FENCE_RE
        .get_or_init(|| Regex::new(r"^ {0,3}(`{3,}|~{3,})(.*)$").expect("valid regex"));
    let any_heading_re =
        ANY_HEADING_RE.get_or_init(|| Regex::new(r"^#{1,6}[ \t]+\S").expect("valid regex"));
    let ri_heading_re = RI_HEADING_RE.get_or_init(|| {
        Regex::new(r"(?i)^#{2,6}[ \t]+runtime[ \t]+interface[ \t]*$").expect("valid regex")
    });

    // ASCII-lowercase preserving byte indices identically to `text`.
    let lower: String = text.chars().map(|c| c.to_ascii_lowercase()).collect();
    let lower_bytes = lower.as_bytes();
    let mut details_spans: Vec<TextSpan> = Vec::new();

    let mut pos = 0usize;
    while pos < lower.len() {
        let Some(rel_det) = lower[pos..].find("<details") else {
            break;
        };
        let det_open = pos + rel_det;
        let after_det = det_open + 8;
        if after_det >= lower_bytes.len() || !is_tag_name_boundary(lower_bytes[after_det]) {
            pos = after_det;
            continue;
        }
        let Some(rel_end) = lower[after_det..].find('>') else {
            break;
        };
        let det_tag_end = after_det + rel_end;
        let mut sum_start = det_tag_end + 1;
        while sum_start < lower_bytes.len()
            && matches!(lower_bytes[sum_start], b' ' | b'\t' | b'\n' | b'\r')
        {
            sum_start += 1;
        }
        if !lower[sum_start..].starts_with("<summary")
            || sum_start + 8 >= lower_bytes.len()
            || !is_tag_name_boundary(lower_bytes[sum_start + 8])
        {
            pos = det_tag_end + 1;
            continue;
        }
        let Some(rel_sum_end) = lower[sum_start + 8..].find('>') else {
            break;
        };
        let sum_tag_end = sum_start + 8 + rel_sum_end;
        let Some(rel_sum_close) = lower[sum_tag_end + 1..].find("</summary>") else {
            break;
        };
        let sum_close = sum_tag_end + 1 + rel_sum_close;
        let sum_inner = &text[sum_tag_end + 1..sum_close];
        if sum_inner.contains(['\r', '\n']) || !runtime_re.is_match(sum_inner) {
            pos = sum_close + 10;
            continue;
        }
        let Some(rel_det_close) = lower[sum_close + 10..].find("</details>") else {
            break;
        };
        let det_close = sum_close + 10 + rel_det_close;
        details_spans.push(TextSpan {
            start: det_open,
            end: det_close + 10,
            body_start: sum_close + 10,
            body_end: det_close,
        });
        pos = det_close + 10;
    }

    let mut heading_spans: Vec<TextSpan> = Vec::new();
    let mut det_idx = 0usize;
    let mut line_start = 0usize;
    let mut active_fence: Option<(char, usize)> = None;
    let mut open_heading: Option<(usize, usize)> = None;

    while line_start <= text.len() {
        let nl = text[line_start..].find('\n').map(|i| line_start + i);
        let line_end = nl.unwrap_or(text.len());
        let next_start = nl.map_or(text.len() + 1, |n| n + 1);
        let line = text[line_start..line_end]
            .strip_suffix('\r')
            .unwrap_or(&text[line_start..line_end]);

        while det_idx < details_spans.len() && details_spans[det_idx].end <= line_start {
            det_idx += 1;
        }
        if det_idx < details_spans.len() && line_start >= details_spans[det_idx].start {
            if let Some((start, body_start)) = open_heading.take() {
                heading_spans.push(TextSpan {
                    start,
                    end: line_start,
                    body_start,
                    body_end: line_start,
                });
            }
            active_fence = None;
            line_start = next_start;
            continue;
        }

        if let Some((fch, flen)) = active_fence {
            if let Some(cap) = close_fence_re.captures(line) {
                let marker = &cap[1];
                if marker.starts_with(fch) && marker.len() >= flen {
                    active_fence = None;
                }
            }
            line_start = next_start;
            continue;
        }

        if let Some(cap) = open_fence_re.captures(line) {
            let marker = &cap[1];
            let rest = &cap[2];
            let fch = marker.chars().next().unwrap_or('`');
            if !(fch == '`' && rest.contains('`')) {
                active_fence = Some((fch, marker.len()));
                line_start = next_start;
                continue;
            }
        }

        if let Some((start, body_start)) = open_heading {
            if any_heading_re.is_match(line) {
                heading_spans.push(TextSpan {
                    start,
                    end: line_start,
                    body_start,
                    body_end: line_start,
                });
                open_heading = if ri_heading_re.is_match(line) {
                    Some((line_start, nl.map_or(text.len(), |n| n + 1)))
                } else {
                    None
                };
            }
        } else if ri_heading_re.is_match(line) {
            open_heading = Some((line_start, nl.map_or(text.len(), |n| n + 1)));
        }

        line_start = next_start;
    }
    if let Some((start, body_start)) = open_heading {
        heading_spans.push(TextSpan {
            start,
            end: text.len(),
            body_start,
            body_end: text.len(),
        });
    }

    let mut spans = details_spans;
    spans.extend(heading_spans);
    spans.sort_by_key(|s| (s.start, s.end));
    let mut merged: Vec<TextSpan> = Vec::new();
    for span in spans {
        if merged.last().is_none_or(|prev| span.start >= prev.end) {
            merged.push(span);
        }
    }
    merged
}

pub fn has_runtime_interface_metadata(text: &str) -> bool {
    !find_runtime_interface_spans(text).is_empty()
}

pub fn has_native_only_frontmatter(text: &str) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| {
        Regex::new(r#"(?i)^[ \t]*kind[ \t]*:[ \t]*['"]?native-only['"]?[ \t]*(?:#[^\r\n]*)?$"#)
            .expect("valid regex")
    });
    let Some(fm) = find_frontmatter_range(text) else {
        return false;
    };
    text[fm.body_start..fm.body_end]
        .lines()
        .any(|line| re.is_match(line))
}

pub fn extract_frontmatter_ports(text: &str) -> Vec<FrontmatterPort> {
    static PORTS_KEY_RE: OnceLock<Regex> = OnceLock::new();
    static ITEM_RE: OnceLock<Regex> = OnceLock::new();
    static PREFIX_RE: OnceLock<Regex> = OnceLock::new();
    static PAREN_TAIL_RE: OnceLock<Regex> = OnceLock::new();
    let ports_key_re = PORTS_KEY_RE
        .get_or_init(|| Regex::new(r"(?i)^[ \t]*ports[ \t]*:[ \t]*(.*)$").expect("valid regex"));
    let item_re = ITEM_RE.get_or_init(|| Regex::new(r"^[ \t]*-[ \t]+(.+)$").expect("valid regex"));
    let prefix_re = PREFIX_RE
        .get_or_init(|| Regex::new(r"(?i)^(?:(?:op|port|name)\s*:\s*)+").expect("valid regex"));
    let paren_tail_re =
        PAREN_TAIL_RE.get_or_init(|| Regex::new(r"\s*\([^()\r\n]*\).*$").expect("valid regex"));

    let Some(fm) = find_frontmatter_range(text) else {
        return Vec::new();
    };
    let mut found = Vec::new();
    let push_val = |raw_val: &str, line_no: usize, out: &mut Vec<FrontmatterPort>| {
        let without_comment = match raw_val.find('#') {
            Some(i) => &raw_val[..i],
            None => raw_val,
        };
        let cleaned = without_comment
            .trim()
            .trim_matches(|c| matches!(c, '\'' | '"' | '`'))
            .trim();
        if cleaned.is_empty() {
            return;
        }
        let no_prefix = prefix_re.replace(cleaned, "");
        let unquoted = no_prefix.trim_matches(|c| matches!(c, '\'' | '"' | '`'));
        let bare = paren_tail_re.replace(unquoted, "").trim().to_string();
        if !bare.is_empty() {
            out.push(FrontmatterPort {
                port: bare,
                line: line_no,
            });
        }
    };

    let mut in_list = false;
    let mut in_flow_list = false;
    for (idx, raw_line) in text[fm.body_start..fm.body_end].split('\n').enumerate() {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        let line_no = idx + 2;
        if in_flow_list {
            let stripped = line.split('#').next().unwrap_or("").trim();
            if let Some(close_idx) = stripped.find(']') {
                for item in stripped[..close_idx].split(',') {
                    push_val(item, line_no, &mut found);
                }
                in_flow_list = false;
            } else {
                for item in stripped.split(',') {
                    push_val(item, line_no, &mut found);
                }
            }
            continue;
        }
        if !in_list {
            let Some(cap) = ports_key_re.captures(line) else {
                continue;
            };
            let rest = cap[1].split('#').next().unwrap_or("").trim();
            if let Some(after_open) = rest.strip_prefix('[') {
                if let Some(close_idx) = after_open.find(']') {
                    for item in after_open[..close_idx].split(',') {
                        push_val(item, line_no, &mut found);
                    }
                } else {
                    for item in after_open.split(',') {
                        push_val(item, line_no, &mut found);
                    }
                    in_flow_list = true;
                }
            } else if rest.is_empty() {
                in_list = true;
            }
            continue;
        }
        if let Some(cap) = item_re.captures(line) {
            push_val(&cap[1], line_no, &mut found);
        } else if !line.trim().is_empty() && !line.trim_start().starts_with('#') {
            in_list = false;
        }
    }
    found
}

pub fn scan_markdown_lines_and_fences(cleaned_text: &str) -> MarkdownScan {
    static CLOSE_RE: OnceLock<Regex> = OnceLock::new();
    static OPEN_RE: OnceLock<Regex> = OnceLock::new();
    let close_re =
        CLOSE_RE.get_or_init(|| Regex::new(r"^ {0,3}(`{3,}|~{3,})\s*$").expect("valid regex"));
    let open_re =
        OPEN_RE.get_or_init(|| Regex::new(r"^ {0,3}(`{3,}|~{3,})(.*)$").expect("valid regex"));

    let mut terminal_screen = false;
    let mut fences = Vec::new();
    let mut prose_lines = Vec::new();
    let mut in_comment = false;
    let mut active_fence: Option<(char, usize, MarkdownFence)> = None;

    for (idx, raw_line) in cleaned_text.split('\n').enumerate() {
        let mut line = raw_line.strip_suffix('\r').unwrap_or(raw_line).to_string();
        let line_no = idx + 1;

        if let Some((fch, flen, mut fence)) = active_fence.take() {
            if let Some(cap) = close_re.captures(&line) {
                let marker = &cap[1];
                if marker.starts_with(fch) && marker.len() >= flen {
                    fence.closed = true;
                    fences.push(fence);
                    continue;
                }
            }
            fence.body_lines.push(NumberedLine {
                line_no,
                text: line,
            });
            active_fence = Some((fch, flen, fence));
            continue;
        }

        if in_comment {
            if let Some(end_idx) = line.find("-->") {
                in_comment = false;
                let mut replaced = " ".repeat(end_idx + 3);
                replaced.push_str(&line[end_idx + 3..]);
                line = replaced;
            } else {
                continue;
            }
        }

        while let Some(open_idx) = line.find("<!--") {
            if let Some(rel_close) = line[open_idx + 4..].find("-->") {
                let close_idx = open_idx + 4 + rel_close;
                terminal_screen |= line[open_idx + 4..close_idx].trim() == "pdd:terminal-screen";
                let mut next = String::with_capacity(line.len());
                next.push_str(&line[..open_idx]);
                next.push_str(&" ".repeat(close_idx + 3 - open_idx));
                next.push_str(&line[close_idx + 3..]);
                line = next;
            } else {
                line.truncate(open_idx);
                in_comment = true;
                break;
            }
        }

        if let Some(cap) = open_re.captures(&line) {
            let marker = &cap[1];
            let rest = &cap[2];
            let fch = marker.chars().next().unwrap_or('`');
            if !(fch == '`' && rest.contains('`')) {
                let info = rest.trim();
                let lang = info
                    .split(|c: char| c.is_whitespace() || matches!(c, '{' | '`' | '~'))
                    .next()
                    .unwrap_or("")
                    .to_ascii_lowercase();
                active_fence = Some((
                    fch,
                    marker.len(),
                    MarkdownFence {
                        open_line: line_no,
                        fence_char: fch,
                        fence_len: marker.len(),
                        lang,
                        closed: false,
                        body_lines: Vec::new(),
                    },
                ));
                continue;
            }
        }

        prose_lines.push(NumberedLine {
            line_no,
            text: line,
        });
    }
    if let Some((_, _, fence)) = active_fence {
        fences.push(fence);
    }
    MarkdownScan {
        terminal_screen,
        fences,
        prose_lines,
    }
}

pub fn extract_runtime_interface_objects(text: &str) -> Vec<serde_json::Map<String, Value>> {
    let spans = find_runtime_interface_spans(text);
    if spans.is_empty() {
        return Vec::new();
    }
    let mut objects = Vec::new();
    for span in spans {
        let scan = scan_markdown_lines_and_fences(&text[span.body_start..span.body_end]);
        for fence in scan.fences() {
            if fence.lang() != "json" && !fence.lang().is_empty() {
                continue;
            }
            let body: String = fence
                .body_lines()
                .iter()
                .map(NumberedLine::text)
                .collect::<Vec<_>>()
                .join("\n");
            if let Ok(Value::Object(map)) = serde_json::from_str::<Value>(&body) {
                objects.push(map);
            }
        }
    }
    objects
}

pub fn is_native_only_prompt(text: &str) -> bool {
    if has_native_only_frontmatter(text) {
        return true;
    }
    extract_runtime_interface_objects(text)
        .iter()
        .any(|obj| obj.get("kind").and_then(Value::as_str) == Some("native-only"))
}

fn strip_metadata_spans(text: &str, preserve_lines: bool) -> String {
    let mut ranges: Vec<(usize, usize)> = Vec::new();
    if let Some(fm) = find_frontmatter_range(text) {
        ranges.push((fm.start, fm.end));
    }
    for span in find_runtime_interface_spans(text) {
        ranges.push((span.start, span.end));
    }
    if ranges.is_empty() {
        return text.to_string();
    }
    ranges.sort_unstable();
    let mut out = String::with_capacity(text.len());
    let mut cursor = 0usize;
    for (r_start, r_end) in ranges {
        let start = r_start.max(cursor);
        if r_end <= start {
            continue;
        }
        out.push_str(&text[cursor..start]);
        if preserve_lines {
            out.push_str(&blank_preserving_lines(&text[start..r_end]));
        }
        cursor = r_end;
    }
    out.push_str(&text[cursor..]);
    out
}

pub fn strip_prompt_metadata_preserving_lines(text: &str) -> String {
    strip_metadata_spans(text, true)
}

pub fn strip_prompt_metadata(text: &str) -> String {
    strip_metadata_spans(text, false)
}

pub fn strip_frontmatter_preserving_lines(text: &str) -> String {
    let Some(fm) = find_frontmatter_range(text) else {
        return text.to_string();
    };
    let mut out = String::with_capacity(text.len());
    out.push_str(&blank_preserving_lines(&text[..fm.end]));
    out.push_str(&text[fm.end..]);
    out
}

pub fn count_prompt_prose_lines(text: &str) -> usize {
    let cleaned = strip_prompt_metadata(text);
    let trimmed = cleaned.trim_end();
    if trimmed.is_empty() {
        0
    } else {
        trimmed.split('\n').count()
    }
}

pub fn count_file_lines(text: &str) -> usize {
    let trimmed = text
        .strip_suffix("\r\n")
        .or_else(|| text.strip_suffix('\n'))
        .unwrap_or(text);
    if trimmed.is_empty() {
        0
    } else {
        trimmed.split('\n').count()
    }
}

pub fn split_markdown_table_row(line: &str) -> Option<Vec<String>> {
    let mut trimmed = line.trim();
    if !trimmed.contains('|') {
        return None;
    }
    if let Some(rest) = trimmed.strip_prefix('|') {
        trimmed = rest;
    }
    if trimmed.ends_with('|') && !trimmed.ends_with("\\|") {
        trimmed = &trimmed[..trimmed.len() - 1];
    }
    let mut cells = Vec::new();
    let mut start = 0usize;
    let bytes = trimmed.as_bytes();
    for i in 0..bytes.len() {
        if bytes[i] == b'|' && (i == 0 || bytes[i - 1] != b'\\') {
            cells.push(trimmed[start..i].trim().to_string());
            start = i + 1;
        }
    }
    cells.push(trimmed[start..].trim().to_string());
    Some(cells)
}

pub fn is_markdown_table_separator(line: &str) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    if !line.contains('|') || !line.contains("--") {
        return false;
    }
    let re = RE.get_or_init(|| {
        Regex::new(r"^\|?\s*:?-{2,}:?\s*(?:\|\s*:?-{2,}:?\s*)+\|?$").expect("valid regex")
    });
    re.is_match(line.trim())
}

fn normalize_ref_label(text: &str) -> String {
    text.split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
        .to_ascii_lowercase()
}

pub fn strip_inline_code_spans_preserving_lines(prose_lines: &[NumberedLine]) -> Vec<NumberedLine> {
    static HEADING_RE: OnceLock<Regex> = OnceLock::new();
    let heading_re =
        HEADING_RE.get_or_init(|| Regex::new(r"^ {0,3}#{1,6}[ \t]+").expect("valid regex"));

    let mut out = Vec::with_capacity(prose_lines.len());
    let mut active_ticks = 0usize;
    let mut prev_line_no: Option<usize> = None;

    for item in prose_lines {
        let contiguous = prev_line_no.is_some_and(|p| item.line_no == p + 1);
        if !contiguous || item.text.trim().is_empty() || heading_re.is_match(&item.text) {
            active_ticks = 0;
        }
        prev_line_no = Some(item.line_no);

        if active_ticks == 0 && !item.text.contains('`') {
            out.push(item.clone());
            continue;
        }
        if active_ticks > 0 && !item.text.contains('`') {
            out.push(NumberedLine {
                line_no: item.line_no,
                text: " ".repeat(item.text.chars().count()),
            });
            continue;
        }

        let mut masked = String::with_capacity(item.text.len());
        let bytes = item.text.as_bytes();
        let mut i = 0usize;
        while i < bytes.len() {
            if let Some(rel) = item.text[i..].find('`') {
                let next = i + rel;
                if next > i {
                    if active_ticks > 0 {
                        masked.push_str(&" ".repeat(item.text[i..next].chars().count()));
                    } else {
                        masked.push_str(&item.text[i..next]);
                    }
                }
                let mut j = next + 1;
                while j < bytes.len() && bytes[j] == b'`' {
                    j += 1;
                }
                let run = j - next;
                if active_ticks == 0 {
                    active_ticks = run;
                } else if run == active_ticks {
                    active_ticks = 0;
                }
                masked.push_str(&" ".repeat(run));
                i = j;
            } else {
                if active_ticks > 0 {
                    masked.push_str(&" ".repeat(item.text[i..].chars().count()));
                } else {
                    masked.push_str(&item.text[i..]);
                }
                break;
            }
        }
        out.push(NumberedLine {
            line_no: item.line_no,
            text: masked,
        });
    }
    out
}

pub fn extract_relative_markdown_links(text: &str, prompt_path: &str) -> Vec<RelativeMarkdownLink> {
    extract_local_markdown_links(text, prompt_path, false)
}

pub fn extract_screen_navigation_links(text: &str, prompt_path: &str) -> Vec<RelativeMarkdownLink> {
    extract_local_markdown_links(text, prompt_path, true)
        .into_iter()
        .filter(|link| {
            !link.is_image() && link.is_canonical() && link.target().ends_with(".prompt.md")
        })
        .collect()
}

fn extract_local_markdown_links(
    text: &str,
    prompt_path: &str,
    allow_repo_root: bool,
) -> Vec<RelativeMarkdownLink> {
    static H2_RE: OnceLock<Regex> = OnceLock::new();
    static DEPS_RE: OnceLock<Regex> = OnceLock::new();
    static CALLER_NAV_RE: OnceLock<Regex> = OnceLock::new();
    static REF_DEF_RE: OnceLock<Regex> = OnceLock::new();
    static INLINE_RE: OnceLock<Regex> = OnceLock::new();
    static REF_USE_RE: OnceLock<Regex> = OnceLock::new();
    static NON_REL_RE: OnceLock<Regex> = OnceLock::new();

    let h2_re = H2_RE.get_or_init(|| Regex::new(r"^ {0,3}##\s+(.+)$").expect("re"));
    let deps_re = DEPS_RE.get_or_init(|| Regex::new(r"(?i)^dependencies\b").expect("re"));
    let caller_nav_re = CALLER_NAV_RE
        .get_or_init(|| Regex::new(r"(?i)^(?:caller|consumer)\s+navigation\b").expect("re"));
    let ref_def_re = REF_DEF_RE.get_or_init(|| {
        Regex::new(
            r#"^ {0,3}\[([^\]]+)\]:\s*(?:<([^>#\r\n]+)(#[^>\r\n]*)?>|([^()\s<>#\r\n]+)(#[^()\s<>#\r\n]*)?)(?:\s+(?:"[^"\n]*"|'[^'\n]*'|\([^)\n]*\)))?\s*$"#,
        )
        .expect("re")
    });
    let inline_re = INLINE_RE.get_or_init(|| {
        Regex::new(
            r#"!?\[[^\[\]\r\n]*\]\(\s*(?:<([^>#\r\n]+)(#[^>\r\n]*)?>|([^()\s<>#\r\n]+)(#[^()\s<>#\r\n]*)?)(?:\s+(?:"[^"\r\n]*"|'[^'\r\n]*'|\([^()\r\n]*\)))?\s*\)"#,
        )
        .expect("re")
    });
    let ref_use_re = REF_USE_RE
        .get_or_init(|| Regex::new(r"!?\[([^\[\]\r\n]*)\]\[([^\[\]\r\n]*)\]").expect("re"));
    let non_rel_re =
        NON_REL_RE.get_or_init(|| Regex::new(r"(?i)^(?:[a-z][a-z0-9+.-]*:|//|#)").expect("re"));

    let cleaned = strip_prompt_metadata_preserving_lines(text);
    let scan = scan_markdown_lines_and_fences(&cleaned);
    let masked = strip_inline_code_spans_preserving_lines(scan.prose_lines());

    // Each reference definition keeps its target and its `#anchor` text (with the `#`, or "").
    let mut ref_map: HashMap<String, (String, String)> = HashMap::new();
    for item in &masked {
        if let Some(cap) = ref_def_re.captures(&item.text) {
            let target = cap
                .get(2)
                .or_else(|| cap.get(4))
                .map(|m| m.as_str())
                .unwrap_or("");
            let hash = cap
                .get(3)
                .or_else(|| cap.get(5))
                .map(|m| m.as_str())
                .unwrap_or("");
            ref_map.insert(
                normalize_ref_label(&cap[1]),
                (target.trim().to_string(), hash.to_string()),
            );
        }
    }

    let mut in_deps = false;
    let mut in_caller_nav = false;
    let mut seen: HashMap<(String, usize, bool), usize> = HashMap::new();
    let mut links: Vec<RelativeMarkdownLink> = Vec::new();
    let base_dir = posix_dirname(prompt_path);

    let mut push_target =
        |raw_target: &str, hash: &str, line_no: usize, in_d: bool, in_cn: bool, image: bool| {
            let trimmed = raw_target
                .trim()
                .split('?')
                .next()
                .unwrap_or("")
                .split('#')
                .next()
                .unwrap_or("");
            if trimmed.is_empty()
                || non_rel_re.is_match(trimmed)
                || (!allow_repo_root && trimmed.starts_with('/'))
            {
                return;
            }
            let decoded = decode_uri_component_lossy(trimmed);
            let resolved = match decoded.strip_prefix('/').filter(|_| allow_repo_root) {
                Some(path) => join_posix("", path),
                None => join_posix(base_dir, &decoded),
            };
            if resolved == prompt_path {
                return;
            }
            let anchor = hash
                .strip_prefix('#')
                .map(str::trim)
                .filter(|f| !f.is_empty())
                .map(str::to_string);
            let index = *seen
                .entry((resolved.clone(), line_no, in_d))
                .or_insert_with(|| {
                    links.push(RelativeMarkdownLink {
                        anchors: Vec::new(),
                        raw_target: trimmed.to_string(),
                        canonical: is_canonical_repo_path(&resolved),
                        image,
                        target: resolved,
                        line: line_no,
                        in_dependencies: in_d,
                        in_caller_navigation: in_cn,
                    });
                    links.len() - 1
                });
            links[index].image &= image;
            if let Some(anchor) = anchor {
                let anchors = &mut links[index].anchors;
                if !anchors.contains(&anchor) {
                    anchors.push(anchor);
                }
            }
        };

    static DETAILS_CLOSE_RE: OnceLock<Regex> = OnceLock::new();
    let details_close_re =
        DETAILS_CLOSE_RE.get_or_init(|| Regex::new(r"(?i)^ {0,3}</details\s*>$").expect("re"));

    for item in &masked {
        if details_close_re.is_match(item.text.trim_end()) {
            in_deps = false;
            in_caller_nav = false;
            continue;
        }
        if let Some(cap) = h2_re.captures(&item.text) {
            let title = cap[1].trim();
            in_deps = deps_re.is_match(title);
            in_caller_nav = caller_nav_re.is_match(title);
            if !allow_repo_root {
                continue;
            }
        }
        if ref_def_re.is_match(&item.text) {
            continue;
        }
        let is_escaped = |offset| {
            item.text.as_bytes()[..offset]
                .iter()
                .rev()
                .take_while(|&&byte| byte == b'\\')
                .count()
                % 2
                == 1
        };
        let is_image = |matched: regex::Match| {
            matched.as_str().starts_with('!') && !is_escaped(matched.start())
        };
        for cap in inline_re.captures_iter(&item.text) {
            let matched = cap.get(0).expect("inline link");
            if is_escaped(matched.start() + usize::from(matched.as_str().starts_with('!'))) {
                continue;
            }
            let target = cap
                .get(1)
                .or_else(|| cap.get(3))
                .map(|m| m.as_str())
                .unwrap_or("");
            let hash = cap
                .get(2)
                .or_else(|| cap.get(4))
                .map(|m| m.as_str())
                .unwrap_or("");
            push_target(
                target,
                hash,
                item.line_no,
                in_deps,
                in_caller_nav,
                is_image(matched),
            );
        }
        for cap in ref_use_re.captures_iter(&item.text) {
            let matched = cap.get(0).expect("reference link");
            if is_escaped(matched.start() + usize::from(matched.as_str().starts_with('!'))) {
                continue;
            }
            let raw_lbl = if !cap[2].is_empty() { &cap[2] } else { &cap[1] };
            let label = normalize_ref_label(raw_lbl);
            if !label.is_empty() {
                if let Some((target, hash)) = ref_map.get(&label) {
                    push_target(
                        target,
                        hash,
                        item.line_no,
                        in_deps,
                        in_caller_nav,
                        is_image(matched),
                    );
                }
            }
        }
    }
    links
}

pub fn extract_dependency_links(text: &str, prompt_path: &str) -> Vec<DependencyLink> {
    extract_relative_markdown_links(text, prompt_path)
        .into_iter()
        .filter(|l| l.in_dependencies)
        .map(|l| DependencyLink {
            raw_target: l.raw_target,
            target: l.target,
            canonical: l.canonical,
            line: l.line,
            anchors: l.anchors,
        })
        .collect()
}

pub fn extract_dependency_link_targets(text: &str, prompt_path: &str) -> Vec<String> {
    let set: BTreeSet<String> = extract_dependency_links(text, prompt_path)
        .into_iter()
        .filter(|l| l.canonical)
        .map(|l| l.target)
        .collect();
    set.into_iter().collect()
}

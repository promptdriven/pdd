// Prompt: prompts/cli/scenario-hygiene.prompt.md

//! UI screen prompt control-ID extraction, negative HTML polarity detection,
//! and error-envelope classification for scenario parity Guards 3 and 4b.

use pdd_core::discovery::markdown_refs::markdown_context_paths;
use pdd_core::discovery::preflight::extract_prose_operations;
use pdd_core::markdown::{is_separator_row, strip_markdown_link_targets_linear, table_cells};
use pdd_core::prompt_meta::scan_markdown_lines_and_fences;
use regex::Regex;
use serde_json::{Map, Value};
use std::collections::{HashSet, VecDeque};
use std::sync::OnceLock;

fn canonical_decimal(raw: &str) -> &str {
    let trimmed = raw.trim_start_matches('0');
    if trimmed.is_empty() {
        "0"
    } else {
        trimmed
    }
}

fn cmp_canonical_decimal(a: &str, b: &str) -> std::cmp::Ordering {
    a.len().cmp(&b.len()).then_with(|| a.cmp(b))
}

fn decimal_token_matches_range(
    raw_token: &str,
    start_canon: &str,
    end_canon: &str,
    pad_width: Option<usize>,
) -> bool {
    if raw_token.is_empty() || !raw_token.bytes().all(|b| b.is_ascii_digit()) {
        return false;
    }
    let canon = canonical_decimal(raw_token);
    if cmp_canonical_decimal(canon, start_canon) == std::cmp::Ordering::Less
        || cmp_canonical_decimal(canon, end_canon) == std::cmp::Ordering::Greater
    {
        return false;
    }
    match pad_width {
        Some(w) => {
            let expected_len = w.max(canon.len());
            raw_token.len() == expected_len
                && raw_token.ends_with(canon)
                && raw_token.as_bytes()[..expected_len - canon.len()]
                    .iter()
                    .all(|&b| b == b'0')
        }
        None => raw_token == canon,
    }
}

/// Compact arbitrary-precision matcher for documented 1D numeric control ranges
/// (`button#row-0 .. button#row-300`, or even >32-digit numeric IDs) in O(len) time and O(1) space.
#[derive(Debug)]
pub(super) struct NumericRange1D {
    prefix: String,
    start_canon: String,
    end_canon: String,
    pad_width: Option<usize>,
}

impl NumericRange1D {
    fn matches(&self, id: &str) -> bool {
        let Some(rest) = id.strip_prefix(&self.prefix) else {
            return false;
        };
        decimal_token_matches_range(rest, &self.start_canon, &self.end_canon, self.pad_width)
    }
}

/// Compact arbitrary-precision matcher for documented 2D numeric grid control ranges
/// (`button#cell-0-0 .. button#cell-19-19`, or arbitrarily large indices).
#[derive(Debug)]
pub(super) struct NumericRange2D {
    prefix: String,
    r1_canon: String,
    r2_canon: String,
    c1_canon: String,
    c2_canon: String,
    r_pad: Option<usize>,
    c_pad: Option<usize>,
}

impl NumericRange2D {
    fn matches(&self, id: &str) -> bool {
        let Some(rest) = id.strip_prefix(&self.prefix) else {
            return false;
        };
        let Some((rs, cs)) = rest.split_once('-') else {
            return false;
        };
        decimal_token_matches_range(rs, &self.r1_canon, &self.r2_canon, self.r_pad)
            && decimal_token_matches_range(cs, &self.c1_canon, &self.c2_canon, self.c_pad)
    }
}

/// Declared element IDs extracted from a UI screen prompt (literals, numeric ranges, templates).
#[derive(Debug, Default)]
pub(super) struct DeclaredUiIds {
    is_ui_prompt: bool,
    literals: HashSet<String>,
    templates: Vec<Regex>,
    ranges_1d: Vec<NumericRange1D>,
    ranges_2d: Vec<NumericRange2D>,
}

impl DeclaredUiIds {
    pub(super) fn is_ui_prompt(&self) -> bool {
        self.is_ui_prompt
    }

    fn mark_ui_prompt(&mut self) {
        self.is_ui_prompt = true;
    }

    fn push_range_1d(&mut self, range: NumericRange1D) {
        self.ranges_1d.push(range);
    }

    fn push_range_2d(&mut self, range: NumericRange2D) {
        self.ranges_2d.push(range);
    }

    pub(super) fn is_empty(&self) -> bool {
        self.literals.is_empty()
            && self.templates.is_empty()
            && self.ranges_1d.is_empty()
            && self.ranges_2d.is_empty()
    }

    pub(super) fn matches(&self, id: &str) -> bool {
        if self.literals.contains(id) {
            return true;
        }
        if self.ranges_1d.iter().any(|r| r.matches(id)) {
            return true;
        }
        if self.ranges_2d.iter().any(|r| r.matches(id)) {
            return true;
        }
        self.templates.iter().any(|re| re.is_match(id))
    }

    /// Add an exact HTML attribute ID (`id="save."`, `[id="save@home"]`) preserving trailing
    /// punctuation such as `.` verbatim.
    fn add_exact_attr_id(&mut self, raw: &str) {
        let id_part = raw.trim();
        if id_part.is_empty() {
            return;
        }
        if id_part.contains('<') || id_part.contains('{') || id_part.contains('*') {
            if let Some(re) = compile_template_id_regex(id_part) {
                self.templates.push(re);
            }
        } else {
            self.literals.insert(id_part.to_string());
        }
    }

    /// Add a literal or template ID from prose / `## Controls` table cells, trimming trailing
    /// sentence punctuation while preserving internal dots such as `save.v2`.
    fn add_literal_or_template_id(&mut self, raw: &str) {
        let id_part = raw.trim().trim_end_matches(['.', ',', ';', ':', ')']);
        if id_part.is_empty() {
            return;
        }
        if id_part.contains('<') || id_part.contains('{') || id_part.contains('*') {
            if let Some(re) = compile_template_id_regex(id_part) {
                self.templates.push(re);
            }
        } else {
            self.literals.insert(id_part.to_string());
        }
    }

    /// Add a CSS shorthand selector ID (`tag#save.primary` or `#save.primary`), stripping
    /// trailing `.class` suffixes outside template placeholders.
    fn add_css_shorthand_id(&mut self, raw: &str) {
        let cleaned = raw.trim().trim_end_matches(['.', ',', ';', ':', ')']);
        if cleaned.is_empty() {
            return;
        }
        let id_part = if !cleaned.contains('<') && !cleaned.contains('{') && !cleaned.contains('*')
        {
            cleaned.split('.').next().unwrap_or(cleaned)
        } else {
            cleaned
        };
        self.add_literal_or_template_id(id_part);
    }
}

fn compile_template_id_regex(raw: &str) -> Option<Regex> {
    let mut pattern = String::from("^");
    let chars: Vec<char> = raw.chars().collect();
    let mut i = 0;
    let mut has_wildcard = false;
    while i < chars.len() {
        if chars[i] == '<' {
            if let Some(end) = chars[i + 1..].iter().position(|&c| c == '>') {
                pattern.push_str("[A-Za-z0-9_.:/@+-]+");
                has_wildcard = true;
                i += end + 2;
                continue;
            }
        }
        if chars[i] == '{' {
            if let Some(end) = chars[i + 1..].iter().position(|&c| c == '}') {
                pattern.push_str("[A-Za-z0-9_.:/@+-]+");
                has_wildcard = true;
                i += end + 2;
                continue;
            }
        }
        if chars[i] == '*' {
            pattern.push_str("[A-Za-z0-9_.:/@+-]*");
            has_wildcard = true;
            i += 1;
            continue;
        }
        pattern.push_str(&regex::escape(&chars[i].to_string()));
        i += 1;
    }
    if !has_wildcard {
        return None;
    }
    pattern.push('$');
    Regex::new(&pattern).ok()
}

fn is_bare_control_ident(raw: &str) -> bool {
    if raw.is_empty() || raw.contains(char::is_whitespace) {
        return false;
    }
    let mut chars = raw.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_ascii_alphanumeric() || first == '_') {
        return false;
    }
    chars.all(|c| {
        c.is_ascii_alphanumeric()
            || matches!(
                c,
                '_' | '-' | ':' | '.' | '/' | '@' | '<' | '>' | '{' | '}' | '*'
            )
    })
}

fn looks_like_hex_color_or_issue_ref(raw: &str) -> bool {
    let t = raw.trim();
    if t.is_empty() {
        return true;
    }
    if t.bytes().all(|b| b.is_ascii_digit()) {
        return true;
    }
    matches!(t.len(), 3 | 4 | 6 | 8) && t.bytes().all(|b| b.is_ascii_hexdigit())
}

fn split_trailing_1d(token: &str) -> Option<(&str, &str)> {
    let idx = token
        .bytes()
        .rposition(|b| !b.is_ascii_digit())
        .map_or(0, |p| p + 1);
    if idx >= token.len() {
        return None;
    }
    Some((&token[..idx], &token[idx..]))
}

fn split_trailing_2d(token: &str) -> Option<(&str, &str, &str)> {
    let (before_c, c) = split_trailing_1d(token)?;
    let before_dash = before_c.strip_suffix('-')?;
    let (prefix, r) = split_trailing_1d(before_dash)?;
    Some((prefix, r, c))
}

fn add_documented_numeric_range(
    lhs: &str,
    rhs: &str,
    has_hash_prefix: bool,
    out: &mut DeclaredUiIds,
) {
    if let (Some((p1, r1, c1)), Some((p2, r2, c2))) =
        (split_trailing_2d(lhs), split_trailing_2d(rhs))
    {
        if (p1 == p2 && (!p1.is_empty() || has_hash_prefix)) || (p2.is_empty() && !p1.is_empty()) {
            let r1_c = canonical_decimal(r1);
            let c1_c = canonical_decimal(c1);
            let r2_c = canonical_decimal(r2);
            let c2_c = canonical_decimal(c2);
            if cmp_canonical_decimal(r1_c, r2_c) != std::cmp::Ordering::Greater
                && cmp_canonical_decimal(c1_c, c2_c) != std::cmp::Ordering::Greater
            {
                out.push_range_2d(NumericRange2D {
                    prefix: p1.to_string(),
                    r1_canon: r1_c.to_string(),
                    r2_canon: r2_c.to_string(),
                    c1_canon: c1_c.to_string(),
                    c2_canon: c2_c.to_string(),
                    r_pad: (r1.starts_with('0') && r1.len() > 1).then_some(r1.len()),
                    c_pad: (c1.starts_with('0') && c1.len() > 1).then_some(c1.len()),
                });
                return;
            }
        }
    }
    if let (Some((p1, n1)), Some((p2, n2))) = (split_trailing_1d(lhs), split_trailing_1d(rhs)) {
        if (p1 == p2 && (!p1.is_empty() || has_hash_prefix)) || (p2.is_empty() && !p1.is_empty()) {
            let start_c = canonical_decimal(n1);
            let end_c = canonical_decimal(n2);
            if cmp_canonical_decimal(start_c, end_c) != std::cmp::Ordering::Greater {
                out.push_range_1d(NumericRange1D {
                    prefix: p1.to_string(),
                    start_canon: start_c.to_string(),
                    end_canon: end_c.to_string(),
                    pad_width: (n1.starts_with('0') && n1.len() > 1).then_some(n1.len()),
                });
            }
        }
    }
}

fn is_standard_html_tag(tag: &str) -> bool {
    matches!(
        tag.to_ascii_lowercase().as_str(),
        "a" | "abbr"
            | "address"
            | "article"
            | "aside"
            | "audio"
            | "b"
            | "blockquote"
            | "body"
            | "button"
            | "canvas"
            | "caption"
            | "cite"
            | "code"
            | "data"
            | "datalist"
            | "dd"
            | "del"
            | "details"
            | "dfn"
            | "dialog"
            | "div"
            | "dl"
            | "dt"
            | "em"
            | "fieldset"
            | "figcaption"
            | "figure"
            | "footer"
            | "form"
            | "h1"
            | "h2"
            | "h3"
            | "h4"
            | "h5"
            | "h6"
            | "header"
            | "hgroup"
            | "hr"
            | "i"
            | "iframe"
            | "img"
            | "input"
            | "ins"
            | "kbd"
            | "label"
            | "legend"
            | "li"
            | "main"
            | "mark"
            | "menu"
            | "meter"
            | "nav"
            | "ol"
            | "optgroup"
            | "option"
            | "output"
            | "p"
            | "picture"
            | "pre"
            | "progress"
            | "q"
            | "s"
            | "samp"
            | "search"
            | "section"
            | "select"
            | "slot"
            | "small"
            | "span"
            | "strong"
            | "sub"
            | "summary"
            | "sup"
            | "svg"
            | "table"
            | "tbody"
            | "td"
            | "template"
            | "textarea"
            | "tfoot"
            | "th"
            | "thead"
            | "time"
            | "tr"
            | "u"
            | "ul"
            | "var"
            | "video"
    )
}

fn is_file_extension_tag(tag: &str) -> bool {
    matches!(
        tag.to_ascii_lowercase().as_str(),
        "md" | "json" | "txt" | "rs" | "ts" | "js" | "py" | "css" | "yml" | "yaml" | "toml"
    )
}

/// Extract raw column-0 text from a Markdown table row before `table_cells` strips backticks.
fn raw_first_table_cell(line: &str) -> Option<&str> {
    let trimmed = line.trim();
    if !trimmed.contains('|') {
        return None;
    }
    let body = trimmed.strip_prefix('|').unwrap_or(trimmed);
    let mut escaped = false;
    for (idx, ch) in body.char_indices() {
        if escaped {
            escaped = false;
            continue;
        }
        if ch == '\\' {
            escaped = true;
            continue;
        }
        if ch == '|' {
            return Some(body[..idx].trim());
        }
    }
    None
}

fn extract_ui_ids_from_text(text: &str, out: &mut DeclaredUiIds, detect_ui_marker: bool) {
    static TAG_HASH_RE: OnceLock<Regex> = OnceLock::new();
    static BACKTICK_HASH_RE: OnceLock<Regex> = OnceLock::new();
    static BACKTICK_TMPL_ID_RE: OnceLock<Regex> = OnceLock::new();
    static HTML_ID_ATTR_RE: OnceLock<Regex> = OnceLock::new();
    static BRACKET_ID_RE: OnceLock<Regex> = OnceLock::new();
    static RANGE_EXPR_RE: OnceLock<Regex> = OnceLock::new();
    static CTRL_HEADING_RE: OnceLock<Regex> = OnceLock::new();

    let tag_hash_re = TAG_HASH_RE.get_or_init(|| {
        Regex::new(
            r"(?i)\b([a-z][a-z0-9-]*)#((?:<[A-Za-z0-9_ .:/@-]+>|\{[A-Za-z0-9_ .:/@-]+\}|[A-Za-z0-9_:*\-])+)",
        )
        .expect("re")
    });
    let backtick_hash_re = BACKTICK_HASH_RE.get_or_init(|| {
        Regex::new(r"`#((?:<[A-Za-z0-9_ .:/@-]+>|\{[A-Za-z0-9_ .:/@-]+\}|[A-Za-z0-9_:*\-])+)`")
            .expect("re")
    });
    let backtick_tmpl_id_re = BACKTICK_TMPL_ID_RE.get_or_init(|| {
        Regex::new(
            r"`([A-Za-z0-9_.-]+(?:<[A-Za-z0-9_ .:/@-]+>|\{[A-Za-z0-9_ .:/@-]+\})[A-Za-z0-9_.:<>{}/@-]*)`",
        )
        .expect("re")
    });
    // Match any valid HTML5 id attribute value (including `@`, `/`, `+`, `.`, and `<...>` / `{...}`
    // templates) in `id="..."`, `id='...'`, and `[id=...]`; require leading start-of-line/whitespace/`<`
    // so `data-id="foo"` never matches.
    let html_id_re = HTML_ID_ATTR_RE.get_or_init(|| {
        Regex::new(
            r#"(?:^|[\s<])id\s*=\s*(?:"((?:<[^"<>]+>|\{[^"{}]+\}|[^\s"'<>])+)"|'((?:<[^'<>]+>|\{[^'{}]+\}|[^\s"'<>])+)')"#,
        )
        .expect("re")
    });
    let bracket_id_re = BRACKET_ID_RE.get_or_init(|| {
        Regex::new(r#"\[\s*id\s*=\s*(?:"([^"\s]+)"|'([^'\s]+)'|([^\s\]"']+))\s*\]"#).expect("re")
    });
    // Documented range forms under `## Controls` (`..`, `…`, `–`, `through`, `to` — excluding
    // em-dash `—` prose separators like `` `button#plan-1` — 10 seats ``). Greedy prefix splitting
    // is performed in plain Rust so multi-number prefixes like `p1-cell-0 .. p1-cell-8` and
    // `2024-row-1 .. 2024-row-5` parse unambiguously.
    let range_expr_re = RANGE_EXPR_RE.get_or_init(|| {
        Regex::new(
            r"(?i)(`?(?:[a-z][a-z0-9-]*#|#))?(`)?([A-Za-z0-9_:-]*[0-9]+)`?(?:\s*(?:\.\.|…|–)\s*|\s+(?:through|to)\s+)(?:`?(?:[a-z][a-z0-9-]*#|#))?(`)?([A-Za-z0-9_:-]*[0-9]+)`?",
        )
        .expect("re")
    });
    // Match UI control/layout headings without matching `## Screen state`.
    let ctrl_heading_re = CTRL_HEADING_RE.get_or_init(|| {
        Regex::new(
            r"(?i)^##\s+(?:Controls|Screen(?:\s+(?:controls|elements|layout))?|Layout|Views|Appearance)\s*$",
        )
        .expect("re")
    });

    if detect_ui_marker {
        let ops = extract_prose_operations(text);
        if ops.contains("render") || ops.contains("handle_event") {
            out.mark_ui_prompt();
        }
    }

    let scan = scan_markdown_lines_and_fences(text);
    let mut in_controls_section = false;
    let mut in_controls_table = false;
    for item in scan.prose_lines() {
        let raw_line = item.text();
        let trimmed = raw_line.trim();
        if trimmed.starts_with("# ") {
            in_controls_section = false;
            in_controls_table = false;
            continue;
        }
        if trimmed.starts_with("## ") {
            in_controls_section = ctrl_heading_re.is_match(trimmed);
            in_controls_table = false;
            if detect_ui_marker && in_controls_section {
                out.mark_ui_prompt();
            }
        }
        let line = strip_markdown_link_targets_linear(raw_line);
        let line_bytes = line.as_bytes();
        // Per `scenario-hygiene.prompt.md`, documented numeric ranges, bare `#id`, and backtick
        // template IDs are extracted only under `## Controls` / `## Screen` / `## Layout` /
        // `## Views` / `## Appearance` so general prose (hex colors `#2563eb`, `#4358`, `1` to `5`,
        // `report-{date}.csv`, linked `product/design.md` palettes) never falsely activates Guard 3.
        if in_controls_section {
            for cap in range_expr_re.captures_iter(&line) {
                let m = cap.get(0).expect("match");
                let has_hash_prefix = cap.get(1).is_some();
                let has_backtick = cap.get(2).is_some();
                if !has_hash_prefix && !has_backtick {
                    continue;
                }
                if m.end() < line_bytes.len()
                    && (line_bytes[m.end()].is_ascii_alphanumeric()
                        || matches!(line_bytes[m.end()], b'_' | b'-' | b':'))
                {
                    continue;
                }
                let lhs = &cap[3];
                let rhs = &cap[5];
                add_documented_numeric_range(lhs, rhs, has_hash_prefix, out);
            }
            for cap in backtick_hash_re.captures_iter(&line) {
                if !looks_like_hex_color_or_issue_ref(&cap[1]) {
                    out.add_css_shorthand_id(&cap[1]);
                }
            }
            for cap in backtick_tmpl_id_re.captures_iter(&line) {
                out.add_exact_attr_id(&cap[1]);
            }
        }
        for cap in tag_hash_re.captures_iter(&line) {
            let m = cap.get(0).expect("match");
            let tag = &cap[1];
            // Reject file paths with fragments such as `contracts/roles.md#admin` inside prose or code spans.
            if is_file_extension_tag(tag) {
                continue;
            }
            if m.start() > 0 && matches!(line_bytes[m.start() - 1], b'/' | b'.' | b'\\' | b'_') {
                continue;
            }
            // Outside explicit UI control sections, require a standard HTML5 tag name (never
            // arbitrary prose like `issue#12` or `follow-up#12`).
            if !in_controls_section && !is_standard_html_tag(tag) {
                continue;
            }
            out.add_css_shorthand_id(&cap[2]);
        }
        for cap in html_id_re.captures_iter(&line) {
            if let Some(m) = cap.get(1).or_else(|| cap.get(2)) {
                out.add_exact_attr_id(m.as_str());
            }
        }
        for cap in bracket_id_re.captures_iter(&line) {
            if let Some(m) = cap.get(1).or_else(|| cap.get(2)).or_else(|| cap.get(3)) {
                out.add_exact_attr_id(m.as_str());
            }
        }
        // Under `## Controls` / `## Screen` / `## Layout` / `## Views` / `## Appearance`,
        // extract single backticked control identifiers from RAW table column 0 (before
        // `table_cells` strips backticks), preserving dotted IDs such as `save.v2`.
        if in_controls_section {
            let stripped_trim = line.trim();
            if stripped_trim.contains('|') && !stripped_trim.starts_with('#') {
                let cells = table_cells(stripped_trim);
                if is_separator_row(&cells) {
                    in_controls_table = true;
                } else if in_controls_table {
                    if let Some(raw_first) = raw_first_table_cell(stripped_trim) {
                        if let Some(inner) = raw_first
                            .strip_prefix('`')
                            .and_then(|s| s.strip_suffix('`'))
                        {
                            let bare = inner.trim().trim_start_matches('#');
                            if !bare.contains('#') && is_bare_control_ident(bare) {
                                out.add_exact_attr_id(bare);
                            }
                        }
                    }
                }
            } else {
                in_controls_table = false;
            }
        }
    }
}

pub(super) fn collect_declared_ui_ids<F>(
    entry_prompt: &str,
    visible_set: &HashSet<String>,
    get_prompt: &mut F,
) -> Option<DeclaredUiIds>
where
    F: FnMut(&str) -> Option<String>,
{
    let entry_text = get_prompt(entry_prompt)?;
    let mut out = DeclaredUiIds::default();
    extract_ui_ids_from_text(&entry_text, &mut out, true);
    if !out.is_ui_prompt {
        return Some(out);
    }
    let mut visited = HashSet::new();
    let mut queue = VecDeque::new();
    visited.insert(entry_prompt.to_string());
    queue.push_back((entry_prompt.to_string(), entry_text));
    while let Some((path, text)) = queue.pop_front() {
        for dep in markdown_context_paths(&text, &path, visible_set) {
            if !visited.insert(dep.clone()) {
                continue;
            }
            if dep.ends_with(".prompt.md") {
                if let Some(dep_text) = get_prompt(&dep) {
                    extract_ui_ids_from_text(&dep_text, &mut out, false);
                    queue.push_back((dep, dep_text));
                }
            } else if dep.ends_with(".md") {
                if let Some(dep_text) = get_prompt(&dep) {
                    extract_ui_ids_from_text(&dep_text, &mut out, false);
                }
            }
        }
    }
    Some(out)
}

/// Return `(raw_id, css_class_stripped_id)` for a screen event target such as
/// `button#save.v2` (`("save.v2", "save")`) so BOTH literal dotted IDs (`id="save.v2"`)
/// and CSS class selectors (`button#save.primary`) match declared screen controls.
pub(super) fn extract_target_id_candidates(raw: &str) -> (String, String) {
    let trimmed = raw.trim();
    if let Some((_tag, id)) = trimmed.split_once('#') {
        let full = id.trim().to_string();
        let stripped = full.split('.').next().unwrap_or("").trim().to_string();
        (full, stripped)
    } else {
        // Bare event target ID (no `#`) is a literal element ID, never a CSS class selector.
        let full = trimmed.to_string();
        (full.clone(), full)
    }
}

/// True when a compiled HTML check asserts element ABSENCE (negative polarity).
pub(super) fn is_negative_html_check(check: &Value, html_obj: &Map<String, Value>) -> bool {
    let kind = html_obj.get("kind").and_then(Value::as_str).unwrap_or("");
    let op = check.get("op").and_then(Value::as_str).unwrap_or("equals");
    let val = check.get("value");
    // `exists: false` on ANY non-layout HTML check (`html_exists`, `html_text`, `html_attr`,
    // `html_count`) asserts element/property absence.
    if kind != "layout" && op == "exists" && val == Some(&Value::Bool(false)) {
        return true;
    }
    let num = val.and_then(|v| v.as_i64().or_else(|| v.as_u64().map(|u| u as i64)));
    if matches!(kind, "element" | "exists" | "count") {
        if (op == "equals" && val == Some(&Value::Bool(false)))
            || (op == "not_equals" && val == Some(&Value::Bool(true)))
        {
            return true;
        }
        if matches!(
            (op, num),
            ("count", Some(0))
                | ("equals", Some(0))
                | ("at_most", Some(0))
                | ("lte", Some(0))
                | ("lt", Some(1))
        ) {
            return true;
        }
    }
    false
}

/// True when a compiled root-level `error` check (`path == ""`) asserts that NO error
/// occurred. Non-root checks such as `["error", "/retryable", "=", false]` inspect fields
/// of a present error object and therefore DO expect an error!
fn is_error_absence_check(check: &Value) -> bool {
    let op = check.get("op").and_then(Value::as_str).unwrap_or("equals");
    let val = check.get("value");
    // `exists: false` on `error` (root `""` OR non-root `/code`) passes when no error occurred.
    if op == "exists" && val == Some(&Value::Bool(false)) {
        return true;
    }
    // `equals null/false` or `count 0` indicates error absence ONLY at the error root `""`
    // (non-root `["error", "/retryable", "=", false]` requires a present error object).
    let path = check.get("path").and_then(Value::as_str).unwrap_or("");
    if !path.is_empty() {
        return false;
    }
    let num = val.and_then(|v| v.as_i64().or_else(|| v.as_u64().map(|u| u as i64)));
    (op == "equals" && matches!(val, Some(Value::Null | Value::Bool(false))))
        || (op == "count" && num == Some(0))
}

pub(super) fn step_expects_error(step: &Value) -> bool {
    if step
        .get("expected_error")
        .is_some_and(|v| !v.is_null() && v != &Value::Bool(false))
    {
        return true;
    }
    step.get("checks")
        .and_then(Value::as_array)
        .is_some_and(|arr| {
            arr.iter().any(|c| {
                c.get("target").and_then(Value::as_str) == Some("error")
                    && !is_error_absence_check(c)
            })
        })
}

pub(super) fn reply_looks_like_error_envelope(ret_obj: &Map<String, Value>) -> bool {
    if ret_obj
        .get("error")
        .is_some_and(|e| !e.is_null() && e != &Value::Bool(false))
    {
        return true;
    }
    if ret_obj.get("ok") == Some(&Value::Bool(false)) {
        return true;
    }
    if ret_obj
        .get("status")
        .and_then(Value::as_i64)
        .is_some_and(|code| code >= 400)
    {
        return true;
    }
    false
}

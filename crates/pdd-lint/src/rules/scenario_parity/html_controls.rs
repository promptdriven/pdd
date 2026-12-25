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

/// Compact matcher for documented 1D numeric control ranges (`button#row-0 .. button#row-300`)
/// so arbitrarily large ranges match in O(1) without memory blowup or false positives.
#[derive(Debug)]
pub(super) struct NumericRange1D {
    prefix: String,
    start: usize,
    end: usize,
    pad_width: Option<usize>,
}

impl NumericRange1D {
    fn matches(&self, id: &str) -> bool {
        let Some(rest) = id.strip_prefix(&self.prefix) else {
            return false;
        };
        if rest.is_empty() || !rest.bytes().all(|b| b.is_ascii_digit()) {
            return false;
        }
        let Ok(n) = rest.parse::<usize>() else {
            return false;
        };
        if n < self.start || n > self.end {
            return false;
        }
        match self.pad_width {
            Some(w) => format!("{n:0>w$}") == rest,
            None => n.to_string() == rest,
        }
    }
}

/// Compact matcher for documented 2D numeric grid control ranges (`button#cell-0-0 .. button#cell-19-19`).
#[derive(Debug)]
pub(super) struct NumericRange2D {
    prefix: String,
    r1: usize,
    r2: usize,
    c1: usize,
    c2: usize,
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
        if rs.is_empty()
            || cs.is_empty()
            || !rs.bytes().all(|b| b.is_ascii_digit())
            || !cs.bytes().all(|b| b.is_ascii_digit())
        {
            return false;
        }
        let (Ok(r), Ok(c)) = (rs.parse::<usize>(), cs.parse::<usize>()) else {
            return false;
        };
        if r < self.r1 || r > self.r2 || c < self.c1 || c > self.c2 {
            return false;
        }
        let r_ok = match self.r_pad {
            Some(w) => format!("{r:0>w$}") == rs,
            None => r.to_string() == rs,
        };
        let c_ok = match self.c_pad {
            Some(w) => format!("{c:0>w$}") == cs,
            None => c.to_string() == cs,
        };
        r_ok && c_ok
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

    fn insert_literal(&mut self, id: String) {
        self.literals.insert(id);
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
                pattern.push_str("[A-Za-z0-9_.:/@-]+");
                has_wildcard = true;
                i += end + 2;
                continue;
            }
        }
        if chars[i] == '{' {
            if let Some(end) = chars[i + 1..].iter().position(|&c| c == '}') {
                pattern.push_str("[A-Za-z0-9_.:/@-]+");
                has_wildcard = true;
                i += end + 2;
                continue;
            }
        }
        if chars[i] == '*' {
            pattern.push_str("[A-Za-z0-9_.:/@-]*");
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

const MAX_RANGE_DIGIT_LEN: usize = 32;

fn format_padded(n: usize, sample_raw: &str) -> String {
    let digits = n.to_string();
    if sample_raw.starts_with('0')
        && sample_raw.len() > digits.len()
        && sample_raw.len() <= MAX_RANGE_DIGIT_LEN
    {
        let mut out = String::with_capacity(sample_raw.len());
        for _ in 0..(sample_raw.len() - digits.len()) {
            out.push('0');
        }
        out.push_str(&digits);
        out
    } else {
        digits
    }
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

fn is_html_tag_or_custom_element(tag: &str) -> bool {
    if tag.contains('-') {
        return true;
    }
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
    static NUMERIC_RANGE_2D_RE: OnceLock<Regex> = OnceLock::new();
    static NUMERIC_RANGE_1D_RE: OnceLock<Regex> = OnceLock::new();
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
    // 2D documented grid range forms (never split on bare `-`):
    let range_2d_re = NUMERIC_RANGE_2D_RE.get_or_init(|| {
        Regex::new(
            r"(?i)(?:`?[a-z][a-z0-9-]*#|`)([A-Za-z0-9_:-]*?)([0-9]+)-([0-9]+)`?(?:\s*(?:\.\.|…|–|—)\s*|\s+(?:through|to)\s+)`?(?:[a-z][a-z0-9-]*#)?([A-Za-z0-9_:-]*?)([0-9]+)-([0-9]+)`?",
        )
        .expect("re")
    });
    // 1D documented range forms (never split on bare `-`; preserves zero-padding):
    let range_1d_re = NUMERIC_RANGE_1D_RE.get_or_init(|| {
        Regex::new(
            r"(?i)(?:`?[a-z][a-z0-9-]*#|`)([A-Za-z0-9_:-]*?)([0-9]+)`?(?:\s*(?:\.\.|…|–|—)\s*|\s+(?:through|to)\s+)`?(?:[a-z][a-z0-9-]*#)?([A-Za-z0-9_:-]*?)([0-9]+)`?",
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
        if trimmed.starts_with("## ") {
            in_controls_section = ctrl_heading_re.is_match(trimmed);
            in_controls_table = false;
            if detect_ui_marker && in_controls_section {
                out.mark_ui_prompt();
            }
        }
        let line = strip_markdown_link_targets_linear(raw_line);
        for cap in range_2d_re.captures_iter(&line) {
            let p1 = &cap[1];
            let p2 = &cap[4];
            if (p1 == p2 || p2.is_empty())
                && cap[2].len() <= MAX_RANGE_DIGIT_LEN
                && cap[3].len() <= MAX_RANGE_DIGIT_LEN
                && cap[5].len() <= MAX_RANGE_DIGIT_LEN
                && cap[6].len() <= MAX_RANGE_DIGIT_LEN
            {
                if let (Ok(r1), Ok(c1), Ok(r2), Ok(c2)) = (
                    cap[2].parse::<usize>(),
                    cap[3].parse::<usize>(),
                    cap[5].parse::<usize>(),
                    cap[6].parse::<usize>(),
                ) {
                    // Checked arithmetic prevents overflow panic or wrap-to-zero OOM on huge indices.
                    if let (Some(dr), Some(dc)) = (
                        r2.checked_sub(r1).and_then(|d| d.checked_add(1)),
                        c2.checked_sub(c1).and_then(|d| d.checked_add(1)),
                    ) {
                        if dr.checked_mul(dc).is_some_and(|count| count <= 256) {
                            for r in r1..=r2 {
                                let rs = format_padded(r, &cap[2]);
                                for c in c1..=c2 {
                                    let cs = format_padded(c, &cap[3]);
                                    out.insert_literal(format!("{p1}{rs}-{cs}"));
                                }
                            }
                        } else {
                            out.push_range_2d(NumericRange2D {
                                prefix: p1.to_string(),
                                r1,
                                r2,
                                c1,
                                c2,
                                r_pad: (cap[2].starts_with('0') && cap[2].len() > 1)
                                    .then_some(cap[2].len()),
                                c_pad: (cap[3].starts_with('0') && cap[3].len() > 1)
                                    .then_some(cap[3].len()),
                            });
                        }
                    }
                }
            }
        }
        for cap in range_1d_re.captures_iter(&line) {
            let p1 = &cap[1];
            let p2 = &cap[3];
            if (p1 == p2 || p2.is_empty())
                && cap[2].len() <= MAX_RANGE_DIGIT_LEN
                && cap[4].len() <= MAX_RANGE_DIGIT_LEN
            {
                if let (Ok(start), Ok(end)) = (cap[2].parse::<usize>(), cap[4].parse::<usize>()) {
                    if let Some(d) = end.checked_sub(start) {
                        if d <= 256 {
                            for n in start..=end {
                                out.insert_literal(format!("{p1}{}", format_padded(n, &cap[2])));
                            }
                        } else {
                            out.push_range_1d(NumericRange1D {
                                prefix: p1.to_string(),
                                start,
                                end,
                                pad_width: (cap[2].starts_with('0') && cap[2].len() > 1)
                                    .then_some(cap[2].len()),
                            });
                        }
                    }
                }
            }
        }
        let line_bytes = line.as_bytes();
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
            // Outside explicit UI control sections, require a standard HTML tag name or custom
            // element (`x-foo`) so general prose like `issue#12` or `pr#42` never activates Guard 3.
            if !in_controls_section && !is_html_tag_or_custom_element(tag) {
                continue;
            }
            out.add_css_shorthand_id(&cap[2]);
        }
        for cap in backtick_hash_re.captures_iter(&line) {
            out.add_css_shorthand_id(&cap[1]);
        }
        for cap in backtick_tmpl_id_re.captures_iter(&line) {
            out.add_literal_or_template_id(&cap[1]);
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
                                out.add_literal_or_template_id(bare);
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

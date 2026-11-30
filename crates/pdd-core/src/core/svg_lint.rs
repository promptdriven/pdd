// Prompt: prompts/pdd-core/svg-lint.prompt.md

use std::collections::{BTreeMap, BTreeSet};

use roxmltree::{Document, Node, NodeId, NodeType};
use serde::{Deserialize, Serialize};

use crate::core::discovery::{detect_fence_open, is_fence_close, normalize_text, FenceState};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SvgLintResult {
    pub ok: bool,
    pub warnings: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScreenAppMapInput {
    pub path: String,
    pub screens: Vec<ScreenEntryInput>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScreenEntryInput {
    pub prompt_path: String,
    pub source: String,
    pub format: String,
    pub stylesheets: Vec<String>,
}

#[derive(Debug, Clone)]
struct CssDecl {
    prop: String,
    val: String,
    important: bool,
}

#[derive(Debug, Clone)]
enum SimpleSelector {
    Tag(String),
    Class(String),
    Id(String),
}

impl SimpleSelector {
    fn specificity(&self) -> u32 {
        match self {
            SimpleSelector::Id(_) => 100,
            SimpleSelector::Class(_) => 10,
            SimpleSelector::Tag(_) => 1,
        }
    }

    fn matches(&self, node: Node<'_, '_>) -> bool {
        match self {
            SimpleSelector::Tag(t) => node.tag_name().name().eq_ignore_ascii_case(t),
            SimpleSelector::Class(c) => node
                .attribute("class")
                .map(|cl| cl.split_whitespace().any(|tok| tok == c))
                .unwrap_or(false),
            SimpleSelector::Id(id) => node.attribute("id") == Some(id.as_str()),
        }
    }
}

#[derive(Debug, Clone)]
struct CssRule {
    selector: SimpleSelector,
    decls: Vec<CssDecl>,
    order: usize,
}

#[derive(Debug, Clone)]
struct VisibleBox {
    id: String,
    node_id: NodeId,
    x: f64,
    y: f64,
    w: f64,
    h: f64,
}

fn warn_msg(prompt_path: &str, drawing_path: &str, detail: &str) -> String {
    format!("Warning: SVG layout {prompt_path} -> {drawing_path}: {detail}")
}

fn strip_css_comments(css: &str) -> String {
    let bytes = css.as_bytes();
    let mut out = String::with_capacity(css.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i..].starts_with(b"/*") {
            let mut j = i + 2;
            while j < bytes.len() && !bytes[j..].starts_with(b"*/") {
                j += 1;
            }
            i = if j < bytes.len() { j + 2 } else { bytes.len() };
            out.push(' ');
        } else {
            let ch = css[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

fn has_external_css_url_or_import(css: &str) -> bool {
    let clean = strip_css_comments(css);
    let lower = clean.to_ascii_lowercase();
    if lower.contains("@import") {
        return true;
    }
    let mut pos = 0;
    while let Some(rel) = lower[pos..].find("url(") {
        let start = pos + rel + 4;
        if let Some(end_rel) = lower[start..].find(')') {
            let raw_arg = clean[start..start + end_rel]
                .trim()
                .trim_matches('"')
                .trim_matches('\'')
                .trim();
            if !raw_arg.starts_with('#') {
                return true;
            }
            pos = start + end_rel + 1;
        } else {
            return true;
        }
    }
    false
}

fn parse_inline_decls(style: &str) -> Vec<CssDecl> {
    let mut out = Vec::new();
    for part in style.split(';') {
        let trimmed = part.trim();
        if trimmed.is_empty() {
            continue;
        }
        if let Some((k, v)) = trimmed.split_once(':') {
            let prop = k.trim().to_ascii_lowercase();
            let v_raw = v.trim();
            let (val_str, important) = if v_raw.to_ascii_lowercase().ends_with("!important") {
                (v_raw[..v_raw.len() - 10].trim(), true)
            } else {
                (v_raw, false)
            };
            out.push(CssDecl {
                prop,
                val: val_str.to_ascii_lowercase(),
                important,
            });
        }
    }
    out
}

fn is_valid_simple_ident(s: &str) -> bool {
    !s.is_empty()
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
}

fn parse_simple_selector(sel: &str) -> Option<SimpleSelector> {
    let t = sel.trim();
    if t.is_empty()
        || t.contains(char::is_whitespace)
        || t.contains('>')
        || t.contains('+')
        || t.contains('~')
        || t.contains('[')
        || t.contains(':')
        || t.contains('*')
    {
        return None;
    }
    if let Some(id) = t.strip_prefix('#') {
        if is_valid_simple_ident(id) {
            return Some(SimpleSelector::Id(id.to_string()));
        }
        return None;
    }
    if let Some(cls) = t.strip_prefix('.') {
        if is_valid_simple_ident(cls) {
            return Some(SimpleSelector::Class(cls.to_string()));
        }
        return None;
    }
    if is_valid_simple_ident(t) {
        return Some(SimpleSelector::Tag(t.to_ascii_lowercase()));
    }
    None
}

fn parse_stylesheet_rules(css: &str, order_start: &mut usize) -> (Vec<CssRule>, bool) {
    let clean = strip_css_comments(css);
    let mut rules = Vec::new();
    let mut complex_found = false;
    let mut rest = clean.as_str();

    while let Some(open_brace) = rest.find('{') {
        let sel_group = rest[..open_brace].trim();
        let after_open = &rest[open_brace + 1..];
        let Some(close_brace) = after_open.find('}') else {
            complex_found = true;
            break;
        };
        let body = &after_open[..close_brace];
        let decls = parse_inline_decls(body);

        if sel_group.starts_with('@') {
            complex_found = true;
        } else {
            for sel in sel_group.split(',') {
                let s = sel.trim();
                if s.is_empty() {
                    continue;
                }
                if let Some(parsed) = parse_simple_selector(s) {
                    *order_start += 1;
                    rules.push(CssRule {
                        selector: parsed,
                        decls: decls.clone(),
                        order: *order_start,
                    });
                } else {
                    complex_found = true;
                }
            }
        }
        rest = &after_open[close_brace + 1..];
    }

    (rules, complex_found)
}

fn resolved_css_prop(node: Node<'_, '_>, rules: &[CssRule], prop_name: &str) -> Option<String> {
    // Priority tuple: (important: u8, specificity: u32, order: usize)
    let mut best: Option<((u8, u32, usize), String)> = None;

    for rule in rules {
        if rule.selector.matches(node) {
            let spec = rule.selector.specificity();
            for d in &rule.decls {
                if d.prop == prop_name {
                    let key = (u8::from(d.important), spec, rule.order);
                    if best.as_ref().map(|(bk, _)| key >= *bk).unwrap_or(true) {
                        best = Some((key, d.val.clone()));
                    }
                }
            }
        }
    }

    // Presentation attribute (specificity 0)
    if let Some(attr_val) = node.attribute(prop_name) {
        let key = (0u8, 0u32, 0usize);
        if best.is_none() {
            best = Some((key, attr_val.trim().to_ascii_lowercase()));
        }
    }

    // Inline style (specificity 1000)
    if let Some(style) = node.attribute("style") {
        for (idx, d) in parse_inline_decls(style).into_iter().enumerate() {
            if d.prop == prop_name {
                let key = (u8::from(d.important), 1000u32, usize::MAX / 2 + idx);
                if best.as_ref().map(|(bk, _)| key >= *bk).unwrap_or(true) {
                    best = Some((key, d.val));
                }
            }
        }
    }

    best.map(|(_, v)| v)
}

fn is_element_hidden(node: Node<'_, '_>, rules: &[CssRule]) -> bool {
    let tag = node.tag_name().name();
    if tag.eq_ignore_ascii_case("title")
        || tag.eq_ignore_ascii_case("desc")
        || tag.eq_ignore_ascii_case("defs")
        || tag.eq_ignore_ascii_case("metadata")
        || tag.eq_ignore_ascii_case("style")
    {
        return true;
    }
    if node
        .attribute("data-context-only")
        .is_some_and(|v| v.trim().eq_ignore_ascii_case("true"))
    {
        return true;
    }
    if node
        .attribute("class")
        .is_some_and(|c| c.split_whitespace().any(|tok| tok == "context-only"))
    {
        return true;
    }
    if resolved_css_prop(node, rules, "display").as_deref() == Some("none") {
        return true;
    }
    if matches!(
        resolved_css_prop(node, rules, "visibility").as_deref(),
        Some("hidden") | Some("collapse")
    ) {
        return true;
    }
    if let Some(op) = resolved_css_prop(node, rules, "opacity") {
        if let Ok(val) = op.parse::<f64>() {
            if val.is_finite() && val <= 0.0 {
                return true;
            }
        }
    }
    false
}

fn parse_viewbox(raw: &str) -> Option<(f64, f64, f64, f64)> {
    let parts: Vec<&str> = raw
        .split(|c: char| c.is_whitespace() || c == ',')
        .filter(|s| !s.is_empty())
        .collect();
    if parts.len() != 4 {
        return None;
    }
    let min_x = parts[0].parse::<f64>().ok()?;
    let min_y = parts[1].parse::<f64>().ok()?;
    let w = parts[2].parse::<f64>().ok()?;
    let h = parts[3].parse::<f64>().ok()?;
    if min_x.is_finite()
        && min_y.is_finite()
        && w.is_finite()
        && h.is_finite()
        && w > 0.0
        && h > 0.0
    {
        Some((min_x, min_y, w, h))
    } else {
        None
    }
}

fn parse_translate(transform: Option<&str>) -> (f64, f64) {
    let Some(t) = transform else {
        return (0.0, 0.0);
    };
    let mut dx_total = 0.0;
    let mut dy_total = 0.0;
    let lower = t.to_ascii_lowercase();
    let mut pos = 0;
    while let Some(rel) = lower[pos..].find("translate(") {
        let start = pos + rel + "translate(".len();
        let Some(end_rel) = lower[start..].find(')') else {
            break;
        };
        let args = &t[start..start + end_rel];
        let nums: Vec<f64> = args
            .split(|c: char| c.is_whitespace() || c == ',')
            .filter(|s| !s.is_empty())
            .filter_map(|s| s.parse::<f64>().ok())
            .filter(|v| v.is_finite())
            .collect();
        if let Some(&x) = nums.first() {
            dx_total += x;
        }
        if let Some(&y) = nums.get(1) {
            dy_total += y;
        }
        pos = start + end_rel + 1;
    }
    (dx_total, dy_total)
}

fn parse_rect_geom(node: Node<'_, '_>) -> Option<(f64, f64, f64, f64)> {
    let x = node
        .attribute("x")
        .map(|s| s.trim().trim_end_matches("px").parse::<f64>())
        .transpose()
        .ok()?
        .unwrap_or(0.0);
    let y = node
        .attribute("y")
        .map(|s| s.trim().trim_end_matches("px").parse::<f64>())
        .transpose()
        .ok()?
        .unwrap_or(0.0);
    let w = node
        .attribute("width")?
        .trim()
        .trim_end_matches("px")
        .parse::<f64>()
        .ok()?;
    let h = node
        .attribute("height")?
        .trim()
        .trim_end_matches("px")
        .parse::<f64>()
        .ok()?;
    if x.is_finite() && y.is_finite() && w.is_finite() && h.is_finite() && w > 0.0 && h > 0.0 {
        Some((x, y, w, h))
    } else {
        None
    }
}

fn collect_visible_text(node: Node<'_, '_>, rules: &[CssRule], buf: &mut String) {
    for child in node.children() {
        match child.node_type() {
            NodeType::Text => {
                if let Some(t) = child.text() {
                    buf.push_str(t);
                }
            }
            NodeType::Element if !is_element_hidden(child, rules) => {
                collect_visible_text(child, rules, buf);
            }
            _ => {}
        }
    }
}

fn normalize_ws(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn is_ancestor(doc: &Document<'_>, potential_anc: NodeId, node_id: NodeId) -> bool {
    let Some(mut cur) = doc.get_node(node_id) else {
        return false;
    };
    while let Some(p) = cur.parent() {
        if p.id() == potential_anc {
            return true;
        }
        cur = p;
    }
    false
}

fn is_purely_numeric_or_punct(label: &str) -> bool {
    !label.chars().any(|c| c.is_alphabetic())
}

fn normalize_word_match(haystack: &str, needle: &str) -> bool {
    let n = normalize_ws(needle).to_ascii_lowercase();
    if n.is_empty() {
        return false;
    }
    let h = normalize_ws(haystack).to_ascii_lowercase();
    let h_bytes = h.as_bytes();
    let n_bytes = n.as_bytes();
    let mut start = 0;
    while let Some(rel) = h[start..].find(&n) {
        let idx = start + rel;
        let end = idx + n_bytes.len();
        let left_ok = !n_bytes[0].is_ascii_alphanumeric()
            || idx == 0
            || !h_bytes[idx - 1].is_ascii_alphanumeric();
        let right_ok = !n_bytes[n_bytes.len() - 1].is_ascii_alphanumeric()
            || end == h_bytes.len()
            || !h_bytes[end].is_ascii_alphanumeric();
        if left_ok && right_ok {
            return true;
        }
        let step = h[idx..].chars().next().map_or(1, char::len_utf8);
        start = idx + step;
    }
    false
}

fn extract_html_attr(attrs_str: &str, attr_name: &str) -> Option<String> {
    let bytes = attrs_str.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        let name_start = i;
        while i < bytes.len()
            && !bytes[i].is_ascii_whitespace()
            && bytes[i] != b'='
            && bytes[i] != b'/'
            && bytes[i] != b'>'
        {
            i += 1;
        }
        let name = &attrs_str[name_start..i];
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        let mut val = String::new();
        if i < bytes.len() && bytes[i] == b'=' {
            i += 1;
            while i < bytes.len() && bytes[i].is_ascii_whitespace() {
                i += 1;
            }
            if i < bytes.len() && (bytes[i] == b'"' || bytes[i] == b'\'') {
                let q = bytes[i];
                i += 1;
                let v_start = i;
                while i < bytes.len() && bytes[i] != q {
                    i += 1;
                }
                val = attrs_str[v_start..i].to_string();
                if i < bytes.len() {
                    i += 1;
                }
            } else {
                let v_start = i;
                while i < bytes.len()
                    && !bytes[i].is_ascii_whitespace()
                    && bytes[i] != b'/'
                    && bytes[i] != b'>'
                {
                    i += 1;
                }
                val = attrs_str[v_start..i].to_string();
            }
        }
        if name.eq_ignore_ascii_case(attr_name) && !val.trim().is_empty() {
            return Some(normalize_ws(&val));
        }
        if name_start == i && i < bytes.len() {
            i += 1;
        }
    }
    None
}

fn strip_html_tags(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut in_tag = false;
    for ch in s.chars() {
        if ch == '<' {
            in_tag = true;
        } else if ch == '>' {
            in_tag = false;
        } else if !in_tag {
            out.push(ch);
        }
    }
    normalize_ws(&out)
}

fn extract_prompt_controls(prompt_text: &str) -> Vec<String> {
    let norm = normalize_text(prompt_text);
    let mut controls = BTreeSet::new();

    // 1. HTML controls: <button>, non-hidden <input>, <select>, <textarea>
    let bytes = norm.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'<' {
            let start = i;
            if let Some(gt_rel) = norm[start + 1..].find('>') {
                let tag_end = start + 1 + gt_rel;
                let tag_inner = norm[start + 1..tag_end].trim();
                if !tag_inner.starts_with('/') && !tag_inner.starts_with('!') {
                    let tag_name_end = tag_inner
                        .find(|c: char| c.is_whitespace() || c == '/')
                        .unwrap_or(tag_inner.len());
                    let tag_name = tag_inner[..tag_name_end].to_ascii_lowercase();
                    let attrs = &tag_inner[tag_name_end..];
                    match tag_name.as_str() {
                        "button" => {
                            if let Some(id) = extract_html_attr(attrs, "id") {
                                controls.insert(id);
                            }
                            if let Some(name) = extract_html_attr(attrs, "name") {
                                controls.insert(name);
                            }
                            if let Some(val) = extract_html_attr(attrs, "value") {
                                controls.insert(val);
                            }
                            let lower_after = norm[tag_end + 1..].to_ascii_lowercase();
                            if let Some(close_rel) = lower_after.find("</button>") {
                                let inner_text =
                                    strip_html_tags(&norm[tag_end + 1..tag_end + 1 + close_rel]);
                                if !inner_text.is_empty() {
                                    controls.insert(inner_text);
                                }
                            }
                        }
                        "input" => {
                            let input_type = extract_html_attr(attrs, "type")
                                .map(|s| s.to_ascii_lowercase())
                                .unwrap_or_else(|| "text".to_string());
                            if input_type != "hidden" {
                                if let Some(id) = extract_html_attr(attrs, "id") {
                                    controls.insert(id);
                                }
                                if let Some(name) = extract_html_attr(attrs, "name") {
                                    controls.insert(name);
                                }
                                if matches!(input_type.as_str(), "submit" | "reset" | "button") {
                                    if let Some(val) = extract_html_attr(attrs, "value") {
                                        controls.insert(val);
                                    }
                                }
                            }
                        }
                        "select" | "textarea" => {
                            if let Some(id) = extract_html_attr(attrs, "id") {
                                controls.insert(id);
                            }
                            if let Some(name) = extract_html_attr(attrs, "name") {
                                controls.insert(name);
                            }
                        }
                        _ => {}
                    }
                }
                i = tag_end + 1;
                continue;
            }
        }
        i += 1;
    }

    // 2. Affirmative prose controls (respecting quotes, code spans/fences, and negation)
    let mut fence: Option<FenceState> = None;
    for line in norm.lines() {
        if let Some(open) = fence {
            if is_fence_close(line, open) {
                fence = None;
            }
            continue;
        }
        if let Some((f, _)) = detect_fence_open(line) {
            fence = Some(f);
            continue;
        }
        if line.contains("<button")
            || line.contains("<input")
            || line.contains("<select")
            || line.contains("<textarea")
            || line.contains("<div")
        {
            continue;
        }

        // Split line into clauses outside quotes and backticks
        let clauses = split_clauses_respecting_quotes(line);
        for clause in clauses {
            let lower = clause.to_ascii_lowercase();
            // Skip negated clauses
            if lower.contains("no button")
                || lower.contains("no buttons")
                || lower.contains("no control")
                || lower.contains("no controls")
                || lower.contains("without a button")
                || lower.contains("without button")
                || lower.contains("without controls")
                || lower.contains("without a control")
            {
                continue;
            }
            let mentions_control =
                lower.contains("button") || lower.contains("control") || lower.contains("toggle");
            if !mentions_control {
                continue;
            }
            for q in extract_quoted_literals(&clause) {
                if !q.is_empty() && !q.contains('<') && !q.contains('>') {
                    controls.insert(q);
                }
            }
            // Directional phrases -> move-<dir>
            if lower.contains("move") || lower.contains("arrow") || lower.contains("direction") {
                for dir in ["left", "right", "up", "down"] {
                    if normalize_word_match(&lower, dir) {
                        controls.insert(format!("move-{dir}"));
                    }
                }
            }
        }
    }

    controls.into_iter().collect()
}

fn split_clauses_respecting_quotes(line: &str) -> Vec<String> {
    let mut clauses = Vec::new();
    let mut cur = String::new();
    let mut in_dq = false;
    let mut in_sq = false;
    let mut in_curly = false;
    let mut in_bt = false;
    let chars: Vec<char> = line.chars().collect();
    for (idx, &c) in chars.iter().enumerate() {
        match c {
            '`' if !in_dq && !in_sq && !in_curly => {
                in_bt = !in_bt;
                cur.push(c);
            }
            '"' if !in_bt && !in_sq && !in_curly => {
                in_dq = !in_dq;
                cur.push(c);
            }
            '\'' if !in_bt && !in_dq && !in_curly => {
                let prev_alnum = idx > 0 && chars[idx - 1].is_alphanumeric();
                let next_alnum = idx + 1 < chars.len() && chars[idx + 1].is_alphanumeric();
                if !(prev_alnum && next_alnum) {
                    in_sq = !in_sq;
                }
                cur.push(c);
            }
            '“' if !in_bt => {
                in_curly = true;
                cur.push(c);
            }
            '”' if !in_bt => {
                in_curly = false;
                cur.push(c);
            }
            '.' | ';' | '!' | '?' if !in_dq && !in_sq && !in_curly && !in_bt => {
                let next_ws = idx + 1 == chars.len() || chars[idx + 1].is_whitespace();
                if next_ws {
                    if !cur.trim().is_empty() {
                        clauses.push(cur.trim().to_string());
                    }
                    cur.clear();
                } else {
                    cur.push(c);
                }
            }
            _ => cur.push(c),
        }
    }
    if !cur.trim().is_empty() {
        clauses.push(cur.trim().to_string());
    }
    clauses
}

fn extract_quoted_literals(clause: &str) -> Vec<String> {
    let mut out = Vec::new();
    let chars: Vec<char> = clause.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        match chars[i] {
            '"' => {
                if let Some(rel) = chars[i + 1..].iter().position(|&c| c == '"') {
                    let s: String = chars[i + 1..i + 1 + rel].iter().collect();
                    let trimmed = normalize_ws(&s);
                    if !trimmed.is_empty() {
                        out.push(trimmed);
                    }
                    i = i + 1 + rel + 1;
                    continue;
                }
            }
            '“' => {
                if let Some(rel) = chars[i + 1..].iter().position(|&c| c == '”') {
                    let s: String = chars[i + 1..i + 1 + rel].iter().collect();
                    let trimmed = normalize_ws(&s);
                    if !trimmed.is_empty() {
                        out.push(trimmed);
                    }
                    i = i + 1 + rel + 1;
                    continue;
                }
            }
            _ => {}
        }
        i += 1;
    }
    out
}

fn is_region_acknowledged(prompt_text: &str, id: &str) -> bool {
    let lower_prompt = prompt_text.to_ascii_lowercase();
    let id_lower = id.to_ascii_lowercase();

    // Direct backticked reference (`id` or `#id`) or HTML id="id" / id='id'
    if lower_prompt.contains(&format!("`{id_lower}`"))
        || lower_prompt.contains(&format!("`#{id_lower}`"))
        || lower_prompt.contains(&format!("id=\"{id_lower}\""))
        || lower_prompt.contains(&format!("id='{id_lower}'"))
        || lower_prompt.contains(&format!("#{id_lower}"))
    {
        return true;
    }

    // Whole-word occurrence of exact id or spaced form near layout nouns
    if normalize_word_match(prompt_text, id) {
        return true;
    }
    let spaced = id.replace(['-', '_'], " ");
    spaced != id && normalize_word_match(prompt_text, &spaced)
}

pub fn lint_svg_document(
    prompt_path: &str,
    prompt_text: &str,
    drawing_path: &str,
    svg_xml: &str,
    plain_link_only: bool,
) -> SvgLintResult {
    let mut warnings: Vec<String> = Vec::new();

    if plain_link_only {
        warnings.push(warn_msg(
            prompt_path,
            drawing_path,
            &format!(
                "link syntax: plain Markdown link outside \"## Dependencies\"; embed as ![...]({drawing_path}) or move under ## Dependencies."
            ),
        ));
    }

    // Real XML parser (ZERO regex XML parsing)
    let doc = match Document::parse(svg_xml) {
        Ok(d) => d,
        Err(e) => {
            warnings.push(warn_msg(
                prompt_path,
                drawing_path,
                &format!("drawing: malformed XML ({e})."),
            ));
            warnings.sort();
            warnings.dedup();
            return SvgLintResult {
                ok: false,
                warnings,
            };
        }
    };

    // Check processing instructions (reject non-<?xml ...?> PIs)
    for node in doc.descendants() {
        if node.node_type() == NodeType::PI {
            if let Some(pi) = node.pi() {
                if !pi.target.eq_ignore_ascii_case("xml") {
                    warnings.push(warn_msg(
                        prompt_path,
                        drawing_path,
                        &format!(
                            "drawing: disallowed processing instruction <?{}?>.",
                            pi.target
                        ),
                    ));
                }
            }
        }
    }

    let root = doc.root_element();
    if !root.tag_name().name().eq_ignore_ascii_case("svg") {
        warnings.push(warn_msg(
            prompt_path,
            drawing_path,
            "drawing: root element is not <svg>.",
        ));
        warnings.sort();
        warnings.dedup();
        return SvgLintResult {
            ok: false,
            warnings,
        };
    }

    // Security & <style> validation over all nodes
    let mut css_rules: Vec<CssRule> = Vec::new();
    let mut rule_order = 0usize;
    let mut fatal_unsafe = false;

    for node in doc.descendants() {
        if node.node_type() != NodeType::Element {
            continue;
        }
        let tag = node.tag_name().name();
        if tag.eq_ignore_ascii_case("script")
            || tag.eq_ignore_ascii_case("foreignobject")
            || tag.eq_ignore_ascii_case("iframe")
            || tag.eq_ignore_ascii_case("object")
            || tag.eq_ignore_ascii_case("embed")
        {
            fatal_unsafe = true;
            warnings.push(warn_msg(
                prompt_path,
                drawing_path,
                &format!("drawing: unsafe element <{tag}>."),
            ));
        }

        for attr in node.attributes() {
            let name_lower = attr.name().to_ascii_lowercase();
            let val = attr.value().trim();
            if name_lower.starts_with("on") && name_lower.len() > 2 {
                fatal_unsafe = true;
                warnings.push(warn_msg(
                    prompt_path,
                    drawing_path,
                    &format!("drawing: unsafe event attribute \"{}\".", attr.name()),
                ));
            }
            if matches!(name_lower.as_str(), "href" | "src") && !val.starts_with('#') {
                fatal_unsafe = true;
                warnings.push(warn_msg(
                    prompt_path,
                    drawing_path,
                    &format!("drawing: external reference in \"{}\".", attr.name()),
                ));
            }
            if name_lower == "style" && has_external_css_url_or_import(val) {
                fatal_unsafe = true;
                warnings.push(warn_msg(
                    prompt_path,
                    drawing_path,
                    "drawing: external CSS reference in inline style.",
                ));
            }
        }

        if tag.eq_ignore_ascii_case("style") {
            let mut css_text = String::new();
            for ch in node.children() {
                if ch.node_type() == NodeType::Text {
                    if let Some(t) = ch.text() {
                        css_text.push_str(t);
                    }
                }
            }
            if has_external_css_url_or_import(&css_text) {
                fatal_unsafe = true;
                warnings.push(warn_msg(
                    prompt_path,
                    drawing_path,
                    "drawing: external @import or url(...) in <style>.",
                ));
            }
            let (parsed, has_complex) = parse_stylesheet_rules(&css_text, &mut rule_order);
            if has_complex {
                warnings.push(warn_msg(
                    prompt_path,
                    drawing_path,
                    "drawing: complex selector in <style> (only tag, .class, #id allowed).",
                ));
            }
            css_rules.extend(parsed);
        }
    }

    let viewbox = root.attribute("viewBox").and_then(parse_viewbox);
    if viewbox.is_none() {
        warnings.push(warn_msg(
            prompt_path,
            drawing_path,
            "viewBox: missing or invalid viewBox.",
        ));
    }

    if fatal_unsafe {
        warnings.sort();
        warnings.dedup();
        return SvgLintResult {
            ok: false,
            warnings,
        };
    }

    let mut visible_ids: Vec<String> = Vec::new();
    let mut visible_labels: Vec<String> = Vec::new();
    let mut visible_boxes: Vec<VisibleBox> = Vec::new();
    let mut seen_ids = BTreeSet::new();
    let mut seen_labels = BTreeSet::new();

    #[allow(clippy::too_many_arguments)]
    fn walk_svg(
        node: Node<'_, '_>,
        rules: &[CssRule],
        tx: f64,
        ty: f64,
        vb_area: Option<f64>,
        visible_ids: &mut Vec<String>,
        seen_ids: &mut BTreeSet<String>,
        visible_labels: &mut Vec<String>,
        seen_labels: &mut BTreeSet<String>,
        visible_boxes: &mut Vec<VisibleBox>,
    ) {
        if node.node_type() != NodeType::Element {
            return;
        }
        if is_element_hidden(node, rules) {
            return;
        }
        let (dx, dy) = parse_translate(node.attribute("transform"));
        let cur_tx = tx + dx;
        let cur_ty = ty + dy;
        let tag = node.tag_name().name();

        if let Some(id) = node
            .attribute("id")
            .map(str::trim)
            .filter(|s| !s.is_empty())
        {
            if seen_ids.insert(id.to_string()) {
                visible_ids.push(id.to_string());
            }
            if tag.eq_ignore_ascii_case("rect") {
                if let Some((rx, ry, rw, rh)) = parse_rect_geom(node) {
                    let is_bg = vb_area.is_some_and(|a| rw * rh >= 0.90 * a);
                    if !is_bg {
                        visible_boxes.push(VisibleBox {
                            id: id.to_string(),
                            node_id: node.id(),
                            x: rx + cur_tx,
                            y: ry + cur_ty,
                            w: rw,
                            h: rh,
                        });
                    }
                }
            } else if tag.eq_ignore_ascii_case("g") {
                for ch in node.children() {
                    if ch.node_type() == NodeType::Element
                        && ch.tag_name().name().eq_ignore_ascii_case("rect")
                        && !is_element_hidden(ch, rules)
                    {
                        if let Some((rx, ry, rw, rh)) = parse_rect_geom(ch) {
                            let (cdx, cdy) = parse_translate(ch.attribute("transform"));
                            let is_bg = vb_area.is_some_and(|a| rw * rh >= 0.90 * a);
                            if !is_bg {
                                visible_boxes.push(VisibleBox {
                                    id: id.to_string(),
                                    node_id: node.id(),
                                    x: rx + cur_tx + cdx,
                                    y: ry + cur_ty + cdy,
                                    w: rw,
                                    h: rh,
                                });
                            }
                            break;
                        }
                    }
                }
            }
        }

        if tag.eq_ignore_ascii_case("text") {
            let mut raw = String::new();
            collect_visible_text(node, rules, &mut raw);
            let label = normalize_ws(&raw);
            if !label.is_empty() && seen_labels.insert(label.clone()) {
                visible_labels.push(label);
            }
            return;
        }

        for ch in node.children() {
            walk_svg(
                ch,
                rules,
                cur_tx,
                cur_ty,
                vb_area,
                visible_ids,
                seen_ids,
                visible_labels,
                seen_labels,
                visible_boxes,
            );
        }
    }

    let vb_area = viewbox.map(|(_, _, w, h)| w * h);
    for ch in root.children() {
        walk_svg(
            ch,
            &css_rules,
            0.0,
            0.0,
            vb_area,
            &mut visible_ids,
            &mut seen_ids,
            &mut visible_labels,
            &mut seen_labels,
            &mut visible_boxes,
        );
    }

    // Geometry checks: bounds and sibling overlap
    if let Some((min_x, min_y, vb_w, vb_h)) = viewbox {
        for b in &visible_boxes {
            if b.x < min_x - 1.0
                || b.y < min_y - 1.0
                || b.x + b.w > min_x + vb_w + 1.0
                || b.y + b.h > min_y + vb_h + 1.0
            {
                warnings.push(warn_msg(
                    prompt_path,
                    drawing_path,
                    &format!("bounds #{}: element extends outside viewBox.", b.id),
                ));
            }
        }
        for i in 0..visible_boxes.len() {
            for j in (i + 1)..visible_boxes.len() {
                let a = &visible_boxes[i];
                let b = &visible_boxes[j];
                if a.node_id == b.node_id
                    || is_ancestor(&doc, a.node_id, b.node_id)
                    || is_ancestor(&doc, b.node_id, a.node_id)
                {
                    continue;
                }
                let overlap_w = (a.x + a.w).min(b.x + b.w) - a.x.max(b.x);
                let overlap_h = (a.y + a.h).min(b.y + b.h) - a.y.max(b.y);
                if overlap_w > 2.0 && overlap_h > 2.0 {
                    let (id1, id2) = if a.id <= b.id {
                        (&a.id, &b.id)
                    } else {
                        (&b.id, &a.id)
                    };
                    warnings.push(warn_msg(
                        prompt_path,
                        drawing_path,
                        &format!("overlap #{id1} / #{id2}: sibling regions overlap."),
                    ));
                }
            }
        }
    }

    // Forward check: prompt controls -> drawing ids / labels
    let declared_controls = extract_prompt_controls(prompt_text);
    for ctrl in declared_controls {
        let ctrl_lower = ctrl.to_ascii_lowercase();
        let in_ids = visible_ids
            .iter()
            .any(|id| id.eq_ignore_ascii_case(&ctrl_lower));
        let in_labels = visible_labels
            .iter()
            .any(|lbl| lbl.eq_ignore_ascii_case(&ctrl_lower));
        if !in_ids && !in_labels {
            warnings.push(warn_msg(
                prompt_path,
                drawing_path,
                &format!("control \"{ctrl}\": prompt control absent from drawing."),
            ));
        }
    }

    // Reverse check: drawing labels -> prompt prose
    for lbl in &visible_labels {
        if is_purely_numeric_or_punct(lbl) {
            continue;
        }
        if !normalize_word_match(prompt_text, lbl) {
            warnings.push(warn_msg(
                prompt_path,
                drawing_path,
                &format!("label \"{lbl}\": drawing label absent from prompt."),
            ));
        }
    }

    // Reverse check: drawing regions -> prompt prose
    for id in &visible_ids {
        if !is_region_acknowledged(prompt_text, id) {
            warnings.push(warn_msg(
                prompt_path,
                drawing_path,
                &format!("region #{id}: drawing region layout unspecified in prompt."),
            ));
        }
    }

    warnings.sort();
    warnings.dedup();
    let ok = warnings.is_empty();
    SvgLintResult { ok, warnings }
}

fn extract_css_class_tokens(css: &str) -> Vec<String> {
    let clean = strip_css_comments(css);
    let mut classes = BTreeSet::new();
    let mut brace_depth = 0usize;
    let mut in_dq = false;
    let mut in_sq = false;
    let bytes = clean.as_bytes();
    let mut i = 0;

    while i < bytes.len() {
        let b = bytes[i];
        if in_dq {
            if b == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_dq = false;
            }
            i += 1;
            continue;
        }
        if in_sq {
            if b == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if b == b'\'' {
                in_sq = false;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' => in_dq = true,
            b'\'' => in_sq = true,
            b'{' => brace_depth += 1,
            b'}' => brace_depth = brace_depth.saturating_sub(1),
            b'.' if brace_depth == 0 => {
                let start = i + 1;
                let mut end = start;
                while end < bytes.len()
                    && (bytes[end].is_ascii_alphanumeric()
                        || bytes[end] == b'-'
                        || bytes[end] == b'_')
                {
                    end += 1;
                }
                if end > start && !bytes[start].is_ascii_digit() {
                    classes.insert(clean[start..end].to_string());
                }
                i = end;
                continue;
            }
            _ => {}
        }
        i += 1;
    }

    classes.into_iter().collect()
}

pub fn lint_screen_design(
    app_maps: &[ScreenAppMapInput],
    stylesheets: &BTreeMap<String, Option<String>>,
    prompts: &BTreeMap<String, String>,
) -> Vec<String> {
    let mut warnings = Vec::new();
    for am in app_maps {
        for screen in &am.screens {
            if screen.source != "operation" || screen.format != "html" {
                continue;
            }
            let Some(prompt_text) = prompts.get(&screen.prompt_path) else {
                continue;
            };
            if !prompt_text.to_ascii_lowercase().contains(".ui.svg") {
                continue;
            }
            if screen.stylesheets.is_empty() {
                warnings.push(format!(
                    "Warning: screen design {}: HTML screen {} links a .ui.svg wireframe but declares no stylesheets.",
                    am.path, screen.prompt_path
                ));
                continue;
            }
            let mut defined_classes = BTreeSet::new();
            for ss in &screen.stylesheets {
                match stylesheets.get(ss).and_then(|o| o.as_ref()) {
                    None => {
                        warnings.push(format!(
                            "Warning: screen design {}: stylesheet \"{ss}\" referenced by {} is missing or unreadable.",
                            am.path, screen.prompt_path
                        ));
                    }
                    Some(css) => {
                        for cls in extract_css_class_tokens(css) {
                            defined_classes.insert(cls);
                        }
                    }
                }
            }
            if !defined_classes.is_empty() {
                let mentions_style = prompt_text.to_ascii_lowercase().contains("style=");
                let mentions_class = defined_classes
                    .iter()
                    .any(|c| normalize_word_match(prompt_text, c));
                if !mentions_style && !mentions_class {
                    warnings.push(format!(
                        "Warning: screen design {}: prompt {} references neither inline style nor any stylesheet CSS class.",
                        am.path, screen.prompt_path
                    ));
                }
            }
        }
    }
    warnings.sort();
    warnings.dedup();
    warnings
}

/// Structural offline `.ui.svg` validator wired into live `pdd-core lint` (matching JS `svg-layout.mjs` + `svg-xml.mjs`).
/// Uses `roxmltree` (zero regex XML parsing, zero DTD/XXE expansion) and omits retired prose-to-SVG control matching.
pub fn validate_svg_structural(
    prompt_path: &str,
    drawing_path: &str,
    svg_xml: &str,
    plain_link_only: bool,
) -> Vec<(String, String)> {
    let mut out: Vec<(String, String)> = Vec::new();
    let mut push = |part: &str, reason: &str| {
        out.push((
            format!("{prompt_path}\0{drawing_path}\0{part}\0{reason}"),
            format!("Warning: SVG layout {prompt_path} -> {drawing_path}: {part}: {reason}."),
        ));
    };

    if plain_link_only {
        push(
            "link syntax",
            "plain Markdown link outside \"## Dependencies\" is skipped by scoped uploads (causes dependency-file-unreadable); use image syntax ![label](...) or link it under \"## Dependencies\"",
        );
    }

    let xml = svg_xml.strip_prefix('\u{feff}').unwrap_or(svg_xml);
    let doc = match Document::parse(xml) {
        Ok(d) => d,
        Err(e) => {
            let emsg = e.to_string();
            let reason =
                if emsg.contains("DTD") || emsg.contains("DOCTYPE") || emsg.contains("entity") {
                    "malformed XML element"
                } else {
                    "malformed SVG"
                };
            push("drawing", reason);
            return out;
        }
    };

    for node in doc.descendants() {
        if node.node_type() == NodeType::PI {
            if let Some(pi) = node.pi() {
                if !pi.target.eq_ignore_ascii_case("xml") {
                    push(
                        "drawing",
                        &format!("disallowed processing instruction <?{}?>", pi.target),
                    );
                    return out;
                }
            }
        }
    }

    let root = doc.root_element();
    if !root.tag_name().name().eq_ignore_ascii_case("svg") {
        push("drawing", "root element is not <svg>");
        return out;
    }

    for node in doc.descendants() {
        if node.node_type() != NodeType::Element {
            continue;
        }
        let tag = node.tag_name().name();
        if tag.eq_ignore_ascii_case("script")
            || tag.eq_ignore_ascii_case("foreignobject")
            || tag.eq_ignore_ascii_case("iframe")
            || tag.eq_ignore_ascii_case("object")
            || tag.eq_ignore_ascii_case("embed")
        {
            push("drawing", &format!("unsafe element <{tag}>"));
            return out;
        }
        for attr in node.attributes() {
            let name_lower = attr.name().to_ascii_lowercase();
            let val = attr.value().trim();
            if name_lower.starts_with("on") && name_lower.len() > 2 {
                push(
                    "drawing",
                    &format!("unsafe event attribute \"{}\"", attr.name()),
                );
                return out;
            }
            if matches!(name_lower.as_str(), "href" | "src") && !val.starts_with('#') {
                push(
                    "drawing",
                    &format!("external reference in \"{}\"", attr.name()),
                );
                return out;
            }
            if name_lower == "style" && has_external_css_url_or_import(val) {
                push(
                    "drawing",
                    "external SVG stylesheet resources are not allowed",
                );
                return out;
            }
        }
        if tag.eq_ignore_ascii_case("style") {
            let mut css_text = String::new();
            for ch in node.children() {
                if ch.node_type() == NodeType::Text {
                    if let Some(t) = ch.text() {
                        css_text.push_str(t);
                    }
                }
            }
            if has_external_css_url_or_import(&css_text) {
                push(
                    "drawing",
                    "external SVG stylesheet resources are not allowed",
                );
                return out;
            }
        }
    }

    match root.attribute("viewBox") {
        None => push("viewBox", "missing viewBox attribute"),
        Some(raw_vb) => {
            if let Some((vx, vy, vw, vh)) = parse_viewbox(raw_vb) {
                let ratio = (vw / vh).max(vh / vw);
                if vw < 1e-3
                    || vh < 1e-3
                    || !ratio.is_finite()
                    || ratio > 50.0
                    || vx.abs() > 1_000_000.0
                    || vy.abs() > 1_000_000.0
                    || vw > 1_000_000.0
                    || vh > 1_000_000.0
                {
                    push("viewBox", &format!("invalid viewBox {raw_vb:?}"));
                }
            } else {
                push("viewBox", &format!("invalid viewBox {raw_vb:?}"));
            }
        }
    }

    out
}

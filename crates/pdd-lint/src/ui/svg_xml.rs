use pdd_core::workspace::{load_workspace_policy, WorkspacePolicy};
use regex::Regex;
use roxmltree::{Document, Node, ParsingOptions};
use std::collections::HashMap;
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::sync::OnceLock;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SvgPart {
    kind: String,
    value: String,
}

impl SvgPart {
    pub fn kind(&self) -> &str {
        &self.kind
    }

    pub fn value(&self) -> &str {
        &self.value
    }
}

pub fn decode_xml(text: &str) -> Result<String, String> {
    let bytes = text.as_bytes();
    let mut out = String::with_capacity(text.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] != b'&' {
            let ch = text[i..].chars().next().expect("char");
            out.push(ch);
            i += ch.len_utf8();
            continue;
        }
        let Some(rel_semi) = text[i + 1..].find(';') else {
            return Err("invalid XML entity".to_string());
        };
        let entity = &text[i + 1..i + 1 + rel_semi];
        if entity.is_empty() || entity.chars().any(char::is_whitespace) {
            return Err("invalid XML entity".to_string());
        }
        let decoded = match entity {
            "amp" => '&',
            "lt" => '<',
            "gt" => '>',
            "quot" => '"',
            "apos" => '\'',
            other => {
                let code = if let Some(hex_s) = other
                    .strip_prefix("#x")
                    .or_else(|| other.strip_prefix("#X"))
                {
                    if hex_s.is_empty() || !hex_s.chars().all(|c| c.is_ascii_hexdigit()) {
                        return Err("invalid XML entity".to_string());
                    }
                    u32::from_str_radix(hex_s, 16).ok()
                } else if let Some(dec_s) = other.strip_prefix('#') {
                    if dec_s.is_empty() || !dec_s.chars().all(|c| c.is_ascii_digit()) {
                        return Err("invalid XML entity".to_string());
                    }
                    dec_s.parse::<u32>().ok()
                } else {
                    None
                };
                match code {
                    Some(n) if n > 0 && n <= 0x10_ffff && !(0xd800..=0xdfff).contains(&n) => {
                        char::from_u32(n).ok_or_else(|| "invalid XML entity".to_string())?
                    }
                    _ => return Err("invalid XML entity".to_string()),
                }
            }
        };
        out.push(decoded);
        i = i + 1 + rel_semi + 1;
    }
    Ok(out)
}

fn normalize_joined(base: &Path, rel: &str) -> PathBuf {
    let mut out = base.to_path_buf();
    for comp in Path::new(rel).components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            Component::Normal(s) => out.push(s),
            Component::RootDir => {
                out = PathBuf::from("/");
            }
            Component::Prefix(p) => out.push(p.as_os_str()),
        }
    }
    out
}

pub fn safe_read(
    root: &Path,
    rel_path: &str,
    policy: Option<&WorkspacePolicy>,
) -> Result<String, String> {
    let owned_policy;
    let pol = match policy {
        Some(p) => p,
        None => {
            owned_policy = load_workspace_policy(root).map_err(|e| e.message().to_string())?;
            &owned_policy
        }
    };
    pol.require_path(rel_path, "SVG advice", &[], "file")
        .map_err(|e| e.message().to_string())?;

    let abs_root = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    let full = normalize_joined(&abs_root, rel_path);
    let rel = full
        .strip_prefix(&abs_root)
        .map_err(|_| "path escapes repository".to_string())?;
    if rel.as_os_str().is_empty() {
        return Err("path escapes repository".to_string());
    }
    let mut cur = abs_root.clone();
    let components: Vec<_> = rel.components().collect();
    for (idx, comp) in components.iter().enumerate() {
        cur.push(comp.as_os_str());
        let meta = fs::symlink_metadata(&cur).map_err(|e| e.to_string())?;
        if meta.file_type().is_symlink() {
            return Err("symlink paths are not allowed".to_string());
        }
        if idx + 1 == components.len() && !meta.file_type().is_file() {
            return Err("not a regular file".to_string());
        }
    }
    fs::read_to_string(&full).map_err(|e| e.to_string())
}

pub fn markup_tokens(source: &str) -> Result<Vec<&str>, String> {
    let bytes = source.as_bytes();
    let mut tokens = Vec::new();
    let mut pos = 0usize;
    while pos < bytes.len() {
        if bytes[pos] != b'<' {
            let next_lt = source[pos..].find('<').map_or(bytes.len(), |rel| pos + rel);
            tokens.push(&source[pos..next_lt]);
            pos = next_lt;
            continue;
        }
        if source[pos..].starts_with("<!--") {
            let end = match source[pos + 4..].find("-->") {
                Some(rel) => pos + 4 + rel + 3,
                None => bytes.len(),
            };
            let tok = &source[pos..end];
            if !tok.ends_with("-->") || tok.len() < 7 {
                return Err("malformed or nested markup comment".to_string());
            }
            let inner = &tok[4..tok.len() - 3];
            if inner.contains("--") || inner.ends_with('-') {
                return Err("malformed or nested markup comment".to_string());
            }
            tokens.push(tok);
            pos = end;
            continue;
        }
        if source[pos..].starts_with("<![CDATA[") {
            if let Some(rel) = source[pos + 9..].find("]]>") {
                let end = pos + 9 + rel + 3;
                tokens.push(&source[pos..end]);
                pos = end;
                continue;
            }
            return Err("unterminated CDATA section".to_string());
        }
        if let Some(rel_gt) = source[pos + 1..].find('>') {
            let end = pos + 1 + rel_gt + 1;
            tokens.push(&source[pos..end]);
            pos = end;
        } else {
            tokens.push(&source[pos..pos + 1]);
            pos += 1;
        }
    }
    Ok(tokens)
}

#[derive(Clone)]
struct CssRule {
    selector: String,
    style: String,
}

fn has_url_or_import_ascii(text: &str) -> bool {
    let bytes = text.as_bytes();
    if bytes.contains(&b'@') {
        return true;
    }
    bytes.windows(3).any(|w| w.eq_ignore_ascii_case(b"url"))
}

fn is_safe_data_image(val: &str) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(
            r"(?i)^data:image/(?:png|jpe?g|gif|webp|avif|bmp|x-icon|vnd\.microsoft\.icon);base64,[A-Za-z0-9+/=\s]+$",
        )
        .expect("re")
    })
    .is_match(val.trim())
}

fn strip_local_hash_urls(text: &str) -> String {
    if !has_url_or_import_ascii(text) {
        return text.to_string();
    }
    static LOCAL_URL_DQ: OnceLock<Regex> = OnceLock::new();
    static LOCAL_URL_SQ: OnceLock<Regex> = OnceLock::new();
    static LOCAL_URL_BARE: OnceLock<Regex> = OnceLock::new();
    let s1 = LOCAL_URL_DQ
        .get_or_init(|| {
            Regex::new(r##"(?i)url\(\s*"(?:#[^)"\s]+|data:image/(?:png|jpe?g|gif|webp|avif|bmp|x-icon|vnd\.microsoft\.icon);base64,[A-Za-z0-9+/=\s]+)"\s*\)"##)
                .expect("re")
        })
        .replace_all(text, "");
    let s2 = LOCAL_URL_SQ
        .get_or_init(|| {
            Regex::new(r"(?i)url\(\s*'(?:#[^)'\s]+|data:image/(?:png|jpe?g|gif|webp|avif|bmp|x-icon|vnd\.microsoft\.icon);base64,[A-Za-z0-9+/=\s]+)'\s*\)")
                .expect("re")
        })
        .replace_all(&s1, "");
    LOCAL_URL_BARE
        .get_or_init(|| {
            Regex::new(r"(?i)url\(\s*(?:#[^)\s]+|data:image/(?:png|jpe?g|gif|webp|avif|bmp|x-icon|vnd\.microsoft\.icon);base64,[A-Za-z0-9+/=\s]+)\s*\)")
                .expect("re")
        })
        .replace_all(&s2, "")
        .into_owned()
}

fn has_external_resources(text: &str) -> bool {
    static EXTERNAL_CSS: OnceLock<Regex> = OnceLock::new();
    has_url_or_import_ascii(text)
        && EXTERNAL_CSS
            .get_or_init(|| Regex::new(r"(?i)@import|url\s*\(").expect("re"))
            .is_match(&strip_local_hash_urls(text))
}

fn parse_styles_and_check(active: &str) -> Result<Vec<CssRule>, String> {
    static STYLE_TAG_RE: OnceLock<Regex> = OnceLock::new();
    static CSS_CMT_RE: OnceLock<Regex> = OnceLock::new();
    static CSS_RULE_RE: OnceLock<Regex> = OnceLock::new();
    static SEL_OK_RE: OnceLock<Regex> = OnceLock::new();

    let style_re =
        STYLE_TAG_RE.get_or_init(|| Regex::new(r"(?s)<style\b[^>]*>(.*?)</style>").expect("re"));
    let cmt_re = CSS_CMT_RE.get_or_init(|| Regex::new(r"(?s)/\*.*?\*/").expect("re"));
    let rule_re = CSS_RULE_RE.get_or_init(|| Regex::new(r"([^{}]+)\{([^{}]*)\}").expect("re"));
    let sel_ok = SEL_OK_RE.get_or_init(|| Regex::new(r"^(?:[\w-]+|[.#][\w-]+)$").expect("re"));

    let mut rules = Vec::new();
    for cap in style_re.captures_iter(active) {
        let body = &cap[1];
        if has_external_resources(body) {
            return Err("external SVG stylesheet resources are not allowed".to_string());
        }
        let cleaned = cmt_re.replace_all(body, "");
        for rcap in rule_re.captures_iter(&cleaned) {
            let style_body = rcap[2].to_string();
            for sel in rcap[1].split(',') {
                let s = sel.trim();
                if !sel_ok.is_match(s) {
                    return Err("unsupported SVG stylesheet selector in static lint".to_string());
                }
                rules.push(CssRule {
                    selector: s.to_string(),
                    style: style_body.clone(),
                });
            }
        }
    }
    Ok(rules)
}

fn is_inert_svg_doctype(tok: &str) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r#"(?i)^<!DOCTYPE\s+svg(?:\s+(?:PUBLIC\s+(?:"[^"\[\]]*"|'[^'\[\]]*')\s+(?:"[^"\[\]]*"|'[^'\[\]]*')|SYSTEM\s+(?:"[^"\[\]]*"|'[^'\[\]]*')))?\s*>$"#)
            .expect("re")
    })
    .is_match(tok)
}

fn validate_raw_tokens(tokens: &[&str]) -> Result<(), String> {
    static XML_PI_RE: OnceLock<Regex> = OnceLock::new();
    static DOCTYPE_PREFIX_RE: OnceLock<Regex> = OnceLock::new();
    static ENTITY_RE: OnceLock<Regex> = OnceLock::new();
    let xml_pi = XML_PI_RE.get_or_init(|| Regex::new(r"(?s)^<\?xml\s.*\?>$").expect("re"));
    let doctype_re = DOCTYPE_PREFIX_RE.get_or_init(|| Regex::new(r"(?i)^<!DOCTYPE\b").expect("re"));
    let entity_re = ENTITY_RE.get_or_init(|| Regex::new(r"(?i)<!ENTITY\b").expect("re"));
    let mut saw_element = false;
    for &tok in tokens {
        if tok.starts_with("<!--") {
            continue;
        }
        let body = if tok.starts_with("<![CDATA[") && tok.ends_with("]]>") {
            &tok[9..tok.len() - 3]
        } else {
            tok
        };
        if entity_re.is_match(body) {
            return Err("unsafe SVG entity declaration".to_string());
        }
        if tok.starts_with("<?") {
            if !xml_pi.is_match(tok) {
                return Err("unsafe SVG processing instruction".to_string());
            }
            continue;
        }
        if doctype_re.is_match(tok) {
            if saw_element || !is_inert_svg_doctype(tok) {
                return Err("unsafe SVG DOCTYPE declaration".to_string());
            }
            continue;
        }
        if tok.starts_with('<') && !tok.starts_with("</") && !tok.starts_with("<![CDATA[") {
            saw_element = true;
        }
    }
    Ok(())
}

fn selector_matches(selector: &str, tag: &str, id_attr: Option<&str>, class_attr: &str) -> bool {
    if selector == tag {
        return true;
    }
    if let Some(rest) = selector.strip_prefix('#') {
        return id_attr == Some(rest);
    }
    if let Some(rest) = selector.strip_prefix('.') {
        return class_attr.split_whitespace().any(|c| c == rest);
    }
    false
}

fn selector_specificity(selector: &str) -> usize {
    if selector.starts_with('#') {
        100
    } else if selector.starts_with('.') {
        10
    } else {
        1
    }
}

fn compute_css_props(node: Node<'_, '_>, styles: &[CssRule]) -> HashMap<String, String> {
    static DECL_RE: OnceLock<Regex> = OnceLock::new();
    let decl_re = DECL_RE.get_or_init(|| {
        Regex::new(r"(?i)^\s*([\w-]+)\s*:\s*(.*?)\s*(!important)?\s*$").expect("re")
    });

    let tag = node.tag_name().name();
    let id_attr = node.attribute("id");
    let class_attr = node.attribute("class").unwrap_or("");
    let mut decls: HashMap<String, (String, bool)> = HashMap::new();
    for attr_name in ["display", "visibility", "opacity"] {
        if let Some(val) = node.attribute(attr_name) {
            decls.insert(attr_name.to_string(), (val.to_string(), false));
        }
    }
    let inline = node.attribute("style").unwrap_or("");
    if styles.is_empty() && inline.is_empty() {
        return decls.into_iter().map(|(k, (v, _))| (k, v)).collect();
    }
    let mut matched: Vec<&CssRule> = styles
        .iter()
        .filter(|r| selector_matches(&r.selector, tag, id_attr, class_attr))
        .collect();
    matched.sort_by_key(|r| selector_specificity(&r.selector));

    let style_iter = matched
        .into_iter()
        .map(|r| r.style.as_str())
        .chain(std::iter::once(inline));
    for style_str in style_iter {
        for entry in style_str.split(';') {
            let Some(cap) = decl_re.captures(entry) else {
                continue;
            };
            let name = cap[1].to_ascii_lowercase();
            let value = cap[2].trim().to_ascii_lowercase();
            let important = cap.get(3).is_some();
            let prev_important = decls.get(&name).is_some_and(|(_, imp)| *imp);
            if !prev_important || important {
                decls.insert(name, (value, important));
            }
        }
    }
    decls.into_iter().map(|(k, (v, _))| (k, v)).collect()
}

fn collect_visible_text(node: Node<'_, '_>, styles: &[CssRule], out: &mut String) {
    for child in node.children() {
        if child.is_text() {
            if let Some(t) = child.text() {
                out.push_str(t);
            }
        } else if child.is_element() {
            let css = compute_css_props(child, styles);
            if is_node_hidden(child, &css) {
                continue;
            }
            collect_visible_text(child, styles, out);
        }
    }
}

fn is_node_hidden(node: Node<'_, '_>, css: &HashMap<String, String>) -> bool {
    let tag = node.tag_name().name();
    if matches!(tag, "title" | "desc" | "defs" | "metadata" | "style") {
        return true;
    }
    if node.attribute("data-context-only") == Some("true") {
        return true;
    }
    if node
        .attribute("class")
        .unwrap_or("")
        .split_whitespace()
        .any(|c| c == "context-only")
    {
        return true;
    }
    if css.get("display").map(String::as_str) == Some("none") {
        return true;
    }
    if matches!(
        css.get("visibility").map(String::as_str),
        Some("hidden" | "collapse")
    ) {
        return true;
    }
    if let Some(op) = css.get("opacity") {
        if let Ok(v) = op.parse::<f64>() {
            if v == 0.0 {
                return true;
            }
        }
    }
    false
}

fn visit_svg_node(
    node: Node<'_, '_>,
    parent_hidden: bool,
    styles: &[CssRule],
    parts: &mut Vec<SvgPart>,
) -> Result<(), String> {
    let tag = node.tag_name().name();
    let local_lower = tag.rsplit(':').next().unwrap_or(tag).to_ascii_lowercase();
    if matches!(
        local_lower.as_str(),
        "script" | "foreignobject" | "iframe" | "object" | "embed"
    ) {
        return Err("unsafe SVG content".to_string());
    }

    let mut all_attr_vals = String::new();
    for attr in node.attributes() {
        let name = attr.name();
        let val = attr.value();
        if name.len() >= 2 && name[..2].eq_ignore_ascii_case("on") {
            return Err("unsafe SVG content".to_string());
        }
        let is_href_like = name.eq_ignore_ascii_case("href")
            || name.eq_ignore_ascii_case("src")
            || (attr.namespace().is_some_and(|ns| ns.contains("xlink"))
                && name.eq_ignore_ascii_case("href"));
        if is_href_like && !val.starts_with('#') && !is_safe_data_image(val) {
            return Err("external SVG resources are not allowed".to_string());
        }
        if !all_attr_vals.is_empty() {
            all_attr_vals.push(' ');
        }
        all_attr_vals.push_str(val);
    }
    if has_external_resources(&all_attr_vals) {
        return Err("external SVG resources are not allowed".to_string());
    }

    let css = compute_css_props(node, styles);
    let hidden = parent_hidden || is_node_hidden(node, &css);

    if !hidden {
        if let Some(id_val) = node.attribute("id").filter(|v| !v.is_empty()) {
            parts.push(SvgPart {
                kind: "id".to_string(),
                value: id_val.to_string(),
            });
        }
        if tag == "text" {
            let mut text_buf = String::new();
            collect_visible_text(node, styles, &mut text_buf);
            let collapsed = text_buf.split_whitespace().collect::<Vec<_>>().join(" ");
            if !collapsed.is_empty() {
                parts.push(SvgPart {
                    kind: "text".to_string(),
                    value: collapsed,
                });
            }
        }
    }

    for child in node.children() {
        if child.is_element() {
            visit_svg_node(child, hidden, styles, parts)?;
        }
    }
    Ok(())
}

fn validate_svg_view_box(raw: &str) -> Result<(), String> {
    let parts: Vec<&str> = raw
        .trim()
        .split(|c: char| c.is_ascii_whitespace() || c == ',')
        .filter(|s| !s.is_empty())
        .collect();
    if parts.len() != 4 {
        return Err(
            "invalid SVG viewBox (expected 4 finite numbers: min-x min-y width height)".to_string(),
        );
    }
    let nums: Vec<f64> = parts
        .iter()
        .filter_map(|p| p.parse::<f64>().ok().filter(|n| n.is_finite()))
        .collect();
    if nums.len() != 4 {
        return Err(
            "invalid SVG viewBox (expected 4 finite numbers: min-x min-y width height)".to_string(),
        );
    }
    if nums[2] <= 0.0 || nums[3] <= 0.0 {
        return Err("invalid SVG viewBox (width and height must be positive)".to_string());
    }
    Ok(())
}

/// Validate SVG XML well-formedness, safety (no scripts/handlers/external refs), and viewBox.
pub fn validate_svg_xml(source: &str) -> Result<Option<String>, (&'static str, String)> {
    validate_svg_xml_with_location(source).map_err(|(part, message, _)| (part, message))
}

pub(super) fn validate_svg_xml_with_location(
    source: &str,
) -> Result<Option<String>, (&'static str, String, usize)> {
    use super::svg_appearance::{validate_declarations, validate_elements};
    validate_declarations(source).map_err(|err| ("drawing", err.message, err.line))?;
    let doc = Document::parse_with_options(
        source,
        ParsingOptions {
            allow_dtd: false,
            nodes_limit: 50_000,
        },
    )
    .map_err(|e| {
        let msg = match e {
            roxmltree::Error::UnexpectedCloseTag(..) => "malformed XML closing tag",
            _ => "malformed SVG",
        };
        ("drawing", msg.to_string(), e.pos().row as usize)
    })?;

    let root_elem = doc.root_element();
    if root_elem.tag_name().name() != "svg" {
        return Err(("drawing", "expected one SVG root".to_string(), 1));
    }
    validate_elements(&doc).map_err(|err| ("drawing", err.message, err.line))?;
    validate_lint_resources(&doc).map_err(|(message, line)| ("drawing", message, line))?;
    let vb = root_elem.attribute("viewBox").map(str::to_string);
    if let Some(ref raw_vb) = vb {
        validate_svg_view_box(raw_vb).map_err(|e| ("viewBox", e, 1))?;
    }
    Ok(vb)
}

fn validate_lint_resources(doc: &Document<'_>) -> Result<(), (String, usize)> {
    use super::svg_appearance::line_at;
    for node in doc.descendants().filter(Node::is_element) {
        let tag = node.tag_name().name();
        if tag == "style" {
            let css: String = node.children().filter_map(|child| child.text()).collect();
            let message =
                if node.children().any(|child| child.is_element()) || css.contains(['<', '&']) {
                    "unsafe SVG content in element <style>"
                } else if has_external_resources(&css) {
                    "external SVG stylesheet resources are not allowed in element <style>"
                } else {
                    ""
                };
            if !message.is_empty() {
                return Err((
                    message.to_string(),
                    line_at(doc.input_text(), node.range().start),
                ));
            }
        }
        for attr in node.attributes() {
            let name = attr.name();
            let value = attr.value();
            if matches!(name, "aria-label" | "lang" | "space" | "dx" | "dy") {
                continue;
            }
            let fragment = value.starts_with('#') && value.len() > 1;
            let embedded_image = tag == "image" && is_safe_data_image(value);
            if (name == "href" && !(fragment || embedded_image)) || has_external_resources(value) {
                let message = format!(
                    "external SVG resources are not allowed in attribute \"{name}\" on <{tag}>"
                );
                return Err((message, line_at(doc.input_text(), attr.range().start)));
            }
        }
    }
    Ok(())
}

pub fn parts_of(source: &str) -> Result<Vec<SvgPart>, String> {
    let tokens = markup_tokens(source)?;
    validate_raw_tokens(&tokens)?;
    let active: String = tokens
        .iter()
        .filter(|t| !t.starts_with("<!--"))
        .map(|t| {
            if t.starts_with("<![CDATA[") && t.ends_with("]]>") {
                &t[9..t.len() - 3]
            } else {
                *t
            }
        })
        .collect::<Vec<_>>()
        .join("\n");
    let styles = parse_styles_and_check(&active)?;
    let parse_src: String = tokens
        .iter()
        .filter(|t| !is_inert_svg_doctype(t))
        .copied()
        .collect();

    let doc = Document::parse_with_options(
        &parse_src,
        ParsingOptions {
            allow_dtd: false,
            nodes_limit: 50_000,
        },
    )
    .map_err(|e| match e {
        roxmltree::Error::UnexpectedCloseTag(..) => "malformed XML closing tag".to_string(),
        _ => "malformed SVG".to_string(),
    })?;

    let root_elem = doc.root_element();
    if root_elem.tag_name().name() != "svg" {
        return Err("expected one SVG root".to_string());
    }

    let mut parts = Vec::new();
    visit_svg_node(root_elem, false, &styles, &mut parts)?;
    Ok(parts)
}

pub fn classify_svg_error_code(part: &str, message: &str) -> &'static str {
    if part == "viewBox" {
        return "svg-invalid-viewbox";
    }
    if message.contains("unsafe SVG") || message.contains("external SVG") {
        return "svg-unsafe-content";
    }
    "svg-invalid-xml"
}

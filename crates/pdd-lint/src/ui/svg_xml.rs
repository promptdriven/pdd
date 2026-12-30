// Prompt: prompts/cli/svg-layout.prompt.md

use super::svg_appearance::{collect_declaration_errors, collect_element_errors, line_at};
use pdd_core::workspace::{load_workspace_policy, WorkspacePolicy};
use regex::Regex;
use roxmltree::{Document, Node, ParsingOptions};
use std::collections::HashSet;
use std::fs;
use std::net::IpAddr;
use std::path::{Component, Path, PathBuf};
use std::sync::OnceLock;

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

fn has_url_or_import_ascii(text: &str) -> bool {
    let bytes = text.as_bytes();
    if bytes.contains(&b'@') {
        return true;
    }
    bytes.windows(3).any(|w| w.eq_ignore_ascii_case(b"url"))
}

pub(crate) fn is_safe_data_image(val: &str) -> bool {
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

fn is_safe_https_anchor_url(val: &str) -> bool {
    if !val.starts_with("https://")
        || val.len() > 2048
        || val.chars().any(|c| {
            c.is_control() || c.is_whitespace() || matches!(c, '<' | '>' | '"' | '\'' | '\\')
        })
    {
        return false;
    }
    let after = &val[8..];
    let authority = after.split(['/', '?', '#']).next().unwrap_or("");
    if authority.is_empty() || authority.contains('@') || authority.starts_with('[') {
        return false;
    }
    let (host, port_opt) = match authority.rsplit_once(':') {
        Some((h, p)) => (h, Some(p)),
        None => (authority, None),
    };
    if let Some(port) = port_opt {
        if port.is_empty()
            || !port.bytes().all(|b| b.is_ascii_digit())
            || port.parse::<u16>().ok().filter(|&n| n >= 1).is_none()
        {
            return false;
        }
    }
    if host.is_empty() || host.len() > 253 || host.parse::<IpAddr>().is_ok() {
        return false;
    }
    let lower = host.to_ascii_lowercase();
    if lower == "localhost"
        || lower.ends_with(".localhost")
        || lower.ends_with(".local")
        || lower.ends_with(".internal")
        || !lower.contains('.')
    {
        return false;
    }
    lower.split('.').all(|label| {
        !label.is_empty()
            && label.len() <= 63
            && !label.starts_with('-')
            && !label.ends_with('-')
            && label
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'-')
    })
}

fn collect_url_fragment_refs(text: &str, out: &mut Vec<String>) {
    static URL_RE: OnceLock<Regex> = OnceLock::new();
    if !text
        .as_bytes()
        .windows(3)
        .any(|w| w.eq_ignore_ascii_case(b"url"))
    {
        return;
    }
    let re =
        URL_RE.get_or_init(|| Regex::new(r"(?i)url\(\s*([^)]*)\)").expect("svg url ref regex"));
    for cap in re.captures_iter(text) {
        let target = cap[1].trim_matches([' ', '\t', '\r', '\n', '"', '\'']);
        if let Some(id) = target.strip_prefix('#').filter(|id| !id.is_empty()) {
            out.push(id.to_string());
        }
    }
}

fn collect_lint_resource_errors(doc: &Document<'_>) -> Vec<(String, usize)> {
    let mut seen_ids: HashSet<&str> = HashSet::new();
    let mut references: Vec<(String, String, usize)> = Vec::new();
    let mut tmp_refs: Vec<String> = Vec::new();
    let mut errors: Vec<(String, usize)> = Vec::new();

    for node in doc.descendants().filter(Node::is_element) {
        let tag = node.tag_name().name();
        if tag == "style" {
            let css: String = node.children().filter_map(|child| child.text()).collect();
            let line = line_at(doc.input_text(), node.range().start);
            let message =
                if node.children().any(|child| child.is_element()) || css.contains(['<', '&']) {
                    "unsafe SVG content in element <style>"
                } else if has_external_resources(&css) {
                    "external SVG stylesheet resources are not allowed in element <style>"
                } else {
                    ""
                };
            if !message.is_empty() {
                errors.push((message.to_string(), line));
            } else {
                tmp_refs.clear();
                collect_url_fragment_refs(&css, &mut tmp_refs);
                for id in tmp_refs.drain(..) {
                    references.push(("<style>".to_string(), id, line));
                }
            }
        }
        for attr in node.attributes() {
            let name = attr.name();
            let value = attr.value();
            let attr_line = line_at(doc.input_text(), attr.range().start);
            if name == "id" {
                if value.is_empty() || !seen_ids.insert(value) {
                    errors.push((format!("duplicate or empty SVG id \"{value}\""), attr_line));
                }
                continue;
            }
            if matches!(name, "aria-label" | "lang" | "space" | "dx" | "dy") {
                continue;
            }
            if matches!(name, "aria-labelledby" | "aria-describedby") {
                for id in value.split_whitespace() {
                    references.push((
                        format!("attribute \"{name}\" on <{tag}>"),
                        id.to_string(),
                        attr_line,
                    ));
                }
                continue;
            }
            if name == "href" {
                if let Some(id) = value.strip_prefix('#').filter(|id| !id.is_empty()) {
                    references.push((
                        format!("attribute \"href\" on <{tag}>"),
                        id.to_string(),
                        attr_line,
                    ));
                } else {
                    let allowed = match tag {
                        "a" => is_safe_https_anchor_url(value),
                        "image" => is_safe_data_image(value),
                        _ => false,
                    };
                    if !allowed {
                        let message = format!(
                            "external SVG resources are not allowed in attribute \"{name}\" on <{tag}>"
                        );
                        errors.push((message, attr_line));
                    }
                }
                continue;
            }
            if has_external_resources(value) {
                let message = format!(
                    "external SVG resources are not allowed in attribute \"{name}\" on <{tag}>"
                );
                errors.push((message, attr_line));
                continue;
            }
            tmp_refs.clear();
            collect_url_fragment_refs(value, &mut tmp_refs);
            for id in tmp_refs.drain(..) {
                references.push((format!("attribute \"{name}\" on <{tag}>"), id, attr_line));
            }
        }
    }

    for (place, target_id, line) in references {
        if !seen_ids.contains(target_id.as_str()) {
            errors.push((
                format!("unresolved SVG reference \"#{target_id}\" in {place}"),
                line,
            ));
        }
    }
    errors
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

/// Validate SVG XML well-formedness, hosted appearance allowlist parity, resource safety,
/// and root `viewBox`, returning the first error when invalid.
pub fn validate_svg_xml(source: &str) -> Result<Option<String>, (&'static str, String)> {
    validate_svg_xml_all(source).map_err(|mut errs| {
        let (part, message, _) = errs.remove(0);
        (part, message)
    })
}

/// Validate SVG XML well-formedness, hosted appearance allowlist parity, resource safety,
/// and root `viewBox`, collecting every error in the drawing at once.
pub fn validate_svg_xml_all(
    source: &str,
) -> Result<Option<String>, Vec<(&'static str, String, usize)>> {
    let mut errors: Vec<(&'static str, String, usize)> = collect_declaration_errors(source)
        .into_iter()
        .map(|err| ("drawing", err.message, err.line))
        .collect();

    let doc = match Document::parse_with_options(
        source,
        ParsingOptions {
            allow_dtd: false,
            nodes_limit: 50_000,
        },
    ) {
        Ok(doc) => doc,
        Err(e) => {
            if errors.is_empty() {
                let msg = match e {
                    roxmltree::Error::UnexpectedCloseTag(..) => "malformed XML closing tag",
                    _ => "malformed SVG",
                };
                errors.push(("drawing", msg.to_string(), e.pos().row as usize));
            }
            return Err(errors);
        }
    };

    let root_elem = doc.root_element();
    let mut vb: Option<String> = None;
    if root_elem.tag_name().name() != "svg" {
        errors.push(("drawing", "expected one SVG root".to_string(), 1));
    } else {
        for err in collect_element_errors(&doc) {
            errors.push(("drawing", err.message, err.line));
        }
        for (message, line) in collect_lint_resource_errors(&doc) {
            errors.push(("drawing", message, line));
        }
        let root_line = doc.text_pos_at(root_elem.range().start).row as usize;
        vb = root_elem.attribute("viewBox").map(str::to_string);
        match vb.as_deref() {
            None => errors.push(("viewBox", "missing SVG viewBox".to_string(), root_line)),
            Some(raw_vb) => {
                if let Err(e) = validate_svg_view_box(raw_vb) {
                    errors.push(("viewBox", e, root_line));
                }
            }
        }
    }

    if !errors.is_empty() {
        let mut deduped: Vec<(&'static str, String, usize)> = Vec::with_capacity(errors.len());
        let mut seen: HashSet<(&'static str, String, usize)> = HashSet::new();
        for item in errors {
            if seen.insert(item.clone()) {
                deduped.push(item);
            }
        }
        deduped.sort_by_key(|(_, _, line)| *line);
        return Err(deduped);
    }
    Ok(vb)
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

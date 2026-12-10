use super::svg_appearance::{line_at, validate_declarations, validate_elements};
use pdd_core::workspace::{load_workspace_policy, WorkspacePolicy};
use regex::Regex;
use roxmltree::{Document, Node, ParsingOptions};
use std::fs;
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

fn validate_lint_resources(doc: &Document<'_>) -> Result<(), (String, usize)> {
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
/// and root `viewBox`.
pub fn validate_svg_xml(source: &str) -> Result<Option<String>, (&'static str, String)> {
    validate_svg_xml_with_location(source).map_err(|(part, message, _)| (part, message))
}

pub(super) fn validate_svg_xml_with_location(
    source: &str,
) -> Result<Option<String>, (&'static str, String, usize)> {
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

pub fn classify_svg_error_code(part: &str, message: &str) -> &'static str {
    if part == "viewBox" {
        return "svg-invalid-viewbox";
    }
    if message.contains("unsafe SVG") || message.contains("external SVG") {
        return "svg-unsafe-content";
    }
    "svg-invalid-xml"
}

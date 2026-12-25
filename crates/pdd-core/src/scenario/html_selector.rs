// Prompt: prompts/cli/scenario-compile.prompt.md

use super::exact_json::{from_serde_value, ExactJson, ExactObj};
use regex::Regex;
use serde_json::Value;
use std::sync::OnceLock;

const MAX_HTML_ATTRIBUTES: usize = 64;

/// Validate a selector read from an expanded scenario check.
pub fn validate_html_selector(selector: &Value) -> Result<(), String> {
    parse_html_selector(&from_serde_value(selector)).map(|_| ())
}

/// Extract the element `id` from a compiled HTML selector object or selector string using
/// the canonical single-element selector parser (handling `.class`, `[id=...]`, and non-letter IDs).
pub fn extract_html_selector_id(selector: &Value) -> Option<String> {
    let parsed = parse_html_selector(&from_serde_value(selector)).ok()?;
    parsed
        .as_object()?
        .get("attributes")?
        .as_object()?
        .get("id")?
        .as_str()
        .map(str::to_string)
}

pub(super) fn parse_html_selector(spec: &ExactJson) -> Result<ExactJson, String> {
    static TAG_OBJ_RE: OnceLock<Regex> = OnceLock::new();
    static TAG_STR_RE: OnceLock<Regex> = OnceLock::new();
    static ID_RE: OnceLock<Regex> = OnceLock::new();
    static CLS_RE: OnceLock<Regex> = OnceLock::new();
    static ATTR_RE: OnceLock<Regex> = OnceLock::new();

    if let Some(obj) = spec.as_object() {
        let name = TAG_OBJ_RE.get_or_init(|| Regex::new(r"^[a-z][a-z0-9:_-]*$").expect("valid"));
        static ATTRIBUTE_NAME: OnceLock<Regex> = OnceLock::new();
        let attribute = ATTRIBUTE_NAME
            .get_or_init(|| Regex::new(r"^[A-Za-z_:][A-Za-z0-9_.:-]*$").expect("valid"));
        let valid_tag = obj
            .get("tag")
            .and_then(ExactJson::as_str)
            .is_some_and(|t| name.is_match(t));
        let valid_attributes = obj.get("attributes").is_none_or(|attrs| {
            attrs.as_object().is_some_and(|attrs| {
                attrs.len() <= MAX_HTML_ATTRIBUTES
                    && attrs
                        .iter()
                        .all(|(key, value)| attribute.is_match(key) && value.as_str().is_some())
            })
        });
        if !valid_tag || !valid_attributes || obj.keys().any(|k| k != "tag" && k != "attributes") {
            return Err(format!("An HTML selector object needs a lowercase string tag and may include up to {MAX_HTML_ATTRIBUTES} attributes with valid names and string values."));
        }
        return Ok(spec.clone());
    }
    let Some(raw_str) = spec.as_str().filter(|text| !text.trim().is_empty()) else {
        return Err("HTML selector must be a tag string (such as \"button\" or \"button#start\") or selector object.".into());
    };
    let mut rest = raw_str.trim();
    let tag_re = TAG_STR_RE.get_or_init(|| Regex::new(r"^([a-zA-Z][a-zA-Z0-9-]*)").expect("valid"));
    let Some(tag_cap) = tag_re.captures(rest) else {
        let example = if raw_str.starts_with('#') {
            format!("button{raw_str}")
        } else {
            "button#id".to_string()
        };
        return Err(format!(
            "HTML selector \"{raw_str}\" needs a tag name, such as \"{example}\"."
        ));
    };
    let tag = tag_cap[1].to_ascii_lowercase();
    rest = &rest[tag_cap[0].len()..];

    let id_re = ID_RE.get_or_init(|| Regex::new(r"^#([A-Za-z0-9_:-]+)").expect("valid"));
    let cls_re = CLS_RE.get_or_init(|| Regex::new(r"^\.([A-Za-z0-9_:-]+)").expect("valid"));
    let attr_re = ATTR_RE.get_or_init(|| {
        Regex::new(r#"^\[([a-zA-Z_:][a-zA-Z0-9_.:-]*)=("([^"]*)"|'([^']*)'|([^\]]*))\]"#)
            .expect("valid")
    });

    let mut attrs = ExactObj::new();
    while !rest.is_empty() {
        if rest.starts_with('#') {
            let Some(cap) = id_re.captures(rest) else {
                return Err(format!("Invalid #id in HTML selector \"{raw_str}\"."));
            };
            attrs.insert("id".to_string(), ExactJson::Str(cap[1].to_string()));
            rest = &rest[cap[0].len()..];
            continue;
        }
        if rest.starts_with('.') {
            let Some(cap) = cls_re.captures(rest) else {
                return Err(format!("Invalid .class in HTML selector \"{raw_str}\"."));
            };
            let next_cls = match attrs.get("class").and_then(ExactJson::as_str) {
                Some(prev) => format!("{prev} {}", &cap[1]),
                None => cap[1].to_string(),
            };
            attrs.insert("class".to_string(), ExactJson::Str(next_cls));
            rest = &rest[cap[0].len()..];
            continue;
        }
        if rest.starts_with('[') {
            let Some(cap) = attr_re.captures(rest) else {
                return Err(format!(
                    "Invalid [attr=value] in HTML selector \"{raw_str}\"."
                ));
            };
            let val = cap
                .get(3)
                .or_else(|| cap.get(4))
                .or_else(|| cap.get(5))
                .map(|m| m.as_str())
                .unwrap_or("");
            attrs.insert(cap[1].to_string(), ExactJson::Str(val.to_string()));
            rest = &rest[cap[0].len()..];
            continue;
        }
        return Err(format!(
                "Unsupported HTML selector syntax \"{rest}\" in \"{raw_str}\". Selectors match one element only (tag, tag#id, or tag[attr=val] — no CSS combinators like >, spaces, or :not(); use html_attr for multi-class elements)."
            ));
    }

    let mut out = ExactObj::new();
    out.insert("tag".to_string(), ExactJson::Str(tag));
    if !attrs.is_empty() {
        out.insert("attributes".to_string(), ExactJson::Object(attrs));
    }
    Ok(ExactJson::Object(out))
}

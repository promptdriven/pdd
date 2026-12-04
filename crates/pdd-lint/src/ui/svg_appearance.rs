// Prompt: prompts/cli/svg-layout.prompt.md

use regex::Regex;
use roxmltree::Document;
use serde::Deserialize;
use std::collections::HashSet;
use std::sync::{LazyLock, OnceLock};

const SVG_NS: &str = "http://www.w3.org/2000/svg";
const XML_NS: &str = "http://www.w3.org/XML/1998/namespace";
const XLINK_NS: &str = "http://www.w3.org/1999/xlink";

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct AppearanceRules {
    elements: HashSet<String>,
    attributes: HashSet<String>,
    inline_style: HashSet<String>,
    function_attributes: HashSet<String>,
    functions: HashSet<String>,
    text_decoration: HashSet<String>,
}

static RULES: LazyLock<AppearanceRules> = LazyLock::new(|| {
    serde_json::from_str(include_str!(
        "../../../../src/core/ui/svg-appearance-rules.json"
    ))
    .expect("valid SVG appearance rules")
});

pub(super) struct AppearanceError {
    pub line: usize,
    pub message: String,
}

pub(super) fn line_at(source: &str, offset: usize) -> usize {
    static LINE_BREAK: OnceLock<Regex> = OnceLock::new();
    1 + LINE_BREAK
        .get_or_init(|| Regex::new(r"\r\n|[\r\n]").unwrap())
        .find_iter(&source[..offset])
        .count()
}

pub(super) fn validate_declarations(source: &str) -> Result<(), AppearanceError> {
    static XML_DECLARATION: OnceLock<Regex> = OnceLock::new();
    static REFUSED: OnceLock<Regex> = OnceLock::new();
    let start = XML_DECLARATION
        .get_or_init(|| Regex::new(r"(?s)\A\u{feff}?<\?xml\s.*?\?>").unwrap())
        .find(source)
        .map_or(0, |declaration| declaration.end());
    if let Some(found) = REFUSED
        .get_or_init(|| Regex::new(r"(?i)<!\s*(DOCTYPE|ENTITY)|<\?([^\s?]*)").unwrap())
        .captures(&source[start..])
    {
        let offset = start + found.get(0).unwrap().start();
        let name = if let Some(declaration) = found.get(1) {
            declaration.as_str().to_ascii_uppercase()
        } else {
            let target = &found[2];
            if target.is_empty() { "<?" } else { target }.to_string()
        };
        return Err(AppearanceError {
            line: line_at(source, offset),
            message: format!("unsafe SVG declaration {name}"),
        });
    }
    Ok(())
}

fn valid_decoration(value: &str) -> bool {
    let value = value.to_ascii_lowercase();
    let mut tokens = value.split_whitespace();
    match tokens.next() {
        None => false,
        Some("none") => tokens.next().is_none(),
        Some(first) => {
            RULES.text_decoration.contains(first)
                && tokens.all(|token| RULES.text_decoration.contains(token))
        }
    }
}

fn valid_attribute(tag: &str, name: &str, namespace: Option<&str>, value: &str) -> bool {
    static LANGUAGE: OnceLock<Regex> = OnceLock::new();
    static OFFSET: OnceLock<Regex> = OnceLock::new();
    static REFUSED_VALUE: OnceLock<Regex> = OnceLock::new();
    static FUNCTION: OnceLock<Regex> = OnceLock::new();

    if namespace == Some(XML_NS) {
        return match name {
            "space" => matches!(value, "default" | "preserve"),
            "lang" => {
                value.is_empty()
                    || LANGUAGE
                        .get_or_init(|| {
                            Regex::new(r"\A[A-Za-z]{1,8}(?:-[A-Za-z0-9]{1,8})*\z").unwrap()
                        })
                        .is_match(value)
            }
            _ => false,
        };
    }
    if namespace.is_some() && !(namespace == Some(XLINK_NS) && name == "href") {
        return false;
    }
    if matches!(name, "dx" | "dy") {
        let value = value.trim();
        let offset = value.strip_suffix("px").unwrap_or(value);
        return tag == "tspan"
            && OFFSET
                .get_or_init(|| {
                    Regex::new(r"\A[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?\z")
                        .unwrap()
                })
                .is_match(offset)
            && offset.parse::<f64>().is_ok_and(f64::is_finite);
    }
    if !RULES.attributes.contains(name) {
        return false;
    }
    if name == "aria-label" {
        return true;
    }
    if (name == "data-scope" && value != "context-only")
        || (name == "text-decoration" && !valid_decoration(value))
        || REFUSED_VALUE
            .get_or_init(|| {
                Regex::new(r"(?i)@import|expression\s*\(|-moz-binding|behavior\s*:|\\|/\*|\*/|\b(?:var|env|attr|paint)\s*\(").unwrap()
            })
            .is_match(value)
    {
        return false;
    }
    if RULES.function_attributes.contains(name)
        && FUNCTION
            .get_or_init(|| Regex::new(r"([a-zA-Z_-][a-zA-Z0-9_-]*)\s*\(").unwrap())
            .captures_iter(value)
            .any(|function| !RULES.functions.contains(&function[1].to_ascii_lowercase()))
    {
        return false;
    }
    if name != "style" {
        return true;
    }
    !value.contains(['@', '<', '>'])
        && value
            .split(';')
            .filter(|declaration| !declaration.trim().is_empty())
            .all(|declaration| {
                declaration
                    .split_once(':')
                    .is_some_and(|(property, value)| {
                        let property = property.trim().to_ascii_lowercase();
                        RULES.inline_style.contains(&property)
                            && (property != "text-decoration" || valid_decoration(value))
                    })
            })
}

pub(super) fn validate_elements(doc: &Document<'_>) -> Result<(), AppearanceError> {
    for node in doc.descendants().filter(|node| node.is_element()) {
        let tag = node.tag_name();
        let name = tag.name();
        if tag.namespace() != Some(SVG_NS) || !RULES.elements.contains(name) {
            return Err(AppearanceError {
                line: line_at(doc.input_text(), node.range().start),
                message: format!("unsafe SVG content: element <{name}>"),
            });
        }
        for attr in node.attributes() {
            if !valid_attribute(name, attr.name(), attr.namespace(), attr.value()) {
                return Err(AppearanceError {
                    line: line_at(doc.input_text(), attr.range().start),
                    message: format!(
                        "unsafe SVG content: attribute \"{}\" on <{name}>",
                        attr.name()
                    ),
                });
            }
        }
    }
    Ok(())
}

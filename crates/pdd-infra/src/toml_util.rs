use regex::Regex;
use serde_json::{Map, Number, Value};
use std::sync::OnceLock;

/// Parse a TOML document into a `serde_json::Value` tree.
pub fn parse_toml_to_json(raw: &str) -> Result<Value, String> {
    let parsed: toml::Value = toml::from_str(raw).map_err(|e| e.to_string())?;
    Ok(toml_to_json(parsed))
}

fn toml_to_json(value: toml::Value) -> Value {
    match value {
        toml::Value::String(s) => Value::String(s),
        toml::Value::Integer(n) => Value::Number(Number::from(n)),
        toml::Value::Float(f) => Number::from_f64(f)
            .map(Value::Number)
            .unwrap_or(Value::Null),
        toml::Value::Boolean(b) => Value::Bool(b),
        toml::Value::Datetime(dt) => Value::String(dt.to_string()),
        toml::Value::Array(items) => Value::Array(items.into_iter().map(toml_to_json).collect()),
        toml::Value::Table(table) => {
            let mut map = Map::new();
            for (k, v) in table {
                map.insert(k, toml_to_json(v));
            }
            Value::Object(map)
        }
    }
}

/// Replace an existing `[mcp_servers.pdd]` section in a TOML file while preserving
/// unrelated extra keys inside that table and surrounding document formatting.
pub fn replace_toml_pdd_section(before: &str, wanted_block: &str) -> Option<String> {
    static SECTION_RE: OnceLock<Regex> = OnceLock::new();
    static ANY_HEADER_RE: OnceLock<Regex> = OnceLock::new();
    static OWNED_KEY_RE: OnceLock<Regex> = OnceLock::new();

    let section_re = SECTION_RE
        .get_or_init(|| Regex::new(r"^\s*\[mcp_servers\.pdd\]\s*(?:#.*)?$").expect("regex"));
    let any_header_re = ANY_HEADER_RE.get_or_init(|| Regex::new(r"^\s*\[").expect("regex"));
    let owned_key_re = OWNED_KEY_RE.get_or_init(|| {
        Regex::new(r"^\s*(?:command|args|default_tools_approval_mode|tool_timeout_sec)\s*=")
            .expect("regex")
    });

    let lines: Vec<&str> = before
        .split('\n')
        .map(|l| l.trim_end_matches('\r'))
        .collect();
    let start = lines.iter().position(|line| section_re.is_match(line))?;
    let mut end = lines.len();
    for (idx, line) in lines.iter().enumerate().skip(start + 1) {
        if any_header_re.is_match(line) {
            end = idx;
            break;
        }
    }

    let before_part = &lines[..start];
    let after_part = &lines[end..];
    let preserved_extras: Vec<&str> = lines[start + 1..end]
        .iter()
        .copied()
        .filter(|line| !line.trim().is_empty() && !owned_key_re.is_match(line))
        .collect();

    let mut merged: Vec<&str> = Vec::new();
    merged.extend_from_slice(before_part);
    for l in wanted_block.trim_end().split('\n') {
        merged.push(l);
    }
    merged.extend(preserved_extras);
    if !after_part.is_empty() && !after_part[0].is_empty() {
        merged.push("");
    }
    merged.extend_from_slice(after_part);

    let mut joined = merged.join("\n");
    if !joined.ends_with('\n') {
        joined.push('\n');
    }
    Some(joined)
}

/// Remove a `[mcp_servers.pdd]` section from a TOML file while preserving all
/// surrounding sections and formatting.
pub fn remove_toml_pdd_section(before: &str) -> Option<String> {
    static SECTION_RE: OnceLock<Regex> = OnceLock::new();
    static ANY_HEADER_RE: OnceLock<Regex> = OnceLock::new();

    let section_re = SECTION_RE
        .get_or_init(|| Regex::new(r"^\s*\[mcp_servers\.pdd\]\s*(?:#.*)?$").expect("regex"));
    let any_header_re = ANY_HEADER_RE.get_or_init(|| Regex::new(r"^\s*\[").expect("regex"));

    let lines: Vec<&str> = before
        .split('\n')
        .map(|l| l.trim_end_matches('\r'))
        .collect();
    let start = lines.iter().position(|line| section_re.is_match(line))?;
    let mut end = lines.len();
    for (idx, line) in lines.iter().enumerate().skip(start + 1) {
        if any_header_re.is_match(line) {
            end = idx;
            break;
        }
    }

    let mut before_part = lines[..start].to_vec();
    while before_part.last().is_some_and(|l| l.trim().is_empty()) {
        before_part.pop();
    }
    let after_part = &lines[end..];
    let mut merged: Vec<&str> = Vec::new();
    merged.extend(before_part);
    if !merged.is_empty() && !after_part.is_empty() && !after_part[0].trim().is_empty() {
        merged.push("");
    }
    merged.extend_from_slice(after_part);
    while merged.last().is_some_and(|l| l.trim().is_empty()) {
        merged.pop();
    }
    if merged.is_empty() {
        Some(String::new())
    } else {
        Some(format!("{}\n", merged.join("\n")))
    }
}

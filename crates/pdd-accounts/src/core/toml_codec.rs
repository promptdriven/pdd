// Prompt: prompts/cli/login-pool.prompt.md

//! TOML codec and Codex gateway-config stripping helpers matching `src/accounts/toml-codec.mjs`.

use super::types::CloudAccountsError;
use pdd_infra::toml_util::parse_toml_to_json;
use regex::Regex;
use serde_json::{Map, Value};
use std::fs;
use std::path::Path;
use std::sync::OnceLock;

pub const CODEX_GATEWAY_PROVIDER_ID: &str = "pdd_codex_gateway";

const INLINE_TOML_TABLE_KEYS: &[&str] = &["http_headers", "env_http_headers", "filters", "set"];

/// Format a TOML basic string (JSON escapes plus DEL `\x7f` -> `\u007f`).
pub fn toml_string(value: &str) -> String {
    serde_json::to_string(value)
        .unwrap_or_else(|_| "\"\"".to_string())
        .replace('\x7f', "\\u007f")
}

pub fn parse_toml_text(raw: &str) -> Result<Value, CloudAccountsError> {
    parse_toml_to_json(raw).map_err(|err| {
        CloudAccountsError::new(
            format!("Failed to parse TOML: {err}"),
            "invalid_codex_config",
        )
    })
}

pub fn is_toml_table(value: &Value) -> bool {
    value.is_object()
}

pub fn format_toml_key(key: &str) -> String {
    static BARE_KEY_RE: OnceLock<Regex> = OnceLock::new();
    let re = BARE_KEY_RE.get_or_init(|| Regex::new(r"^[A-Za-z0-9_-]+$").expect("valid regex"));
    if re.is_match(key) {
        key.to_string()
    } else {
        toml_string(key)
    }
}

pub fn format_toml_value(value: &Value) -> String {
    match value {
        Value::String(s) => toml_string(s),
        Value::Bool(b) => if *b { "true" } else { "false" }.to_string(),
        Value::Number(n) => n.to_string(),
        Value::Array(items) => {
            let rendered: Vec<String> = items.iter().map(format_toml_value).collect();
            format!("[{}]", rendered.join(", "))
        }
        Value::Object(map) => {
            let pairs: Vec<String> = map
                .iter()
                .filter(|(_, v)| !v.is_null())
                .map(|(k, v)| format!("{} = {}", format_toml_key(k), format_toml_value(v)))
                .collect();
            if pairs.is_empty() {
                "{}".to_string()
            } else {
                format!("{{ {} }}", pairs.join(", "))
            }
        }
        Value::Null => toml_string("null"),
    }
}

fn is_inline_leaf_map(key: &str, value: &Value, depth: usize) -> bool {
    if depth < 1 || !INLINE_TOML_TABLE_KEYS.contains(&key) {
        return false;
    }
    let Some(map) = value.as_object() else {
        return false;
    };
    map.values()
        .all(|v| v.is_null() || (!v.is_object() && !v.is_array()))
}

pub fn parse_codex_toml_quiet(text: Option<&str>) -> Option<Map<String, Value>> {
    let raw = text?.trim();
    if raw.is_empty() {
        return None;
    }
    parse_toml_text(raw).ok()?.as_object().cloned()
}

pub fn read_codex_toml_quiet(file_path: &Path) -> Option<Map<String, Value>> {
    let raw = fs::read_to_string(file_path).ok()?;
    parse_codex_toml_quiet(Some(&raw))
}

#[derive(Debug, Clone)]
pub struct CodexTomlDoc {
    exists: bool,
    data: Map<String, Value>,
}

impl CodexTomlDoc {
    pub fn exists(&self) -> bool {
        self.exists
    }

    pub fn data(&self) -> &Map<String, Value> {
        &self.data
    }

    pub fn into_data(self) -> Map<String, Value> {
        self.data
    }
}

pub fn read_codex_toml_object(
    config_path: &Path,
    strict: bool,
) -> Result<CodexTomlDoc, CloudAccountsError> {
    let raw = match fs::read_to_string(config_path) {
        Ok(text) => text,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound || !strict => {
            return Ok(CodexTomlDoc {
                exists: false,
                data: Map::new(),
            });
        }
        Err(err) => {
            return Err(CloudAccountsError::new(
                format!("Failed to read {}: {err}", config_path.display()),
                "invalid_codex_config",
            ));
        }
    };
    match parse_toml_text(&raw) {
        Ok(Value::Object(map)) => Ok(CodexTomlDoc {
            exists: true,
            data: map,
        }),
        Ok(_) => Ok(CodexTomlDoc {
            exists: true,
            data: Map::new(),
        }),
        Err(_) if !strict => Ok(CodexTomlDoc {
            exists: true,
            data: Map::new(),
        }),
        Err(_) => Err(CloudAccountsError::new(
            format!(
                "{} contains malformed TOML; fix it before updating Codex Cloud accounts.",
                config_path.display()
            ),
            "invalid_codex_config",
        )),
    }
}

fn visit_toml_table(table: &Map<String, Value>, path: &[String], blocks: &mut Vec<String>) {
    let mut scalars: Vec<(&str, &Value)> = Vec::new();
    let mut subtables: Vec<(&str, &Map<String, Value>)> = Vec::new();
    let mut table_arrays: Vec<(&str, &Vec<Value>)> = Vec::new();

    for (key, val) in table {
        if val.is_null() {
            continue;
        }
        if let Some(arr) = val.as_array() {
            if !arr.is_empty() && arr.iter().all(Value::is_object) {
                table_arrays.push((key, arr));
                continue;
            }
        }
        if let Some(obj) = val.as_object() {
            if !is_inline_leaf_map(key, val, path.len()) {
                subtables.push((key, obj));
                continue;
            }
        }
        scalars.push((key, val));
    }

    if path.is_empty() {
        if !scalars.is_empty() {
            let lines: Vec<String> = scalars
                .iter()
                .map(|(k, v)| format!("{} = {}", format_toml_key(k), format_toml_value(v)))
                .collect();
            blocks.push(lines.join("\n"));
        }
    } else if !scalars.is_empty() || (subtables.is_empty() && table_arrays.is_empty()) {
        let header = format!(
            "[{}]",
            path.iter()
                .map(|p| format_toml_key(p))
                .collect::<Vec<_>>()
                .join(".")
        );
        let mut lines = vec![header];
        for (k, v) in &scalars {
            lines.push(format!("{} = {}", format_toml_key(k), format_toml_value(v)));
        }
        blocks.push(lines.join("\n"));
    }

    for (key, sub) in subtables {
        let mut next_path = path.to_vec();
        next_path.push(key.to_string());
        visit_toml_table(sub, &next_path, blocks);
    }

    for (key, list) in table_arrays {
        let mut arr_path = path.to_vec();
        arr_path.push(key.to_string());
        let header = format!(
            "[[{}]]",
            arr_path
                .iter()
                .map(|p| format_toml_key(p))
                .collect::<Vec<_>>()
                .join(".")
        );
        for item in list {
            let Some(item_obj) = item.as_object() else {
                continue;
            };
            let mut item_scalars = Vec::new();
            let mut item_subs = Vec::new();
            for (ik, iv) in item_obj {
                if iv.is_null() {
                    continue;
                }
                if let Some(sub) = iv.as_object() {
                    if !is_inline_leaf_map(ik, iv, arr_path.len()) {
                        item_subs.push((ik.as_str(), sub));
                        continue;
                    }
                }
                item_scalars.push((ik.as_str(), iv));
            }
            let mut lines = vec![header.clone()];
            for (k, v) in item_scalars {
                lines.push(format!("{} = {}", format_toml_key(k), format_toml_value(v)));
            }
            blocks.push(lines.join("\n"));
            for (sk, sv) in item_subs {
                let mut sub_path = arr_path.clone();
                sub_path.push(sk.to_string());
                visit_toml_table(sv, &sub_path, blocks);
            }
        }
    }
}

pub fn serialize_toml_config(
    root: &Map<String, Value>,
    file_label: &str,
) -> Result<String, CloudAccountsError> {
    let mut blocks = Vec::new();
    visit_toml_table(root, &[], &mut blocks);
    let text = if blocks.is_empty() {
        String::new()
    } else {
        format!("{}\n", blocks.join("\n\n"))
    };
    if parse_toml_text(&text).is_err() {
        return Err(CloudAccountsError::new(
            format!("Failed to serialize valid TOML for {file_label}."),
            "invalid_codex_config",
        ));
    }
    Ok(text)
}

pub fn is_managed_codex_gateway_url(value: Option<&Value>) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    let Some(s) = value.and_then(Value::as_str) else {
        return false;
    };
    let re = RE.get_or_init(|| {
        Regex::new(r"(?i)/v1/(?:accounts/)?codex-gateway(?:/|$)").expect("valid regex")
    });
    re.is_match(s.trim())
}

#[derive(Debug, Clone)]
pub struct StripGatewayOutcome {
    changed: bool,
    next_data: Map<String, Value>,
}

impl StripGatewayOutcome {
    pub fn changed(&self) -> bool {
        self.changed
    }

    pub fn next_data(&self) -> &Map<String, Value> {
        &self.next_data
    }

    pub fn into_next_data(self) -> Map<String, Value> {
        self.next_data
    }
}

pub fn strip_gateway_from_toml_object(
    config_data: &Map<String, Value>,
    previous_model_provider: Option<&str>,
) -> StripGatewayOutcome {
    let has_gateway_section = config_data
        .get("model_providers")
        .and_then(Value::as_object)
        .is_some_and(|p| p.contains_key(CODEX_GATEWAY_PROVIDER_ID));
    let has_gateway_provider = config_data.get("model_provider").and_then(Value::as_str)
        == Some(CODEX_GATEWAY_PROVIDER_ID);
    let has_gateway_openai_base_url =
        is_managed_codex_gateway_url(config_data.get("openai_base_url"));
    let has_gateway_chatgpt_base_url =
        is_managed_codex_gateway_url(config_data.get("chatgpt_base_url"));
    let was_gateway_managed = has_gateway_section
        || has_gateway_provider
        || has_gateway_openai_base_url
        || has_gateway_chatgpt_base_url;

    let mut next_data = config_data.clone();
    if let Some(Value::Object(mut providers)) = next_data.remove("model_providers") {
        providers.remove(CODEX_GATEWAY_PROVIDER_ID);
        if !providers.is_empty() {
            next_data.insert("model_providers".to_string(), Value::Object(providers));
        }
    }
    if has_gateway_openai_base_url {
        next_data.remove("openai_base_url");
    }
    if has_gateway_chatgpt_base_url {
        next_data.remove("chatgpt_base_url");
    }
    let prior_provider = previous_model_provider
        .map(str::trim)
        .filter(|s| !s.is_empty() && *s != CODEX_GATEWAY_PROVIDER_ID);

    if next_data.get("model_provider").and_then(Value::as_str) == Some(CODEX_GATEWAY_PROVIDER_ID) {
        if let Some(prior) = prior_provider {
            next_data.insert(
                "model_provider".to_string(),
                Value::String(prior.to_string()),
            );
        } else {
            next_data.remove("model_provider");
        }
    } else if was_gateway_managed && !next_data.contains_key("model_provider") {
        if let Some(prior) = prior_provider {
            next_data.insert(
                "model_provider".to_string(),
                Value::String(prior.to_string()),
            );
        }
    }
    StripGatewayOutcome {
        changed: was_gateway_managed,
        next_data,
    }
}

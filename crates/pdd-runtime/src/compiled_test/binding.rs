// Prompt: prompts/cli/code-binding.prompt.md

//! Pure-Rust port of `src/core/code-binding.mjs` (`#3650`, `#3651`):
//! Unified `pdd.json` `code.targets` / `code.entries` / `code.commands` and interface
//! `entry.implementation` resolution (`cli`, `http`, `mcp`, `door`), with `shell: false`
//! command spec validation and glob specificity matching.

use pdd_infra::fs_safe::{read_regular_bytes, ReadStatus, DEFAULT_MAX_FILE_BYTES};
use regex::Regex;
use serde_json::{Map, Value};
use std::collections::{BTreeMap, HashSet};
use std::path::Path;
use url::Url;

pub const SUPPORTED_TARGET_KINDS: &[&str] = &["cli", "http", "mcp", "door"];
pub const SUPPORTED_PORT_MODES: &[&str] = &["sim", "real"];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CodeBinding {
    pub kind: String,
    pub command: Option<Vec<String>>,
    pub url: Option<String>,
    pub ready: Option<String>,
    pub ready_timeout_ms: Option<u64>,
    pub headers: BTreeMap<String, String>,
    pub tool: Option<String>,
    pub env: BTreeMap<String, String>,
    pub ports: Option<String>,
    pub timeout_ms: Option<u64>,
}

#[derive(Debug, Clone, Default)]
pub struct CodeConfig {
    pub present: bool,
    pub valid: bool,
    pub targets: Map<String, Value>,
    pub entries: Map<String, Value>,
    pub commands: Map<String, Value>,
    pub error: Option<String>,
}

#[derive(Debug, Clone)]
pub struct ResolvedCodeBinding {
    pub binding: Option<CodeBinding>,
    pub source: Option<&'static str>,
    pub error: Option<String>,
}

fn has_control_chars(text: &str, allow_tab: bool) -> bool {
    text.chars().any(|ch| {
        let code = ch as u32;
        if allow_tab && code == 0x09 {
            return false;
        }
        code < 0x20 || code == 0x7f
    })
}

fn strip_port_placeholders(s: &str) -> String {
    s.replace("{port}", "").replace("{PORT}", "")
}

pub fn validate_command_spec(
    command: &Value,
    allow_port_placeholder: bool,
) -> Result<Vec<String>, String> {
    if let Some(raw) = command.as_str() {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            return Err("Command must be a non-empty string or argv array.".to_string());
        }
        if has_control_chars(raw, true) {
            return Err("Command contains disallowed control or newline characters.".to_string());
        }
        let scrubbed = if allow_port_placeholder {
            strip_port_placeholders(trimmed)
        } else {
            trimmed.to_string()
        };
        if scrubbed.chars().any(|c| {
            matches!(
                c,
                ';' | '|'
                    | '&'
                    | '<'
                    | '>'
                    | '`'
                    | '$'
                    | '\\'
                    | '\''
                    | '"'
                    | '('
                    | ')'
                    | '{'
                    | '}'
                    | '*'
                    | '?'
                    | '['
                    | ']'
            )
        }) {
            return Err("Command contains disallowed shell metacharacters or quotes.".to_string());
        }
        return Ok(trimmed.split_whitespace().map(String::from).collect());
    }

    if let Some(arr) = command.as_array() {
        if arr.is_empty() {
            return Err("Command argv array must not be empty.".to_string());
        }
        let mut words = Vec::with_capacity(arr.len());
        for part in arr {
            let Some(s) = part.as_str().filter(|s| !s.is_empty()) else {
                return Err("Command argv entries must be non-empty strings.".to_string());
            };
            if has_control_chars(s, false) {
                return Err(
                    "Command argv contains disallowed control, NUL, or newline characters."
                        .to_string(),
                );
            }
            if s.chars()
                .any(|c| matches!(c, ';' | '|' | '&' | '<' | '>' | '`' | '$'))
            {
                return Err("Command argv contains disallowed shell metacharacters.".to_string());
            }
            let scrubbed = if allow_port_placeholder {
                strip_port_placeholders(s)
            } else {
                s.to_string()
            };
            if scrubbed.contains('{') || scrubbed.contains('}') {
                return Err("Command argv contains unsupported brace placeholders.".to_string());
            }
            words.push(s.to_string());
        }
        return Ok(words);
    }

    Err("Command must be a string or non-empty argv array.".to_string())
}

pub fn validate_target_url(raw_url: &str) -> Result<String, String> {
    if raw_url.trim().is_empty()
        || raw_url.chars().any(char::is_whitespace)
        || has_control_chars(raw_url, false)
    {
        return Err(
            "HTTP target url must be a valid http:// or https:// URL without whitespace or control characters."
                .to_string(),
        );
    }
    let parsed =
        Url::parse(raw_url).map_err(|_| "HTTP target url is not a valid URL.".to_string())?;
    if parsed.scheme() != "http" && parsed.scheme() != "https" {
        return Err("HTTP target url must use http: or https:.".to_string());
    }
    if !parsed.username().is_empty() || parsed.password().is_some() {
        return Err("HTTP target url must not embed credentials.".to_string());
    }
    let Some(host) = parsed.host_str() else {
        return Err("HTTP target url must include a hostname.".to_string());
    };
    let origin = match parsed.port() {
        Some(p) => format!("{}://{host}:{p}", parsed.scheme()),
        None => format!("{}://{host}", parsed.scheme()),
    };
    let path = parsed.path();
    let base_path = if path == "/" {
        ""
    } else {
        path.trim_end_matches('/')
    };
    Ok(format!("{origin}{base_path}"))
}

fn validate_string_map(
    raw: Option<&Value>,
    label: &str,
    disallow_equals_in_key: bool,
) -> Result<BTreeMap<String, String>, String> {
    let Some(v) = raw else {
        return Ok(BTreeMap::new());
    };
    let Some(obj) = v.as_object() else {
        return Err(format!("{label} must be a plain object of strings."));
    };
    let mut out = BTreeMap::new();
    for (k, val) in obj {
        if k.is_empty()
            || has_control_chars(k, false)
            || (disallow_equals_in_key && k.contains('='))
        {
            return Err(format!("{label} key \"{k}\" is invalid."));
        }
        let Some(s) = val.as_str().filter(|s| !has_control_chars(s, false)) else {
            return Err(format!(
                "{label} value for \"{k}\" must be a string without control characters."
            ));
        };
        out.insert(k.clone(), s.to_string());
    }
    Ok(out)
}

fn validate_timeout(
    raw: Option<&Value>,
    label: &str,
    min: u64,
    max: u64,
) -> Result<Option<u64>, String> {
    let Some(v) = raw else {
        return Ok(None);
    };
    let Some(n) = v.as_u64() else {
        return Err(format!(
            "{label} must be an integer between {min} and {max}."
        ));
    };
    if n < min || n > max {
        return Err(format!(
            "{label} must be an integer between {min} and {max}."
        ));
    }
    Ok(Some(n))
}

pub fn normalize_binding_spec(
    raw: &Value,
    default_kind: Option<&str>,
) -> Result<CodeBinding, String> {
    if (raw.is_string() || raw.is_array()) && default_kind == Some("cli") {
        let words = validate_command_spec(raw, false)?;
        return Ok(CodeBinding {
            kind: "cli".to_string(),
            command: Some(words),
            url: None,
            ready: None,
            ready_timeout_ms: None,
            headers: BTreeMap::new(),
            tool: None,
            env: BTreeMap::new(),
            ports: None,
            timeout_ms: None,
        });
    }

    let Some(obj) = raw.as_object() else {
        return Err(
            "Target binding must be an object with kind (\"cli\", \"http\", \"mcp\", or \"door\")."
                .to_string(),
        );
    };
    let kind = obj
        .get("kind")
        .and_then(Value::as_str)
        .unwrap_or("undefined");
    if !SUPPORTED_TARGET_KINDS.contains(&kind) {
        return Err(format!(
            "Unsupported target kind \"{kind}\". Expected cli, http, mcp, or door."
        ));
    }

    let ports = match obj.get("ports") {
        None => None,
        Some(v) => {
            let Some(p) = v.as_str().filter(|p| SUPPORTED_PORT_MODES.contains(p)) else {
                return Err(format!(
                    "Unsupported ports mode \"{}\". Expected \"sim\" or \"real\".",
                    v.as_str().unwrap_or("invalid")
                ));
            };
            Some(p.to_string())
        }
    };

    let env = validate_string_map(obj.get("env"), "env", true)?;
    let timeout_ms = validate_timeout(obj.get("timeout_ms"), "timeout_ms", 100, 600_000)?;
    let ready_timeout_ms = validate_timeout(
        obj.get("ready_timeout_ms"),
        "ready_timeout_ms",
        100,
        120_000,
    )?;
    let headers = validate_string_map(obj.get("headers"), "headers", false)?;

    let mut command = None;
    let mut url = None;
    let mut ready = None;
    let mut tool = None;

    if kind == "http" {
        let has_cmd = obj.get("command").is_some_and(|v| !v.is_null());
        let has_url = obj.get("url").is_some_and(|v| !v.is_null());
        if has_cmd && has_url {
            return Err("HTTP target must specify either command or url, not both.".to_string());
        }
        if !has_cmd && !has_url {
            return Err(
                "HTTP target must specify command (managed server) or url (pre-running server)."
                    .to_string(),
            );
        }
        if has_cmd {
            command = Some(validate_command_spec(
                obj.get("command").expect("cmd"),
                true,
            )?);
        } else {
            let raw_u = obj
                .get("url")
                .and_then(Value::as_str)
                .ok_or_else(|| "HTTP target url is not a valid URL.".to_string())?;
            url = Some(validate_target_url(raw_u)?);
        }
        if let Some(rv) = obj.get("ready").filter(|v| !v.is_null()) {
            let Some(r) = rv.as_str().filter(|s| {
                s.starts_with('/')
                    && !s.chars().any(char::is_whitespace)
                    && !has_control_chars(s, false)
            }) else {
                return Err(
                    "HTTP ready path must start with \"/\" and contain no whitespace or control characters."
                        .to_string(),
                );
            };
            ready = Some(r.to_string());
        }
    } else {
        if obj.get("url").is_some_and(|v| !v.is_null()) {
            return Err(format!("{kind} target does not support url."));
        }
        let cmd_val = obj
            .get("command")
            .ok_or_else(|| "Command must be a string or non-empty argv array.".to_string())?;
        command = Some(validate_command_spec(cmd_val, false)?);
        if kind == "mcp" {
            if let Some(tv) = obj.get("tool").filter(|v| !v.is_null()) {
                let Some(t) = tv
                    .as_str()
                    .map(str::trim)
                    .filter(|s| !s.is_empty() && !has_control_chars(s, false))
                else {
                    return Err(
                        "MCP tool name must be a non-empty string without control characters."
                            .to_string(),
                    );
                };
                tool = Some(t.to_string());
            }
        }
    }

    Ok(CodeBinding {
        kind: kind.to_string(),
        command,
        url,
        ready,
        ready_timeout_ms,
        headers,
        tool,
        env,
        ports,
        timeout_ms,
    })
}

fn glob_to_regex(pattern: &str) -> Option<Regex> {
    let mut out = String::from("^");
    let chars: Vec<char> = pattern.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        if chars[i] == '*' {
            if chars.get(i + 1) == Some(&'*') {
                out.push_str(".*");
                i += 2;
            } else {
                out.push_str("[^/]*");
                i += 1;
            }
        } else {
            out.push_str(&regex::escape(&chars[i].to_string()));
            i += 1;
        }
    }
    out.push('$');
    Regex::new(&out).ok()
}

fn match_pattern_entry<'a>(map: &'a Map<String, Value>, entry_path: &str) -> Option<&'a Value> {
    if let Some(exact) = map.get(entry_path) {
        return Some(exact);
    }
    let mut matches: Vec<(&str, &Value, bool, usize, usize)> = Vec::new();
    for (pattern, raw) in map {
        if !pattern.contains('*') {
            continue;
        }
        let is_catch_all = pattern == "*";
        let matched =
            is_catch_all || glob_to_regex(pattern).is_some_and(|re| re.is_match(entry_path));
        if !matched {
            continue;
        }
        let literal_prefix = pattern.find('*').unwrap_or(pattern.len());
        let literal_len = pattern.chars().filter(|&c| c != '*').count();
        matches.push((
            pattern.as_str(),
            raw,
            is_catch_all,
            literal_prefix,
            literal_len,
        ));
    }
    if matches.is_empty() {
        return None;
    }
    matches.sort_by(|a, b| {
        a.2.cmp(&b.2)
            .then_with(|| b.3.cmp(&a.3))
            .then_with(|| b.4.cmp(&a.4))
            .then_with(|| a.0.cmp(b.0))
    });
    Some(matches[0].1)
}

pub fn load_code_config(root: &Path, visible: Option<&HashSet<String>>) -> CodeConfig {
    if let Some(vis) = visible {
        if !vis.contains("pdd.json") {
            return CodeConfig {
                present: false,
                valid: true,
                ..CodeConfig::default()
            };
        }
    } else if !root.join("pdd.json").exists() {
        return CodeConfig {
            present: false,
            valid: true,
            ..CodeConfig::default()
        };
    }
    let ReadStatus::Ok(bytes) = read_regular_bytes(root, "pdd.json", DEFAULT_MAX_FILE_BYTES, false)
    else {
        return CodeConfig {
            present: true,
            valid: false,
            error: Some("Invalid pdd.json.".to_string()),
            ..CodeConfig::default()
        };
    };
    let parsed: Value = match serde_json::from_slice(&bytes) {
        Ok(v) => v,
        Err(e) => {
            return CodeConfig {
                present: true,
                valid: false,
                error: Some(e.to_string()),
                ..CodeConfig::default()
            }
        }
    };
    let Some(root_obj) = parsed.as_object() else {
        return CodeConfig {
            present: true,
            valid: false,
            error: Some("pdd.json root must be an object.".to_string()),
            ..CodeConfig::default()
        };
    };
    let Some(code_val) = root_obj.get("code") else {
        return CodeConfig {
            present: true,
            valid: true,
            ..CodeConfig::default()
        };
    };
    let Some(code_obj) = code_val.as_object() else {
        return CodeConfig {
            present: true,
            valid: false,
            error: Some("pdd.json \"code\" must be an object.".to_string()),
            ..CodeConfig::default()
        };
    };
    CodeConfig {
        present: true,
        valid: true,
        targets: code_obj
            .get("targets")
            .and_then(Value::as_object)
            .cloned()
            .unwrap_or_default(),
        entries: code_obj
            .get("entries")
            .and_then(Value::as_object)
            .cloned()
            .unwrap_or_default(),
        commands: code_obj
            .get("commands")
            .and_then(Value::as_object)
            .cloned()
            .unwrap_or_default(),
        error: None,
    }
}

pub fn resolve_code_binding(
    entry_path: &str,
    entry: Option<&Map<String, Value>>,
    code_config: &CodeConfig,
) -> ResolvedCodeBinding {
    if let Some(ent) = entry {
        if let Some(impl_val) = ent.get("implementation").filter(|v| !v.is_null()) {
            return match normalize_binding_spec(impl_val, None) {
                Ok(binding) => ResolvedCodeBinding {
                    binding: Some(binding),
                    source: Some("interface"),
                    error: None,
                },
                Err(e) => ResolvedCodeBinding {
                    binding: None,
                    source: Some("interface"),
                    error: Some(e),
                },
            };
        }
    }

    if let Some(raw) = match_pattern_entry(&code_config.targets, entry_path) {
        return match normalize_binding_spec(raw, None) {
            Ok(binding) => ResolvedCodeBinding {
                binding: Some(binding),
                source: Some("targets"),
                error: None,
            },
            Err(e) => ResolvedCodeBinding {
                binding: None,
                source: Some("targets"),
                error: Some(e),
            },
        };
    }

    if let Some(raw) = match_pattern_entry(&code_config.entries, entry_path) {
        return match normalize_binding_spec(raw, None) {
            Ok(binding) => ResolvedCodeBinding {
                binding: Some(binding),
                source: Some("entries"),
                error: None,
            },
            Err(e) => ResolvedCodeBinding {
                binding: None,
                source: Some("entries"),
                error: Some(e),
            },
        };
    }

    // Embedded Runtime interfaces keep interface authority over code.commands (#3641).
    if entry.is_none() {
        if let Some(raw) = match_pattern_entry(&code_config.commands, entry_path) {
            return match normalize_binding_spec(raw, Some("cli")) {
                Ok(binding) => ResolvedCodeBinding {
                    binding: Some(binding),
                    source: Some("commands"),
                    error: None,
                },
                Err(e) => ResolvedCodeBinding {
                    binding: None,
                    source: Some("commands"),
                    error: Some(e),
                },
            };
        }
    }

    ResolvedCodeBinding {
        binding: None,
        source: None,
        error: None,
    }
}

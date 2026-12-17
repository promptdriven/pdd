// Prompt: prompts/cli/agent-config.prompt.md

use pdd_infra::fs_safe::read_bounded_utf8;
use pdd_infra::glob_regex::sha256_hex;
use pdd_infra::redact::remember_secret;
use pdd_infra::subprocess::lookup_env_ci;
use regex::Regex;
use serde_json::Value;
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::io;
use std::path::Path;
use std::sync::OnceLock;

const MAX_AGENTS_CONFIG_BYTES: usize = 65536;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AgentDefinition {
    pub id: String,
    pub name: String,
    pub kind: String,
    pub command: String,
    pub env: BTreeMap<String, String>,
}

fn default_agents() -> Vec<AgentDefinition> {
    [
        ("codex", "Codex"),
        ("claude", "Claude"),
        ("gemini", "Gemini"),
        ("agy", "Antigravity"),
    ]
    .into_iter()
    .map(|(kind, name)| AgentDefinition {
        id: kind.to_string(),
        name: name.to_string(),
        kind: kind.to_string(),
        command: kind.to_string(),
        env: BTreeMap::new(),
    })
    .collect()
}

fn has_control_chars(text: &str) -> bool {
    text.chars().any(|c| {
        let code = c as u32;
        code <= 0x1f || (0x7f..=0x9f).contains(&code)
    })
}

fn expand_tilde_strict(value: &str, home: &str) -> Result<String, String> {
    if value == "~" || value.starts_with("~/") || value.starts_with("~\\") {
        if home.is_empty() {
            return Err(
                "Invalid agents configuration: HOME is required for tilde paths.".to_string(),
            );
        }
        if value == "~" {
            return Ok(home.to_string());
        }
        return Ok(Path::new(home)
            .join(&value[2..])
            .to_string_lossy()
            .into_owned());
    }
    Ok(value.to_string())
}

pub fn load_agent_definitions(
    env: &BTreeMap<String, String>,
) -> Result<Vec<AgentDefinition>, String> {
    static ENV_KEY_RE: OnceLock<Regex> = OnceLock::new();
    static SECRET_KEY_RE: OnceLock<Regex> = OnceLock::new();
    let home = lookup_env_ci(env, "HOME")
        .or_else(|| lookup_env_ci(env, "USERPROFILE"))
        .map(str::trim)
        .filter(|h| !h.is_empty())
        .map(str::to_string)
        .or_else(|| {
            if cfg!(windows) {
                dirs::home_dir().map(|p| p.to_string_lossy().into_owned())
            } else {
                None
            }
        });
    let Some(home) = home else {
        return Ok(default_agents());
    };
    let home = home.as_str();
    let path = Path::new(home)
        .join(".config")
        .join("pdd")
        .join("agents.json");
    let meta = match fs::symlink_metadata(&path) {
        Ok(m) => m,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(default_agents()),
        Err(_) => {
            return Err(
                "Invalid agents configuration: cannot inspect configuration file.".to_string(),
            );
        }
    };
    if !meta.file_type().is_file() || meta.file_type().is_symlink() {
        return Err(
            "Invalid agents configuration: file must be regular and not a symlink.".to_string(),
        );
    }
    if meta.len() as usize > MAX_AGENTS_CONFIG_BYTES {
        return Err("Invalid agents configuration: file exceeds 65536 bytes.".to_string());
    }
    let raw = read_bounded_utf8(&path, MAX_AGENTS_CONFIG_BYTES, true).map_err(|e| {
        if e.contains("exceeds") {
            "Invalid agents configuration: file exceeds 65536 bytes.".to_string()
        } else if e.contains("regular file") {
            "Invalid agents configuration: file must be regular and at most 65536 bytes."
                .to_string()
        } else {
            "Invalid agents configuration: cannot read configuration file.".to_string()
        }
    })?;
    let parsed: Value = serde_json::from_str(&raw)
        .map_err(|_| "Invalid agents configuration: file must contain valid JSON.".to_string())?;
    let Some(obj) = parsed.as_object() else {
        return Err(
            "Invalid agents configuration: expected agents array with at most 24 entries."
                .to_string(),
        );
    };
    if obj.keys().any(|k| k != "agents" && k != "include_defaults") {
        return Err(
            "Invalid agents configuration: expected agents array with at most 24 entries."
                .to_string(),
        );
    }
    let Some(agents_arr) = obj.get("agents").and_then(Value::as_array) else {
        return Err(
            "Invalid agents configuration: expected agents array with at most 24 entries."
                .to_string(),
        );
    };
    if agents_arr.len() > 24 {
        return Err(
            "Invalid agents configuration: expected agents array with at most 24 entries."
                .to_string(),
        );
    }
    let include_defaults = match obj.get("include_defaults") {
        None => true,
        Some(Value::Bool(b)) => *b,
        Some(_) => {
            return Err(
                "Invalid agents configuration: include_defaults must be boolean.".to_string(),
            );
        }
    };

    let mut names: HashSet<String> = if include_defaults {
        default_agents()
            .into_iter()
            .flat_map(|a| [a.name, a.id])
            .collect()
    } else {
        HashSet::new()
    };

    let env_key_re =
        ENV_KEY_RE.get_or_init(|| Regex::new(r"^[A-Za-z_][A-Za-z0-9_]*$").expect("re"));
    let secret_re = SECRET_KEY_RE.get_or_init(|| {
        Regex::new(
            r"(?i)token|secret|password|passwd|credential|authorization|cookie|api[_-]?key|_key$",
        )
        .expect("re")
    });

    let mut definitions = Vec::new();
    for item in agents_arr {
        let Some(entry) = item.as_object() else {
            return Err("Invalid agents configuration: invalid agent entry.".to_string());
        };
        if entry
            .keys()
            .any(|k| !matches!(k.as_str(), "name" | "kind" | "command" | "env"))
        {
            return Err("Invalid agents configuration: invalid agent entry.".to_string());
        }
        let Some(name) = entry.get("name").and_then(Value::as_str) else {
            return Err("Invalid agents configuration: invalid agent name.".to_string());
        };
        if name.is_empty() || name.len() > 100 || name != name.trim() || has_control_chars(name) {
            return Err("Invalid agents configuration: invalid agent name.".to_string());
        }
        if !names.insert(name.to_string()) {
            return Err("Invalid agents configuration: duplicate agent name.".to_string());
        }
        let Some(kind) = entry.get("kind").and_then(Value::as_str) else {
            return Err("Invalid agents configuration: unknown agent kind.".to_string());
        };
        if !matches!(kind, "codex" | "claude" | "gemini" | "agy") {
            return Err("Invalid agents configuration: unknown agent kind.".to_string());
        }
        let Some(raw_cmd) = entry.get("command").and_then(Value::as_str) else {
            return Err(
                "Invalid agents configuration: missing or invalid agent command.".to_string(),
            );
        };
        if raw_cmd.trim().is_empty() || raw_cmd.len() > 4096 || has_control_chars(raw_cmd) {
            return Err(
                "Invalid agents configuration: missing or invalid agent command.".to_string(),
            );
        }
        let mut child_env = BTreeMap::new();
        if let Some(env_val) = entry.get("env") {
            let Some(env_obj) = env_val.as_object() else {
                return Err("Invalid agents configuration: invalid agent env.".to_string());
            };
            if env_obj.len() > 64 {
                return Err("Invalid agents configuration: invalid agent env.".to_string());
            }
            for (k, v) in env_obj {
                let Some(vs) = v.as_str() else {
                    return Err(
                        "Invalid agents configuration: invalid agent env value or key.".to_string(),
                    );
                };
                if !env_key_re.is_match(k) || vs.len() > 8192 || vs.contains('\0') {
                    return Err(
                        "Invalid agents configuration: invalid agent env value or key.".to_string(),
                    );
                }
                let expanded = expand_tilde_strict(vs, home)?;
                if secret_re.is_match(k) {
                    remember_secret(&expanded);
                }
                child_env.insert(k.clone(), expanded);
            }
        }
        let mut command = expand_tilde_strict(raw_cmd, home)?;
        if !Path::new(&command).is_absolute() && command.contains('/') {
            let base = path.parent().unwrap_or_else(|| Path::new("."));
            command = base.join(&command).to_string_lossy().into_owned();
        }
        let id = format!("custom-{}", &sha256_hex(name.as_bytes())[..24]);
        definitions.push(AgentDefinition {
            id,
            name: name.to_string(),
            kind: kind.to_string(),
            command,
            env: child_env,
        });
    }

    if include_defaults {
        definitions.extend(default_agents());
    }
    Ok(definitions)
}

// Prompt: prompts/cli/live-local.prompt.md

//! Strict parser and validator for optional `--command-manifest PATH`.
//!
//! Enforces:
//! - Non-blank path, regular file (no symlinks), <= 2 MiB
//! - Valid UTF-8, valid JSON object, ZERO duplicate keys anywhere
//! - Supports all three valid manifest shapes:
//!   1. `pdd.local-commands.v1` concise Prompt Space command map (`commands: { "res.op": [...] }`)
//!   2. `pdd.live-local-manifest.v1` expanded Prompt Space manifest (`selection` + `commands`)
//!   3. Narrowing / legacy `#4323` manifest (`allowed_needs`/`needs` or legacy `commands`)
//! - Strictly narrowing when combined with `pdd.json` `needs`.

use pdd_core::live_local::{is_valid_need_id, is_valid_tool_binary, sha256_hex};
use pdd_core::scenario::exact_json::{parse_strict_exact_json, ExactValue};
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

pub const MAX_MANIFEST_BYTES: u64 = 2 * 1024 * 1024;
pub const MANIFEST_INVALID_CODE: &str = "live-local-manifest-invalid";

/// Read vs write classification of a legacy manifest command entry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ManifestCommandMode {
    Read,
    Write,
}

/// One validated legacy command entry from `--command-manifest`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ManifestCommand {
    id: String,
    binary: String,
    args: Vec<String>,
    mode: ManifestCommandMode,
    clause: String,
    part: String,
}

impl ManifestCommand {
    pub fn id(&self) -> &str {
        &self.id
    }

    pub fn binary(&self) -> &str {
        &self.binary
    }

    pub fn args(&self) -> &[String] {
        &self.args
    }

    pub const fn mode(&self) -> ManifestCommandMode {
        self.mode
    }

    pub fn clause(&self) -> &str {
        &self.clause
    }

    pub fn part(&self) -> &str {
        &self.part
    }
}

/// Validated `--command-manifest` content.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedCommandManifest {
    sha256: String,
    allowed_needs: Option<BTreeSet<String>>,
    commands: Vec<ManifestCommand>,
    prompt_runtime_raw_json: Option<String>,
    prompt_runtime_resources: BTreeSet<String>,
    prompt_runtime_executables: BTreeSet<String>,
    prompt_runtime_ops: BTreeSet<String>,
}

impl ValidatedCommandManifest {
    pub fn sha256(&self) -> &str {
        &self.sha256
    }

    /// True when the manifest is a `pdd.local-commands.v1` or `pdd.live-local-manifest.v1`
    /// Prompt Space manifest consumed by `@promptdriven/runtime-client`.
    pub fn is_prompt_runtime_manifest(&self) -> bool {
        self.prompt_runtime_raw_json.is_some()
    }

    pub fn prompt_runtime_raw_json(&self) -> Option<&str> {
        self.prompt_runtime_raw_json.as_deref()
    }

    pub fn prompt_runtime_executables(&self) -> &BTreeSet<String> {
        &self.prompt_runtime_executables
    }

    pub fn prompt_runtime_ops(&self) -> &BTreeSet<String> {
        &self.prompt_runtime_ops
    }

    /// Returns whether a declared `need_id` is permitted by this manifest.
    pub fn allows_need(&self, need_id: &str) -> bool {
        if let Some(ref allowed) = self.allowed_needs {
            return allowed.contains(need_id);
        }
        if self.prompt_runtime_raw_json.is_some() {
            return self.prompt_runtime_resources.contains(need_id)
                || self.prompt_runtime_executables.contains(need_id);
        }
        if !self.commands.is_empty() {
            return self
                .commands
                .iter()
                .any(|c| c.id == need_id || c.binary == need_id);
        }
        // Empty `{}` manifest allows zero needs when narrowing declared needs.
        false
    }

    pub fn commands(&self) -> &[ManifestCommand] {
        &self.commands
    }
}

/// Strictly validate and parse a `--command-manifest` file from disk.
pub fn load_command_manifest(path: &Path) -> Result<ValidatedCommandManifest, String> {
    let raw_str = path.to_string_lossy();
    if raw_str.trim().is_empty() {
        return Err(format!("{MANIFEST_INVALID_CODE}: manifest path is empty"));
    }
    let meta = fs::symlink_metadata(path).map_err(|e| {
        format!(
            "{MANIFEST_INVALID_CODE}: cannot inspect {}: {e}",
            path.display()
        )
    })?;
    if meta.file_type().is_symlink() || !meta.is_file() {
        return Err(format!(
            "{MANIFEST_INVALID_CODE}: {} must be a regular file",
            path.display()
        ));
    }
    if meta.len() > MAX_MANIFEST_BYTES {
        return Err(format!(
            "{MANIFEST_INVALID_CODE}: {} exceeds 2 MiB limit",
            path.display()
        ));
    }
    let bytes = fs::read(path).map_err(|e| {
        format!(
            "{MANIFEST_INVALID_CODE}: cannot read {}: {e}",
            path.display()
        )
    })?;
    if bytes.len() as u64 > MAX_MANIFEST_BYTES {
        return Err(format!(
            "{MANIFEST_INVALID_CODE}: {} exceeds 2 MiB limit",
            path.display()
        ));
    }
    let text = std::str::from_utf8(&bytes)
        .map_err(|_| format!("{MANIFEST_INVALID_CODE}: manifest is not valid UTF-8"))?;
    parse_command_manifest_text(text)
}

/// Strictly validate and parse `--command-manifest` JSON text (rejecting duplicate keys).
pub fn parse_command_manifest_text(text: &str) -> Result<ValidatedCommandManifest, String> {
    if text.len() as u64 > MAX_MANIFEST_BYTES {
        return Err(format!(
            "{MANIFEST_INVALID_CODE}: manifest exceeds 2 MiB limit"
        ));
    }
    let root = parse_strict_exact_json(text)
        .map_err(|e| format!("{MANIFEST_INVALID_CODE}: invalid JSON ({e})"))?;
    let Some(entries) = root.as_object() else {
        return Err(format!(
            "{MANIFEST_INVALID_CODE}: manifest root must be a JSON object"
        ));
    };

    let get_field = |name: &str| -> Option<&ExactValue> {
        entries.iter().find(|(k, _)| k == name).map(|(_, v)| v)
    };

    let schema_version = get_field("schema_version").and_then(ExactValue::as_str);

    // 1. Expanded Prompt Space manifest (`pdd.live-local-manifest.v1`).
    if schema_version == Some("pdd.live-local-manifest.v1") {
        return parse_expanded_prompt_runtime_manifest(text, get_field);
    }

    // 2. Concise Prompt Space manifest (`pdd.local-commands.v1` or `commands` map with `"res.op"` keys).
    let looks_like_concise_prompt_manifest = schema_version == Some("pdd.local-commands.v1")
        || get_field("commands")
            .and_then(ExactValue::as_object)
            .is_some_and(|map| {
                !map.is_empty()
                    && map.iter().all(|(k, v)| {
                        k.contains('.')
                            && (v.as_array().is_some()
                                || v.as_object().is_some_and(|o| {
                                    o.iter().any(|(ck, _)| ck == "cmd" || ck == "argv")
                                }))
                    })
            });
    if looks_like_concise_prompt_manifest {
        return parse_concise_prompt_runtime_manifest(text, get_field);
    }

    // 3. Narrowing / legacy `#4323` manifest.
    let mut allowed_needs = None;
    if let Some(needs_val) = get_field("needs").or_else(|| get_field("allowed_needs")) {
        let Some(arr) = needs_val.as_array() else {
            return Err(format!(
                "{MANIFEST_INVALID_CODE}: needs allowlist must be an array"
            ));
        };
        let mut set = BTreeSet::new();
        for item in arr {
            let Some(id) = item.as_str() else {
                return Err(format!("{MANIFEST_INVALID_CODE}: need IDs must be strings"));
            };
            if !is_valid_need_id(id) {
                return Err(format!("{MANIFEST_INVALID_CODE}: invalid need ID \"{id}\""));
            }
            set.insert(id.to_string());
        }
        allowed_needs = Some(set);
    }

    let mut commands = Vec::new();
    if let Some(cmds_val) = get_field("commands") {
        match cmds_val {
            ExactValue::Array(items) => {
                for item in items {
                    commands.push(parse_command_item(None, item)?);
                }
            }
            ExactValue::Object(map) => {
                for (id, item) in map {
                    commands.push(parse_command_item(Some(id.as_str()), item)?);
                }
            }
            _ => {
                return Err(format!(
                    "{MANIFEST_INVALID_CODE}: commands must be an array or object"
                ));
            }
        }
    }

    Ok(ValidatedCommandManifest {
        sha256: sha256_hex(text.as_bytes()),
        allowed_needs,
        commands,
        prompt_runtime_raw_json: None,
        prompt_runtime_resources: BTreeSet::new(),
        prompt_runtime_executables: BTreeSet::new(),
        prompt_runtime_ops: BTreeSet::new(),
    })
}

fn parse_concise_prompt_runtime_manifest<'a>(
    text: &str,
    get_field: impl Fn(&str) -> Option<&'a ExactValue>,
) -> Result<ValidatedCommandManifest, String> {
    let Some(cmds_obj) = get_field("commands").and_then(ExactValue::as_object) else {
        return Err(format!(
            "{MANIFEST_INVALID_CODE}: pdd.local-commands.v1 requires a commands object"
        ));
    };
    if cmds_obj.is_empty() {
        return Err(format!(
            "{MANIFEST_INVALID_CODE}: pdd.local-commands.v1 commands cannot be empty"
        ));
    }
    let mut resources = BTreeSet::new();
    let mut executables = BTreeSet::new();
    let mut ops = BTreeSet::new();

    for (qualified, spec) in cmds_obj {
        let Some((res, op)) = qualified.split_once('.') else {
            return Err(format!(
                "{MANIFEST_INVALID_CODE}: command key \"{qualified}\" must be <resource>.<operation>"
            ));
        };
        if res.is_empty() || op.is_empty() {
            return Err(format!(
                "{MANIFEST_INVALID_CODE}: command key \"{qualified}\" must be <resource>.<operation>"
            ));
        }
        let tokens = if let Some(arr) = spec.as_array() {
            arr
        } else if let Some(obj) = spec.as_object() {
            let cmd_arr = obj
                .iter()
                .find(|(k, _)| k == "cmd" || k == "argv")
                .and_then(|(_, v)| v.as_array())
                .ok_or_else(|| {
                    format!(
                        "{MANIFEST_INVALID_CODE}: command \"{qualified}\" missing cmd/argv array"
                    )
                })?;
            cmd_arr
        } else {
            return Err(format!(
                "{MANIFEST_INVALID_CODE}: command \"{qualified}\" must be an array or object"
            ));
        };
        let Some(exe) = tokens.first().and_then(ExactValue::as_str) else {
            return Err(format!(
                "{MANIFEST_INVALID_CODE}: command \"{qualified}\" must start with an executable string"
            ));
        };
        if !is_valid_tool_binary(exe) {
            return Err(format!(
                "{MANIFEST_INVALID_CODE}: executable \"{exe}\" must be a safe basename"
            ));
        }
        resources.insert(res.to_string());
        executables.insert(exe.to_string());
        ops.insert(qualified.clone());
    }

    Ok(ValidatedCommandManifest {
        sha256: sha256_hex(text.as_bytes()),
        allowed_needs: None,
        commands: Vec::new(),
        prompt_runtime_raw_json: Some(text.to_string()),
        prompt_runtime_resources: resources,
        prompt_runtime_executables: executables,
        prompt_runtime_ops: ops,
    })
}

fn parse_expanded_prompt_runtime_manifest<'a>(
    text: &str,
    get_field: impl Fn(&str) -> Option<&'a ExactValue>,
) -> Result<ValidatedCommandManifest, String> {
    let Some(cmds_arr) = get_field("commands").and_then(ExactValue::as_array) else {
        return Err(format!(
            "{MANIFEST_INVALID_CODE}: pdd.live-local-manifest.v1 requires a commands array"
        ));
    };
    if cmds_arr.is_empty() {
        return Err(format!(
            "{MANIFEST_INVALID_CODE}: pdd.live-local-manifest.v1 commands cannot be empty"
        ));
    }
    let mut resources = BTreeSet::new();
    let mut executables = BTreeSet::new();
    let mut ops = BTreeSet::new();

    for item in cmds_arr {
        let Some(obj) = item.as_object() else {
            return Err(format!(
                "{MANIFEST_INVALID_CODE}: expanded command entry must be an object"
            ));
        };
        let get = |name: &str| {
            obj.iter()
                .find(|(k, _)| k == name)
                .and_then(|(_, v)| v.as_str())
        };
        let Some(res) = get("resource") else {
            return Err(format!(
                "{MANIFEST_INVALID_CODE}: expanded command missing resource"
            ));
        };
        let Some(op) = get("operation") else {
            return Err(format!(
                "{MANIFEST_INVALID_CODE}: expanded command missing operation"
            ));
        };
        let Some(exe) = get("executable") else {
            return Err(format!(
                "{MANIFEST_INVALID_CODE}: expanded command missing executable"
            ));
        };
        if !is_valid_tool_binary(exe) {
            return Err(format!(
                "{MANIFEST_INVALID_CODE}: executable \"{exe}\" must be a safe basename"
            ));
        }
        resources.insert(res.to_string());
        executables.insert(exe.to_string());
        ops.insert(format!("{res}.{op}"));
    }

    Ok(ValidatedCommandManifest {
        sha256: sha256_hex(text.as_bytes()),
        allowed_needs: None,
        commands: Vec::new(),
        prompt_runtime_raw_json: Some(text.to_string()),
        prompt_runtime_resources: resources,
        prompt_runtime_executables: executables,
        prompt_runtime_ops: ops,
    })
}

fn parse_command_item(key_id: Option<&str>, val: &ExactValue) -> Result<ManifestCommand, String> {
    let Some(obj) = val.as_object() else {
        return Err(format!(
            "{MANIFEST_INVALID_CODE}: command entry must be an object"
        ));
    };
    let get = |name: &str| obj.iter().find(|(k, _)| k == name).map(|(_, v)| v);
    let binary = get("binary")
        .or_else(|| get("command"))
        .or_else(|| get("program"))
        .and_then(|v| v.as_str())
        .ok_or_else(|| format!("{MANIFEST_INVALID_CODE}: command entry missing binary"))?;
    if !is_valid_tool_binary(binary) {
        return Err(format!(
            "{MANIFEST_INVALID_CODE}: command binary \"{binary}\" must be a basename without separators"
        ));
    }
    let id = key_id
        .or_else(|| get("id").and_then(|v| v.as_str()))
        .unwrap_or(binary)
        .to_string();
    let mode = match get("mode")
        .or_else(|| get("access"))
        .and_then(|v| v.as_str())
    {
        None | Some("read") => ManifestCommandMode::Read,
        Some("write") => ManifestCommandMode::Write,
        Some(other) => {
            return Err(format!(
                "{MANIFEST_INVALID_CODE}: invalid command mode \"{other}\""
            ));
        }
    };
    let mut args = Vec::new();
    if let Some(raw_args) = get("args") {
        let Some(arr) = raw_args.as_array() else {
            return Err(format!(
                "{MANIFEST_INVALID_CODE}: command args must be an array"
            ));
        };
        for item in arr {
            let Some(s) = item.as_str() else {
                return Err(format!(
                    "{MANIFEST_INVALID_CODE}: command args must be strings"
                ));
            };
            args.push(s.to_string());
        }
    }
    let clause = get("clause")
        .and_then(|v| v.as_str())
        .unwrap_or("check")
        .to_string();
    let part = get("part")
        .and_then(|v| v.as_str())
        .unwrap_or("app")
        .to_string();

    Ok(ManifestCommand {
        id,
        binary: binary.to_string(),
        args,
        mode,
        clause,
        part,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_duplicate_keys_and_parses_legacy_commands() {
        assert!(parse_command_manifest_text(r#"{"x":1,"x":2}"#).is_err());
        assert!(parse_command_manifest_text(r#"{"a":[{"x":1,"x":2}]}"#).is_err());
        assert!(parse_command_manifest_text("{").is_err());

        let m = parse_command_manifest_text(
            r#"{"needs":["git"],"commands":[{"id":"git","binary":"git","args":["status"],"mode":"read","clause":"check","part":"app"}]}"#,
        )
        .expect("valid legacy manifest");
        assert!(!m.is_prompt_runtime_manifest());
        assert!(m.allows_need("git"));
        assert!(!m.allows_need("postgres"));
        assert_eq!(m.commands().len(), 1);
        assert_eq!(m.commands()[0].mode(), ManifestCommandMode::Read);
    }

    #[test]
    fn parses_concise_and_expanded_prompt_runtime_manifests() {
        let concise = parse_command_manifest_text(
            r#"{"schema_version":"pdd.local-commands.v1","commands":{"git.branch":["git","rev-parse","--abbrev-ref","HEAD"],"gh.whoami":{"cmd":["gh","api","user"]}}}"#,
        )
        .expect("valid concise prompt-runtime manifest");
        assert!(concise.is_prompt_runtime_manifest());
        assert!(concise.allows_need("git"));
        assert!(concise.allows_need("gh"));
        assert!(!concise.allows_need("postgres"));
        assert!(concise.prompt_runtime_ops().contains("git.branch"));

        let expanded = parse_command_manifest_text(
            r#"{"schema_version":"pdd.live-local-manifest.v1","selection":{"schema_version":"prompt-runtime.resource-selection.v2","resources":[{"resource":"git","mode":"real","location":"local","binding_id":"local-git"}]},"commands":[{"binding_id":"local-git","resource":"git","operation":"branch","executable":"git","argv":[{"literal":"rev-parse"}],"parameters":[],"stdin":{"literal":""},"cwd":".","environment":[],"timeout_ms":30000,"stdout_limit_bytes":16384,"stderr_limit_bytes":16384}]}"#,
        )
        .expect("valid expanded prompt-runtime manifest");
        assert!(expanded.is_prompt_runtime_manifest());
        assert!(expanded.allows_need("git"));
        assert!(!expanded.allows_need("redis"));
    }
}

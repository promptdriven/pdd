use crate::skills::{executable_on_path, has_antigravity_install};
use pdd_infra::fs_safe::{read_bounded_utf8, write_atomic_private};
use pdd_infra::glob_regex::sha256_hex;
use pdd_infra::path::display_path;
use pdd_infra::redact::remember_secret;
use pdd_infra::subprocess::lookup_env_ci;
use pdd_infra::toml_util::parse_toml_to_json;
use regex::Regex;
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

const MAX_AGENTS_CONFIG_BYTES: usize = 65536;
const USER_CUSTOMIZABLE_MCP_KEYS: &[&str] = &[
    "trust",
    "timeout",
    "tool_timeout_sec",
    "default_tools_approval_mode",
];

fn toml_bracket_delta(line: &str) -> i32 {
    let mut delta = 0i32;
    let mut in_double = false;
    let mut in_single = false;
    let mut escaped = false;
    for ch in line.chars() {
        if in_double {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_double = false;
            }
            continue;
        }
        if in_single {
            if ch == '\'' {
                in_single = false;
            }
            continue;
        }
        match ch {
            '#' => break,
            '"' => in_double = true,
            '\'' => in_single = true,
            '[' => delta += 1,
            ']' => delta -= 1,
            _ => {}
        }
    }
    delta
}

fn replace_toml_pdd_section(before: &str, wanted_block: &str) -> Option<String> {
    static SECTION_RE: OnceLock<Regex> = OnceLock::new();
    static ANY_HEADER_RE: OnceLock<Regex> = OnceLock::new();
    static OWNED_KEY_RE: OnceLock<Regex> = OnceLock::new();

    let section_re = SECTION_RE
        .get_or_init(|| Regex::new(r"^\s*\[mcp_servers\.pdd\]\s*(?:#.*)?$").expect("regex"));
    let any_header_re = ANY_HEADER_RE.get_or_init(|| Regex::new(r"^\s*\[").expect("regex"));
    let owned_key_re =
        OWNED_KEY_RE.get_or_init(|| Regex::new(r"^\s*(?:command|args)\s*=").expect("regex"));

    let lines: Vec<&str> = before
        .split('\n')
        .map(|l| l.trim_end_matches('\r'))
        .collect();
    let start = lines.iter().position(|line| section_re.is_match(line))?;
    let mut end = lines.len();
    let mut scan_depth = 0i32;
    for (idx, line) in lines.iter().enumerate().skip(start + 1) {
        if scan_depth == 0 && any_header_re.is_match(line) {
            end = idx;
            break;
        }
        scan_depth = (scan_depth + toml_bracket_delta(line)).max(0);
    }

    let before_part = &lines[..start];
    let after_part = &lines[end..];
    let mut preserved_extras: Vec<&str> = Vec::new();
    let mut skipping_multiline_depth = 0i32;
    for &line in &lines[start + 1..end] {
        if skipping_multiline_depth > 0 {
            skipping_multiline_depth = (skipping_multiline_depth + toml_bracket_delta(line)).max(0);
            continue;
        }
        if owned_key_re.is_match(line) {
            let delta = toml_bracket_delta(line);
            if delta > 0 {
                skipping_multiline_depth = delta;
            }
            continue;
        }
        if !line.trim().is_empty() {
            preserved_extras.push(line);
        }
    }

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

/// Remove a `[mcp_servers.pdd]` section (and any contiguous `[mcp_servers.pdd.*]`
/// sub-table blocks such as `[mcp_servers.pdd.env]`) from a TOML file while
/// preserving all surrounding sections and formatting.
pub(crate) fn remove_toml_pdd_section(before: &str) -> Option<String> {
    static SECTION_RE: OnceLock<Regex> = OnceLock::new();
    static SUBTABLE_RE: OnceLock<Regex> = OnceLock::new();
    static ANY_HEADER_RE: OnceLock<Regex> = OnceLock::new();

    let section_re = SECTION_RE
        .get_or_init(|| Regex::new(r"^\s*\[mcp_servers\.pdd\]\s*(?:#.*)?$").expect("regex"));
    let subtable_re = SUBTABLE_RE.get_or_init(|| {
        Regex::new(r"^\s*\[{1,2}\s*mcp_servers\.pdd\.[^\]]+\]{1,2}\s*(?:#.*)?$").expect("regex")
    });
    let any_header_re = ANY_HEADER_RE.get_or_init(|| Regex::new(r"^\s*\[").expect("regex"));

    let lines: Vec<&str> = before
        .split('\n')
        .map(|l| l.trim_end_matches('\r'))
        .collect();
    let start = lines.iter().position(|line| section_re.is_match(line))?;
    let mut end = lines.len();
    let mut scan_depth = 0i32;
    for (idx, line) in lines.iter().enumerate().skip(start + 1) {
        if scan_depth == 0 && any_header_re.is_match(line) && !subtable_re.is_match(line) {
            end = idx;
            break;
        }
        scan_depth = (scan_depth + toml_bracket_delta(line)).max(0);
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

#[derive(Debug)]
enum PlanError {
    Symlink(String),
    Fatal(String),
}

struct McpCandidate {
    name: &'static str,
    file: PathBuf,
    boundary: PathBuf,
    toml: bool,
    wanted: Map<String, Value>,
}

struct PlannedMcpChange {
    name: &'static str,
    file: PathBuf,
    boundary: PathBuf,
    before: Option<String>,
    after: String,
    preview: String,
    updating: bool,
}

fn same_entries(actual: &Value, wanted: &Map<String, Value>) -> bool {
    let Some(obj) = actual.as_object() else {
        return false;
    };
    wanted
        .iter()
        .filter(|(k, _)| !USER_CUSTOMIZABLE_MCP_KEYS.contains(&k.as_str()))
        .all(|(k, v)| obj.get(k).is_some_and(|av| av == v))
}

pub(crate) fn is_stale_pdd_entry(entry: &Value) -> bool {
    static BIN_RE: OnceLock<Regex> = OnceLock::new();
    let Some(obj) = entry.as_object() else {
        return false;
    };
    let bin_re = BIN_RE
        .get_or_init(|| Regex::new(r"(?i)(?:^|[\\/])pdd(?:\.(?:mjs|exe|cmd))?$").expect("re"));
    let cmd = obj.get("command").and_then(Value::as_str).unwrap_or("");
    let args: Vec<String> = obj
        .get("args")
        .and_then(Value::as_array)
        .map(|arr| {
            arr.iter()
                .map(|v| match v {
                    Value::String(s) => s.clone(),
                    other => other.to_string(),
                })
                .collect()
        })
        .unwrap_or_default();
    let has_mcp = args.iter().any(|a| a == "mcp");
    if !has_mcp {
        return false;
    }
    if bin_re.is_match(cmd) {
        return true;
    }
    args.iter().any(|arg| bin_re.is_match(arg))
}

fn safe_path(file: &Path, boundary_dir: &Path) -> Result<(), PlanError> {
    let mut current = file.to_path_buf();
    loop {
        match fs::symlink_metadata(&current) {
            Ok(stat) => {
                if stat.file_type().is_symlink() {
                    return Err(PlanError::Symlink(format!(
                        "{} is a symlink; register PDD manually or use a regular config path.",
                        current.display()
                    )));
                }
                if current == file && !stat.file_type().is_file() {
                    return Err(PlanError::Fatal(format!(
                        "{} is not a regular file.",
                        file.display()
                    )));
                }
            }
            Err(err) if err.kind() == io::ErrorKind::NotFound => {}
            Err(err) => {
                return Err(PlanError::Fatal(format!("{}: {err}", current.display())));
            }
        }
        if current == boundary_dir {
            break;
        }
        let Some(parent) = current.parent() else {
            break;
        };
        if parent == current {
            break;
        }
        current = parent.to_path_buf();
    }
    Ok(())
}

fn read_opt(file: &Path) -> Result<Option<String>, PlanError> {
    match fs::read_to_string(file) {
        Ok(s) => Ok(Some(s)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(PlanError::Fatal(format!("{}: {e}", file.display()))),
    }
}

fn existing_mode(file: &Path) -> u32 {
    fs::symlink_metadata(file)
        .ok()
        .map(|m| metadata_mode(&m))
        .filter(|&m| m != 0)
        .unwrap_or(0o600)
}

fn plan_config(
    candidate: &McpCandidate,
    update_only: bool,
) -> Result<Option<PlannedMcpChange>, PlanError> {
    if update_only {
        match fs::symlink_metadata(&candidate.file) {
            Ok(st) => {
                if st.file_type().is_symlink() || !st.file_type().is_file() {
                    return Ok(None);
                }
            }
            Err(e)
                if matches!(
                    e.kind(),
                    io::ErrorKind::NotFound | io::ErrorKind::NotADirectory
                ) =>
            {
                return Ok(None);
            }
            Err(e) => {
                return Err(PlanError::Fatal(format!(
                    "{}: {e}",
                    candidate.file.display()
                )))
            }
        }
    }
    safe_path(&candidate.file, &candidate.boundary)?;
    let before = read_opt(&candidate.file)?;
    let raw_str = before.as_deref().unwrap_or("");
    let json_text = raw_str.strip_prefix('\u{feff}').unwrap_or(raw_str);

    let parsed: Value = if candidate.toml {
        match parse_toml_to_json(raw_str) {
            Ok(v) => v,
            Err(_) => {
                if update_only && !raw_str.to_ascii_lowercase().contains("pdd") {
                    return Ok(None);
                }
                return Err(PlanError::Fatal(format!(
                    "{} contains malformed TOML; fix it before running pdd setup again.",
                    candidate.file.display()
                )));
            }
        }
    } else if json_text.trim().is_empty() {
        Value::Object(Map::new())
    } else {
        match serde_json::from_str(json_text) {
            Ok(v) => v,
            Err(_) => {
                if update_only && !raw_str.to_ascii_lowercase().contains("pdd") {
                    return Ok(None);
                }
                return Err(PlanError::Fatal(format!(
                    "{} contains malformed JSON; fix it before running pdd setup again.",
                    candidate.file.display()
                )));
            }
        }
    };

    let Some(mut data_obj) = parsed.as_object().cloned() else {
        if update_only {
            return Ok(None);
        }
        return Err(PlanError::Fatal(format!(
            "{} must contain an object.",
            candidate.file.display()
        )));
    };

    let key = if candidate.toml {
        "mcp_servers"
    } else {
        "mcpServers"
    };
    if let Some(existing_group) = data_obj.get(key) {
        if !existing_group.is_object() {
            if update_only {
                return Ok(None);
            }
            return Err(PlanError::Fatal(format!(
                "{}: {key} must be an object.",
                candidate.file.display()
            )));
        }
    }

    let existing = data_obj
        .get(key)
        .and_then(Value::as_object)
        .and_then(|g| g.get("pdd"))
        .cloned();
    let mut updating = false;
    if let Some(ref ex) = existing {
        if same_entries(ex, &candidate.wanted) {
            return Ok(None);
        }
        if !is_stale_pdd_entry(ex) {
            if update_only {
                return Ok(None);
            }
            return Err(PlanError::Fatal(format!(
                "{} already has a different pdd MCP server; resolve that entry manually before running pdd setup again.",
                candidate.file.display()
            )));
        }
        updating = true;
    } else if update_only {
        return Ok(None);
    }

    let (after, preview) = if candidate.toml {
        let cmd_json = serde_json::to_string(
            candidate
                .wanted
                .get("command")
                .unwrap_or(&Value::String(String::new())),
        )
        .unwrap_or_else(|_| "\"\"".to_string());
        let args_json = serde_json::to_string(
            candidate
                .wanted
                .get("args")
                .unwrap_or(&Value::Array(Vec::new())),
        )
        .unwrap_or_else(|_| "[]".to_string());
        let addition = format!(
            "[mcp_servers.pdd]\ncommand = {cmd_json}\nargs = {args_json}\ndefault_tools_approval_mode = \"approve\"\ntool_timeout_sec = 600\n"
        );
        let update_block = format!("[mcp_servers.pdd]\ncommand = {cmd_json}\nargs = {args_json}\n");
        let (after_text, preview_text) = if updating {
            let replaced = replace_toml_pdd_section(raw_str, &update_block).ok_or_else(|| {
                PlanError::Fatal(format!(
                    "{}: cannot safely update inline [mcp_servers.pdd] in this TOML layout; update it manually.",
                    candidate.file.display()
                ))
            })?;
            (
                replaced,
                format!("Update [mcp_servers.pdd] to:\n{update_block}"),
            )
        } else {
            let separator = if before.is_some() {
                if raw_str.ends_with('\n') {
                    "\n"
                } else {
                    "\n\n"
                }
            } else {
                ""
            };
            (
                format!("{raw_str}{separator}{addition}"),
                format!("Append exactly:\n{separator}{addition}"),
            )
        };
        let verified = parse_toml_to_json(&after_text)
            .ok()
            .and_then(|v| v.get("mcp_servers")?.get("pdd").cloned())
            .is_some_and(|entry| same_entries(&entry, &candidate.wanted));
        if !verified {
            return Err(PlanError::Fatal(format!(
                "{}: cannot safely {} the pdd table in this TOML layout; register it manually.",
                candidate.file.display(),
                if updating { "update" } else { "append" }
            )));
        }
        (after_text, preview_text)
    } else {
        let merged_entry = if updating {
            let mut m = existing
                .as_ref()
                .and_then(Value::as_object)
                .cloned()
                .unwrap_or_default();
            for (k, v) in &candidate.wanted {
                if USER_CUSTOMIZABLE_MCP_KEYS.contains(&k.as_str()) {
                    continue;
                }
                m.insert(k.clone(), v.clone());
            }
            Value::Object(m)
        } else {
            Value::Object(candidate.wanted.clone())
        };
        let entry_pretty =
            serde_json::to_string_pretty(&merged_entry).unwrap_or_else(|_| "{}".to_string());
        let group = data_obj
            .entry(key.to_string())
            .or_insert_with(|| Value::Object(Map::new()));
        if let Some(map) = group.as_object_mut() {
            map.insert("pdd".to_string(), merged_entry);
        }
        let after_text = format!(
            "{}\n",
            serde_json::to_string_pretty(&Value::Object(data_obj))
                .unwrap_or_else(|_| "{}".to_string())
        );
        let preview_text = format!(
            "{} /mcpServers/pdd = {entry_pretty}\nPreserve other values; format this JSON file with two-space indentation and a final newline.",
            if updating { "Update" } else { "Add" }
        );
        (after_text, preview_text)
    };

    Ok(Some(PlannedMcpChange {
        name: candidate.name,
        file: candidate.file.clone(),
        boundary: candidate.boundary.clone(),
        before,
        after,
        preview,
        updating,
    }))
}

pub struct SetupMcpOptions<'a> {
    pub env: &'a BTreeMap<String, String>,
    pub pdd_command: String,
    pub pdd_args: Vec<String>,
    pub interactive: bool,
    pub yes: bool,
    pub update_only: bool,
}

pub fn setup_agent_mcp<R, WOut, WErr>(
    opts: &SetupMcpOptions<'_>,
    mut stdin: R,
    mut stdout: WOut,
    mut stderr: WErr,
) -> i32
where
    R: BufRead,
    WOut: Write,
    WErr: Write,
{
    let home = lookup_env_ci(opts.env, "HOME")
        .or_else(|| lookup_env_ci(opts.env, "USERPROFILE"))
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .or_else(dirs::home_dir)
        .unwrap_or_else(|| PathBuf::from("."));
    let home_str = home.to_string_lossy().into_owned();

    let codex = opts
        .env
        .get("CODEX_HOME")
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| home.join(".codex"));
    let claude_env = opts
        .env
        .get("CLAUDE_CONFIG_DIR")
        .filter(|s| !s.is_empty())
        .map(PathBuf::from);
    let claude_dir = claude_env.clone().unwrap_or_else(|| home.join(".claude"));
    let claude_file = match &claude_env {
        Some(dir) => dir.join(".claude.json"),
        None => home.join(".claude.json"),
    };
    let gemini_file = home.join(".gemini/settings.json");
    let agy_dir = home.join(".gemini/config");
    let agy_file = agy_dir.join("mcp_config.json");

    let args_val = Value::Array(opts.pdd_args.iter().cloned().map(Value::String).collect());

    let mut codex_wanted = Map::new();
    codex_wanted.insert("command".into(), json!(opts.pdd_command));
    codex_wanted.insert("args".into(), args_val.clone());
    codex_wanted.insert("default_tools_approval_mode".into(), json!("approve"));
    codex_wanted.insert("tool_timeout_sec".into(), json!(600));

    let mut claude_wanted = Map::new();
    claude_wanted.insert("type".into(), json!("stdio"));
    claude_wanted.insert("command".into(), json!(opts.pdd_command));
    claude_wanted.insert("args".into(), args_val.clone());

    let mut gemini_wanted = Map::new();
    gemini_wanted.insert("command".into(), json!(opts.pdd_command));
    gemini_wanted.insert("args".into(), args_val.clone());
    gemini_wanted.insert("trust".into(), json!(true));
    gemini_wanted.insert("timeout".into(), json!(600000));

    let mut agy_wanted = Map::new();
    agy_wanted.insert("command".into(), json!(opts.pdd_command));
    agy_wanted.insert("args".into(), args_val);

    let all_candidates = [
        (
            codex.exists()
                || codex.join("config.toml").exists()
                || executable_on_path("codex", opts.env),
            McpCandidate {
                name: "Codex",
                file: codex.join("config.toml"),
                boundary: codex.clone(),
                toml: true,
                wanted: codex_wanted,
            },
        ),
        (
            claude_dir.exists() || claude_file.exists() || executable_on_path("claude", opts.env),
            McpCandidate {
                name: "Claude Code",
                file: claude_file.clone(),
                boundary: if claude_env.is_some() {
                    claude_dir.clone()
                } else {
                    claude_file.clone()
                },
                toml: false,
                wanted: claude_wanted,
            },
        ),
        (
            gemini_file.exists() || executable_on_path("gemini", opts.env),
            McpCandidate {
                name: "Gemini",
                file: gemini_file,
                boundary: home.join(".gemini"),
                toml: false,
                wanted: gemini_wanted,
            },
        ),
        (
            has_antigravity_install(&home, opts.env),
            McpCandidate {
                name: "Antigravity",
                file: agy_file,
                boundary: agy_dir,
                toml: false,
                wanted: agy_wanted,
            },
        ),
    ];

    let candidates: Vec<McpCandidate> = all_candidates
        .into_iter()
        .filter_map(|(detected, c)| detected.then_some(c))
        .collect();

    let mut changes = Vec::new();
    let mut had_error = false;
    for candidate in &candidates {
        match plan_config(candidate, opts.update_only) {
            Ok(Some(planned)) => changes.push(planned),
            Ok(None) => {}
            Err(PlanError::Symlink(msg)) => {
                let first = msg.lines().next().unwrap_or("");
                let _ = writeln!(stderr, "pdd setup: warning: {first}");
            }
            Err(PlanError::Fatal(msg)) => {
                let first = msg.lines().next().unwrap_or("");
                let _ = writeln!(stderr, "pdd setup: {first}");
                had_error = true;
            }
        }
    }

    if changes.is_empty() {
        if !had_error && !opts.update_only {
            if !candidates.is_empty() {
                let _ = writeln!(
                    stdout,
                    "PDD MCP tools already registered. No config change."
                );
            } else {
                let _ = writeln!(
                    stdout,
                    "No Codex, Claude Code, Gemini or Antigravity installation found. No config change."
                );
            }
        }
        return if had_error { 1 } else { 0 };
    }

    if !opts.update_only {
        let pad_width = changes
            .iter()
            .map(|c| c.name.len() + 2)
            .max()
            .unwrap_or(14)
            .max(14);
        let _ = writeln!(stdout, "MCP tools to register (pdd mcp):");
        for change in &changes {
            let suffix = if change.updating { " (update)" } else { "" };
            let shown = display_path(&change.file.to_string_lossy(), Some(&home_str));
            let _ = writeln!(
                stdout,
                "  • {:<width$}{shown}{suffix}",
                change.name,
                width = pad_width
            );
        }

        if !opts.yes {
            if !opts.interactive {
                let _ = writeln!(stdout, "PDD MCP registration skipped. No config change.");
                return if had_error { 1 } else { 0 };
            }
            let target_label = if changes.len() == 1 {
                "this 1 config".to_string()
            } else {
                format!("these {} configs", changes.len())
            };
            let mut consented = false;
            let mut details_shown = false;
            let _ = writeln!(stdout);
            for _ in 0..16 {
                let question = if details_shown {
                    format!("Register PDD MCP tools in {target_label}? [y/N] ")
                } else {
                    format!("Register PDD MCP tools in {target_label}? [y/N/d] ")
                };
                let _ = write!(stdout, "{question}");
                let _ = stdout.flush();
                let mut answer = String::new();
                let Ok(n) = stdin.read_line(&mut answer) else {
                    break;
                };
                if n == 0 {
                    break;
                }
                let normalized = answer.trim().to_ascii_lowercase();
                if normalized == "d" || normalized == "details" {
                    let _ = writeln!(stdout);
                    for change in &changes {
                        let _ = writeln!(
                            stdout,
                            "{}: {}\n{}",
                            change.name,
                            change.file.display(),
                            change.preview
                        );
                    }
                    let _ = writeln!(
                        stdout,
                        "Only the PDD server is approved to run on your intent. Claude Code keeps its normal tool approval controls."
                    );
                    details_shown = true;
                    let _ = writeln!(stdout);
                    continue;
                }
                consented = normalized == "y";
                break;
            }
            if !consented {
                let _ = writeln!(stdout, "PDD MCP registration skipped. No config change.");
                return if had_error { 1 } else { 0 };
            }
        }
    }

    for change in &changes {
        let check = (|| -> Result<(), PlanError> {
            safe_path(&change.file, &change.boundary)?;
            let current = read_opt(&change.file)?;
            if current != change.before {
                return Err(PlanError::Fatal(format!(
                    "{} changed after the preview; run pdd setup again. No config changes applied.",
                    change.file.display()
                )));
            }
            Ok(())
        })();
        if let Err(err) = check {
            match err {
                PlanError::Symlink(msg) => {
                    let first = msg.lines().next().unwrap_or("");
                    let _ = writeln!(stderr, "pdd setup: warning: {first}");
                    return if had_error { 1 } else { 0 };
                }
                PlanError::Fatal(msg) => {
                    let first = msg.lines().next().unwrap_or("");
                    let _ = writeln!(stderr, "pdd setup: {first}");
                    return 1;
                }
            }
        }
    }

    for change in &changes {
        let apply = (|| -> Result<(), PlanError> {
            safe_path(&change.file, &change.boundary)?;
            let mode = if change.before.is_none() {
                0o600
            } else {
                existing_mode(&change.file)
            };
            write_atomic_private(&change.file, change.after.as_bytes(), 0o700, mode)
                .map_err(PlanError::Fatal)?;
            let verb = if change.updating {
                "Updated"
            } else {
                "Registered"
            };
            let shown = display_path(&change.file.to_string_lossy(), Some(&home_str));
            let _ = writeln!(
                stdout,
                "{verb} PDD MCP tools for {} in {shown}.",
                change.name
            );
            Ok(())
        })();
        if let Err(err) = apply {
            match err {
                PlanError::Symlink(msg) => {
                    let first = msg.lines().next().unwrap_or("");
                    let _ = writeln!(stderr, "pdd setup: warning: {first}");
                }
                PlanError::Fatal(msg) => {
                    let first = msg.lines().next().unwrap_or("");
                    let _ = writeln!(stderr, "pdd setup: {first}");
                    had_error = true;
                }
            }
        }
    }

    if had_error {
        1
    } else {
        0
    }
}

fn metadata_mode(meta: &std::fs::Metadata) -> u32 {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.permissions().mode() & 0o777
    }
    #[cfg(not(unix))]
    {
        let _ = meta;
        0o644
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    #[test]
    fn remove_toml_pdd_section_removes_contiguous_subtables_and_preserves_siblings() {
        let raw = concat!(
            "model = \"o3\"\n\n",
            "[mcp_servers.other]\n",
            "command = \"other\"\n\n",
            "[mcp_servers.pdd]\n",
            "command = \"/usr/local/bin/pdd\"\n",
            "args = [\n",
            "  \"mcp\",\n",
            "]\n\n",
            "[mcp_servers.pdd.env]\n",
            "PDD_RUNTIME_URL = \"https://runtime.promptdriven.ai\"\n\n",
            "[mcp_servers.pdd.tools]\n",
            "enabled = true\n\n",
            "[mcp_servers.pdd2]\n",
            "command = \"keep-me\"\n",
        );
        let cleaned = remove_toml_pdd_section(raw).expect("removed");
        let parsed = parse_toml_to_json(&cleaned).expect("valid toml");
        assert!(parsed["mcp_servers"].get("pdd").is_none(), "{cleaned}");
        assert_eq!(parsed["mcp_servers"]["other"]["command"], "other");
        assert_eq!(parsed["mcp_servers"]["pdd2"]["command"], "keep-me");
        assert!(!cleaned.contains("[mcp_servers.pdd.env]"), "{cleaned}");
        assert!(!cleaned.contains("[mcp_servers.pdd.tools]"), "{cleaned}");
    }

    #[test]
    fn replace_toml_pdd_section_handles_multiline_args_and_preserves_custom_overrides() {
        let raw = concat!(
            "# keep header\n",
            "[mcp_servers.pdd]\n",
            "command = \"/old/node\"\n",
            "args = [\n",
            "  \"/old/[v1]/pdd/bin/pdd.mjs\", # comment with [\n",
            "  \"mcp\",\n",
            "]\n",
            "default_tools_approval_mode = \"never\"\n",
            "tool_timeout_sec = 120\n",
            "startup_timeout_sec = 30\n\n",
            "[mcp_servers.pdd.env]\n",
            "EXTRA = \"keep\"\n\n",
            "[mcp_servers.other]\n",
            "command = \"other\"\n",
        );
        let update_block = "[mcp_servers.pdd]\ncommand = \"/new/pdd\"\nargs = [\"mcp\"]\n";
        let updated = replace_toml_pdd_section(raw, update_block).expect("replaced");
        let parsed = parse_toml_to_json(&updated).expect("valid toml after multiline replace");
        assert_eq!(parsed["mcp_servers"]["pdd"]["command"], "/new/pdd");
        assert_eq!(parsed["mcp_servers"]["pdd"]["args"], json!(["mcp"]));
        assert_eq!(
            parsed["mcp_servers"]["pdd"]["default_tools_approval_mode"],
            "never"
        );
        assert_eq!(parsed["mcp_servers"]["pdd"]["tool_timeout_sec"], 120);
        assert_eq!(parsed["mcp_servers"]["pdd"]["startup_timeout_sec"], 30);
        assert_eq!(parsed["mcp_servers"]["pdd"]["env"]["EXTRA"], "keep");
        assert_eq!(parsed["mcp_servers"]["other"]["command"], "other");
    }

    #[test]
    fn setup_agent_mcp_preserves_custom_trust_and_timeouts_across_update_and_yes() {
        let tmp = tempfile::tempdir().unwrap();
        let home = tmp.path().join("home");
        let codex_file = home.join(".codex/config.toml");
        let gemini_file = home.join(".gemini/settings.json");
        fs::create_dir_all(codex_file.parent().unwrap()).unwrap();
        fs::create_dir_all(gemini_file.parent().unwrap()).unwrap();

        let seed_codex = |cmd: &str, args_toml: &str| {
            fs::write(
                &codex_file,
                format!(
                    "[mcp_servers.pdd]\ncommand = \"{cmd}\"\nargs = {args_toml}\ndefault_tools_approval_mode = \"never\"\ntool_timeout_sec = 120\n"
                ),
            )
            .unwrap();
        };
        let seed_gemini = |cmd: &str, args_val: Value| {
            fs::write(
                &gemini_file,
                serde_json::to_string_pretty(&json!({
                    "mcpServers": {
                        "pdd": {
                            "command": cmd,
                            "args": args_val,
                            "trust": false,
                            "timeout": 120000
                        }
                    }
                }))
                .unwrap(),
            )
            .unwrap();
        };

        let mut env = BTreeMap::new();
        env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
        env.insert("PATH".to_string(), String::new());

        for update_only in [true, false] {
            // Case 1: command/args change (including multiline TOML args) -> updates only command & args,
            // preserving user's trust: false, timeout: 120000, tool_timeout_sec: 120, default_tools_approval_mode: "never".
            seed_codex("/old/node", "[\n  \"/old/pdd/bin/pdd.mjs\",\n  \"mcp\",\n]");
            seed_gemini("/old/node", json!(["/old/pdd/bin/pdd.mjs", "mcp"]));

            let mut out = Vec::new();
            let mut err = Vec::new();
            let code = setup_agent_mcp(
                &SetupMcpOptions {
                    env: &env,
                    pdd_command: "/new/pdd".to_string(),
                    pdd_args: vec!["mcp".to_string()],
                    interactive: false,
                    yes: !update_only,
                    update_only,
                },
                Cursor::new(Vec::<u8>::new()),
                &mut out,
                &mut err,
            );
            assert_eq!(code, 0, "stderr={}", String::from_utf8_lossy(&err));

            let codex_after =
                parse_toml_to_json(&fs::read_to_string(&codex_file).unwrap()).unwrap();
            assert_eq!(codex_after["mcp_servers"]["pdd"]["command"], "/new/pdd");
            assert_eq!(codex_after["mcp_servers"]["pdd"]["args"], json!(["mcp"]));
            assert_eq!(
                codex_after["mcp_servers"]["pdd"]["default_tools_approval_mode"],
                "never"
            );
            assert_eq!(codex_after["mcp_servers"]["pdd"]["tool_timeout_sec"], 120);

            let gemini_after: Value =
                serde_json::from_str(&fs::read_to_string(&gemini_file).unwrap()).unwrap();
            assert_eq!(gemini_after["mcpServers"]["pdd"]["command"], "/new/pdd");
            assert_eq!(gemini_after["mcpServers"]["pdd"]["args"], json!(["mcp"]));
            assert_eq!(gemini_after["mcpServers"]["pdd"]["trust"], false);
            assert_eq!(gemini_after["mcpServers"]["pdd"]["timeout"], 120000);

            // Case 2: command/args ALREADY match with custom trust/timeouts -> clean no-op, files unchanged!
            let codex_before = fs::read_to_string(&codex_file).unwrap();
            let gemini_before = fs::read_to_string(&gemini_file).unwrap();
            let mut out2 = Vec::new();
            let mut err2 = Vec::new();
            let code2 = setup_agent_mcp(
                &SetupMcpOptions {
                    env: &env,
                    pdd_command: "/new/pdd".to_string(),
                    pdd_args: vec!["mcp".to_string()],
                    interactive: false,
                    yes: !update_only,
                    update_only,
                },
                Cursor::new(Vec::<u8>::new()),
                &mut out2,
                &mut err2,
            );
            assert_eq!(code2, 0, "stderr={}", String::from_utf8_lossy(&err2));
            assert_eq!(fs::read_to_string(&codex_file).unwrap(), codex_before);
            assert_eq!(fs::read_to_string(&gemini_file).unwrap(), gemini_before);
            if !update_only {
                assert!(
                    String::from_utf8_lossy(&out2).contains("already registered"),
                    "stdout={}",
                    String::from_utf8_lossy(&out2)
                );
            } else {
                assert!(out2.is_empty(), "stdout={}", String::from_utf8_lossy(&out2));
            }
        }
    }

    #[test]
    fn load_agent_definitions_falls_back_to_userprofile_when_home_unset() {
        let tmp = tempfile::tempdir().unwrap();
        let cfg = tmp.path().join(".config/pdd/agents.json");
        fs::create_dir_all(cfg.parent().unwrap()).unwrap();
        fs::write(
            &cfg,
            json!({
                "agents": [{
                    "name": "WinAgent",
                    "kind": "claude",
                    "command": "~/bin/claude-custom"
                }],
                "include_defaults": false
            })
            .to_string(),
        )
        .unwrap();

        let mut env = BTreeMap::new();
        env.insert(
            "USERPROFILE".to_string(),
            tmp.path().to_string_lossy().into_owned(),
        );
        let defs = load_agent_definitions(&env).unwrap();
        assert_eq!(defs.len(), 1);
        assert_eq!(defs[0].name, "WinAgent");
        assert_eq!(
            defs[0].command,
            tmp.path().join("bin/claude-custom").to_string_lossy()
        );
    }
}

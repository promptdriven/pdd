// Prompt: prompts/cli/login-pool.prompt.md

//! Codex home baseline, symlink guards, path mirroring, and config writeback normalization
//! matching `src/accounts/codex-mirror.mjs`.

use crate::cloud::state::resolve_home_dir;
use crate::config::codex_rollout_repair::is_pdd_temporary_codex_runtime_hook_key;
use crate::core::toml_codec::{
    format_toml_key, format_toml_value, parse_codex_toml_quiet, serialize_toml_config,
};
use crate::core::types::CloudAccountsError;
use pdd_infra::fs_safe::{is_path_at_or_inside, resolve_absolute, write_atomic_private};
use pdd_infra::fs_safe::{open_options_mode, set_unix_mode};
use regex::Regex;
use serde_json::{Map, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use uuid::Uuid;

pub const MIRRORED_CODEX_DOT_TMP_ENTRIES: &[&str] = &[
    "bundled-marketplaces",
    "marketplaces",
    "plugins",
    "plugins.sha",
];
const USER_CODEX_BASELINE_DIRS: &[&str] = &[
    "sessions",
    "archived_sessions",
    "plugins",
    "skills",
    "rules",
    "memories",
];
const USER_CODEX_BASELINE_DOT_TMP_DIRS: &[&str] =
    &["bundled-marketplaces", "marketplaces", "plugins"];

const ISOLATED_CODEX_HOME_EXACT: &[&str] = &[
    ".",
    "..",
    ".ds_store",
    "auth.json",
    "auth.lock",
    "config.toml",
    ".config.toml.merge-lock",
    "model-switch-backups",
    "app-server-daemon",
    "app-server-control",
    "ipc",
    "tmp",
    ".tmp",
    "log",
    "logs_2.sqlite",
    "logs_2.sqlite-wal",
    "logs_2.sqlite-shm",
    "models_cache.json",
    "shell_snapshots",
    ".sqlite-maintenance.lock",
    "installation_id",
    ".codex-global-state.json",
    "version.json",
    "vendor_imports",
];

pub fn is_isolated_codex_home_entry(name: &str) -> bool {
    static TMP_RE: OnceLock<Regex> = OnceLock::new();
    static BAK_RE: OnceLock<Regex> = OnceLock::new();
    static LOGS_RE: OnceLock<Regex> = OnceLock::new();

    if name.is_empty() || name.contains('/') || name.contains('\\') {
        return true;
    }
    let lower = name.to_ascii_lowercase();
    if matches!(
        lower.as_str(),
        "session_index.jsonl.lock" | "slash_command_usage.lock" | "mcp-oauth-locks"
    ) {
        return false;
    }
    if ISOLATED_CODEX_HOME_EXACT.contains(&lower.as_str()) {
        return true;
    }
    if lower.starts_with("auth.json")
        || lower.starts_with("config.toml")
        || lower == "tmp"
        || lower == ".tmp"
        || lower.starts_with(".tmp")
        || lower.ends_with(".tmp")
        || lower.ends_with(".lock")
        || lower.ends_with("-lock")
        || lower.ends_with(".sqlite")
        || lower.ends_with(".sqlite3")
        || lower.contains(".sqlite-")
        || lower.contains(".sqlite3-")
        || lower.ends_with("-wal")
        || lower.ends_with("-shm")
        || lower.ends_with("-journal")
    {
        return true;
    }
    let tmp_re = TMP_RE.get_or_init(|| Regex::new(r"(?i)\.tmp[._~-]").expect("re"));
    let bak_re = BAK_RE.get_or_init(|| Regex::new(r"(?i)\.bak[^/]*$").expect("re"));
    let logs_re = LOGS_RE.get_or_init(|| Regex::new(r"(?i)^logs_.*\.sqlite").expect("re"));
    tmp_re.is_match(&lower) || bak_re.is_match(&lower) || logs_re.is_match(&lower)
}

pub fn assert_no_symlink_codex_path(target_path: &Path) -> Result<(), CloudAccountsError> {
    if let Some(parent) = target_path.parent() {
        match fs::symlink_metadata(parent) {
            Ok(st) => {
                if st.file_type().is_symlink() || !st.file_type().is_dir() {
                    return Err(CloudAccountsError::new(
                        format!(
                            "Refusing symlink or non-directory Codex folder at {}.",
                            parent.display()
                        ),
                        "symlink_refused",
                    ));
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => {
                return Err(CloudAccountsError::new(
                    format!("lstat {}: {e}", parent.display()),
                    "io_error",
                ));
            }
        }
    }
    match fs::symlink_metadata(target_path) {
        Ok(st) => {
            if st.file_type().is_symlink() || !st.file_type().is_file() {
                return Err(CloudAccountsError::new(
                    format!(
                        "Refusing symlink or non-regular Codex file at {}.",
                        target_path.display()
                    ),
                    "symlink_refused",
                ));
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => {
            return Err(CloudAccountsError::new(
                format!("lstat {}: {e}", target_path.display()),
                "io_error",
            ));
        }
    }
    Ok(())
}

#[derive(Debug, Clone)]
pub struct ResolvedCodexConfigTarget {
    exists: bool,
    read_path: Option<PathBuf>,
    write_path: PathBuf,
    is_symlink: bool,
}

impl ResolvedCodexConfigTarget {
    pub fn exists(&self) -> bool {
        self.exists
    }

    pub fn read_path(&self) -> Option<&Path> {
        self.read_path.as_deref()
    }

    pub fn write_path(&self) -> &Path {
        &self.write_path
    }

    pub fn is_symlink(&self) -> bool {
        self.is_symlink
    }
}

pub fn resolve_user_codex_config_target(
    user_config_path: &Path,
    disallowed_roots: &[PathBuf],
    strict: bool,
) -> Result<ResolvedCodexConfigTarget, CloudAccountsError> {
    let reject_or_skip = |msg: String| -> Result<ResolvedCodexConfigTarget, CloudAccountsError> {
        if strict {
            Err(CloudAccountsError::new(msg, "symlink_refused"))
        } else {
            Ok(ResolvedCodexConfigTarget {
                exists: false,
                read_path: None,
                write_path: user_config_path.to_path_buf(),
                is_symlink: false,
            })
        }
    };

    if let Some(parent) = user_config_path.parent() {
        match fs::symlink_metadata(parent) {
            Ok(st) => {
                if st.file_type().is_symlink() || !st.file_type().is_dir() {
                    return reject_or_skip(format!(
                        "Refusing symlink or non-directory Codex folder at {}.",
                        parent.display()
                    ));
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound || !strict => {
                return Ok(ResolvedCodexConfigTarget {
                    exists: false,
                    read_path: None,
                    write_path: user_config_path.to_path_buf(),
                    is_symlink: false,
                });
            }
            Err(e) => {
                return Err(CloudAccountsError::new(
                    format!("lstat {}: {e}", parent.display()),
                    "io_error",
                ));
            }
        }
    }

    let file_stat = match fs::symlink_metadata(user_config_path) {
        Ok(st) => st,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound || !strict => {
            return Ok(ResolvedCodexConfigTarget {
                exists: false,
                read_path: None,
                write_path: user_config_path.to_path_buf(),
                is_symlink: false,
            });
        }
        Err(e) => {
            return Err(CloudAccountsError::new(
                format!("lstat {}: {e}", user_config_path.display()),
                "io_error",
            ));
        }
    };

    if !file_stat.file_type().is_symlink() {
        if file_stat.file_type().is_file() {
            return Ok(ResolvedCodexConfigTarget {
                exists: true,
                read_path: Some(user_config_path.to_path_buf()),
                write_path: user_config_path.to_path_buf(),
                is_symlink: false,
            });
        }
        return reject_or_skip(format!(
            "Refusing symlink or non-regular Codex file at {}.",
            user_config_path.display()
        ));
    }

    let Ok(real_target) = fs::canonicalize(user_config_path) else {
        return reject_or_skip(format!(
            "Refusing symlink or non-regular Codex file at {}.",
            user_config_path.display()
        ));
    };
    if !fs::metadata(&real_target).is_ok_and(|m| m.file_type().is_file()) {
        return reject_or_skip(format!(
            "Refusing symlink or non-regular Codex file at {}.",
            user_config_path.display()
        ));
    }
    if let Some(target_parent) = real_target.parent() {
        let ok_parent = fs::symlink_metadata(target_parent)
            .is_ok_and(|st| !st.file_type().is_symlink() && st.file_type().is_dir());
        if !ok_parent {
            return reject_or_skip(format!(
                "Refusing symlink or non-directory Codex folder at {}.",
                target_parent.display()
            ));
        }
    }

    for root in disallowed_roots {
        if root.as_os_str().is_empty() {
            continue;
        }
        if is_path_at_or_inside(&real_target, root) {
            return reject_or_skip(format!(
                "Refusing symlink or non-regular Codex file at {}.",
                user_config_path.display()
            ));
        }
        if let Ok(real_root) = fs::canonicalize(root) {
            if is_path_at_or_inside(&real_target, &real_root) {
                return reject_or_skip(format!(
                    "Refusing symlink or non-regular Codex file at {}.",
                    user_config_path.display()
                ));
            }
        }
    }

    Ok(ResolvedCodexConfigTarget {
        exists: true,
        read_path: Some(real_target.clone()),
        write_path: real_target,
        is_symlink: true,
    })
}

pub fn canonicalize_codex_path(target_path: &Path) -> PathBuf {
    let resolved = resolve_absolute(target_path);
    let mut cur = resolved.clone();
    let mut trailing = Vec::new();
    loop {
        if let Ok(real_base) = fs::canonicalize(&cur) {
            let mut out = real_base;
            for seg in trailing.into_iter().rev() {
                out.push(seg);
            }
            return out;
        }
        let Some(parent) = cur.parent() else {
            return resolved;
        };
        if parent == cur {
            return resolved;
        }
        if let Some(name) = cur.file_name() {
            trailing.push(name.to_os_string());
        }
        cur = parent.to_path_buf();
    }
}

fn expand_tilde_path(raw_path: &str, env: &BTreeMap<String, String>) -> String {
    if let Some(rest) = raw_path
        .strip_prefix("~/")
        .or_else(|| raw_path.strip_prefix("~\\"))
    {
        return resolve_home_dir(env)
            .join(rest)
            .to_string_lossy()
            .into_owned();
    }
    raw_path.to_string()
}

fn strip_codex_home_prefix(
    raw_path: &str,
    prefixes: &[String],
    env: &BTreeMap<String, String>,
) -> Option<String> {
    if raw_path.is_empty() {
        return None;
    }
    let expanded = expand_tilde_path(raw_path, env);
    for prefix in prefixes {
        if prefix.is_empty() {
            continue;
        }
        if let Some(rest) = expanded.strip_prefix(&format!("{prefix}/")) {
            return Some(rest.to_string());
        }
        if let Some(rest) = expanded.strip_prefix(&format!("{prefix}\\")) {
            return Some(rest.to_string());
        }
    }
    None
}

fn is_mirrored_codex_relative_path(rel_path: &str) -> bool {
    if rel_path.is_empty() {
        return false;
    }
    let segments: Vec<&str> = rel_path
        .split(['/', '\\'])
        .filter(|s| !s.is_empty())
        .collect();
    if segments.is_empty() {
        return false;
    }
    if segments[0].eq_ignore_ascii_case(".tmp") {
        return segments.len() >= 2 && MIRRORED_CODEX_DOT_TMP_ENTRIES.contains(&segments[1]);
    }
    !is_isolated_codex_home_entry(segments[0])
}

struct MirrorMappings {
    marketplace_sources: Vec<(String, String)>,
    hook_states: Vec<(String, Map<String, Value>)>,
}

fn collect_codex_home_mirror_mappings(
    parsed: &Map<String, Value>,
    user_codex_home: Option<&Path>,
    runtime_codex_home: Option<&Path>,
    env: &BTreeMap<String, String>,
) -> MirrorMappings {
    let (Some(u_home), Some(r_home)) = (user_codex_home, runtime_codex_home) else {
        return MirrorMappings {
            marketplace_sources: Vec::new(),
            hook_states: Vec::new(),
        };
    };
    let resolved_user = resolve_absolute(u_home);
    let real_user = canonicalize_codex_path(&resolved_user);
    let resolved_rt = resolve_absolute(r_home);
    let real_rt = canonicalize_codex_path(&resolved_rt);
    if real_user == real_rt || resolved_user == resolved_rt {
        return MirrorMappings {
            marketplace_sources: Vec::new(),
            hook_states: Vec::new(),
        };
    }

    let mut prefix_set = BTreeSet::new();
    prefix_set.insert(real_user.to_string_lossy().into_owned());
    prefix_set.insert(resolved_user.to_string_lossy().into_owned());
    let mut user_prefixes: Vec<String> = prefix_set.into_iter().collect();
    user_prefixes.sort_by_key(|a| std::cmp::Reverse(a.len()));

    let mut marketplace_sources = Vec::new();
    if let Some(markets) = parsed.get("marketplaces").and_then(Value::as_object) {
        for (name, table_val) in markets {
            let Some(table) = table_val.as_object() else {
                continue;
            };
            let Some(source) = table.get("source").and_then(Value::as_str) else {
                continue;
            };
            let Some(rel) = strip_codex_home_prefix(source.trim(), &user_prefixes, env) else {
                continue;
            };
            if !is_mirrored_codex_relative_path(&rel) {
                continue;
            }
            let mut dest = real_rt.clone();
            for seg in rel.split(['/', '\\']).filter(|s| !s.is_empty()) {
                dest.push(seg);
            }
            marketplace_sources.push((name.clone(), dest.to_string_lossy().into_owned()));
        }
    }

    let mut hook_states = Vec::new();
    if let Some(state_tbl) = parsed
        .get("hooks")
        .and_then(|h| h.get("state"))
        .and_then(Value::as_object)
    {
        let rt_str = real_rt.to_string_lossy();
        for (key, entry_val) in state_tbl {
            let Some(entry) = entry_val.as_object() else {
                continue;
            };
            let Some(rest) = strip_codex_home_prefix(key, &user_prefixes, env) else {
                continue;
            };
            let rel_part = rest.split(':').next().unwrap_or("");
            if !is_mirrored_codex_relative_path(rel_part) {
                continue;
            }
            hook_states.push((format!("{rt_str}/{rest}"), entry.clone()));
        }
    }

    MirrorMappings {
        marketplace_sources,
        hook_states,
    }
}

pub fn remap_codex_home_config_object(
    config_data: &Map<String, Value>,
    user_codex_home: Option<&Path>,
    runtime_codex_home: Option<&Path>,
    env: &BTreeMap<String, String>,
) -> Map<String, Value> {
    let mappings =
        collect_codex_home_mirror_mappings(config_data, user_codex_home, runtime_codex_home, env);
    let homes_differ = match (user_codex_home, runtime_codex_home) {
        (Some(u), Some(r)) => canonicalize_codex_path(u) != canonicalize_codex_path(r),
        _ => false,
    };
    let needs_allow_symlink =
        homes_differ && !config_data.contains_key("allow_symlinked_codex_home");
    if mappings.marketplace_sources.is_empty()
        && mappings.hook_states.is_empty()
        && !needs_allow_symlink
    {
        return config_data.clone();
    }

    let mut next = config_data.clone();
    if needs_allow_symlink {
        next.insert("allow_symlinked_codex_home".to_string(), Value::Bool(true));
    }
    if !mappings.marketplace_sources.is_empty() {
        if let Some(Value::Object(mut markets)) = next.remove("marketplaces") {
            for (name, rewritten) in mappings.marketplace_sources {
                if let Some(Value::Object(mut entry)) = markets.remove(&name) {
                    entry.insert("source".to_string(), Value::String(rewritten));
                    markets.insert(name, Value::Object(entry));
                }
            }
            next.insert("marketplaces".to_string(), Value::Object(markets));
        }
    }
    if !mappings.hook_states.is_empty() {
        if let Some(Value::Object(mut hooks)) = next.remove("hooks") {
            if let Some(Value::Object(mut state_tbl)) = hooks.remove("state") {
                for (rewritten_key, entry) in mappings.hook_states {
                    state_tbl.insert(rewritten_key, Value::Object(entry));
                }
                hooks.insert("state".to_string(), Value::Object(state_tbl));
            }
            next.insert("hooks".to_string(), Value::Object(hooks));
        }
    }
    next
}

pub fn build_codex_home_mirror_cli_args(
    user_codex_home: Option<&Path>,
    runtime_codex_home: Option<&Path>,
    user_config_text: Option<&str>,
    env: &BTreeMap<String, String>,
) -> Vec<String> {
    static BARE_NAME_RE: OnceLock<Regex> = OnceLock::new();
    let parsed = parse_codex_toml_quiet(user_config_text);
    let mut args = Vec::new();
    let homes_differ = match (user_codex_home, runtime_codex_home) {
        (Some(u), Some(r)) => canonicalize_codex_path(u) != canonicalize_codex_path(r),
        _ => false,
    };
    let explicitly_false = parsed
        .as_ref()
        .and_then(|p| p.get("allow_symlinked_codex_home"))
        .and_then(Value::as_bool)
        == Some(false);
    if homes_differ && !explicitly_false {
        args.push("-c".to_string());
        args.push("allow_symlinked_codex_home=true".to_string());
    }
    let Some(parsed_doc) = parsed else {
        return args;
    };
    let mappings =
        collect_codex_home_mirror_mappings(&parsed_doc, user_codex_home, runtime_codex_home, env);
    let bare_re = BARE_NAME_RE.get_or_init(|| Regex::new(r"^[A-Za-z0-9_-]+$").expect("re"));
    let mut inline_markets = Vec::new();
    for (name, rewritten) in mappings.marketplace_sources {
        let q_rewritten = serde_json::to_string(&rewritten).unwrap_or_else(|_| "\"\"".to_string());
        if bare_re.is_match(&name) {
            args.push("-c".to_string());
            args.push(format!("marketplaces.{name}.source={q_rewritten}"));
        } else {
            let q_name = serde_json::to_string(&name).unwrap_or_else(|_| "\"\"".to_string());
            inline_markets.push(format!("{q_name} = {{ source = {q_rewritten} }}"));
        }
    }
    if !inline_markets.is_empty() {
        args.push("-c".to_string());
        args.push(format!("marketplaces={{ {} }}", inline_markets.join(", ")));
    }

    let mut hook_state_entries = Vec::new();
    for (rewritten_key, entry) in mappings.hook_states {
        let mut fields = Vec::new();
        for (field, value) in entry {
            if value.is_null() {
                continue;
            }
            fields.push(format!(
                "{} = {}",
                format_toml_key(&field),
                format_toml_value(&value)
            ));
        }
        if !fields.is_empty() {
            let q_key =
                serde_json::to_string(&rewritten_key).unwrap_or_else(|_| "\"\"".to_string());
            hook_state_entries.push(format!("{q_key} = {{ {} }}", fields.join(", ")));
        }
    }
    if !hook_state_entries.is_empty() {
        args.push("-c".to_string());
        args.push(format!(
            "hooks.state={{ {} }}",
            hook_state_entries.join(", ")
        ));
    }
    args
}

fn collect_runtime_writeback_prefixes(
    runtime_codex_home: &Path,
) -> (PathBuf, PathBuf, Vec<String>) {
    let resolved_rt = resolve_absolute(runtime_codex_home);
    let real_rt = canonicalize_codex_path(&resolved_rt);
    let mut set = BTreeSet::new();
    set.insert(real_rt.to_string_lossy().into_owned());
    set.insert(resolved_rt.to_string_lossy().into_owned());
    let mut prefixes: Vec<String> = set.into_iter().collect();
    prefixes.sort_by_key(|a| std::cmp::Reverse(a.len()));
    (resolved_rt, real_rt, prefixes)
}

fn contains_pdd_temp_runtime_marker(content: &str) -> bool {
    content.contains("codex-runtime/")
        || content.contains("codex-runtime\\")
        || content.contains("agy-runtime/")
        || content.contains("agy-runtime\\")
        || content.contains("agy-rt/")
        || content.contains("agy-rt\\")
        || content.contains("codex-home/")
        || content.contains("codex-home\\")
}

fn collect_user_writeback_prefixes(user_codex_home: &Path) -> (PathBuf, Vec<String>) {
    let resolved_user = resolve_absolute(user_codex_home);
    let real_user = canonicalize_codex_path(&resolved_user);
    let mut set = BTreeSet::new();
    set.insert(real_user.to_string_lossy().into_owned());
    set.insert(resolved_user.to_string_lossy().into_owned());
    let mut prefixes: Vec<String> = set.into_iter().collect();
    prefixes.sort_by_key(|a| std::cmp::Reverse(a.len()));
    (resolved_user, prefixes)
}

pub fn needs_codex_config_writeback_normalization(
    runtime_codex_home: &Path,
    user_config_path: &Path,
    before_content: Option<&str>,
) -> bool {
    let (resolved_rt, real_rt, prefixes) = collect_runtime_writeback_prefixes(runtime_codex_home);
    let Ok(target) =
        resolve_user_codex_config_target(user_config_path, &[resolved_rt, real_rt], false)
    else {
        return false;
    };
    let Some(read_path) = target.read_path() else {
        return false;
    };
    let Ok(after_content) = fs::read_to_string(read_path) else {
        return false;
    };
    let has_active_prefix = prefixes
        .iter()
        .any(|p| !p.is_empty() && after_content.contains(p.as_str()));
    let has_temp_marker = contains_pdd_temp_runtime_marker(&after_content);
    if !has_active_prefix && !has_temp_marker {
        return false;
    }
    if before_content.is_some_and(|b| b == after_content) {
        let user_prefixes = user_config_path
            .parent()
            .map(|p| collect_user_writeback_prefixes(p).1)
            .unwrap_or_default();
        let empty_env = BTreeMap::new();
        return parse_codex_toml_quiet(Some(&after_content))
            .and_then(|doc| {
                doc.get("hooks")
                    .and_then(Value::as_object)
                    .and_then(|h| h.get("state"))
                    .and_then(Value::as_object)
                    .map(|state_tbl| {
                        state_tbl.keys().any(|k| {
                            is_pdd_temporary_codex_runtime_hook_key(
                                k,
                                &user_prefixes,
                                &prefixes,
                                &empty_env,
                            )
                        })
                    })
            })
            .unwrap_or(false);
    }
    true
}

pub fn normalize_codex_config_writeback(
    user_codex_home: &Path,
    runtime_codex_home: &Path,
    user_config_path: &Path,
    before_content: Option<&str>,
    env: &BTreeMap<String, String>,
) -> bool {
    let (resolved_user, user_prefixes) = collect_user_writeback_prefixes(user_codex_home);
    let (resolved_rt, real_rt, prefixes) = collect_runtime_writeback_prefixes(runtime_codex_home);
    let Ok(target) =
        resolve_user_codex_config_target(user_config_path, &[resolved_rt, real_rt], false)
    else {
        return false;
    };
    let Some(read_path) = target.read_path() else {
        return false;
    };
    let Ok(after_content) = fs::read_to_string(read_path) else {
        return false;
    };
    let has_active_prefix = prefixes
        .iter()
        .any(|p| !p.is_empty() && after_content.contains(p.as_str()));
    let has_temp_marker = contains_pdd_temp_runtime_marker(&after_content);
    if !has_active_prefix && !has_temp_marker {
        return false;
    }
    let unchanged_from_before = before_content.is_some_and(|b| b == after_content);
    let Some(parsed) = parse_codex_toml_quiet(Some(&after_content)) else {
        return false;
    };

    let mut changed = false;
    let mut next = parsed.clone();
    if !unchanged_from_before {
        if let Some(markets) = parsed.get("marketplaces").and_then(Value::as_object) {
            let mut next_markets = markets.clone();
            let mut m_changed = false;
            for (name, table_val) in markets {
                let Some(table) = table_val.as_object() else {
                    continue;
                };
                let Some(source) = table.get("source").and_then(Value::as_str) else {
                    continue;
                };
                let Some(rel) = strip_codex_home_prefix(source.trim(), &prefixes, env) else {
                    continue;
                };
                if !is_mirrored_codex_relative_path(&rel) {
                    continue;
                }
                let mut dest = resolved_user.clone();
                for seg in rel.split(['/', '\\']).filter(|s| !s.is_empty()) {
                    dest.push(seg);
                }
                let mut new_tbl = table.clone();
                new_tbl.insert(
                    "source".to_string(),
                    Value::String(dest.to_string_lossy().into_owned()),
                );
                next_markets.insert(name.clone(), Value::Object(new_tbl));
                m_changed = true;
            }
            if m_changed {
                next.insert("marketplaces".to_string(), Value::Object(next_markets));
                changed = true;
            }
        }
    }

    let mut stripped_hook_keys = BTreeSet::new();
    if let Some(hooks) = parsed.get("hooks").and_then(Value::as_object) {
        if let Some(state_tbl) = hooks.get("state").and_then(Value::as_object) {
            let mut next_state = Map::new();
            let mut hooks_changed = false;
            for (key, entry) in state_tbl {
                if is_pdd_temporary_codex_runtime_hook_key(key, &user_prefixes, &prefixes, env) {
                    stripped_hook_keys.insert(key.clone());
                    hooks_changed = true;
                    continue;
                }
                if !next_state.contains_key(key) {
                    next_state.insert(key.clone(), entry.clone());
                }
            }
            if hooks_changed {
                let mut next_hooks = hooks.clone();
                if next_state.is_empty() {
                    next_hooks.remove("state");
                } else {
                    next_hooks.insert("state".to_string(), Value::Object(next_state));
                }
                if next_hooks.is_empty() {
                    next.remove("hooks");
                } else {
                    next.insert("hooks".to_string(), Value::Object(next_hooks));
                }
                changed = true;
            }
        }
    }

    if !changed {
        return false;
    }
    let write_path = target.write_path();
    if let Some(surgical) = surgically_normalize_codex_toml(
        &after_content,
        &parsed,
        &next,
        &resolved_user,
        &prefixes,
        &stripped_hook_keys,
        env,
    ) {
        return write_atomic_private(write_path, surgical.as_bytes(), 0o700, 0o600).is_ok();
    }
    let Ok(serialized) = serialize_toml_config(&next, &write_path.to_string_lossy()) else {
        return false;
    };
    write_atomic_private(write_path, serialized.as_bytes(), 0o700, 0o600).is_ok()
}

fn toml_escape_basic_string(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\t' => out.push_str("\\t"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            _ => out.push(ch),
        }
    }
    out
}

fn apply_basic_toml_replacements(segment: &str, replacements: &[(String, String)]) -> String {
    let mut out = segment.to_string();
    for (from, to) in replacements {
        let escaped_from = toml_escape_basic_string(from);
        if out.contains(escaped_from.as_str()) {
            let escaped_to = toml_escape_basic_string(to);
            out = out.replace(escaped_from.as_str(), escaped_to.as_str());
        }
    }
    out
}

fn apply_literal_toml_replacements(
    segment: &str,
    replacements: &[(String, String)],
    multiline: bool,
) -> String {
    let mut out = segment.to_string();
    let forbidden = if multiline { "'''" } else { "'" };
    for (from, to) in replacements {
        if to.contains(forbidden) {
            continue;
        }
        if out.contains(from.as_str()) {
            out = out.replace(from.as_str(), to.as_str());
        }
    }
    out
}

fn rewrite_toml_quoted_strings(source: &str, replacements: &[(String, String)]) -> String {
    let bytes = source.as_bytes();
    let mut out = String::with_capacity(source.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'#' {
            let start = i;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            out.push_str(&source[start..i]);
            continue;
        }
        if bytes[i..].starts_with(b"\"\"\"") {
            out.push_str("\"\"\"");
            i += 3;
            let start = i;
            let mut closed = false;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    // Advance past ASCII backslash and the full next UTF-8 codepoint.
                    i += 1;
                    if i < bytes.len() {
                        i += source[i..].chars().next().map_or(0, char::len_utf8);
                    }
                    continue;
                }
                if bytes[i..].starts_with(b"\"\"\"") {
                    let mut end = i;
                    while end + 3 < bytes.len() && bytes[end + 3] == b'"' && end - i < 2 {
                        end += 1;
                    }
                    out.push_str(&apply_basic_toml_replacements(
                        &source[start..end],
                        replacements,
                    ));
                    out.push_str("\"\"\"");
                    i = end + 3;
                    closed = true;
                    break;
                }
                i += 1;
            }
            if !closed {
                out.push_str(&source[start..]);
            }
            continue;
        }
        if bytes[i..].starts_with(b"'''") {
            out.push_str("'''");
            i += 3;
            let start = i;
            if let Some(rel_end) = source[start..].find("'''") {
                let mut end = start + rel_end;
                while end + 3 < bytes.len()
                    && bytes[end + 3] == b'\''
                    && end - (start + rel_end) < 2
                {
                    end += 1;
                }
                out.push_str(&apply_literal_toml_replacements(
                    &source[start..end],
                    replacements,
                    true,
                ));
                out.push_str("'''");
                i = end + 3;
            } else {
                out.push_str(&source[start..]);
                i = bytes.len();
            }
            continue;
        }
        if bytes[i] == b'"' {
            out.push('"');
            i += 1;
            let start = i;
            let mut closed = false;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    // Advance past ASCII backslash and the full next UTF-8 codepoint.
                    i += 1;
                    if i < bytes.len() {
                        i += source[i..].chars().next().map_or(0, char::len_utf8);
                    }
                    continue;
                }
                if bytes[i] == b'"' {
                    out.push_str(&apply_basic_toml_replacements(
                        &source[start..i],
                        replacements,
                    ));
                    out.push('"');
                    i += 1;
                    closed = true;
                    break;
                }
                i += 1;
            }
            if !closed {
                out.push_str(&source[start..]);
            }
            continue;
        }
        if bytes[i] == b'\'' {
            out.push('\'');
            i += 1;
            let start = i;
            if let Some(rel_end) = source[start..].find('\'') {
                let end = start + rel_end;
                out.push_str(&apply_literal_toml_replacements(
                    &source[start..end],
                    replacements,
                    false,
                ));
                out.push('\'');
                i = end + 1;
            } else {
                out.push_str(&source[start..]);
                i = bytes.len();
            }
            continue;
        }
        let ch = source[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TomlMultiStringState {
    None,
    BasicMulti,
    LiteralMulti,
}

fn advance_toml_multiline_state(line: &str, state: &mut TomlMultiStringState) {
    let bytes = line.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        match *state {
            TomlMultiStringState::None => {
                if bytes[i] == b'#' {
                    break;
                }
                if bytes[i..].starts_with(b"\"\"\"") {
                    *state = TomlMultiStringState::BasicMulti;
                    i += 3;
                    continue;
                }
                if bytes[i..].starts_with(b"'''") {
                    *state = TomlMultiStringState::LiteralMulti;
                    i += 3;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    while i < bytes.len() {
                        if bytes[i] == b'\\' {
                            i += 1;
                            if i < bytes.len() {
                                i += line[i..].chars().next().map_or(0, char::len_utf8);
                            }
                            continue;
                        }
                        if bytes[i] == b'"' {
                            i += 1;
                            break;
                        }
                        i += 1;
                    }
                    continue;
                }
                if bytes[i] == b'\'' {
                    i += 1;
                    while i < bytes.len() {
                        if bytes[i] == b'\'' {
                            i += 1;
                            break;
                        }
                        i += 1;
                    }
                    continue;
                }
                i += line[i..].chars().next().map_or(1, char::len_utf8);
            }
            TomlMultiStringState::BasicMulti => {
                if bytes[i] == b'\\' {
                    i += 1;
                    if i < bytes.len() {
                        i += line[i..].chars().next().map_or(0, char::len_utf8);
                    }
                    continue;
                }
                if bytes[i..].starts_with(b"\"\"\"") {
                    i += 3;
                    while i < bytes.len() && bytes[i] == b'"' {
                        i += 1;
                    }
                    *state = TomlMultiStringState::None;
                    continue;
                }
                i += line[i..].chars().next().map_or(1, char::len_utf8);
            }
            TomlMultiStringState::LiteralMulti => {
                if bytes[i..].starts_with(b"'''") {
                    i += 3;
                    while i < bytes.len() && bytes[i] == b'\'' {
                        i += 1;
                    }
                    *state = TomlMultiStringState::None;
                    continue;
                }
                i += line[i..].chars().next().map_or(1, char::len_utf8);
            }
        }
    }
}

fn extract_hook_state_table_header_key(trimmed_line: &str) -> Option<String> {
    if !trimmed_line.starts_with('[') || trimmed_line.starts_with("[[") {
        return None;
    }
    let probe = format!("{trimmed_line}\n__pdd_probe = 1\n");
    let doc: toml::Value = toml::from_str(&probe).ok()?;
    let root = doc.as_table()?;
    if root.len() != 1 {
        return None;
    }
    let hooks = root.get("hooks")?.as_table()?;
    if hooks.len() != 1 {
        return None;
    }
    let state = hooks.get("state")?.as_table()?;
    if state.len() != 1 {
        return None;
    }
    let (key, val) = state.iter().next()?;
    if val.is_table() {
        Some(key.clone())
    } else {
        None
    }
}

fn remove_toml_hook_state_sections(source: &str, stripped_hook_keys: &BTreeSet<String>) -> String {
    if stripped_hook_keys.is_empty() {
        return source.to_string();
    }
    let mut out = String::with_capacity(source.len());
    let mut state = TomlMultiStringState::None;
    let mut skipping = false;
    let mut pending_leading: Vec<&str> = Vec::new();

    for raw_line in source.split_inclusive('\n') {
        let trimmed = raw_line.trim();
        if state == TomlMultiStringState::None && trimmed.starts_with('[') {
            if let Some(hook_key) = extract_hook_state_table_header_key(trimmed) {
                if stripped_hook_keys.contains(&hook_key) {
                    pending_leading.clear();
                    skipping = true;
                    continue;
                }
            }
            if skipping {
                for line in pending_leading.drain(..) {
                    out.push_str(line);
                }
                skipping = false;
            }
        }
        let prev_state = state;
        advance_toml_multiline_state(raw_line, &mut state);
        if skipping {
            if prev_state == TomlMultiStringState::None
                && state == TomlMultiStringState::None
                && (trimmed.is_empty() || trimmed.starts_with('#'))
            {
                pending_leading.push(raw_line);
            } else {
                pending_leading.clear();
            }
        } else {
            out.push_str(raw_line);
        }
    }
    out
}

fn surgically_normalize_codex_toml(
    after_content: &str,
    parsed: &Map<String, Value>,
    expected_next: &Map<String, Value>,
    resolved_user: &Path,
    prefixes: &[String],
    stripped_hook_keys: &BTreeSet<String>,
    env: &BTreeMap<String, String>,
) -> Option<String> {
    let mut replacements: Vec<(String, String)> = Vec::new();

    if expected_next.get("marketplaces") != parsed.get("marketplaces") {
        if let Some(markets) = parsed.get("marketplaces").and_then(Value::as_object) {
            for table_val in markets.values() {
                let Some(source) = table_val
                    .as_object()
                    .and_then(|t| t.get("source"))
                    .and_then(Value::as_str)
                else {
                    continue;
                };
                let trimmed = source.trim();
                let Some(rel) = strip_codex_home_prefix(trimmed, prefixes, env) else {
                    continue;
                };
                if !is_mirrored_codex_relative_path(&rel) {
                    continue;
                }
                let mut dest = resolved_user.to_path_buf();
                for seg in rel.split(['/', '\\']).filter(|s| !s.is_empty()) {
                    dest.push(seg);
                }
                replacements.push((trimmed.to_string(), dest.to_string_lossy().into_owned()));
            }
        }
    }

    if replacements.is_empty() && stripped_hook_keys.is_empty() {
        return None;
    }

    let after_strip = if stripped_hook_keys.is_empty() {
        after_content.to_string()
    } else {
        remove_toml_hook_state_sections(after_content, stripped_hook_keys)
    };

    let rewritten = if replacements.is_empty() {
        after_strip
    } else {
        replacements.sort_by_key(|(from, _)| std::cmp::Reverse(from.len()));
        replacements.dedup();
        rewrite_toml_quoted_strings(&after_strip, &replacements)
    };
    if rewritten == after_content {
        return None;
    }
    let reparsed = parse_codex_toml_quiet(Some(&rewritten))?;
    if reparsed != *expected_next {
        return None;
    }
    Some(rewritten)
}

fn is_codex_runtime_bookkeeping_entry(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    matches!(
        lower.as_str(),
        "lease.json"
            | "lock"
            | "pids"
            | "shared.json"
            | "runtime.json"
            | "ca.pem"
            | "session.json"
            | "membership.json"
    ) || lower.starts_with("app-server-")
        || lower.starts_with(".pdd-")
        || lower.starts_with("pane-")
}

fn is_safe_codex_writeback_dir(path: &Path) -> bool {
    let Ok(entries) = fs::read_dir(path) else {
        return false;
    };
    for ent in entries.flatten() {
        let Ok(ft) = ent.file_type() else {
            return false;
        };
        if ft.is_symlink() || !(ft.is_file() || ft.is_dir()) {
            return false;
        }
        if ft.is_dir() && !is_safe_codex_writeback_dir(&ent.path()) {
            return false;
        }
    }
    true
}

fn copy_codex_dir_recursive(src: &Path, dst: &Path) -> std::io::Result<()> {
    fs::create_dir_all(dst)?;
    let _ = set_unix_mode(dst, 0o700);
    for ent in fs::read_dir(src)? {
        let ent = ent?;
        let ft = ent.file_type()?;
        let child_dst = dst.join(ent.file_name());
        if ft.is_dir() {
            copy_codex_dir_recursive(&ent.path(), &child_dst)?;
        } else if ft.is_file() {
            fs::copy(ent.path(), &child_dst)?;
            if let Ok(meta) = ent.metadata() {
                let _ = fs::set_permissions(&child_dst, meta.permissions());
            }
        } else {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                "non-regular codex writeback entry",
            ));
        }
    }
    Ok(())
}

/// Move newly created top-level user files and directories from a temporary/runtime
/// `CODEX_HOME` back to `user_codex_home` without clobbering existing targets or
/// leaking isolated runtime artifacts (`auth.json`, `lease.json`, `*.sqlite*`, etc.).
pub fn write_back_new_codex_runtime_entries(
    user_codex_home: &Path,
    runtime_codex_home: &Path,
) -> usize {
    let real_user = canonicalize_codex_path(&resolve_absolute(user_codex_home));
    let real_rt = canonicalize_codex_path(&resolve_absolute(runtime_codex_home));
    if real_user == real_rt {
        return 0;
    }
    let Ok(entries) = fs::read_dir(&real_rt) else {
        return 0;
    };
    let mut moved = 0usize;
    for ent in entries.flatten() {
        let name = ent.file_name().to_string_lossy().into_owned();
        if is_isolated_codex_home_entry(&name) || is_codex_runtime_bookkeeping_entry(&name) {
            continue;
        }
        let Ok(ft) = ent.file_type() else {
            continue;
        };
        if ft.is_symlink() || !(ft.is_file() || ft.is_dir()) {
            continue;
        }
        let target = real_user.join(&name);
        if fs::symlink_metadata(&target).is_ok() {
            continue;
        }
        let src = ent.path();
        if ft.is_file() {
            let is_secret = name.eq_ignore_ascii_case(".credentials.json");
            let ok = match fs::hard_link(&src, &target) {
                Ok(()) => {
                    let _ = fs::remove_file(&src);
                    true
                }
                Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => false,
                Err(_) => {
                    if let Ok(bytes) = fs::read(&src) {
                        let mut opts = fs::OpenOptions::new();
                        opts.write(true).create_new(true);
                        #[cfg(unix)]
                        {
                            use std::os::unix::fs::OpenOptionsExt;
                            opts.mode(0o600);
                        }
                        match opts.open(&target) {
                            Ok(mut file) => {
                                use std::io::Write;
                                if file.write_all(&bytes).is_ok() {
                                    drop(file);
                                    let _ = fs::remove_file(&src);
                                    true
                                } else {
                                    drop(file);
                                    let _ = fs::remove_file(&target);
                                    false
                                }
                            }
                            Err(_) => false,
                        }
                    } else {
                        false
                    }
                }
            };
            if ok {
                if is_secret {
                    let _ = set_unix_mode(&target, 0o600);
                }
                moved += 1;
            }
        } else if ft.is_dir() && is_safe_codex_writeback_dir(&src) {
            let ok = match fs::rename(&src, &target) {
                Ok(()) => true,
                Err(_) => {
                    let tmp = real_user.join(format!(".pdd-codex-wb-{}", Uuid::new_v4().simple()));
                    let copied = copy_codex_dir_recursive(&src, &tmp).is_ok()
                        && fs::rename(&tmp, &target).is_ok();
                    if copied {
                        let _ = fs::remove_dir_all(&src);
                        true
                    } else {
                        let _ = fs::remove_dir_all(&tmp);
                        false
                    }
                }
            };
            if ok {
                moved += 1;
            }
        }
    }
    moved
}

pub fn ensure_user_codex_home_baseline(user_home: &Path) -> Result<PathBuf, CloudAccountsError> {
    fs::create_dir_all(user_home).map_err(|e| {
        CloudAccountsError::new(
            format!("Failed to create {}: {e}", user_home.display()),
            "io_error",
        )
    })?;
    let _ = set_unix_mode(user_home, 0o700);

    let cfg_path = user_home.join("config.toml");
    if fs::symlink_metadata(&cfg_path).is_err() {
        let mut opts = OpenOptions::new();
        opts.write(true).create_new(true);
        open_options_mode(&mut opts, 0o600);
        match opts.open(&cfg_path) {
            Ok(mut f) => {
                let _ = f.write_all(b"");
                let _ = set_unix_mode(&cfg_path, 0o600);
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
            Err(e) => {
                return Err(CloudAccountsError::new(
                    format!("Failed to create {}: {e}", cfg_path.display()),
                    "io_error",
                ));
            }
        }
    }

    for dir_name in USER_CODEX_BASELINE_DIRS {
        let dir_path = user_home.join(dir_name);
        if fs::symlink_metadata(&dir_path).is_err() {
            let _ = fs::create_dir_all(&dir_path);
            let _ = set_unix_mode(&dir_path, 0o700);
        }
    }

    let dot_tmp = user_home.join(".tmp");
    let dot_tmp_safe = match fs::symlink_metadata(&dot_tmp) {
        Ok(st) => st.file_type().is_dir() && !st.file_type().is_symlink(),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            if fs::create_dir_all(&dot_tmp).is_ok() {
                let _ = set_unix_mode(&dot_tmp, 0o700);
                true
            } else {
                false
            }
        }
        Err(_) => false,
    };
    if dot_tmp_safe {
        for sub_name in USER_CODEX_BASELINE_DOT_TMP_DIRS {
            let sub_path = dot_tmp.join(sub_name);
            if fs::symlink_metadata(&sub_path).is_err() {
                let _ = fs::create_dir_all(&sub_path);
                let _ = set_unix_mode(&sub_path, 0o700);
            }
        }
    }

    Ok(cfg_path)
}

#[cfg(test)]
mod windows_toml_normalization_tests {
    use super::*;

    #[test]
    fn surgically_normalize_codex_toml_handles_windows_paths_without_escape_corruption() {
        let env = BTreeMap::new();
        let resolved_user = Path::new(r"C:\temp\user\.codex");
        let prefixes = vec![
            r"C:\runtime\pdd-codex".to_string(),
            "C:/runtime/pdd-codex".to_string(),
        ];

        // 1. Basic double-quoted strings (both forward-slash and escaped backslash) with \t / \u hazards
        let basic_src = "# keep user comment\n[marketplaces.fwd]\nsource = \"C:/runtime/pdd-codex/plugins/demo\"\n\n[marketplaces.back]\nsource = \"C:\\\\runtime\\\\pdd-codex\\\\plugins\\\\demo\"\n";
        let parsed = parse_codex_toml_quiet(Some(basic_src)).unwrap();
        let mut expected_dest = resolved_user.to_path_buf();
        expected_dest.push("plugins");
        expected_dest.push("demo");
        let expected_str = expected_dest.to_string_lossy().into_owned();
        let mut expected_next = parsed.clone();
        expected_next["marketplaces"]["fwd"]["source"] = Value::String(expected_str.clone());
        expected_next["marketplaces"]["back"]["source"] = Value::String(expected_str.clone());

        let rewritten = surgically_normalize_codex_toml(
            basic_src,
            &parsed,
            &expected_next,
            resolved_user,
            &prefixes,
            &BTreeSet::new(),
            &env,
        )
        .expect("surgical rewrite should succeed for Windows basic TOML strings");
        assert!(rewritten.contains("# keep user comment"), "{rewritten}");
        let reparsed = parse_codex_toml_quiet(Some(&rewritten)).unwrap();
        assert_eq!(reparsed, expected_next);
        assert!(
            !reparsed["marketplaces"]["fwd"]["source"]
                .as_str()
                .unwrap()
                .contains('\t'),
            "must never turn \\t into a literal tab"
        );

        // 2. Literal single-quoted string keeps single backslashes without doubling
        let literal_src = "# literal comment\n[marketplaces.lit]\nsource = 'C:\\runtime\\pdd-codex\\plugins\\demo'\n";
        let lit_parsed = parse_codex_toml_quiet(Some(literal_src)).unwrap();
        let mut lit_expected = lit_parsed.clone();
        lit_expected["marketplaces"]["lit"]["source"] = Value::String(expected_str.clone());
        let lit_rewritten = surgically_normalize_codex_toml(
            literal_src,
            &lit_parsed,
            &lit_expected,
            resolved_user,
            &prefixes,
            &BTreeSet::new(),
            &env,
        )
        .expect("surgical rewrite should succeed for Windows literal TOML strings");
        assert!(
            lit_rewritten.contains("# literal comment"),
            "{lit_rewritten}"
        );
        assert_eq!(
            parse_codex_toml_quiet(Some(&lit_rewritten)).unwrap(),
            lit_expected
        );

        // 3. Literal single-quoted string with apostrophe in destination safely falls back (returns None)
        let apo_user = Path::new(r"C:\temp\o'brien\.codex");
        let mut apo_dest = apo_user.to_path_buf();
        apo_dest.push("plugins");
        apo_dest.push("demo");
        let mut apo_expected = lit_parsed.clone();
        apo_expected["marketplaces"]["lit"]["source"] =
            Value::String(apo_dest.to_string_lossy().into_owned());
        assert!(
            surgically_normalize_codex_toml(
                literal_src,
                &lit_parsed,
                &apo_expected,
                apo_user,
                &prefixes,
                &BTreeSet::new(),
                &env,
            )
            .is_none(),
            "apostrophe in single-quoted literal path must trigger clean serializer fallback"
        );
    }

    #[test]
    fn surgically_normalize_codex_toml_handles_non_ascii_utf8_and_multiline_strings() {
        let env = BTreeMap::new();
        let resolved_user = Path::new(r"C:\temp\user\.codex");
        let prefixes = vec![
            r"C:\runtime\pdd-codex".to_string(),
            "C:/runtime/pdd-codex".to_string(),
        ];
        let mut expected_dest = resolved_user.to_path_buf();
        expected_dest.push("plugins");
        expected_dest.push("demo");
        let expected_str = expected_dest.to_string_lossy().into_owned();

        // Includes non-ASCII UTF-8 (accented, em-dash, emoji, CJK) inside """...""" and '''...''',
        // a multiline backslash line-ending continuation, and Windows paths inside both multiline forms.
        let src = concat!(
            "# comment with UTF-8: café — 🚀 日本語\n",
            "developer_instructions = \"\"\"\n",
            "Always keep café — 🚀 日本語 intact \\\n",
            "across lines.\n",
            "\"\"\"\n",
            "notes = '''\n",
            "Literal café — 🚀 日本語 block\n",
            "'''\n",
            "[marketplaces.multi_basic]\n",
            "source = \"\"\"C:/runtime/pdd-codex/plugins/demo\"\"\"\n",
            "[marketplaces.multi_lit]\n",
            "source = '''C:\\runtime\\pdd-codex\\plugins\\demo'''\n",
        );
        let parsed = parse_codex_toml_quiet(Some(src)).unwrap();
        let mut expected_next = parsed.clone();
        expected_next["marketplaces"]["multi_basic"]["source"] =
            Value::String(expected_str.clone());
        expected_next["marketplaces"]["multi_lit"]["source"] = Value::String(expected_str);

        let rewritten = surgically_normalize_codex_toml(
            src,
            &parsed,
            &expected_next,
            resolved_user,
            &prefixes,
            &BTreeSet::new(),
            &env,
        )
        .expect("multiline UTF-8 TOML should normalize cleanly without panic");
        assert!(rewritten.contains("café — 🚀 日本語"), "{rewritten}");
        let reparsed = parse_codex_toml_quiet(Some(&rewritten)).unwrap();
        assert_eq!(reparsed, expected_next);

        // Edge case: pathological backslash immediately before multi-byte UTF-8 inside """ and " must never panic.
        let escaped_non_ascii = "a = \"\"\"\\é\"\"\"\nb = \"\\é\"\n";
        let untouched = rewrite_toml_quoted_strings(escaped_non_ascii, &[]);
        assert_eq!(untouched, escaped_non_ascii);
    }

    #[test]
    fn write_back_new_codex_runtime_entries_uses_atomic_non_clobbering_link() {
        let tmp = tempfile::tempdir().unwrap();
        let user = tmp.path().join("user");
        let rt = tmp.path().join("rt");
        fs::create_dir_all(&user).unwrap();
        fs::create_dir_all(&rt).unwrap();
        fs::write(user.join("existing.jsonl"), b"original-user-data\n").unwrap();
        fs::write(rt.join("existing.jsonl"), b"runtime-do-not-clobber\n").unwrap();
        fs::write(rt.join("brand-new.jsonl"), b"new-history\n").unwrap();

        let moved = write_back_new_codex_runtime_entries(&user, &rt);
        assert_eq!(moved, 1);
        assert_eq!(
            fs::read_to_string(user.join("existing.jsonl")).unwrap(),
            "original-user-data\n"
        );
        assert_eq!(
            fs::read_to_string(user.join("brand-new.jsonl")).unwrap(),
            "new-history\n"
        );
        assert!(
            !rt.join("brand-new.jsonl").exists(),
            "source file must be unlinked after atomic hard_link write-back"
        );
    }

    #[test]
    fn normalize_writeback_strips_temp_pane_hook_state_preserves_user_plugin_and_comments() {
        let tmp = tempfile::tempdir().unwrap();
        let user_codex = tmp.path().join("home/.codex");
        let rt_dir = tmp.path().join("state/codex-runtime/pane-active1");
        fs::create_dir_all(&user_codex).unwrap();
        fs::create_dir_all(&rt_dir).unwrap();
        let cfg_path = user_codex.join("config.toml");

        let user_hook_key = format!("{}/hooks.json:session_start:0:0", user_codex.display());
        let plugin_hook_key = "gitkraken-hooks@gitkraken:hooks/hooks.json:session_start:0:0";
        let dead_pane_key =
            "/Users/alice/.local/state/pdd/codex-runtime/pane-rsvJk9/hooks.json:session_start:2:0";
        let active_pane_key = format!("{}/hooks.json:session_start:2:0", rt_dir.display());
        let agy_hook_key =
            "/Users/alice/.local/state/pdd/agy-runtime/session-z1/home/.codex/hooks.json:session_start:0:0";

        let raw = format!(
            "# Top user comment\nmodel = \"gpt-5.4\"\n\n# Real user hook\n[hooks.state.{u}]\ntrusted_hash = \"sha256:user111\"\n\n[hooks.state.{d}]\ntrusted_hash = \"sha256:dead222\"\n\n[hooks.state.{a}]\ntrusted_hash = \"sha256:act333\"\n\n[hooks.state.{g}]\ntrusted_hash = \"sha256:agy444\"\n\n# Plugin hook comment\n[hooks.state.{p}]\ntrusted_hash = \"sha256:plug555\"\n",
            u = serde_json::to_string(&user_hook_key).unwrap(),
            d = serde_json::to_string(dead_pane_key).unwrap(),
            a = serde_json::to_string(&active_pane_key).unwrap(),
            g = serde_json::to_string(agy_hook_key).unwrap(),
            p = serde_json::to_string(plugin_hook_key).unwrap(),
        );
        fs::write(&cfg_path, &raw).unwrap();

        let env = BTreeMap::new();
        assert!(needs_codex_config_writeback_normalization(
            &rt_dir,
            &cfg_path,
            Some(&raw)
        ));
        assert!(normalize_codex_config_writeback(
            &user_codex,
            &rt_dir,
            &cfg_path,
            Some(&raw),
            &env
        ));

        let cleaned = fs::read_to_string(&cfg_path).unwrap();
        assert!(cleaned.contains("# Top user comment"), "{cleaned}");
        assert!(cleaned.contains("# Real user hook"), "{cleaned}");
        assert!(cleaned.contains("# Plugin hook comment"), "{cleaned}");
        assert!(!cleaned.contains("pane-rsvJk9"), "{cleaned}");
        assert!(!cleaned.contains("pane-active1"), "{cleaned}");
        assert!(!cleaned.contains("agy-runtime"), "{cleaned}");
        let parsed = parse_codex_toml_quiet(Some(&cleaned)).unwrap();
        let state_tbl = parsed["hooks"]["state"].as_object().unwrap();
        assert_eq!(state_tbl.len(), 2, "{state_tbl:?}");
        assert!(state_tbl.contains_key(&user_hook_key));
        assert!(state_tbl.contains_key(plugin_hook_key));
        assert!(!needs_codex_config_writeback_normalization(
            &rt_dir,
            &cfg_path,
            Some(&cleaned)
        ));
    }

    #[test]
    fn write_back_new_codex_runtime_entries_ignores_pdd_pane_pid_marker() {
        let tmp = tempfile::tempdir().unwrap();
        let user = tmp.path().join("user");
        let rt = tmp.path().join("pane-test1");
        fs::create_dir_all(&user).unwrap();
        fs::create_dir_all(&rt).unwrap();
        fs::write(rt.join(".pdd-pane.pid"), b"12345\n").unwrap();

        let moved = write_back_new_codex_runtime_entries(&user, &rt);
        assert_eq!(moved, 0);
        assert!(!user.join(".pdd-pane.pid").exists());
    }

    #[test]
    fn normalize_writeback_strips_windows_codex_home_and_custom_active_rt_when_unchanged() {
        let tmp = tempfile::tempdir().unwrap();
        let user_codex = tmp.path().join("home/.codex");
        let custom_rt = tmp.path().join("custom-isolated-dir");
        fs::create_dir_all(&user_codex).unwrap();
        fs::create_dir_all(&custom_rt).unwrap();
        let cfg_path = user_codex.join("config.toml");

        let win_ch_key = r"C:\Users\alice\.local\state\pdd\codex-home\hooks.json:session_start:0:0";
        let custom_rt_key = format!("{}/hooks.json:session_start:0:0", custom_rt.display());
        let plugin_key = "gitkraken-hooks@gitkraken:hooks/hooks.json:session_start:0:0";
        let raw = format!(
            "# Keep me\n[hooks.state.{w}]\ntrusted_hash = \"sha256:win1\"\n\n[hooks.state.{c}]\ntrusted_hash = \"sha256:cust2\"\n\n# Keep plugin comment\n[hooks.state.{p}]\ntrusted_hash = \"sha256:plug3\"\n",
            w = serde_json::to_string(win_ch_key).unwrap(),
            c = serde_json::to_string(&custom_rt_key).unwrap(),
            p = serde_json::to_string(plugin_key).unwrap(),
        );
        fs::write(&cfg_path, &raw).unwrap();

        let env = BTreeMap::new();
        assert!(needs_codex_config_writeback_normalization(
            &custom_rt,
            &cfg_path,
            Some(&raw)
        ));
        assert!(normalize_codex_config_writeback(
            &user_codex,
            &custom_rt,
            &cfg_path,
            Some(&raw),
            &env
        ));

        let cleaned = fs::read_to_string(&cfg_path).unwrap();
        assert!(cleaned.contains("# Keep me"), "{cleaned}");
        assert!(cleaned.contains("# Keep plugin comment"), "{cleaned}");
        assert!(!cleaned.contains("codex-home"), "{cleaned}");
        assert!(!cleaned.contains("custom-isolated-dir"), "{cleaned}");
        assert!(cleaned.contains(plugin_key), "{cleaned}");
    }
}

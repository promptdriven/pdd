// Prompt: prompts/cli/doctor.prompt.md

use crate::mcp::{is_stale_pdd_entry, remove_toml_pdd_section};
use crate::skills::{
    canonical_path, canonical_user_skill_roots, is_inside_any_root, is_inside_git_checkout,
    parse_abs_env_path, pdd_managed, recorded_custom_skills_dirs, CUSTOM_SKILLS_DIRS_FILE,
    PDD_SKILL_NAMES, RETIRED_SKILL_NAMES,
};
use pdd_infra::fs_safe::{
    open_options_mode, open_options_nofollow, resolve_pdd_state_base, set_unix_mode,
    write_atomic_private,
};
use pdd_infra::path::display_path;
use pdd_infra::toml_util::parse_toml_to_json;
use serde_json::Value;
use std::collections::{BTreeMap, HashSet};
use std::fs::{self, File, OpenOptions};
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};
use uuid::Uuid;

fn metadata_mode(meta: &fs::Metadata) -> u32 {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.permissions().mode() & 0o777
    }
    #[cfg(not(unix))]
    {
        let _ = meta;
        0
    }
}

fn set_file_unix_mode(file: &File, mode: u32) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        file.set_permissions(fs::Permissions::from_mode(mode))
    }
    #[cfg(not(unix))]
    {
        let _ = (file, mode);
        Ok(())
    }
}

fn write_atomic_preserving_symlink_and_mode(
    target_path: &Path,
    content: &[u8],
    default_mode: u32,
) -> Result<(PathBuf, u32), String> {
    let mut write_path = target_path.to_path_buf();
    let mut mode = default_mode;
    if let Ok(lstat) = fs::symlink_metadata(target_path) {
        if lstat.file_type().is_symlink() {
            if let Ok(real) = fs::canonicalize(target_path) {
                write_path = real;
            }
        }
        if let Ok(st) = fs::metadata(&write_path) {
            let m = metadata_mode(&st);
            if m != 0 {
                mode = m;
            }
        }
    }
    if let Some(parent) = write_path.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("mkdir {}: {e}", parent.display()))?;
    }
    let name = write_path
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("pdd");
    let tmp_path = write_path.with_file_name(format!(
        "{name}.{}.{}.tmp",
        std::process::id(),
        Uuid::new_v4()
    ));
    let write_res = (|| -> Result<(), String> {
        let mut fopts = OpenOptions::new();
        fopts.write(true).create_new(true);
        open_options_mode(&mut fopts, mode);
        open_options_nofollow(&mut fopts);
        let mut f = fopts
            .open(&tmp_path)
            .map_err(|e| format!("open {}: {e}", tmp_path.display()))?;
        f.write_all(content)
            .map_err(|e| format!("write {}: {e}", tmp_path.display()))?;
        let _ = set_file_unix_mode(&f, mode);
        drop(f);
        fs::rename(&tmp_path, &write_path).map_err(|e| {
            format!(
                "rename {} -> {}: {e}",
                tmp_path.display(),
                write_path.display()
            )
        })?;
        let _ = set_unix_mode(&write_path, mode);
        Ok(())
    })();
    if write_res.is_err() {
        let _ = fs::remove_file(&tmp_path);
    }
    write_res?;
    Ok((write_path, mode))
}

const AUTO_BEGIN: &str = "# >>> pdd accounts auto >>>";
const AUTO_END: &str = "# <<< pdd accounts auto <<<";
const RUNTIME_CLIENT_HOME_ENV: &str = "PDD_RUNTIME_CLIENT_HOME";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UninstallSkillTarget {
    pub path: PathBuf,
    pub is_symlink: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UninstallMcpTarget {
    pub agent: &'static str,
    pub file: PathBuf,
    pub is_toml: bool,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct UninstallPlan {
    pub skills: Vec<UninstallSkillTarget>,
    pub mcp: Vec<UninstallMcpTarget>,
    pub runtime_client_dir: Option<PathBuf>,
    pub runtime_dir: Option<PathBuf>,
    pub state_dir: Option<PathBuf>,
    pub shell_blocks: Vec<PathBuf>,
    pub skipped_warnings: Vec<String>,
}

impl UninstallPlan {
    pub fn is_empty(&self) -> bool {
        self.skills.is_empty()
            && self.mcp.is_empty()
            && self.runtime_client_dir.is_none()
            && self.runtime_dir.is_none()
            && self.state_dir.is_none()
            && self.shell_blocks.is_empty()
    }
}

pub struct UninstallOptions<'a> {
    pub env: &'a BTreeMap<String, String>,
    pub yes: bool,
    pub dry_run: bool,
    pub interactive: bool,
}

fn resolve_home(env: &BTreeMap<String, String>) -> PathBuf {
    env.get("HOME")
        .or_else(|| env.get("USERPROFILE"))
        .filter(|s| !s.trim().is_empty())
        .map(PathBuf::from)
        .or_else(dirs::home_dir)
        .unwrap_or_default()
}

fn managed_runtime_client_dir(env: &BTreeMap<String, String>, home: &Path) -> Option<PathBuf> {
    if let Some(override_dir) = env
        .get(RUNTIME_CLIENT_HOME_ENV)
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        return Some(PathBuf::from(override_dir));
    }
    (!home.as_os_str().is_empty()).then(|| home.join(".pdd").join("runtime-client"))
}

fn pdd_runtime_dir(home: &Path) -> Option<PathBuf> {
    (!home.as_os_str().is_empty()).then(|| home.join(".pdd").join("runtime"))
}

fn pdd_state_dir(env: &BTreeMap<String, String>) -> Option<PathBuf> {
    if let Some(explicit) = env
        .get("PDD_STATE_DIR")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        return Some(PathBuf::from(explicit));
    }
    if let Some(xdg) = env
        .get("XDG_STATE_HOME")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        return Some(PathBuf::from(xdg).join("pdd"));
    }
    let resolved = resolve_pdd_state_base(env);
    (!resolved.as_os_str().is_empty()).then_some(resolved)
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum DirVerifyResult {
    Absent,
    Verified,
    Skipped(&'static str),
}

fn is_unsafe_delete_root(dir: &Path, home: &Path) -> bool {
    let Ok(meta) = fs::symlink_metadata(dir) else {
        return true;
    };
    if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
        return true;
    }
    let canon = fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf());
    if canon.parent().is_none() {
        return true;
    }
    let home_opt = (!home.as_os_str().is_empty()).then_some(home);
    if let Some(h) = home_opt {
        let canon_home = fs::canonicalize(h).unwrap_or_else(|_| h.to_path_buf());
        if canon == canon_home {
            return true;
        }
    }
    is_inside_git_checkout(&canon, home_opt)
}

fn is_runtime_client_package_dir(pkg_dir: &Path) -> bool {
    let pkg_json = pkg_dir.join("package.json");
    let Ok(meta) = fs::symlink_metadata(&pkg_json) else {
        return false;
    };
    if !meta.file_type().is_file() {
        return false;
    }
    let Ok(raw) = fs::read_to_string(&pkg_json) else {
        return false;
    };
    serde_json::from_str::<Value>(&raw)
        .ok()
        .and_then(|v| v.get("name").and_then(Value::as_str).map(str::to_string))
        .is_some_and(|name| name == "@promptdriven/runtime-client")
}

fn dir_contains_runtime_client_pkg(dir: &Path) -> bool {
    is_runtime_client_package_dir(&dir.join("node_modules/@promptdriven/runtime-client"))
        || is_runtime_client_package_dir(dir)
}

fn dir_contains_materialized_pdd_runners(runners_dir: &Path) -> bool {
    let Ok(entries) = fs::read_dir(runners_dir) else {
        return false;
    };
    entries.flatten().any(|entry| {
        let p = entry.path();
        p.join(".complete").is_file()
            && p.join("runtime-runner.mjs").is_file()
            && p.join("try-doors.mjs").is_file()
    })
}

/// Verify a runtime-client directory carries unambiguous PDD ownership markers and contains
/// no foreign/unrelated entries before allowing recursive deletion (applies to both default
/// `~/.pdd/runtime-client` and explicit `PDD_RUNTIME_CLIENT_HOME` overrides).
fn verify_runtime_client_dir(dir: &Path, home: &Path) -> DirVerifyResult {
    match fs::symlink_metadata(dir) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => return DirVerifyResult::Absent,
        Err(_) => return DirVerifyResult::Skipped("cannot inspect directory"),
        Ok(_) => {}
    }
    if is_unsafe_delete_root(dir, home) {
        return DirVerifyResult::Skipped("unsafe root, symlink, or inside a Git checkout");
    }
    let Ok(entries) = fs::read_dir(dir) else {
        return DirVerifyResult::Skipped("directory is unreadable");
    };
    let mut saw_pdd_marker = false;
    let mut saw_foreign = false;
    for entry in entries.flatten() {
        let name = entry.file_name();
        let name = name.to_string_lossy();
        let path = entry.path();

        if matches!(name.as_ref(), ".pdd-owned" | "refresh.lock") || name.starts_with(".prev-") {
            saw_pdd_marker = true;
            continue;
        }
        if name == "current" {
            if dir_contains_runtime_client_pkg(&path) {
                saw_pdd_marker = true;
            }
            continue;
        }
        if name == "versions" {
            if let Ok(sub) = fs::read_dir(&path) {
                if sub
                    .flatten()
                    .any(|child| dir_contains_runtime_client_pkg(&child.path()))
                {
                    saw_pdd_marker = true;
                }
            }
            continue;
        }
        if name == "runners" {
            if dir_contains_materialized_pdd_runners(&path) {
                saw_pdd_marker = true;
            }
            continue;
        }
        if name == "node_modules" {
            if is_runtime_client_package_dir(&path.join("@promptdriven/runtime-client")) {
                saw_pdd_marker = true;
            }
            continue;
        }
        if name == "package.json" {
            if is_runtime_client_package_dir(dir) {
                saw_pdd_marker = true;
            }
            continue;
        }
        let is_allowed_aux = matches!(name.as_ref(), ".install.lock" | "package-lock.json")
            || name.starts_with(".staging-")
            || name.starts_with("staging-");
        if !is_allowed_aux {
            saw_foreign = true;
        }
    }
    if saw_foreign {
        return DirVerifyResult::Skipped("contains unrelated files");
    }
    if !saw_pdd_marker {
        return DirVerifyResult::Skipped("missing PDD runtime-client ownership markers");
    }
    DirVerifyResult::Verified
}

fn has_pdd_state_json_keys(path: &Path) -> bool {
    let Ok(meta) = fs::symlink_metadata(path) else {
        return false;
    };
    if !meta.file_type().is_file() || meta.len() > 2 * 1024 * 1024 {
        return false;
    }
    let Ok(raw) = fs::read_to_string(path) else {
        return false;
    };
    let Ok(Value::Object(map)) = serde_json::from_str::<Value>(&raw) else {
        return false;
    };
    const PDD_STATE_KEYS: &[&str] = &[
        "pdd",
        "pdd_version",
        "pdd_runtime",
        "runtime_url",
        "active_by_provider",
        "managed_claude_token_hashes",
        "last_batch_id",
    ];
    PDD_STATE_KEYS.iter().any(|k| map.contains_key(*k))
}

fn has_pdd_runtime_repos_marker(repos_dir: &Path) -> bool {
    let Ok(entries) = fs::read_dir(repos_dir) else {
        return false;
    };
    for entry in entries.flatten() {
        let p = entry.path();
        if p.extension().and_then(|e| e.to_str()) != Some("json") {
            continue;
        }
        if let Ok(raw) = fs::read_to_string(&p) {
            if let Ok(Value::Object(map)) = serde_json::from_str::<Value>(&raw) {
                if map.contains_key("last_batch_id")
                    || map.contains_key("lastBatchId")
                    || map.contains_key("repoRoot")
                    || map.contains_key("runtimeUrl")
                {
                    return true;
                }
            }
        }
    }
    false
}

fn has_pdd_runtime_batches_marker(batches_dir: &Path) -> bool {
    let Ok(entries) = fs::read_dir(batches_dir) else {
        return false;
    };
    for entry in entries.flatten() {
        let summary = entry.path().join("summary.json");
        if let Ok(raw) = fs::read_to_string(&summary) {
            if let Ok(Value::Object(map)) = serde_json::from_str::<Value>(&raw) {
                if map.contains_key("batch_id")
                    || map.contains_key("stories")
                    || map.contains_key("rows")
                {
                    return true;
                }
            }
        }
    }
    false
}

/// Verify a PDD state/runtime directory carries unambiguous PDD ownership markers and contains
/// no foreign/unrelated files before allowing recursive deletion (applies to both default/XDG
/// dirs and explicit `PDD_STATE_DIR` overrides).
fn verify_pdd_state_dir(dir: &Path, home: &Path, allow_runtime_layout: bool) -> DirVerifyResult {
    match fs::symlink_metadata(dir) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => return DirVerifyResult::Absent,
        Err(_) => return DirVerifyResult::Skipped("cannot inspect directory"),
        Ok(_) => {}
    }
    if is_unsafe_delete_root(dir, home) {
        return DirVerifyResult::Skipped("unsafe root, symlink, or inside a Git checkout");
    }
    let Ok(entries) = fs::read_dir(dir) else {
        return DirVerifyResult::Skipped("directory is unreadable");
    };
    const PDD_MARKERS: &[&str] = &[
        "accounts-state.json",
        "skills-sync.json",
        CUSTOM_SKILLS_DIRS_FILE,
        "release-check.json",
        "claude-runtime",
        "agy-runtime",
        "agy-enrollment",
        "codex-runtime",
        "codex-home",
        "claude-home",
        "agy-home",
        "client-jit",
        "lease.json",
        "ai-lint-cache",
        "request-access.json",
        "claude-gateway-backup.json",
        "mcp-cache.json",
        ".pdd-state",
        ".pdd-owned",
        "refresh.lock",
    ];
    const ALLOWED_AUX_ENTRIES: &[&str] = &[
        "accounts",
        "gateway",
        "runs",
        "batches",
        "repos",
        "jobs",
        "jit",
        "autopilot",
        "cache",
        "try",
        "state.json",
    ];
    let mut saw_pdd_marker = false;
    let mut saw_foreign = false;
    for entry in entries.flatten() {
        let name = entry.file_name();
        let name = name.to_string_lossy();
        let path = entry.path();
        let is_unambiguous_marker = PDD_MARKERS.contains(&name.as_ref())
            || name.starts_with("pdd-")
            || name.starts_with("claude-gateway")
            || name.starts_with("skills-sync.")
            || name.starts_with("release-check.")
            || name.starts_with("accounts-state.")
            || name.starts_with("custom-skills-dirs.");
        if is_unambiguous_marker {
            saw_pdd_marker = true;
            continue;
        }
        if name == "state.json" {
            if has_pdd_state_json_keys(&path) {
                saw_pdd_marker = true;
            }
            continue;
        }
        if allow_runtime_layout && name == "repos" {
            if has_pdd_runtime_repos_marker(&path) {
                saw_pdd_marker = true;
            }
            continue;
        }
        if allow_runtime_layout && name == "batches" {
            if has_pdd_runtime_batches_marker(&path) {
                saw_pdd_marker = true;
            }
            continue;
        }
        if !ALLOWED_AUX_ENTRIES.contains(&name.as_ref()) {
            saw_foreign = true;
        }
    }
    if saw_foreign {
        return DirVerifyResult::Skipped("contains unrelated files");
    }
    if !saw_pdd_marker {
        return DirVerifyResult::Skipped("missing PDD state ownership markers");
    }
    DirVerifyResult::Verified
}

fn has_complete_auto_switch_block(text: &str) -> bool {
    let mut in_block = false;
    for line in text.split_inclusive('\n') {
        let trimmed = line.trim();
        if !in_block {
            if trimmed == AUTO_BEGIN {
                in_block = true;
            }
        } else if trimmed == AUTO_END {
            return true;
        }
    }
    false
}

/// Strict line-preserving removal of `# >>> pdd accounts auto >>>` ... `# <<< pdd accounts auto <<<`
/// blocks. Preserves every surrounding line and its exact newline terminator (never concatenates
/// adjacent lines, never strips unclosed markers).
fn remove_auto_switch_block(existing_text: &str) -> String {
    if !has_complete_auto_switch_block(existing_text) {
        return existing_text.to_string();
    }
    let lines: Vec<&str> = existing_text.split_inclusive('\n').collect();
    let mut out: Vec<&str> = Vec::with_capacity(lines.len());
    let mut i = 0;
    while i < lines.len() {
        if lines[i].trim() == AUTO_BEGIN {
            if let Some(rel_end) = lines[i + 1..].iter().position(|l| l.trim() == AUTO_END) {
                let end_idx = i + 1 + rel_end;
                let prev_blank = out.last().is_some_and(|l| l.trim().is_empty());
                let next_blank_or_eof = lines.get(end_idx + 1).is_none_or(|l| l.trim().is_empty());
                if prev_blank && next_blank_or_eof {
                    out.pop();
                }
                i = end_idx + 1;
                continue;
            }
        }
        out.push(lines[i]);
        i += 1;
    }
    out.concat()
}

fn should_remove_skill_entry(
    dest: &Path,
    known_roots: &[PathBuf],
    home: Option<&Path>,
) -> Option<UninstallSkillTarget> {
    let info = fs::symlink_metadata(dest).ok()?;
    if info.file_type().is_symlink() {
        match fs::metadata(dest) {
            Ok(target_stat) => {
                let resolved = fs::canonicalize(dest).ok()?;
                if is_inside_git_checkout(&resolved, home) {
                    return None;
                }
                if target_stat.is_dir()
                    && is_inside_any_root(&resolved, known_roots)
                    && pdd_managed(&resolved).unwrap_or(false)
                {
                    return Some(UninstallSkillTarget {
                        path: dest.to_path_buf(),
                        is_symlink: true,
                    });
                }
                None
            }
            Err(e)
                if matches!(
                    e.kind(),
                    io::ErrorKind::NotFound | io::ErrorKind::NotADirectory
                ) =>
            {
                if let Ok(link_target) = fs::read_link(dest) {
                    let lexical = if link_target.is_absolute() {
                        link_target
                    } else {
                        dest.parent()
                            .unwrap_or_else(|| Path::new("."))
                            .join(link_target)
                    };
                    if is_inside_git_checkout(&lexical, home) {
                        return None;
                    }
                }
                Some(UninstallSkillTarget {
                    path: dest.to_path_buf(),
                    is_symlink: true,
                })
            }
            Err(_) => None,
        }
    } else if info.file_type().is_dir() && pdd_managed(dest).unwrap_or(false) {
        Some(UninstallSkillTarget {
            path: dest.to_path_buf(),
            is_symlink: false,
        })
    } else {
        None
    }
}

fn has_pdd_mcp_entry(file: &Path, is_toml: bool) -> bool {
    let Ok(st) = fs::symlink_metadata(file) else {
        return false;
    };
    if st.file_type().is_symlink() || !st.file_type().is_file() {
        return false;
    }
    let Ok(raw) = fs::read_to_string(file) else {
        return false;
    };
    if is_toml {
        let Ok(parsed) = parse_toml_to_json(&raw) else {
            return false;
        };
        let Some(entry) = parsed.get("mcp_servers").and_then(|g| g.get("pdd")) else {
            return false;
        };
        is_stale_pdd_entry(entry) && remove_toml_pdd_section(&raw).is_some()
    } else {
        let trimmed = raw.strip_prefix('\u{feff}').unwrap_or(&raw);
        let Ok(parsed) = serde_json::from_str::<Value>(trimmed) else {
            return false;
        };
        let Some(entry) = parsed.get("mcpServers").and_then(|g| g.get("pdd")) else {
            return false;
        };
        is_stale_pdd_entry(entry)
    }
}

fn remove_pdd_mcp_entry(target: &UninstallMcpTarget) -> Result<bool, String> {
    let st = match fs::symlink_metadata(&target.file) {
        Ok(m) => m,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(false),
        Err(e) => return Err(format!("{}: {e}", target.file.display())),
    };
    if st.file_type().is_symlink() || !st.file_type().is_file() {
        return Ok(false);
    }
    let raw = fs::read_to_string(&target.file)
        .map_err(|e| format!("read {}: {e}", target.file.display()))?;
    let mode = existing_mode(&target.file);

    if target.is_toml {
        let parsed = parse_toml_to_json(&raw)
            .map_err(|e| format!("parse {}: {e}", target.file.display()))?;
        let Some(entry) = parsed.get("mcp_servers").and_then(|g| g.get("pdd")) else {
            return Ok(false);
        };
        if !is_stale_pdd_entry(entry) {
            return Ok(false);
        }
        let Some(next) = remove_toml_pdd_section(&raw) else {
            return Err(format!(
                "{}: cannot safely remove [mcp_servers.pdd] from this TOML layout; edit manually.",
                target.file.display()
            ));
        };
        if !next.trim().is_empty() {
            parse_toml_to_json(&next).map_err(|e| {
                format!(
                    "{}: resulting TOML failed validation ({e}); left unchanged.",
                    target.file.display()
                )
            })?;
        }
        write_atomic_private(&target.file, next.as_bytes(), mode, 0o700)
            .map_err(|e| format!("write {}: {e}", target.file.display()))?;
        Ok(true)
    } else {
        let trimmed = raw.strip_prefix('\u{feff}').unwrap_or(&raw);
        let mut parsed: Value = serde_json::from_str(trimmed)
            .map_err(|e| format!("parse {}: {e}", target.file.display()))?;
        let removed = parsed
            .as_object_mut()
            .and_then(|obj| obj.get_mut("mcpServers"))
            .and_then(Value::as_object_mut)
            .and_then(|servers| {
                if servers.get("pdd").is_some_and(is_stale_pdd_entry) {
                    servers.remove("pdd")
                } else {
                    None
                }
            })
            .is_some();
        if !removed {
            return Ok(false);
        }
        let next = format!(
            "{}\n",
            serde_json::to_string_pretty(&parsed).unwrap_or_else(|_| "{}".to_string())
        );
        write_atomic_private(&target.file, next.as_bytes(), mode, 0o700)
            .map_err(|e| format!("write {}: {e}", target.file.display()))?;
        Ok(true)
    }
}

/// Recursively delete a directory without ever following symbolic links.
/// Symlinks inside the directory are unlinked only; their targets are never touched.
fn remove_dir_no_follow_symlinks(path: &Path) -> io::Result<()> {
    let meta = match fs::symlink_metadata(path) {
        Ok(m) => m,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(e),
    };
    if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
        return fs::remove_file(path);
    }
    for entry in fs::read_dir(path)? {
        let entry = entry?;
        let child = entry.path();
        let child_meta = fs::symlink_metadata(&child)?;
        if child_meta.file_type().is_symlink() || !child_meta.file_type().is_dir() {
            fs::remove_file(&child)?;
        } else {
            remove_dir_no_follow_symlinks(&child)?;
        }
    }
    fs::remove_dir(path)
}

pub fn plan_uninstall(env: &BTreeMap<String, String>) -> UninstallPlan {
    plan_uninstall_with_skills_dirs(env, &[])
}

pub fn plan_uninstall_with_skills_dirs(
    env: &BTreeMap<String, String>,
    extra_skills_dirs: &[PathBuf],
) -> UninstallPlan {
    let home = resolve_home(env);
    let home_str = home.to_string_lossy().into_owned();
    let home_opt = (!home.as_os_str().is_empty()).then_some(home.as_path());
    let claude_env = parse_abs_env_path(env, "CLAUDE_CONFIG_DIR");
    let codex_env = parse_abs_env_path(env, "CODEX_HOME");
    let show_path = |p: &Path| {
        display_path(
            &p.to_string_lossy(),
            (!home_str.is_empty()).then_some(home_str.as_str()),
        )
    };

    let mut plan = UninstallPlan::default();

    // 1. PDD-managed skills (active + retired) across user agent skill roots, recorded custom
    //    `--skills-dir` installs, and any explicit extra `--skills-dir` paths.
    let mut roots = canonical_user_skill_roots(&home, claude_env.as_deref(), codex_env.as_deref());
    let mut seen_roots: HashSet<PathBuf> = roots.iter().map(|r| canonical_path(r)).collect();
    for custom in recorded_custom_skills_dirs(env)
        .into_iter()
        .chain(extra_skills_dirs.iter().cloned())
    {
        if custom.as_os_str().is_empty() {
            continue;
        }
        let key = canonical_path(&custom);
        if seen_roots.insert(key) {
            roots.push(custom);
        }
    }
    let mut seen_skill_paths = HashSet::new();
    for root in &roots {
        for &name in PDD_SKILL_NAMES.iter().chain(RETIRED_SKILL_NAMES.iter()) {
            let candidate = root.join(name);
            if seen_skill_paths.insert(candidate.clone()) {
                if let Some(target) = should_remove_skill_entry(&candidate, &roots, home_opt) {
                    plan.skills.push(target);
                }
            }
        }
    }

    // 2. MCP registrations across Codex, Claude Code, Gemini, and Antigravity.
    if !home.as_os_str().is_empty() || claude_env.is_some() || codex_env.is_some() {
        let codex_file = codex_env
            .clone()
            .unwrap_or_else(|| home.join(".codex"))
            .join("config.toml");
        let claude_file = match &claude_env {
            Some(dir) => dir.join(".claude.json"),
            None => home.join(".claude.json"),
        };
        let gemini_file = home.join(".gemini/settings.json");
        let agy_file = home.join(".gemini/config/mcp_config.json");

        for (agent, file, is_toml) in [
            ("Codex", codex_file, true),
            ("Claude Code", claude_file, false),
            ("Gemini", gemini_file, false),
            ("Antigravity", agy_file, false),
        ] {
            if has_pdd_mcp_entry(&file, is_toml) {
                plan.mcp.push(UninstallMcpTarget {
                    agent,
                    file,
                    is_toml,
                });
            }
        }
    }

    // 3. Managed @promptdriven/runtime-client cache (verified PDD ownership before deletion).
    if let Some(rc_dir) = managed_runtime_client_dir(env, &home) {
        match verify_runtime_client_dir(&rc_dir, &home) {
            DirVerifyResult::Verified => plan.runtime_client_dir = Some(rc_dir),
            DirVerifyResult::Skipped(reason) => plan.skipped_warnings.push(format!(
                "skipping runtime client cache {} ({reason})",
                show_path(&rc_dir)
            )),
            DirVerifyResult::Absent => {}
        }
    }

    // 4. PDD state folder (~/.local/state/pdd, $XDG_STATE_HOME/pdd, or $PDD_STATE_DIR — verified).
    let mut planned_state_canon: Option<PathBuf> = None;
    if let Some(state_dir) = pdd_state_dir(env) {
        match verify_pdd_state_dir(&state_dir, &home, false) {
            DirVerifyResult::Verified => {
                planned_state_canon = Some(canonical_path(&state_dir));
                plan.state_dir = Some(state_dir);
            }
            DirVerifyResult::Skipped(reason) => plan.skipped_warnings.push(format!(
                "skipping PDD state folder {} ({reason})",
                show_path(&state_dir)
            )),
            DirVerifyResult::Absent => {}
        }
    }

    // 5. PDD runtime state folder (~/.pdd/runtime — verified PDD ownership before deletion).
    if let Some(rt_dir) = pdd_runtime_dir(&home) {
        let same_as_state = planned_state_canon
            .as_ref()
            .is_some_and(|st| *st == canonical_path(&rt_dir));
        if !same_as_state {
            match verify_pdd_state_dir(&rt_dir, &home, true) {
                DirVerifyResult::Verified => plan.runtime_dir = Some(rt_dir),
                DirVerifyResult::Skipped(reason) => plan.skipped_warnings.push(format!(
                    "skipping PDD runtime folder {} ({reason})",
                    show_path(&rt_dir)
                )),
                DirVerifyResult::Absent => {}
            }
        }
    }

    // 6. Legacy marked shell blocks in ~/.zshrc, ~/.bashrc, ~/.config/fish/config.fish.
    if !home.as_os_str().is_empty() {
        let xdg_config = env
            .get("XDG_CONFIG_HOME")
            .map(|s| s.trim())
            .filter(|s| !s.is_empty())
            .map(PathBuf::from)
            .unwrap_or_else(|| home.join(".config"));
        for profile in [
            home.join(".zshrc"),
            home.join(".bashrc"),
            xdg_config.join("fish").join("config.fish"),
        ] {
            if let Ok(text) = fs::read_to_string(&profile) {
                if has_complete_auto_switch_block(&text) {
                    plan.shell_blocks.push(profile);
                }
            }
        }
    }

    plan
}

pub fn run_uninstall<R, WOut, WErr>(
    opts: &UninstallOptions<'_>,
    restore_claude_gateway: Option<&mut dyn FnMut() -> Result<(), String>>,
    stdin: R,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> i32
where
    R: BufRead,
    WOut: Write,
    WErr: Write,
{
    run_uninstall_with_skills_dirs(opts, &[], restore_claude_gateway, stdin, stdout, stderr)
}

pub fn run_uninstall_with_skills_dirs<R, WOut, WErr>(
    opts: &UninstallOptions<'_>,
    extra_skills_dirs: &[PathBuf],
    mut restore_claude_gateway: Option<&mut dyn FnMut() -> Result<(), String>>,
    mut stdin: R,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> i32
where
    R: BufRead,
    WOut: Write,
    WErr: Write,
{
    let home = resolve_home(opts.env);
    let home_str = home.to_string_lossy().into_owned();
    let show_path = |p: &Path| {
        display_path(
            &p.to_string_lossy(),
            (!home_str.is_empty()).then_some(home_str.as_str()),
        )
    };

    let plan = plan_uninstall_with_skills_dirs(opts.env, extra_skills_dirs);
    for warning in &plan.skipped_warnings {
        let _ = writeln!(stderr, "pdd uninstall: warning: {warning}");
    }

    if plan.is_empty() {
        if !opts.dry_run {
            if let Some(restore) = restore_claude_gateway.as_mut() {
                if !opts.yes && !opts.interactive {
                    let _ = writeln!(
                        stderr,
                        "pdd uninstall: non-interactive uninstall requires --yes (or pass --dry-run to preview). No files were changed."
                    );
                    return 2;
                }
                if let Err(e) = restore() {
                    let _ = writeln!(
                        stderr,
                        "pdd uninstall: could not restore Claude gateway config: {e}"
                    );
                    return 1;
                }
            }
        }
        let _ = writeln!(
            stdout,
            "Nothing left to remove — PDD is already clean on this machine."
        );
        print_uninstall_closing_notes(stdout);
        return 0;
    }

    let _ = writeln!(stdout, "PDD items to remove:");
    for skill in &plan.skills {
        let kind = if skill.is_symlink { " (symlink)" } else { "" };
        let _ = writeln!(stdout, "  • Skill: {}{kind}", show_path(&skill.path));
    }
    for mcp in &plan.mcp {
        let _ = writeln!(
            stdout,
            "  • MCP entry ({}): {}",
            mcp.agent,
            show_path(&mcp.file)
        );
    }
    if let Some(ref rc) = plan.runtime_client_dir {
        let _ = writeln!(stdout, "  • Runtime client cache: {}", show_path(rc));
    }
    if let Some(ref rt) = plan.runtime_dir {
        let _ = writeln!(stdout, "  • Runtime state folder: {}", show_path(rt));
    }
    if let Some(ref st) = plan.state_dir {
        let _ = writeln!(stdout, "  • PDD state folder: {}", show_path(st));
    }
    for profile in &plan.shell_blocks {
        let _ = writeln!(stdout, "  • Legacy shell block: {}", show_path(profile));
    }
    let _ = writeln!(
        stdout,
        "\nYour own agent data (~/.claude, ~/.codex, sessions, history, settings, logins) will NOT be touched."
    );

    if opts.dry_run {
        let _ = writeln!(
            stdout,
            "\nDry run: no files were changed. Re-run with `pdd uninstall` (or `pdd uninstall --yes`) to remove these items."
        );
        print_uninstall_closing_notes(stdout);
        return 0;
    }

    if !opts.yes {
        if !opts.interactive {
            let _ = writeln!(
                stderr,
                "pdd uninstall: non-interactive uninstall requires --yes (or pass --dry-run to preview). No files were changed."
            );
            return 2;
        }
        let _ = write!(stdout, "\nRemove these PDD items? [y/N] ");
        let _ = stdout.flush();
        let mut reply = String::new();
        let consented = stdin.read_line(&mut reply).ok().is_some_and(|n| {
            n > 0 && matches!(reply.trim().to_ascii_lowercase().as_str(), "y" | "yes")
        });
        if !consented {
            let _ = writeln!(stdout, "Canceled. No files were changed.");
            return 0;
        }
    }

    let mut had_error = false;
    let mut removed_skills = 0usize;
    let mut removed_mcp = 0usize;
    let mut removed_rc = false;
    let mut removed_rt = false;
    let mut removed_state = false;
    let mut removed_shells = 0usize;

    for skill in &plan.skills {
        let res = if skill.is_symlink {
            fs::remove_file(&skill.path)
        } else {
            remove_dir_no_follow_symlinks(&skill.path)
        };
        match res {
            Ok(()) => removed_skills += 1,
            Err(e) => {
                let _ = writeln!(
                    stderr,
                    "pdd uninstall: could not remove skill {}: {e}",
                    show_path(&skill.path)
                );
                had_error = true;
            }
        }
    }

    for mcp in &plan.mcp {
        match remove_pdd_mcp_entry(mcp) {
            Ok(true) => removed_mcp += 1,
            Ok(false) => {}
            Err(e) => {
                let _ = writeln!(stderr, "pdd uninstall: {e}");
                had_error = true;
            }
        }
    }

    if let Some(ref rc) = plan.runtime_client_dir {
        match remove_dir_no_follow_symlinks(rc) {
            Ok(()) => {
                removed_rc = true;
                if let Some(parent) = rc.parent() {
                    if parent.file_name().is_some_and(|n| n == ".pdd") {
                        let _ = fs::remove_dir(parent);
                    }
                }
            }
            Err(e) => {
                let _ = writeln!(
                    stderr,
                    "pdd uninstall: could not remove runtime client cache {}: {e}",
                    show_path(rc)
                );
                had_error = true;
            }
        }
    }

    if let Some(ref rt) = plan.runtime_dir {
        match remove_dir_no_follow_symlinks(rt) {
            Ok(()) => {
                removed_rt = true;
                if let Some(parent) = rt.parent() {
                    if parent.file_name().is_some_and(|n| n == ".pdd") {
                        let _ = fs::remove_dir(parent);
                    }
                }
            }
            Err(e) => {
                let _ = writeln!(
                    stderr,
                    "pdd uninstall: could not remove runtime state folder {}: {e}",
                    show_path(rt)
                );
                had_error = true;
            }
        }
    }

    // Restore Claude gateway config BEFORE deleting PDD state so token-hash backups in state_dir
    // remain readable; preserve state_dir if restore fails so the user can retry cleanly.
    let mut claude_restore_failed = false;
    if let Some(restore) = restore_claude_gateway.as_mut() {
        if let Err(e) = restore() {
            let _ = writeln!(
                stderr,
                "pdd uninstall: could not restore Claude gateway config: {e}"
            );
            claude_restore_failed = true;
            had_error = true;
        }
    }

    if let Some(ref st) = plan.state_dir {
        if claude_restore_failed {
            let _ = writeln!(
                stderr,
                "pdd uninstall: preserving PDD state folder {} so Claude gateway restore can be retried.",
                show_path(st)
            );
        } else {
            match remove_dir_no_follow_symlinks(st) {
                Ok(()) => removed_state = true,
                Err(e) => {
                    let _ = writeln!(
                        stderr,
                        "pdd uninstall: could not remove PDD state folder {}: {e}",
                        show_path(st)
                    );
                    had_error = true;
                }
            }
        }
    }

    for profile in &plan.shell_blocks {
        match fs::read_to_string(profile) {
            Ok(current) => {
                let updated = remove_auto_switch_block(&current);
                if updated != current {
                    match write_atomic_preserving_symlink_and_mode(
                        profile,
                        updated.as_bytes(),
                        0o644,
                    ) {
                        Ok(_) => removed_shells += 1,
                        Err(e) => {
                            let _ = writeln!(
                                stderr,
                                "pdd uninstall: could not update {}: {e}",
                                show_path(profile)
                            );
                            had_error = true;
                        }
                    }
                }
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => {
                let _ = writeln!(
                    stderr,
                    "pdd uninstall: could not read {}: {e}",
                    show_path(profile)
                );
                had_error = true;
            }
        }
    }

    let mut summary = Vec::new();
    if removed_skills > 0 {
        summary.push(format!(
            "{removed_skills} skill{}",
            if removed_skills == 1 { "" } else { "s" }
        ));
    }
    if removed_mcp > 0 {
        summary.push(format!(
            "{removed_mcp} MCP entr{}",
            if removed_mcp == 1 { "y" } else { "ies" }
        ));
    }
    if removed_rc {
        summary.push("runtime client cache".to_string());
    }
    if removed_rt {
        summary.push("runtime state folder".to_string());
    }
    if removed_state {
        summary.push("PDD state folder".to_string());
    }
    if removed_shells > 0 {
        summary.push(format!(
            "{removed_shells} legacy shell block{}",
            if removed_shells == 1 { "" } else { "s" }
        ));
    }
    let _ = writeln!(stdout);
    if !summary.is_empty() {
        let _ = writeln!(stdout, "Removed: {}.", summary.join(", "));
    }
    print_uninstall_closing_notes(stdout);
    if had_error {
        1
    } else {
        0
    }
}

fn print_uninstall_closing_notes<WOut: Write>(stdout: &mut WOut) {
    let _ = writeln!(
        stdout,
        "\nNote: Cloud accounts on the server were not deleted. To unenroll an account, run `pdd accounts remove LABEL`."
    );
    let _ = writeln!(stdout, "To remove the pdd binary itself:");
    let _ = writeln!(stdout, "  npm:  npm uninstall -g @promptdriven/pdd");
    let _ = writeln!(stdout, "  uv:   uv tool uninstall pdd-cli");
    let _ = writeln!(stdout, "  pipx: pipx uninstall pdd-cli");
}

#[cfg(unix)]
fn existing_mode(file: &Path) -> u32 {
    use std::os::unix::fs::PermissionsExt;
    fs::symlink_metadata(file)
        .ok()
        .map(|m| m.permissions().mode() & 0o777)
        .filter(|&m| m != 0)
        .unwrap_or(0o600)
}

#[cfg(not(unix))]
fn existing_mode(_file: &Path) -> u32 {
    0o600
}

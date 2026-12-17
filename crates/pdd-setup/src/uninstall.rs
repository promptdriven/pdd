// Prompt: prompts/cli/doctor.prompt.md

use crate::mcp::{is_stale_pdd_entry, remove_toml_pdd_section};
use crate::skills::{
    canonical_path, canonical_user_skill_roots, is_inside_any_root, is_inside_git_checkout,
    parse_abs_env_path, pdd_managed, recorded_custom_skills_dirs, CUSTOM_SKILLS_DIRS_FILE,
    PDD_SKILL_NAMES, RETIRED_SKILL_NAMES,
};
use pdd_infra::fs_safe::{
    open_options_mode, open_options_nofollow, remove_symlink_cross_platform,
    resolve_pdd_state_base, set_unix_mode, write_atomic_private,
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
    pub runtime_client_entries: Vec<PathBuf>,
    pub runtime_dir: Option<PathBuf>,
    pub runtime_entries: Vec<PathBuf>,
    pub state_dir: Option<PathBuf>,
    pub state_entries: Vec<PathBuf>,
    pub shell_blocks: Vec<PathBuf>,
    pub skipped_warnings: Vec<String>,
}

impl UninstallPlan {
    pub fn is_empty(&self) -> bool {
        self.skills.is_empty()
            && self.mcp.is_empty()
            && self.runtime_client_dir.is_none()
            && self.runtime_client_entries.is_empty()
            && self.runtime_dir.is_none()
            && self.runtime_entries.is_empty()
            && self.state_dir.is_none()
            && self.state_entries.is_empty()
            && self.shell_blocks.is_empty()
    }
}

pub struct UninstallOptions<'a> {
    pub env: &'a BTreeMap<String, String>,
    pub yes: bool,
    pub dry_run: bool,
    pub interactive: bool,
    pub verbose: bool,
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
enum PruneTargetKind {
    File,
    EmptyDir,
    RuntimeClientPkgDir,
    PddExclusiveDir,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct PruneTarget {
    path: PathBuf,
    kind: PruneTargetKind,
    /// Ancestor directories strictly inside the managed root (deepest first)
    /// to remove via `fs::remove_dir` ONLY if empty after pruning verified entries.
    empty_ancestors: Vec<PathBuf>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ManagedDirScan {
    Absent,
    Skipped(&'static str),
    Clean { targets: Vec<PruneTarget> },
    Partial { targets: Vec<PruneTarget> },
}

#[derive(Default)]
struct PruneOutcome {
    removed_dir: bool,
    removed_entries: usize,
    errors: Vec<String>,
}

const PDD_EXCLUSIVE_SUBDIRS: &[&str] = &[
    "claude-runtime",
    "agy-runtime",
    "agy-rt",
    "agy-enrollment",
    "codex-runtime",
    "codex-home",
    "claude-home",
    "agy-home",
    "client-jit",
    "ai-lint-cache",
];

const PDD_STATE_FILES: &[&str] = &[
    "accounts-state.json",
    "skills-sync.json",
    CUSTOM_SKILLS_DIRS_FILE,
    "release-check.json",
    "lease.json",
    "request-access.json",
    "claude-gateway-backup.json",
    "mcp-cache.json",
    ".pdd-state",
    ".pdd-owned",
    "refresh.lock",
    "pdd-auto-switch-cleanup.version",
];

fn is_non_symlink_dir(path: &Path) -> bool {
    fs::symlink_metadata(path)
        .map(|m| !m.file_type().is_symlink() && m.file_type().is_dir())
        .unwrap_or(false)
}

fn is_non_symlink_file(path: &Path) -> bool {
    fs::symlink_metadata(path)
        .map(|m| !m.file_type().is_symlink() && m.file_type().is_file())
        .unwrap_or(false)
}

fn sorted_dir_entries(dir: &Path) -> Option<Vec<(String, PathBuf)>> {
    let entries = fs::read_dir(dir).ok()?;
    let mut items: Vec<(String, PathBuf)> = entries
        .flatten()
        .map(|e| (e.file_name().to_string_lossy().into_owned(), e.path()))
        .collect();
    items.sort_by(|a, b| a.0.cmp(&b.0));
    Some(items)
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

fn read_small_json_object(path: &Path) -> Option<serde_json::Map<String, Value>> {
    let meta = fs::symlink_metadata(path).ok()?;
    if meta.file_type().is_symlink() || !meta.file_type().is_file() || meta.len() > 2 * 1024 * 1024
    {
        return None;
    }
    let raw = fs::read_to_string(path).ok()?;
    match serde_json::from_str::<Value>(&raw).ok()? {
        Value::Object(map) => Some(map),
        _ => None,
    }
}

fn is_runtime_client_package_dir(pkg_dir: &Path) -> bool {
    if !is_non_symlink_dir(pkg_dir) {
        return false;
    }
    read_small_json_object(&pkg_dir.join("package.json"))
        .and_then(|map| map.get("name").and_then(Value::as_str).map(str::to_string))
        .is_some_and(|name| name == "@promptdriven/runtime-client")
}

fn is_runtime_client_prefix_package_json(path: &Path) -> bool {
    let Some(map) = read_small_json_object(path) else {
        return false;
    };
    if map.contains_key("scripts") || map.contains_key("bin") || map.contains_key("main") {
        return false;
    }
    let Some(deps) = map.get("dependencies").and_then(Value::as_object) else {
        return false;
    };
    deps.len() == 1 && deps.contains_key("@promptdriven/runtime-client")
}

fn non_empty_non_symlink_entries(
    dir: &Path,
    saw_foreign: &mut bool,
) -> Option<Vec<(String, PathBuf)>> {
    let entries = is_non_symlink_dir(dir)
        .then(|| sorted_dir_entries(dir))
        .flatten()
        .filter(|items| !items.is_empty());
    if entries.is_none() {
        *saw_foreign = true;
    }
    entries
}

fn push_target(
    targets: &mut Vec<PruneTarget>,
    path: PathBuf,
    kind: PruneTargetKind,
    empty_ancestors: Vec<PathBuf>,
) {
    targets.push(PruneTarget {
        path,
        kind,
        empty_ancestors,
    });
}

fn scan_runtime_client_node_modules(
    nm_dir: &Path,
    parent_ancestors: &[PathBuf],
    targets: &mut Vec<PruneTarget>,
    saw_pdd_marker: &mut bool,
    saw_foreign: &mut bool,
) -> (bool, bool) {
    let Some(entries) = non_empty_non_symlink_entries(nm_dir, saw_foreign) else {
        return (false, true);
    };
    let mut nm_ancestors = vec![nm_dir.to_path_buf()];
    nm_ancestors.extend_from_slice(parent_ancestors);

    let (mut found_pkg, mut nm_has_foreign, mut nm_lock) = (false, false, None);
    for (name, path) in entries {
        if name == "@promptdriven" {
            let Some(scope_entries) = non_empty_non_symlink_entries(&path, saw_foreign) else {
                nm_has_foreign = true;
                continue;
            };
            for (pkg_name, pkg_path) in scope_entries {
                if pkg_name == "runtime-client" && is_runtime_client_package_dir(&pkg_path) {
                    found_pkg = true;
                    *saw_pdd_marker = true;
                    let mut ancestors = vec![path.clone()];
                    ancestors.extend(nm_ancestors.iter().cloned());
                    push_target(
                        targets,
                        pkg_path,
                        PruneTargetKind::RuntimeClientPkgDir,
                        ancestors,
                    );
                } else {
                    nm_has_foreign = true;
                    *saw_foreign = true;
                }
            }
        } else if name == ".package-lock.json" && is_non_symlink_file(&path) {
            nm_lock = Some(path);
        } else {
            nm_has_foreign = true;
            *saw_foreign = true;
        }
    }
    if let Some(lock_path) = nm_lock {
        if found_pkg && !nm_has_foreign {
            push_target(targets, lock_path, PruneTargetKind::File, nm_ancestors);
        } else {
            nm_has_foreign = true;
            *saw_foreign = true;
        }
    }
    (found_pkg, nm_has_foreign)
}

fn scan_runtime_client_slot(
    slot_dir: &Path,
    is_prev: bool,
    is_staging: bool,
    parent_ancestors: &[PathBuf],
    targets: &mut Vec<PruneTarget>,
    saw_pdd_marker: &mut bool,
    saw_foreign: &mut bool,
) {
    if !is_non_symlink_dir(slot_dir) {
        *saw_foreign = true;
        return;
    }
    if is_runtime_client_package_dir(slot_dir) {
        *saw_pdd_marker = true;
        push_target(
            targets,
            slot_dir.to_path_buf(),
            PruneTargetKind::RuntimeClientPkgDir,
            parent_ancestors.to_vec(),
        );
        return;
    }
    let Some(entries) = sorted_dir_entries(slot_dir) else {
        *saw_foreign = true;
        return;
    };
    if entries.is_empty() {
        if is_prev || is_staging {
            *saw_pdd_marker |= is_prev;
            push_target(
                targets,
                slot_dir.to_path_buf(),
                PruneTargetKind::EmptyDir,
                parent_ancestors.to_vec(),
            );
        } else {
            *saw_foreign = true;
        }
        return;
    }

    let mut slot_ancestors = vec![slot_dir.to_path_buf()];
    slot_ancestors.extend_from_slice(parent_ancestors);
    let (mut slot_has_pkg, mut slot_nm_has_foreign) = (false, false);
    let (mut deferred_pkg_json, mut deferred_pkg_lock) = (None, None);

    for (name, path) in entries {
        if name == "node_modules" {
            let (has_pkg, has_foreign) = scan_runtime_client_node_modules(
                &path,
                &slot_ancestors,
                targets,
                saw_pdd_marker,
                saw_foreign,
            );
            slot_has_pkg |= has_pkg;
            slot_nm_has_foreign |= has_foreign;
        } else if name == "package.json" && is_non_symlink_file(&path) {
            deferred_pkg_json = Some(path);
        } else if name == "package-lock.json" && is_non_symlink_file(&path) {
            deferred_pkg_lock = Some(path);
        } else {
            *saw_foreign = true;
        }
    }
    if let Some(pkg_json) = deferred_pkg_json {
        if slot_has_pkg && !slot_nm_has_foreign && is_runtime_client_prefix_package_json(&pkg_json)
        {
            push_target(
                targets,
                pkg_json,
                PruneTargetKind::File,
                slot_ancestors.clone(),
            );
        } else {
            *saw_foreign = true;
        }
    }
    if let Some(pkg_lock) = deferred_pkg_lock {
        if slot_has_pkg && !slot_nm_has_foreign {
            push_target(targets, pkg_lock, PruneTargetKind::File, slot_ancestors);
        } else {
            *saw_foreign = true;
        }
    }
}

fn scan_runtime_client_runners(
    runners_dir: &Path,
    targets: &mut Vec<PruneTarget>,
    saw_pdd_marker: &mut bool,
    saw_foreign: &mut bool,
) {
    let Some(entries) = non_empty_non_symlink_entries(runners_dir, saw_foreign) else {
        return;
    };
    for (_name, digest_dir) in entries {
        if !is_non_symlink_dir(&digest_dir)
            || !is_non_symlink_file(&digest_dir.join(pdd_infra::managed_assets::COMPLETE_MARKER))
            || !is_non_symlink_file(
                &digest_dir.join(pdd_infra::managed_assets::RUNNER_RUNTIME_RUNNER),
            )
            || !is_non_symlink_file(&digest_dir.join(pdd_infra::managed_assets::RUNNER_TRY_DOORS))
        {
            *saw_foreign = true;
            continue;
        }
        *saw_pdd_marker = true;
        let Some(files) = sorted_dir_entries(&digest_dir) else {
            *saw_foreign = true;
            continue;
        };
        for (fname, fpath) in files {
            if (fname == pdd_infra::managed_assets::COMPLETE_MARKER
                || pdd_infra::managed_assets::EMBEDDED_RUNNERS
                    .iter()
                    .any(|asset| asset.name == fname))
                && is_non_symlink_file(&fpath)
            {
                push_target(
                    targets,
                    fpath,
                    PruneTargetKind::File,
                    vec![digest_dir.clone(), runners_dir.to_path_buf()],
                );
            } else {
                *saw_foreign = true;
            }
        }
    }
}

/// Surgically scan a runtime-client directory for verified PDD-owned entries.
/// Unknown sibling or descendant entries (including foreign packages in `node_modules/`)
/// are NEVER scheduled for deletion; parent directories are only removed when empty.
fn scan_runtime_client_dir(dir: &Path, home: &Path) -> ManagedDirScan {
    match fs::symlink_metadata(dir) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => return ManagedDirScan::Absent,
        Err(_) => return ManagedDirScan::Skipped("cannot inspect directory"),
        Ok(_) => {}
    }
    if is_unsafe_delete_root(dir, home) {
        return ManagedDirScan::Skipped("unsafe root, symlink, or inside a Git checkout");
    }
    let Some(entries) = sorted_dir_entries(dir) else {
        return ManagedDirScan::Skipped("directory is unreadable");
    };

    let (mut targets, mut saw_pdd_marker, mut saw_foreign) = (Vec::new(), false, false);
    let (mut root_nm_has_pkg, mut root_nm_has_foreign) = (false, false);
    let (mut deferred_pkg_json, mut deferred_pkg_lock) = (None, None);

    for (name, path) in entries {
        if matches!(
            name.as_str(),
            ".pdd-owned" | "refresh.lock" | ".install.lock"
        ) {
            if is_non_symlink_file(&path) {
                saw_pdd_marker |= matches!(name.as_str(), ".pdd-owned" | "refresh.lock");
                push_target(&mut targets, path, PruneTargetKind::File, Vec::new());
            } else {
                saw_foreign = true;
            }
        } else if name.starts_with(".prev-")
            || name.starts_with(".staging-")
            || name.starts_with("staging-")
        {
            let is_prev = name.starts_with(".prev-");
            scan_runtime_client_slot(
                &path,
                is_prev,
                !is_prev,
                &[],
                &mut targets,
                &mut saw_pdd_marker,
                &mut saw_foreign,
            );
        } else if name == "current" {
            scan_runtime_client_slot(
                &path,
                false,
                false,
                &[],
                &mut targets,
                &mut saw_pdd_marker,
                &mut saw_foreign,
            );
        } else if name == "versions" {
            if let Some(ver_entries) = non_empty_non_symlink_entries(&path, &mut saw_foreign) {
                let ver_ancestors = [path.clone()];
                for (_vname, vpath) in ver_entries {
                    scan_runtime_client_slot(
                        &vpath,
                        false,
                        false,
                        &ver_ancestors,
                        &mut targets,
                        &mut saw_pdd_marker,
                        &mut saw_foreign,
                    );
                }
            }
        } else if name == "runners" {
            scan_runtime_client_runners(&path, &mut targets, &mut saw_pdd_marker, &mut saw_foreign);
        } else if name == "node_modules" {
            let (has_pkg, has_foreign) = scan_runtime_client_node_modules(
                &path,
                &[],
                &mut targets,
                &mut saw_pdd_marker,
                &mut saw_foreign,
            );
            root_nm_has_pkg |= has_pkg;
            root_nm_has_foreign |= has_foreign;
        } else if name == "package.json" && is_non_symlink_file(&path) {
            deferred_pkg_json = Some(path);
        } else if name == "package-lock.json" && is_non_symlink_file(&path) {
            deferred_pkg_lock = Some(path);
        } else {
            saw_foreign = true;
        }
    }

    let root_is_pkg = is_runtime_client_package_dir(dir);
    saw_pdd_marker |= root_is_pkg;
    if let Some(pkg_json) = deferred_pkg_json {
        if root_is_pkg
            || (root_nm_has_pkg
                && !root_nm_has_foreign
                && is_runtime_client_prefix_package_json(&pkg_json))
        {
            push_target(&mut targets, pkg_json, PruneTargetKind::File, Vec::new());
        } else {
            saw_foreign = true;
        }
    }
    if let Some(pkg_lock) = deferred_pkg_lock {
        if root_is_pkg || (root_nm_has_pkg && !root_nm_has_foreign) {
            push_target(&mut targets, pkg_lock, PruneTargetKind::File, Vec::new());
        } else {
            saw_foreign = true;
        }
    }

    if !saw_pdd_marker || targets.is_empty() {
        ManagedDirScan::Skipped("missing PDD runtime-client ownership markers")
    } else if saw_foreign {
        ManagedDirScan::Partial { targets }
    } else {
        ManagedDirScan::Clean { targets }
    }
}

fn has_pdd_state_json_keys(path: &Path) -> bool {
    let Some(map) = read_small_json_object(path) else {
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

fn is_lower_hex_len(s: &str, expected_len: usize) -> bool {
    s.len() == expected_len && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn is_pdd_state_filename(name: &str) -> bool {
    if PDD_STATE_FILES.contains(&name) {
        return true;
    }
    let has_aux_ext = name.ends_with(".tmp") || name.ends_with(".lock") || name.ends_with(".bak");
    if has_aux_ext {
        for base in PDD_STATE_FILES {
            if let Some(rest) = name.strip_prefix(base) {
                if rest.starts_with('.') {
                    return true;
                }
            }
        }
    }
    let is_json_or_aux = name.ends_with(".json") || has_aux_ext;
    is_json_or_aux
        && (name.starts_with("pdd-")
            || name.starts_with("claude-gateway")
            || name.starts_with("skills-sync.")
            || name.starts_with("release-check.")
            || name.starts_with("accounts-state.")
            || name.starts_with("custom-skills-dirs."))
}

fn is_pdd_lint_cache_file(name: &str, path: &Path) -> bool {
    if !is_non_symlink_file(path) {
        return false;
    }
    if let Some(stem) = name.strip_suffix(".json") {
        if !is_lower_hex_len(stem, 64) {
            return false;
        }
        return read_small_json_object(path).is_some_and(|map| {
            map.get("cache_schema")
                .and_then(Value::as_str)
                .is_some_and(|s| s.starts_with("pdd."))
                && map.get("cache_key").and_then(Value::as_str) == Some(stem)
        });
    }
    if name.ends_with(".tmp") {
        if let Some((stem, rest)) = name.split_once(".json.") {
            return is_lower_hex_len(stem, 64) && !rest.is_empty();
        }
    }
    false
}

fn is_pdd_repo_state_file(name: &str, path: &Path) -> bool {
    if !is_non_symlink_file(path) {
        return false;
    }
    if !(name.ends_with(".json") || (name.contains(".json.") && name.ends_with(".tmp"))) {
        return false;
    }
    read_small_json_object(path).is_some_and(|map| {
        map.contains_key("last_batch_id")
            || map.contains_key("lastBatchId")
            || map.contains_key("repoRoot")
            || map.contains_key("runtimeUrl")
    })
}

fn is_pdd_batch_marker_file(path: &Path) -> bool {
    read_small_json_object(path).is_some_and(|map| {
        map.contains_key("batch_id")
            || map.contains_key("batch")
            || map.contains_key("stories")
            || map.contains_key("rows")
    })
}

fn is_pdd_batch_entry_file(name: &str, path: &Path) -> bool {
    if !is_non_symlink_file(path) {
        return false;
    }
    if matches!(name, "summary.json" | "batch.json") {
        return is_pdd_batch_marker_file(path);
    }
    if name.ends_with(".json") {
        return read_small_json_object(path).is_some_and(|map| {
            map.contains_key("batch_id")
                || map.contains_key("batch")
                || map.contains_key("story")
                || map.contains_key("stories")
                || map.contains_key("rows")
                || map.contains_key("steps")
                || map.contains_key("checks")
                || map.contains_key("test")
        });
    }
    if name.ends_with(".tmp") || name.ends_with(".lock") {
        return name.starts_with("summary.json.")
            || name.starts_with("batch.json.")
            || name.starts_with("results.json.");
    }
    false
}

fn is_pdd_autopilot_ledger_file(name: &str, path: &Path) -> bool {
    if !is_non_symlink_file(path) {
        return false;
    }
    let Some(stem) = name.strip_suffix(".jsonl") else {
        return false;
    };
    if !is_lower_hex_len(stem, 20) {
        return false;
    }
    let Ok(meta) = fs::symlink_metadata(path) else {
        return false;
    };
    if meta.len() > 8 * 1024 * 1024 {
        return false;
    }
    let Ok(raw) = fs::read_to_string(path) else {
        return false;
    };
    let mut saw_event = false;
    for line in raw.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let Ok(Value::Object(map)) = serde_json::from_str::<Value>(trimmed) else {
            return false;
        };
        if map.get("event").and_then(Value::as_str).is_some() {
            saw_event = true;
        }
    }
    saw_event
}

fn scan_named_leaf_subdir<F>(
    container: &Path,
    expected_subdir: &str,
    targets: &mut Vec<PruneTarget>,
    saw_foreign: &mut bool,
    mut check_file: F,
) where
    F: FnMut(&str, &Path) -> bool,
{
    let Some(entries) = non_empty_non_symlink_entries(container, saw_foreign) else {
        return;
    };
    for (name, path) in entries {
        if name != expected_subdir {
            *saw_foreign = true;
            continue;
        }
        let Some(files) = non_empty_non_symlink_entries(&path, saw_foreign) else {
            continue;
        };
        for (fname, fpath) in files {
            if check_file(&fname, &fpath) {
                push_target(
                    targets,
                    fpath,
                    PruneTargetKind::File,
                    vec![path.clone(), container.to_path_buf()],
                );
            } else {
                *saw_foreign = true;
            }
        }
    }
}

fn scan_state_repos_dir(
    repos_dir: &Path,
    allow_runtime_layout: bool,
    targets: &mut Vec<PruneTarget>,
    saw_pdd_marker: &mut bool,
    saw_foreign: &mut bool,
) {
    let Some(entries) = non_empty_non_symlink_entries(repos_dir, saw_foreign) else {
        return;
    };
    for (name, path) in entries {
        if is_pdd_repo_state_file(&name, &path) {
            *saw_pdd_marker |= allow_runtime_layout;
            push_target(
                targets,
                path,
                PruneTargetKind::File,
                vec![repos_dir.to_path_buf()],
            );
        } else {
            *saw_foreign = true;
        }
    }
}

fn scan_state_batches_dir(
    batches_dir: &Path,
    allow_runtime_layout: bool,
    targets: &mut Vec<PruneTarget>,
    saw_pdd_marker: &mut bool,
    saw_foreign: &mut bool,
) {
    let Some(entries) = non_empty_non_symlink_entries(batches_dir, saw_foreign) else {
        return;
    };
    for (_name, batch_dir) in entries {
        if !is_non_symlink_dir(&batch_dir)
            || !(is_pdd_batch_marker_file(&batch_dir.join("summary.json"))
                || is_pdd_batch_marker_file(&batch_dir.join("batch.json")))
        {
            *saw_foreign = true;
            continue;
        }
        *saw_pdd_marker |= allow_runtime_layout;
        let Some(files) = sorted_dir_entries(&batch_dir) else {
            *saw_foreign = true;
            continue;
        };
        for (fname, fpath) in files {
            if is_pdd_batch_entry_file(&fname, &fpath) {
                push_target(
                    targets,
                    fpath,
                    PruneTargetKind::File,
                    vec![batch_dir.clone(), batches_dir.to_path_buf()],
                );
            } else {
                *saw_foreign = true;
            }
        }
    }
}

/// Surgically scan a PDD state/runtime directory for verified PDD-owned entries.
/// NEVER schedules blind recursive deletion of generic directories (such as `cache/`,
/// `repos/`, `batches/`, `autopilot/`, or `PDD_STATE_DIR` itself); unknown sibling or
/// descendant files/folders are always preserved.
fn scan_pdd_state_dir(dir: &Path, home: &Path, allow_runtime_layout: bool) -> ManagedDirScan {
    match fs::symlink_metadata(dir) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => return ManagedDirScan::Absent,
        Err(_) => return ManagedDirScan::Skipped("cannot inspect directory"),
        Ok(_) => {}
    }
    if is_unsafe_delete_root(dir, home) {
        return ManagedDirScan::Skipped("unsafe root, symlink, or inside a Git checkout");
    }
    let Some(entries) = sorted_dir_entries(dir) else {
        return ManagedDirScan::Skipped("directory is unreadable");
    };

    let (mut targets, mut saw_pdd_marker, mut saw_foreign) = (Vec::new(), false, false);
    for (name, path) in entries {
        if is_pdd_state_filename(&name) {
            if is_non_symlink_file(&path) {
                saw_pdd_marker = true;
                push_target(&mut targets, path, PruneTargetKind::File, Vec::new());
            } else {
                saw_foreign = true;
            }
        } else if PDD_EXCLUSIVE_SUBDIRS.contains(&name.as_str()) {
            if is_non_symlink_dir(&path) {
                saw_pdd_marker = true;
                push_target(
                    &mut targets,
                    path,
                    PruneTargetKind::PddExclusiveDir,
                    Vec::new(),
                );
            } else {
                saw_foreign = true;
            }
        } else if name == "state.json" {
            if is_non_symlink_file(&path) && has_pdd_state_json_keys(&path) {
                saw_pdd_marker = true;
                push_target(&mut targets, path, PruneTargetKind::File, Vec::new());
            } else {
                saw_foreign = true;
            }
        } else if name == "cache" {
            scan_named_leaf_subdir(&path, "lint", &mut targets, &mut saw_foreign, |f, p| {
                let ok = is_pdd_lint_cache_file(f, p);
                if ok && f.ends_with(".json") {
                    saw_pdd_marker = true;
                }
                ok
            });
        } else if name == "repos" {
            scan_state_repos_dir(
                &path,
                allow_runtime_layout,
                &mut targets,
                &mut saw_pdd_marker,
                &mut saw_foreign,
            );
        } else if name == "batches" {
            scan_state_batches_dir(
                &path,
                allow_runtime_layout,
                &mut targets,
                &mut saw_pdd_marker,
                &mut saw_foreign,
            );
        } else if name == "autopilot" {
            scan_named_leaf_subdir(
                &path,
                "ledger",
                &mut targets,
                &mut saw_foreign,
                is_pdd_autopilot_ledger_file,
            );
        } else {
            saw_foreign = true;
        }
    }

    if !saw_pdd_marker || targets.is_empty() {
        ManagedDirScan::Skipped("missing PDD state ownership markers")
    } else if saw_foreign {
        ManagedDirScan::Partial { targets }
    } else {
        ManagedDirScan::Clean { targets }
    }
}

/// Delete ONLY verified PDD entries from a freshly re-scanned managed directory,
/// re-verifying ownership right before deleting each target and removing parent
/// directories via `fs::remove_dir` ONLY if they are completely empty.
fn execute_managed_dir_prune(
    root: &Path,
    fresh_scan: ManagedDirScan,
    show_path: &dyn Fn(&Path) -> String,
) -> PruneOutcome {
    let mut outcome = PruneOutcome::default();
    let targets = match fresh_scan {
        ManagedDirScan::Clean { targets } | ManagedDirScan::Partial { targets } => targets,
        ManagedDirScan::Absent | ManagedDirScan::Skipped(_) => return outcome,
    };

    let mut ancestor_candidates: Vec<PathBuf> = Vec::new();
    for target in targets {
        let res = match target.kind {
            PruneTargetKind::File => {
                if !is_non_symlink_file(&target.path) {
                    continue;
                }
                fs::remove_file(&target.path)
            }
            PruneTargetKind::EmptyDir => {
                if !is_non_symlink_dir(&target.path) {
                    continue;
                }
                fs::remove_dir(&target.path)
            }
            PruneTargetKind::RuntimeClientPkgDir => {
                if !is_runtime_client_package_dir(&target.path) {
                    continue;
                }
                remove_dir_no_follow_symlinks(&target.path)
            }
            PruneTargetKind::PddExclusiveDir => {
                let valid_name = target
                    .path
                    .file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| PDD_EXCLUSIVE_SUBDIRS.contains(&n));
                if !valid_name || !is_non_symlink_dir(&target.path) {
                    continue;
                }
                remove_dir_no_follow_symlinks(&target.path)
            }
        };
        match res {
            Ok(()) => {
                outcome.removed_entries += 1;
                ancestor_candidates.extend(target.empty_ancestors);
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => {
                outcome
                    .errors
                    .push(format!("could not remove {}: {e}", show_path(&target.path)));
            }
        }
    }

    // Prune touched ancestor dirs deepest-first ONLY when empty.
    ancestor_candidates.sort_by(|a, b| {
        b.components()
            .count()
            .cmp(&a.components().count())
            .then_with(|| a.cmp(b))
    });
    ancestor_candidates.dedup();
    for ancestor in ancestor_candidates {
        if ancestor != root && ancestor.starts_with(root) && is_non_symlink_dir(&ancestor) {
            let _ = fs::remove_dir(&ancestor);
        }
    }

    // Remove the managed root itself ONLY if it is now completely empty.
    if is_non_symlink_dir(root) && fs::remove_dir(root).is_ok() {
        outcome.removed_dir = true;
    }

    outcome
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
        write_atomic_private(&target.file, next.as_bytes(), 0o700, mode)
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
        write_atomic_private(&target.file, next.as_bytes(), 0o700, mode)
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
    if meta.file_type().is_symlink() {
        return remove_symlink_cross_platform(path);
    }
    if !meta.file_type().is_dir() {
        return fs::remove_file(path);
    }
    for entry in fs::read_dir(path)? {
        let entry = entry?;
        let child = entry.path();
        let child_meta = fs::symlink_metadata(&child)?;
        if child_meta.file_type().is_symlink() {
            remove_symlink_cross_platform(&child)?;
        } else if !child_meta.file_type().is_dir() {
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

    // 3. Managed @promptdriven/runtime-client cache (surgical PDD-only verification).
    if let Some(rc_dir) = managed_runtime_client_dir(env, &home) {
        match scan_runtime_client_dir(&rc_dir, &home) {
            ManagedDirScan::Clean { .. } => plan.runtime_client_dir = Some(rc_dir),
            ManagedDirScan::Partial { targets } => {
                plan.runtime_client_entries = targets.into_iter().map(|t| t.path).collect();
                plan.skipped_warnings.push(format!(
                    "preserving unrelated files in runtime client cache {} (only verified PDD entries will be removed)",
                    show_path(&rc_dir)
                ));
            }
            ManagedDirScan::Skipped(reason) => plan.skipped_warnings.push(format!(
                "skipping runtime client cache {} ({reason})",
                show_path(&rc_dir)
            )),
            ManagedDirScan::Absent => {}
        }
    }

    // 4. PDD state folder (~/.local/state/pdd, $XDG_STATE_HOME/pdd, or $PDD_STATE_DIR — surgical).
    let mut planned_state_canon: Option<PathBuf> = None;
    if let Some(state_dir) = pdd_state_dir(env) {
        match scan_pdd_state_dir(&state_dir, &home, false) {
            ManagedDirScan::Clean { .. } => {
                planned_state_canon = Some(canonical_path(&state_dir));
                plan.state_dir = Some(state_dir);
            }
            ManagedDirScan::Partial { targets } => {
                planned_state_canon = Some(canonical_path(&state_dir));
                plan.state_entries = targets.into_iter().map(|t| t.path).collect();
                plan.skipped_warnings.push(format!(
                    "preserving unrelated files in PDD state folder {} (only verified PDD entries will be removed)",
                    show_path(&state_dir)
                ));
            }
            ManagedDirScan::Skipped(reason) => plan.skipped_warnings.push(format!(
                "skipping PDD state folder {} ({reason})",
                show_path(&state_dir)
            )),
            ManagedDirScan::Absent => {}
        }
    }

    // 5. PDD runtime state folder (~/.pdd/runtime — surgical PDD-only verification).
    if let Some(rt_dir) = pdd_runtime_dir(&home) {
        let same_as_state = planned_state_canon
            .as_ref()
            .is_some_and(|st| *st == canonical_path(&rt_dir));
        if !same_as_state {
            match scan_pdd_state_dir(&rt_dir, &home, true) {
                ManagedDirScan::Clean { .. } => plan.runtime_dir = Some(rt_dir),
                ManagedDirScan::Partial { targets } => {
                    plan.runtime_entries = targets.into_iter().map(|t| t.path).collect();
                    plan.skipped_warnings.push(format!(
                        "preserving unrelated files in PDD runtime folder {} (only verified PDD entries will be removed)",
                        show_path(&rt_dir)
                    ));
                }
                ManagedDirScan::Skipped(reason) => plan.skipped_warnings.push(format!(
                    "skipping PDD runtime folder {} ({reason})",
                    show_path(&rt_dir)
                )),
                ManagedDirScan::Absent => {}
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

fn collect_skill_roots(
    env: &BTreeMap<String, String>,
    extra_skills_dirs: &[PathBuf],
) -> Vec<PathBuf> {
    let home = resolve_home(env);
    let claude_env = parse_abs_env_path(env, "CLAUDE_CONFIG_DIR");
    let codex_env = parse_abs_env_path(env, "CODEX_HOME");
    let mut roots = canonical_user_skill_roots(&home, claude_env.as_deref(), codex_env.as_deref());
    let mut seen_roots: HashSet<PathBuf> = roots.iter().map(|r| canonical_path(r)).collect();
    for custom in recorded_custom_skills_dirs(env)
        .into_iter()
        .chain(extra_skills_dirs.iter().cloned())
    {
        if custom.as_os_str().is_empty() {
            continue;
        }
        if seen_roots.insert(canonical_path(&custom)) {
            roots.push(custom);
        }
    }
    roots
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
    let home_opt = (!home.as_os_str().is_empty()).then_some(home.as_path());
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

    let has_claude_restore = restore_claude_gateway.is_some();
    if plan.is_empty() && !has_claude_restore {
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
    let rc_base = managed_runtime_client_dir(opts.env, &home);
    let rt_base = pdd_runtime_dir(&home);
    let st_base = pdd_state_dir(opts.env);
    let mut collapsed = false;
    collapsed |= crate::uninstall_format::write_managed_uninstall_section(
        stdout,
        "Runtime client cache",
        "Runtime client cache entry",
        plan.runtime_client_dir.as_deref(),
        &plan.runtime_client_entries,
        rc_base.as_deref(),
        opts.verbose,
        &show_path,
    );
    collapsed |= crate::uninstall_format::write_managed_uninstall_section(
        stdout,
        "Runtime state folder",
        "Runtime state entry",
        plan.runtime_dir.as_deref(),
        &plan.runtime_entries,
        rt_base.as_deref(),
        opts.verbose,
        &show_path,
    );
    collapsed |= crate::uninstall_format::write_managed_uninstall_section(
        stdout,
        "PDD state folder",
        "PDD state entry",
        plan.state_dir.as_deref(),
        &plan.state_entries,
        st_base.as_deref(),
        opts.verbose,
        &show_path,
    );
    if collapsed && !opts.verbose {
        let _ = writeln!(
            stdout,
            "  (pass --verbose to list every individual cache/state file)"
        );
    }
    for profile in &plan.shell_blocks {
        let _ = writeln!(stdout, "  • Legacy shell block: {}", show_path(profile));
    }
    if has_claude_restore {
        let _ = writeln!(stdout, "  • Claude gateway config restore");
    }
    let _ = writeln!(
        stdout,
        "\nNote: PDD's own `agy-runtime/session-*` wrapper homes inside PDD state are removed as part of PDD state.\nYour native ~/.claude and ~/.codex histories, sessions, settings, and logins will NOT be touched."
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
    let mut removed_rc_dir = false;
    let mut removed_rc_entries = 0usize;
    let mut removed_rt_dir = false;
    let mut removed_rt_entries = 0usize;
    let mut removed_state_dir = false;
    let mut removed_state_entries = 0usize;
    let mut restored_claude = false;
    let mut removed_shells = 0usize;

    let skill_roots = collect_skill_roots(opts.env, extra_skills_dirs);
    for skill in &plan.skills {
        let Some(verified) = should_remove_skill_entry(&skill.path, &skill_roots, home_opt) else {
            continue;
        };
        let res = if verified.is_symlink {
            remove_symlink_cross_platform(&verified.path)
        } else {
            remove_dir_no_follow_symlinks(&verified.path)
        };
        match res {
            Ok(()) => removed_skills += 1,
            Err(e) => {
                let _ = writeln!(
                    stderr,
                    "pdd uninstall: could not remove skill {}: {e}",
                    show_path(&verified.path)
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

    if plan.runtime_client_dir.is_some() || !plan.runtime_client_entries.is_empty() {
        if let Some(rc_dir) = plan
            .runtime_client_dir
            .clone()
            .or_else(|| managed_runtime_client_dir(opts.env, &home))
        {
            let fresh = scan_runtime_client_dir(&rc_dir, &home);
            let outcome = execute_managed_dir_prune(&rc_dir, fresh, &show_path);
            removed_rc_dir = outcome.removed_dir;
            removed_rc_entries = outcome.removed_entries;
            if outcome.removed_dir {
                if let Some(parent) = rc_dir.parent() {
                    if parent.file_name().is_some_and(|n| n == ".pdd") {
                        let _ = fs::remove_dir(parent);
                    }
                }
            }
            for e in outcome.errors {
                let _ = writeln!(stderr, "pdd uninstall: {e}");
                had_error = true;
            }
        }
    }

    if plan.runtime_dir.is_some() || !plan.runtime_entries.is_empty() {
        if let Some(rt_dir) = plan.runtime_dir.clone().or_else(|| pdd_runtime_dir(&home)) {
            let fresh = scan_pdd_state_dir(&rt_dir, &home, true);
            let outcome = execute_managed_dir_prune(&rt_dir, fresh, &show_path);
            removed_rt_dir = outcome.removed_dir;
            removed_rt_entries = outcome.removed_entries;
            if outcome.removed_dir {
                if let Some(parent) = rt_dir.parent() {
                    if parent.file_name().is_some_and(|n| n == ".pdd") {
                        let _ = fs::remove_dir(parent);
                    }
                }
            }
            for e in outcome.errors {
                let _ = writeln!(stderr, "pdd uninstall: {e}");
                had_error = true;
            }
        }
    }

    // Restore Claude gateway config BEFORE deleting PDD state so token-hash backups in state_dir
    // remain readable; preserve state_dir if restore fails so the user can retry cleanly.
    let mut claude_restore_failed = false;
    if let Some(restore) = restore_claude_gateway.as_mut() {
        match restore() {
            Ok(()) => restored_claude = true,
            Err(e) => {
                let _ = writeln!(
                    stderr,
                    "pdd uninstall: could not restore Claude gateway config: {e}"
                );
                claude_restore_failed = true;
                had_error = true;
            }
        }
    }

    if plan.state_dir.is_some() || !plan.state_entries.is_empty() {
        if let Some(st_dir) = plan.state_dir.clone().or_else(|| pdd_state_dir(opts.env)) {
            if claude_restore_failed {
                let _ = writeln!(
                    stderr,
                    "pdd uninstall: preserving PDD state folder {} so Claude gateway restore can be retried.",
                    show_path(&st_dir)
                );
            } else {
                let fresh = scan_pdd_state_dir(&st_dir, &home, false);
                let outcome = execute_managed_dir_prune(&st_dir, fresh, &show_path);
                removed_state_dir = outcome.removed_dir;
                removed_state_entries = outcome.removed_entries;
                for e in outcome.errors {
                    let _ = writeln!(stderr, "pdd uninstall: {e}");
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
    if removed_rc_dir {
        summary.push("runtime client cache".to_string());
    } else if removed_rc_entries > 0 {
        summary.push(format!(
            "{removed_rc_entries} runtime client cache entr{}",
            if removed_rc_entries == 1 { "y" } else { "ies" }
        ));
    }
    if removed_rt_dir {
        summary.push("runtime state folder".to_string());
    } else if removed_rt_entries > 0 {
        summary.push(format!(
            "{removed_rt_entries} runtime state entr{}",
            if removed_rt_entries == 1 { "y" } else { "ies" }
        ));
    }
    if removed_state_dir {
        summary.push("PDD state folder".to_string());
    } else if removed_state_entries > 0 {
        summary.push(format!(
            "{removed_state_entries} PDD state entr{}",
            if removed_state_entries == 1 {
                "y"
            } else {
                "ies"
            }
        ));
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
    if restored_claude {
        let _ = writeln!(stdout, "Restored: Claude gateway config.");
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

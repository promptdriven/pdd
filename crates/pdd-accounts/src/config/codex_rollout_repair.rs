// Prompt: prompts/cli/codex-rollout-repair.prompt.md

//! Canonicalizes temporary PDD Codex runtime rollout paths back to the user's
//! durable `~/.codex/sessions/` and `~/.codex/archived_sessions/` files,
//! atomically repairs `threads.rollout_path` and
//! `rollout_migration_skipped_rollouts.rollout_path` rows in Codex `state*.sqlite` DBs,
//! safely sweeps orphaned dead `pane-*` directories, and classifies temporary runtime
//! `hooks.state` keys for `~/.codex/config.toml` writeback hygiene.

use pdd_infra::fs_safe::{current_uid, write_atomic_private};
use rusqlite::{params, Connection, OpenFlags, TransactionBehavior};
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

const SQLITE_BUSY_TIMEOUT_MS: u64 = 2000;
const BUCKETS: [&str; 2] = ["sessions", "archived_sessions"];
pub const PANE_PID_MARKER_FILE: &str = ".pdd-pane.pid";
pub const DEFAULT_LEGACY_PANE_STALE_SECS: u64 = 3600;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CanonicalizeReason {
    Rewritten,
    AlreadyDurable,
    NotRuntimePath,
    UnsafePath,
    MissingTarget,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonicalizeResult {
    pub rewritten: bool,
    pub target_path: Option<String>,
    pub reason: CanonicalizeReason,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RolloutRow {
    pub id: String,
    pub rollout_path: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RolloutUpdate {
    pub id: String,
    pub old_path: String,
    pub new_path: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SkippedRolloutRow {
    pub migration_id: String,
    pub rollout_path: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SkippedRolloutUpdate {
    pub migration_id: String,
    pub old_path: String,
    pub new_path: String,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RolloutRepairReport {
    pub scanned: usize,
    pub repaired: usize,
    pub skipped: usize,
    pub updates: Vec<RolloutUpdate>,
    pub skipped_rollouts_repaired: usize,
    pub skipped_rollout_updates: Vec<SkippedRolloutUpdate>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PaneSweepEntry {
    pub name: String,
    pub is_dir: bool,
    pub is_symlink: bool,
    pub owned_by_user: bool,
    pub owner_pid: Option<u32>,
    pub pid_alive: Option<bool>,
    pub mtime_epoch_secs: u64,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct PaneSweepPlan {
    pub remove: Vec<String>,
    pub keep: Vec<String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct HookStateFilterResult {
    pub keep: Vec<String>,
    pub strip: Vec<String>,
}

fn has_control_or_nul(s: &str) -> bool {
    s.bytes().any(|b| b <= 0x1f || b == 0x7f)
}

fn normalize_slashes(s: &str) -> String {
    s.replace('\\', "/")
}

fn trim_trailing_slashes(s: &str) -> &str {
    s.trim_end_matches('/')
}

fn path_to_norm_prefix(path: &Path) -> String {
    trim_trailing_slashes(&normalize_slashes(&path.to_string_lossy())).to_string()
}

fn split_bucket_and_tail(after_dir: &str) -> Option<(&'static str, &str)> {
    for bucket in BUCKETS {
        if let Some(rest) = after_dir.strip_prefix(bucket) {
            if let Some(tail) = rest.strip_prefix('/') {
                return Some((bucket, tail));
            }
        }
    }
    None
}

fn split_child_bucket_and_tail(after_root: &str) -> Option<(&str, &'static str, &str)> {
    let (child, rest) = after_root.split_once('/')?;
    if child.is_empty() {
        return None;
    }
    let (bucket, tail) = split_bucket_and_tail(rest)?;
    Some((child, bucket, tail))
}

fn split_agy_session_bucket_and_tail<'a>(
    after_marker: &'a str,
    home_subpath: &str,
) -> Option<(&'a str, &'static str, &'a str)> {
    let (session, rest) = after_marker.split_once('/')?;
    if session.is_empty() {
        return None;
    }
    let after_codex = rest.strip_prefix(home_subpath)?;
    let (bucket, tail) = split_bucket_and_tail(after_codex)?;
    Some((session, bucket, tail))
}

fn is_safe_segment(seg: &str) -> bool {
    !seg.is_empty() && seg != "." && seg != ".." && !seg.contains(':')
}

fn is_safe_relative_tail(rel: &str) -> bool {
    if rel.is_empty() || rel.starts_with('/') {
        return false;
    }
    let mut count = 0usize;
    for seg in rel.split('/') {
        if !is_safe_segment(seg) {
            return false;
        }
        count += 1;
    }
    count > 0
}

fn find_boundary_marker<'a>(
    norm_path: &'a str,
    marker: &'static str,
) -> impl Iterator<Item = &'a str> {
    let mut search_from = 0usize;
    std::iter::from_fn(move || {
        while let Some(rel_idx) = norm_path[search_from..].find(marker) {
            let abs_idx = search_from + rel_idx;
            let boundary_ok = abs_idx == 0 || norm_path.as_bytes()[abs_idx - 1] == b'/';
            search_from = abs_idx + marker.len();
            if boundary_ok {
                return Some(&norm_path[abs_idx + marker.len()..]);
            }
        }
        None
    })
}

fn extract_runtime_match<'a>(
    norm_path: &'a str,
    runtime_prefixes: &[String],
    codex_home_prefixes: &[String],
    active_prefixes: &[String],
) -> Option<(&'a str, &'static str, &'a str)> {
    // 1. Exact active runtime dir match: <active_dir>/<bucket>/<rel>
    for prefix in active_prefixes {
        if prefix.is_empty() {
            continue;
        }
        if let Some(rest) = norm_path.strip_prefix(prefix.as_str()) {
            if let Some(after_slash) = rest.strip_prefix('/') {
                if let Some((bucket, tail)) = split_bucket_and_tail(after_slash) {
                    return Some(("active", bucket, tail));
                }
            }
        }
    }

    // 2. Runtime root child match: <runtime_root>/<child>/<bucket>/<rel>
    for prefix in runtime_prefixes {
        if prefix.is_empty() {
            continue;
        }
        if let Some(rest) = norm_path.strip_prefix(prefix.as_str()) {
            if let Some(after_slash) = rest.strip_prefix('/') {
                if let Some((child, bucket, tail)) = split_child_bucket_and_tail(after_slash) {
                    return Some((child, bucket, tail));
                }
            }
        }
    }

    // 3. Sibling managed codex-home match: <runtime_root_parent>/codex-home/<bucket>/<rel>
    for prefix in codex_home_prefixes {
        if prefix.is_empty() {
            continue;
        }
        if let Some(rest) = norm_path.strip_prefix(prefix.as_str()) {
            if let Some(after_slash) = rest.strip_prefix('/') {
                if let Some((bucket, tail)) = split_bucket_and_tail(after_slash) {
                    return Some(("codex-home", bucket, tail));
                }
            }
        }
    }

    // 4. Fallback `codex-runtime/<child>/<bucket>/<rel>` anywhere in path
    //    (heals dead pane paths across macOS /var vs /private/var or moved state roots).
    for after_marker in find_boundary_marker(norm_path, "codex-runtime/") {
        if let Some((child, bucket, tail)) = split_child_bucket_and_tail(after_marker) {
            return Some((child, bucket, tail));
        }
    }

    // 5. Fallback AGY runtime Codex homes:
    //    `agy-runtime/<session>/home/.codex/<bucket>/<rel>`
    //    and `agy-rt/<session>/h/.codex/<bucket>/<rel>`.
    for after_marker in find_boundary_marker(norm_path, "agy-runtime/") {
        if let Some(found) = split_agy_session_bucket_and_tail(after_marker, "home/.codex/") {
            return Some(found);
        }
    }
    for after_marker in find_boundary_marker(norm_path, "agy-rt/") {
        if let Some(found) = split_agy_session_bucket_and_tail(after_marker, "h/.codex/") {
            return Some(found);
        }
    }

    // 6. Fallback PDD managed codex-home: `pdd/codex-home/<bucket>/<rel>`.
    for after_marker in find_boundary_marker(norm_path, "pdd/codex-home/") {
        if let Some((bucket, tail)) = split_bucket_and_tail(after_marker) {
            return Some(("codex-home", bucket, tail));
        }
    }

    None
}

fn build_target_path(user_codex_home: &Path, bucket: &str, rel: &str) -> PathBuf {
    let mut out = user_codex_home.join(bucket);
    for seg in rel.split('/') {
        out.push(seg);
    }
    out
}

/// Pure canonicalization decision for one recorded `rollout_path` value.
pub fn canonicalize_rollout_path_with_checker<F>(
    rollout_path: &str,
    user_codex_home: &Path,
    runtime_root: Option<&Path>,
    active_runtime_dirs: &[PathBuf],
    target_exists: F,
) -> CanonicalizeResult
where
    F: Fn(&Path, &str, &str) -> bool,
{
    let trimmed = rollout_path.trim();
    if trimmed.is_empty() || has_control_or_nul(trimmed) {
        return CanonicalizeResult {
            rewritten: false,
            target_path: None,
            reason: CanonicalizeReason::UnsafePath,
        };
    }

    let norm_path = normalize_slashes(trimmed);

    // Check already-durable under user_codex_home (raw and canonical forms).
    let mut durable_prefixes = vec![path_to_norm_prefix(user_codex_home)];
    if let Ok(canon) = fs::canonicalize(user_codex_home) {
        let c = path_to_norm_prefix(&canon);
        if !durable_prefixes.contains(&c) {
            durable_prefixes.push(c);
        }
    }
    for prefix in &durable_prefixes {
        if prefix.is_empty() {
            continue;
        }
        if let Some(rest) = norm_path.strip_prefix(prefix.as_str()) {
            if let Some(after_slash) = rest.strip_prefix('/') {
                if split_bucket_and_tail(after_slash).is_some() {
                    return CanonicalizeResult {
                        rewritten: false,
                        target_path: None,
                        reason: CanonicalizeReason::AlreadyDurable,
                    };
                }
            }
        }
    }

    let mut runtime_prefixes = Vec::new();
    let mut codex_home_prefixes = Vec::new();
    if let Some(root) = runtime_root {
        let p = path_to_norm_prefix(root);
        if !p.is_empty() {
            runtime_prefixes.push(p);
        }
        if let Some(parent) = root.parent().filter(|par| !par.as_os_str().is_empty()) {
            let ch = path_to_norm_prefix(&parent.join("codex-home"));
            if !ch.is_empty() && !codex_home_prefixes.contains(&ch) {
                codex_home_prefixes.push(ch);
            }
        }
        if let Ok(canon) = fs::canonicalize(root) {
            let c = path_to_norm_prefix(&canon);
            if !c.is_empty() && !runtime_prefixes.contains(&c) {
                runtime_prefixes.push(c);
            }
            if let Some(parent) = canon.parent().filter(|par| !par.as_os_str().is_empty()) {
                let ch = path_to_norm_prefix(&parent.join("codex-home"));
                if !ch.is_empty() && !codex_home_prefixes.contains(&ch) {
                    codex_home_prefixes.push(ch);
                }
            }
        }
    }

    let mut active_prefixes = Vec::new();
    for dir in active_runtime_dirs {
        let p = path_to_norm_prefix(dir);
        if !p.is_empty() && !active_prefixes.contains(&p) {
            active_prefixes.push(p);
        }
        if let Ok(canon) = fs::canonicalize(dir) {
            let c = path_to_norm_prefix(&canon);
            if !c.is_empty() && !active_prefixes.contains(&c) {
                active_prefixes.push(c);
            }
        }
    }

    let Some((child, bucket, rel)) = extract_runtime_match(
        &norm_path,
        &runtime_prefixes,
        &codex_home_prefixes,
        &active_prefixes,
    ) else {
        return CanonicalizeResult {
            rewritten: false,
            target_path: None,
            reason: CanonicalizeReason::NotRuntimePath,
        };
    };

    if !is_safe_segment(child) || !is_safe_relative_tail(rel) {
        return CanonicalizeResult {
            rewritten: false,
            target_path: None,
            reason: CanonicalizeReason::UnsafePath,
        };
    }

    let target = build_target_path(user_codex_home, bucket, rel);
    if !target_exists(&target, bucket, rel) {
        return CanonicalizeResult {
            rewritten: false,
            target_path: None,
            reason: CanonicalizeReason::MissingTarget,
        };
    }

    CanonicalizeResult {
        rewritten: true,
        target_path: Some(target.to_string_lossy().into_owned()),
        reason: CanonicalizeReason::Rewritten,
    }
}

/// Pure batch planner matching `repair_codex_rollout_paths` in the owning prompt.
pub fn plan_codex_rollout_repairs(
    user_codex_home: &Path,
    runtime_root: Option<&Path>,
    active_runtime_dirs: &[PathBuf],
    rows: &[RolloutRow],
    existing_user_files: &HashSet<String>,
) -> RolloutRepairReport {
    plan_codex_rollout_repairs_with_skipped(
        user_codex_home,
        runtime_root,
        active_runtime_dirs,
        rows,
        &[],
        existing_user_files,
    )
}

/// Pure batch planner for both `threads` and `rollout_migration_skipped_rollouts`.
pub fn plan_codex_rollout_repairs_with_skipped(
    user_codex_home: &Path,
    runtime_root: Option<&Path>,
    active_runtime_dirs: &[PathBuf],
    rows: &[RolloutRow],
    skipped_rollout_rows: &[SkippedRolloutRow],
    existing_user_files: &HashSet<String>,
) -> RolloutRepairReport {
    let mut report = RolloutRepairReport {
        scanned: rows.len(),
        repaired: 0,
        skipped: 0,
        updates: Vec::new(),
        skipped_rollouts_repaired: 0,
        skipped_rollout_updates: Vec::new(),
    };
    let norm_existing: HashSet<String> = existing_user_files
        .iter()
        .map(|p| normalize_slashes(p))
        .collect();

    for row in rows {
        let res = canonicalize_rollout_path_with_checker(
            &row.rollout_path,
            user_codex_home,
            runtime_root,
            active_runtime_dirs,
            |target, _, _| norm_existing.contains(&normalize_slashes(&target.to_string_lossy())),
        );
        if res.rewritten {
            if let Some(new_path) = res.target_path {
                report.updates.push(RolloutUpdate {
                    id: row.id.clone(),
                    old_path: row.rollout_path.clone(),
                    new_path,
                });
                report.repaired += 1;
                continue;
            }
        }
        report.skipped += 1;
    }

    let mut claimed: HashSet<(String, String)> = skipped_rollout_rows
        .iter()
        .map(|r| (r.migration_id.clone(), normalize_slashes(&r.rollout_path)))
        .collect();
    for row in skipped_rollout_rows {
        let res = canonicalize_rollout_path_with_checker(
            &row.rollout_path,
            user_codex_home,
            runtime_root,
            active_runtime_dirs,
            |target, _, _| norm_existing.contains(&normalize_slashes(&target.to_string_lossy())),
        );
        if res.rewritten {
            if let Some(new_path) = res.target_path {
                let key = (row.migration_id.clone(), normalize_slashes(&new_path));
                if claimed.insert(key) {
                    report.skipped_rollout_updates.push(SkippedRolloutUpdate {
                        migration_id: row.migration_id.clone(),
                        old_path: row.rollout_path.clone(),
                        new_path,
                    });
                    report.skipped_rollouts_repaired += 1;
                }
            }
        }
    }
    report
}

/// Pure classifier matching `plan_orphaned_pane_sweep` in the owning prompt.
pub fn plan_orphaned_pane_sweep(
    now_epoch_secs: u64,
    legacy_stale_secs: u64,
    current_pane_name: Option<&str>,
    entries: &[PaneSweepEntry],
) -> PaneSweepPlan {
    let mut plan = PaneSweepPlan::default();
    for entry in entries {
        let is_pane_dir = entry.name.starts_with("pane-") && entry.name.len() > "pane-".len();
        let is_current = current_pane_name.is_some_and(|cur| cur == entry.name);
        if !is_pane_dir || is_current || entry.is_symlink || !entry.is_dir || !entry.owned_by_user {
            plan.keep.push(entry.name.clone());
            continue;
        }
        if entry.owner_pid.is_some_and(|p| p > 0) {
            if entry.pid_alive == Some(false) {
                plan.remove.push(entry.name.clone());
            } else {
                plan.keep.push(entry.name.clone());
            }
        } else if now_epoch_secs.saturating_sub(entry.mtime_epoch_secs) >= legacy_stale_secs {
            plan.remove.push(entry.name.clone());
        } else {
            plan.keep.push(entry.name.clone());
        }
    }
    plan
}

fn is_pdd_temp_codex_runtime_segment_path(norm_key: &str) -> bool {
    for after_marker in find_boundary_marker(norm_key, "codex-runtime/") {
        if let Some((child, rest)) = after_marker.split_once('/') {
            if rest.is_empty() || !is_safe_segment(child) {
                continue;
            }
            let is_pane = child.starts_with("pane-") && child.len() > "pane-".len();
            let is_pin =
                child.starts_with("pdd-codex-pin-") && child.len() > "pdd-codex-pin-".len();
            let is_codex = child.starts_with("pdd-codex-")
                && child.len() > "pdd-codex-".len()
                && child != "pdd-codex-pin-";
            if is_pane || is_pin || is_codex {
                return true;
            }
        }
    }
    for after_marker in find_boundary_marker(norm_key, "agy-runtime/") {
        if let Some((session, rest)) = after_marker.split_once('/') {
            if is_safe_segment(session) && rest.starts_with("home/.codex/") {
                return true;
            }
        }
    }
    for after_marker in find_boundary_marker(norm_key, "agy-rt/") {
        if let Some((session, rest)) = after_marker.split_once('/') {
            if is_safe_segment(session) && rest.starts_with("h/.codex/") {
                return true;
            }
        }
    }
    find_boundary_marker(norm_key, "pdd/codex-home/").any(|rest| !rest.is_empty())
}

fn expand_tilde_for_hook_key(raw: &str, env: &BTreeMap<String, String>) -> String {
    if let Some(rest) = raw.strip_prefix("~/").or_else(|| raw.strip_prefix("~\\")) {
        if let Some(home) = env
            .get("HOME")
            .or_else(|| env.get("USERPROFILE"))
            .map(|s| s.trim())
            .filter(|s| !s.is_empty())
        {
            return format!(
                "{}/{}",
                trim_trailing_slashes(&normalize_slashes(home)),
                rest
            );
        }
    }
    raw.to_string()
}

/// Returns `true` when a `hooks.state.<key>` entry in `~/.codex/config.toml`
/// references a temporary PDD Codex runtime directory (and should be omitted on
/// writeback) while preserving real `~/.codex` and plugin hook keys.
pub fn is_pdd_temporary_codex_runtime_hook_key(
    key: &str,
    user_prefixes: &[String],
    runtime_prefixes: &[String],
    env: &BTreeMap<String, String>,
) -> bool {
    let expanded = expand_tilde_for_hook_key(key.trim(), env);
    let norm_key = normalize_slashes(&expanded);
    if norm_key.is_empty() {
        return false;
    }
    for prefix in user_prefixes {
        let norm = normalize_slashes(prefix);
        let p = trim_trailing_slashes(&norm);
        if !p.is_empty() && norm_key.starts_with(&format!("{p}/")) {
            return false;
        }
    }
    for prefix in runtime_prefixes {
        let norm = normalize_slashes(prefix);
        let p = trim_trailing_slashes(&norm);
        if !p.is_empty() && norm_key.starts_with(&format!("{p}/")) {
            return true;
        }
    }
    is_pdd_temp_codex_runtime_segment_path(&norm_key)
}

/// Pure classifier matching `filter_codex_hook_state_writeback` in the owning prompt.
pub fn filter_codex_hook_state_writeback(
    user_codex_home: &Path,
    runtime_codex_home: Option<&Path>,
    hook_state_keys: &[String],
    env: &BTreeMap<String, String>,
) -> HookStateFilterResult {
    let user_prefixes = vec![path_to_norm_prefix(user_codex_home)];
    let runtime_prefixes = runtime_codex_home
        .map(|p| vec![path_to_norm_prefix(p)])
        .unwrap_or_default();
    let mut out = HookStateFilterResult::default();
    for key in hook_state_keys {
        if is_pdd_temporary_codex_runtime_hook_key(key, &user_prefixes, &runtime_prefixes, env) {
            out.strip.push(key.clone());
        } else {
            out.keep.push(key.clone());
        }
    }
    out
}

/// Writes the `0600` `.pdd-pane.pid` owner marker inside a temporary `pane-*` dir.
pub fn write_pane_pid_marker(pane_dir: &Path, pid: u32) -> Result<(), String> {
    write_atomic_private(
        &pane_dir.join(PANE_PID_MARKER_FILE),
        format!("{pid}\n").as_bytes(),
        0o700,
        0o600,
    )
}

#[cfg(unix)]
fn meta_owned_by_uid(meta: &fs::Metadata, expected_uid: u32) -> bool {
    use std::os::unix::fs::MetadataExt;
    meta.uid() == expected_uid
}

#[cfg(not(unix))]
fn meta_owned_by_uid(_meta: &fs::Metadata, _expected_uid: u32) -> bool {
    true
}

fn system_time_to_epoch_secs(time: SystemTime, fallback: u64) -> u64 {
    time.duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(fallback)
}

fn read_pane_pid_marker(pane_dir: &Path, expected_uid: u32) -> Result<Option<u32>, ()> {
    let pid_path = pane_dir.join(PANE_PID_MARKER_FILE);
    let meta = match fs::symlink_metadata(&pid_path) {
        Ok(m) => m,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(_) => return Err(()),
    };
    if meta.file_type().is_symlink() || !meta.is_file() || !meta_owned_by_uid(&meta, expected_uid) {
        return Err(());
    }
    if meta.len() > 64 {
        return Err(());
    }
    let Ok(raw) = fs::read_to_string(&pid_path) else {
        return Err(());
    };
    match raw.trim().parse::<u32>() {
        Ok(pid) if pid > 0 => Ok(Some(pid)),
        _ => Ok(None),
    }
}

fn pane_dir_has_app_server_artifacts(pane_dir: &Path) -> bool {
    let Ok(entries) = fs::read_dir(pane_dir) else {
        return false;
    };
    for ent in entries.flatten() {
        let name = ent.file_name().to_string_lossy().to_ascii_lowercase();
        if name == "app-server-daemon"
            || name == "app-server-control"
            || name == "ipc"
            || name.starts_with("app-server-")
        {
            return true;
        }
    }
    false
}

/// Sweeps orphaned/dead `pane-*` directories inside `runtime_root` using a custom
/// PID-liveness predicate and legacy stale threshold. Must run strictly AFTER
/// `repair_codex_rollout_paths` so no SQLite row still points into a removed pane.
pub fn sweep_orphaned_codex_pane_dirs_with<F, S>(
    runtime_root: &Path,
    current_pane_dir: Option<&Path>,
    legacy_stale_secs: u64,
    is_pid_alive: F,
    stop_daemon: S,
) -> usize
where
    F: Fn(u32) -> bool,
    S: Fn(&Path),
{
    let expected_uid = current_uid();
    let Ok(root_meta) = fs::symlink_metadata(runtime_root) else {
        return 0;
    };
    if root_meta.file_type().is_symlink()
        || !root_meta.is_dir()
        || !meta_owned_by_uid(&root_meta, expected_uid)
    {
        return 0;
    }

    let now_epoch_secs = system_time_to_epoch_secs(SystemTime::now(), 0);
    let current_pane_name = current_pane_dir
        .and_then(|p| p.file_name())
        .and_then(|n| n.to_str());
    let current_pane_canon = current_pane_dir.and_then(|p| fs::canonicalize(p).ok());

    let Ok(read_dir) = fs::read_dir(runtime_root) else {
        return 0;
    };
    let mut entries = Vec::new();
    for ent in read_dir.flatten() {
        let name = ent.file_name().to_string_lossy().into_owned();
        let path = ent.path();
        let Ok(meta) = fs::symlink_metadata(&path) else {
            continue;
        };
        let is_symlink = meta.file_type().is_symlink();
        let is_dir = meta.file_type().is_dir();
        let mut owned_by_user = meta_owned_by_uid(&meta, expected_uid);

        let mut mtime_epoch_secs = meta
            .modified()
            .ok()
            .map(|t| system_time_to_epoch_secs(t, now_epoch_secs))
            .unwrap_or(now_epoch_secs);
        if is_dir && !is_symlink && owned_by_user {
            if let Ok(hooks_meta) = fs::symlink_metadata(path.join("hooks.json")) {
                if !hooks_meta.file_type().is_symlink() && hooks_meta.is_file() {
                    if let Ok(t) = hooks_meta.modified() {
                        mtime_epoch_secs =
                            mtime_epoch_secs.max(system_time_to_epoch_secs(t, now_epoch_secs));
                    }
                }
            }
        }

        let (owner_pid, pid_alive) =
            if name.starts_with("pane-") && is_dir && !is_symlink && owned_by_user {
                match read_pane_pid_marker(&path, expected_uid) {
                    Ok(Some(pid)) => (Some(pid), Some(is_pid_alive(pid))),
                    Ok(None) => (None, None),
                    Err(()) => {
                        owned_by_user = false;
                        (None, None)
                    }
                }
            } else {
                (None, None)
            };

        entries.push(PaneSweepEntry {
            name,
            is_dir,
            is_symlink,
            owned_by_user,
            owner_pid,
            pid_alive,
            mtime_epoch_secs,
        });
    }

    let plan = plan_orphaned_pane_sweep(
        now_epoch_secs,
        legacy_stale_secs,
        current_pane_name,
        &entries,
    );
    let mut removed = 0usize;
    for name in plan.remove {
        let pane_path = runtime_root.join(&name);
        let Ok(meta) = fs::symlink_metadata(&pane_path) else {
            continue;
        };
        if meta.file_type().is_symlink()
            || !meta.is_dir()
            || !meta_owned_by_uid(&meta, expected_uid)
        {
            continue;
        }
        if let (Some(cur), Ok(cand)) = (&current_pane_canon, fs::canonicalize(&pane_path)) {
            if cur == &cand {
                continue;
            }
        }
        if pane_dir_has_app_server_artifacts(&pane_path) {
            stop_daemon(&pane_path);
        }
        if fs::remove_dir_all(&pane_path).is_ok() {
            removed += 1;
        }
    }
    removed
}

/// Verifies `user_codex_home/<bucket>/<rel>` is an existing regular non-symlink
/// file with no symlinked components under `user_codex_home` and whose canonical
/// path stays inside canonical `user_codex_home`.
fn is_safe_durable_rollout_file(user_codex_home: &Path, bucket: &str, rel: &str) -> bool {
    let Ok(user_meta) = fs::symlink_metadata(user_codex_home) else {
        return false;
    };
    if user_meta.file_type().is_symlink() || !user_meta.is_dir() {
        return false;
    }
    let Ok(canon_home) = fs::canonicalize(user_codex_home) else {
        return false;
    };

    let mut cur = user_codex_home.join(bucket);
    let Ok(bucket_meta) = fs::symlink_metadata(&cur) else {
        return false;
    };
    if bucket_meta.file_type().is_symlink() || !bucket_meta.is_dir() {
        return false;
    }

    let segments: Vec<&str> = rel.split('/').collect();
    if segments.is_empty() {
        return false;
    }
    for (idx, seg) in segments.iter().enumerate() {
        cur.push(seg);
        let Ok(meta) = fs::symlink_metadata(&cur) else {
            return false;
        };
        if meta.file_type().is_symlink() {
            return false;
        }
        if idx + 1 < segments.len() {
            if !meta.is_dir() {
                return false;
            }
        } else if !meta.is_file() {
            return false;
        }
    }

    let Ok(canon_target) = fs::canonicalize(&cur) else {
        return false;
    };
    canon_target.starts_with(&canon_home)
}

fn is_state_sqlite_filename(name: &str) -> bool {
    name.starts_with("state") && name.ends_with(".sqlite")
}

fn has_unsafe_sqlite_sidecar(db_path: &Path) -> bool {
    let base = db_path.as_os_str();
    for suffix in ["-wal", "-shm", "-journal"] {
        let mut sidecar = base.to_os_string();
        sidecar.push(suffix);
        match fs::symlink_metadata(Path::new(&sidecar)) {
            Ok(meta) if meta.file_type().is_symlink() || !meta.is_file() => return true,
            Ok(_) => {}
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => {}
            Err(_) => return true,
        }
    }
    false
}

fn discover_state_sqlite_files(sqlite_dir: &Path) -> Vec<PathBuf> {
    let Ok(dir_meta) = fs::symlink_metadata(sqlite_dir) else {
        return Vec::new();
    };
    if dir_meta.file_type().is_symlink() || !dir_meta.is_dir() {
        return Vec::new();
    }
    let Ok(canon_dir) = fs::canonicalize(sqlite_dir) else {
        return Vec::new();
    };
    let Ok(entries) = fs::read_dir(sqlite_dir) else {
        return Vec::new();
    };
    let mut files = Vec::new();
    for entry in entries.flatten() {
        let name = entry.file_name();
        let Some(name_str) = name.to_str() else {
            continue;
        };
        if !is_state_sqlite_filename(name_str) {
            continue;
        }
        let path = entry.path();
        let Ok(meta) = fs::symlink_metadata(&path) else {
            continue;
        };
        if meta.file_type().is_symlink() || !meta.is_file() || has_unsafe_sqlite_sidecar(&path) {
            continue;
        }
        let Ok(canon_file) = fs::canonicalize(&path) else {
            continue;
        };
        if canon_file.starts_with(&canon_dir) {
            files.push(path);
        }
    }
    files.sort();
    files
}

fn table_columns(conn: &Connection, pragma_sql: &str) -> HashSet<String> {
    let Ok(mut stmt) = conn.prepare(pragma_sql) else {
        return HashSet::new();
    };
    let Ok(rows) = stmt.query_map([], |row| row.get::<_, String>(1)) else {
        return HashSet::new();
    };
    rows.flatten().collect()
}

fn threads_table_has_rollout_columns(conn: &Connection) -> bool {
    let cols = table_columns(conn, "PRAGMA table_info(threads)");
    cols.contains("id") && cols.contains("rollout_path")
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SkippedTableSchema {
    Absent,
    PathOnly,
    WithMigrationId,
}

fn skipped_rollouts_table_schema(conn: &Connection) -> SkippedTableSchema {
    let cols = table_columns(
        conn,
        "PRAGMA table_info(rollout_migration_skipped_rollouts)",
    );
    if !cols.contains("rollout_path") {
        return SkippedTableSchema::Absent;
    }
    if cols.contains("migration_id") {
        SkippedTableSchema::WithMigrationId
    } else {
        SkippedTableSchema::PathOnly
    }
}

fn sqlite_value_to_display_id(val: &rusqlite::types::Value) -> String {
    match val {
        rusqlite::types::Value::Text(s) => s.clone(),
        rusqlite::types::Value::Integer(i) => i.to_string(),
        rusqlite::types::Value::Real(f) => f.to_string(),
        rusqlite::types::Value::Null => String::new(),
        rusqlite::types::Value::Blob(b) => hex::encode(b),
    }
}

fn repair_one_sqlite_db(
    db_path: &Path,
    user_codex_home: &Path,
    runtime_root: Option<&Path>,
    active_runtime_dirs: &[PathBuf],
    report: &mut RolloutRepairReport,
) {
    let flags = OpenFlags::SQLITE_OPEN_READ_WRITE | OpenFlags::SQLITE_OPEN_NO_MUTEX;
    let Ok(mut conn) = Connection::open_with_flags(db_path, flags) else {
        return;
    };
    let _ = conn.busy_timeout(Duration::from_millis(SQLITE_BUSY_TIMEOUT_MS));

    let has_threads = threads_table_has_rollout_columns(&conn);
    let skipped_schema = skipped_rollouts_table_schema(&conn);
    if !has_threads && skipped_schema == SkippedTableSchema::Absent {
        return;
    }

    let mut planned_threads: Vec<(rusqlite::types::Value, String, String, String)> = Vec::new();
    if has_threads {
        let raw_rows: Vec<(rusqlite::types::Value, String)> = {
            let Ok(mut stmt) =
                conn.prepare("SELECT id, rollout_path FROM threads WHERE rollout_path IS NOT NULL")
            else {
                return;
            };
            let Ok(iter) = stmt.query_map([], |row| {
                let id: rusqlite::types::Value = row.get(0)?;
                let path: String = row.get(1)?;
                Ok((id, path))
            }) else {
                return;
            };
            iter.filter_map(Result::ok).collect()
        };

        for (id_val, old_path) in raw_rows {
            report.scanned += 1;
            let res = canonicalize_rollout_path_with_checker(
                &old_path,
                user_codex_home,
                runtime_root,
                active_runtime_dirs,
                |_, bucket, rel| is_safe_durable_rollout_file(user_codex_home, bucket, rel),
            );
            if res.rewritten {
                if let Some(new_path) = res.target_path {
                    let id_str = sqlite_value_to_display_id(&id_val);
                    planned_threads.push((id_val, id_str, old_path, new_path));
                    continue;
                }
            }
            report.skipped += 1;
        }
    }

    let mut planned_skipped: Vec<(Option<rusqlite::types::Value>, String, String, String)> =
        Vec::new();
    match skipped_schema {
        SkippedTableSchema::Absent => {}
        SkippedTableSchema::WithMigrationId => {
            let raw_skipped: Vec<(rusqlite::types::Value, String)> = {
                if let Ok(mut stmt) = conn.prepare(
                    "SELECT migration_id, rollout_path FROM rollout_migration_skipped_rollouts WHERE rollout_path IS NOT NULL",
                ) {
                    stmt.query_map([], |row| {
                        let mig: rusqlite::types::Value = row.get(0)?;
                        let path: String = row.get(1)?;
                        Ok((mig, path))
                    })
                    .map(|iter| iter.filter_map(Result::ok).collect())
                    .unwrap_or_default()
                } else {
                    Vec::new()
                }
            };
            for (mig_val, old_path) in raw_skipped {
                let res = canonicalize_rollout_path_with_checker(
                    &old_path,
                    user_codex_home,
                    runtime_root,
                    active_runtime_dirs,
                    |_, bucket, rel| is_safe_durable_rollout_file(user_codex_home, bucket, rel),
                );
                if res.rewritten {
                    if let Some(new_path) = res.target_path {
                        let mig_str = sqlite_value_to_display_id(&mig_val);
                        planned_skipped.push((Some(mig_val), mig_str, old_path, new_path));
                    }
                }
            }
        }
        SkippedTableSchema::PathOnly => {
            let raw_skipped: Vec<String> = {
                if let Ok(mut stmt) = conn.prepare(
                    "SELECT DISTINCT rollout_path FROM rollout_migration_skipped_rollouts WHERE rollout_path IS NOT NULL",
                ) {
                    stmt.query_map([], |row| row.get::<_, String>(0))
                        .map(|iter| iter.filter_map(Result::ok).collect())
                        .unwrap_or_default()
                } else {
                    Vec::new()
                }
            };
            for old_path in raw_skipped {
                let res = canonicalize_rollout_path_with_checker(
                    &old_path,
                    user_codex_home,
                    runtime_root,
                    active_runtime_dirs,
                    |_, bucket, rel| is_safe_durable_rollout_file(user_codex_home, bucket, rel),
                );
                if res.rewritten {
                    if let Some(new_path) = res.target_path {
                        planned_skipped.push((None, String::new(), old_path, new_path));
                    }
                }
            }
        }
    }

    if planned_threads.is_empty() && planned_skipped.is_empty() {
        return;
    }

    let Ok(tx) = conn.transaction_with_behavior(TransactionBehavior::Immediate) else {
        report.skipped += planned_threads.len();
        return;
    };
    let mut applied_threads = Vec::new();
    let mut skipped_cas = 0usize;
    let mut applied_skipped = Vec::new();
    {
        if !planned_threads.is_empty() {
            let Ok(mut upd) = tx.prepare(
                "UPDATE threads SET rollout_path = ?1 WHERE id = ?2 AND rollout_path = ?3",
            ) else {
                report.skipped += planned_threads.len();
                return;
            };
            for (id_val, id_str, old_path, new_path) in &planned_threads {
                match upd.execute(params![new_path, id_val, old_path]) {
                    Ok(changed) if changed > 0 => {
                        applied_threads.push(RolloutUpdate {
                            id: id_str.clone(),
                            old_path: old_path.clone(),
                            new_path: new_path.clone(),
                        });
                    }
                    Ok(_) => {
                        skipped_cas += 1;
                    }
                    Err(_) => {
                        report.skipped += planned_threads.len();
                        return;
                    }
                }
            }
        }

        if !planned_skipped.is_empty() {
            match skipped_schema {
                SkippedTableSchema::WithMigrationId => {
                    if let Ok(mut upd) = tx.prepare(
                        "UPDATE OR IGNORE rollout_migration_skipped_rollouts SET rollout_path = ?1 WHERE migration_id = ?2 AND rollout_path = ?3",
                    ) {
                        for (mig_opt, mig_str, old_path, new_path) in &planned_skipped {
                            let Some(mig_val) = mig_opt else {
                                continue;
                            };
                            if let Ok(changed) = upd.execute(params![new_path, mig_val, old_path]) {
                                if changed > 0 {
                                    applied_skipped.push(SkippedRolloutUpdate {
                                        migration_id: mig_str.clone(),
                                        old_path: old_path.clone(),
                                        new_path: new_path.clone(),
                                    });
                                }
                            }
                        }
                    }
                }
                SkippedTableSchema::PathOnly => {
                    if let Ok(mut upd) = tx.prepare(
                        "UPDATE OR IGNORE rollout_migration_skipped_rollouts SET rollout_path = ?1 WHERE rollout_path = ?2",
                    ) {
                        for (_, mig_str, old_path, new_path) in &planned_skipped {
                            if let Ok(changed) = upd.execute(params![new_path, old_path]) {
                                if changed > 0 {
                                    applied_skipped.push(SkippedRolloutUpdate {
                                        migration_id: mig_str.clone(),
                                        old_path: old_path.clone(),
                                        new_path: new_path.clone(),
                                    });
                                }
                            }
                        }
                    }
                }
                SkippedTableSchema::Absent => {}
            }
        }
    }
    if tx.commit().is_ok() {
        report.repaired += applied_threads.len();
        report.skipped += skipped_cas;
        report.updates.extend(applied_threads);
        report.skipped_rollouts_repaired += applied_skipped.len();
        report.skipped_rollout_updates.extend(applied_skipped);
    } else {
        report.skipped += planned_threads.len();
    }
}

/// Discovers regular non-symlink `state*.sqlite` files in `sqlite_home`
/// (defaulting to `user_codex_home`) and atomically rewrites temporary PDD
/// runtime `threads.rollout_path` and `rollout_migration_skipped_rollouts.rollout_path`
/// rows whose durable target file exists under `user_codex_home`.
/// Fails open on missing, busy, or non-matching databases.
pub fn repair_codex_sqlite_rollout_paths(
    user_codex_home: &Path,
    sqlite_home: Option<&Path>,
    runtime_root: Option<&Path>,
    active_runtime_dirs: &[PathBuf],
) -> RolloutRepairReport {
    let mut report = RolloutRepairReport::default();
    let sqlite_dir = sqlite_home.unwrap_or(user_codex_home);
    for db_path in discover_state_sqlite_files(sqlite_dir) {
        repair_one_sqlite_db(
            &db_path,
            user_codex_home,
            runtime_root,
            active_runtime_dirs,
            &mut report,
        );
    }
    report
}

fn expand_sqlite_home_path(
    raw: &str,
    user_codex_home: &Path,
    env: &BTreeMap<String, String>,
) -> Option<PathBuf> {
    let trimmed = raw.trim();
    if trimmed.is_empty() || has_control_or_nul(trimmed) {
        return None;
    }
    if trimmed == "~" || trimmed.starts_with("~/") || trimmed.starts_with("~\\") {
        let home = env
            .get("HOME")
            .or_else(|| env.get("USERPROFILE"))
            .map(|s| s.trim())
            .filter(|s| !s.is_empty())
            .map(PathBuf::from)
            .or_else(dirs::home_dir)?;
        if trimmed == "~" {
            return Some(home);
        }
        return Some(home.join(&trimmed[2..]));
    }
    let path = PathBuf::from(trimmed);
    if path.is_absolute() {
        Some(path)
    } else {
        Some(user_codex_home.join(path))
    }
}

/// Resolves the actual directory where Codex stores `state*.sqlite`:
/// `CODEX_SQLITE_HOME` env -> `sqlite_home` in `config.toml` -> `user_codex_home`.
pub fn resolve_codex_sqlite_home_dir(
    user_codex_home: &Path,
    user_config_text: Option<&str>,
    env: &BTreeMap<String, String>,
) -> PathBuf {
    if let Some(env_val) = env.get("CODEX_SQLITE_HOME") {
        if let Some(dir) = expand_sqlite_home_path(env_val, user_codex_home, env) {
            return dir;
        }
    }
    if let Some(cfg_text) = user_config_text {
        if let Ok(doc) = toml::from_str::<toml::Value>(cfg_text) {
            if let Some(cfg_val) = doc.get("sqlite_home").and_then(toml::Value::as_str) {
                if let Some(dir) = expand_sqlite_home_path(cfg_val, user_codex_home, env) {
                    return dir;
                }
            }
        }
    }
    user_codex_home.to_path_buf()
}

/// Convenience wrapper for `pdd-codex` startup and exit hooks using the same
/// `sqlite_home` resolution as the launcher.
pub fn repair_codex_rollouts_for_env(
    user_codex_home: &Path,
    user_config_text: Option<&str>,
    env: &BTreeMap<String, String>,
    runtime_root: Option<&Path>,
    active_runtime_dirs: &[PathBuf],
) -> RolloutRepairReport {
    let sqlite_home = resolve_codex_sqlite_home_dir(user_codex_home, user_config_text, env);
    repair_codex_sqlite_rollout_paths(
        user_codex_home,
        Some(&sqlite_home),
        runtime_root,
        active_runtime_dirs,
    )
}

#[cfg(test)]
#[path = "codex_rollout_repair_tests.rs"]
mod tests;

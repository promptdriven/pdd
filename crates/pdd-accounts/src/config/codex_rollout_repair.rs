// Prompt: prompts/cli/codex-rollout-repair.prompt.md

//! Canonicalizes temporary PDD Codex runtime rollout paths back to the user's
//! durable `~/.codex/sessions/` and `~/.codex/archived_sessions/` files,
//! atomically repairs `threads.rollout_path` and
//! `rollout_migration_skipped_rollouts.rollout_path` rows in Codex `state_*.sqlite` DBs,
//! safely sweeps orphaned dead `pane-*` directories, and classifies temporary runtime
//! `hooks.state` keys for `~/.codex/config.toml` writeback hygiene.

use pdd_infra::fs_safe::current_uid;
#[cfg(unix)]
use pdd_infra::fs_safe::write_atomic_private;
use rusqlite::{params, types::Value, Connection, OpenFlags, TransactionBehavior};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

const SQLITE_BUSY_TIMEOUT_MS: u64 = 2000;
const BUCKETS: [&str; 2] = ["sessions", "archived_sessions"];
pub const PANE_PID_MARKER_FILE: &str = ".pdd-pane.pid";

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
pub struct RolloutUpdate {
    pub id: String,
    pub old_path: String,
    pub new_path: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SkippedRolloutUpdate {
    pub migration_id: String,
    pub old_path: String,
    pub new_path: String,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RolloutRepairReport {
    clean: bool,
    referenced_panes: HashSet<String>,
    pub scanned: usize,
    pub repaired: usize,
    pub skipped: usize,
    pub updates: Vec<RolloutUpdate>,
    pub skipped_rollouts_repaired: usize,
    pub skipped_rollout_updates: Vec<SkippedRolloutUpdate>,
}

fn has_control_or_nul(s: &str) -> bool {
    s.bytes().any(|b| b <= 0x1f || b == 0x7f)
}

fn normalize_slashes(s: &str) -> String {
    s.replace('\\', "/")
}

// SQLite may record a drive or UNC path with the Windows verbatim prefix.
fn normalize_path(path: &str) -> String {
    let normalized = normalize_slashes(path);
    if let Some(unc) = normalized.strip_prefix("//?/UNC/") {
        return format!("//{unc}");
    }
    normalized
        .strip_prefix("//?/")
        .unwrap_or(&normalized)
        .to_owned()
}

fn trim_trailing_slashes(s: &str) -> &str {
    s.trim_end_matches('/')
}

fn path_to_norm_prefix(path: &Path) -> String {
    trim_trailing_slashes(&normalize_path(&path.to_string_lossy())).to_string()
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
            if ["pane-", "pdd-codex-"].iter().any(|prefix| {
                child
                    .strip_prefix(prefix)
                    .is_some_and(|suffix| !suffix.is_empty())
            }) {
                return Some((child, bucket, tail));
            }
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
    if rollout_path.trim().is_empty()
        || user_codex_home
            .as_os_str()
            .to_string_lossy()
            .trim()
            .is_empty()
        || has_control_or_nul(rollout_path)
    {
        return CanonicalizeResult {
            rewritten: false,
            target_path: None,
            reason: CanonicalizeReason::UnsafePath,
        };
    }

    let norm_path = normalize_path(rollout_path);

    // Check already-durable under user_codex_home (raw and canonical forms).
    let mut durable_prefixes = vec![path_to_norm_prefix(user_codex_home)];
    if let Ok(canon) = fs::canonicalize(user_codex_home) {
        let c = path_to_norm_prefix(&canon);
        if !durable_prefixes.contains(&c) {
            durable_prefixes.push(c);
        }
    }
    for prefix in &durable_prefixes {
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

struct PaneMarker {
    pid: u32,
    hook_index: Option<usize>,
    sqlite_home: Option<PathBuf>,
    child_pid: Option<u32>,
}

#[cfg(unix)]
pub fn write_pane_pid_marker(
    pane_dir: &Path,
    pid: u32,
    hook_index: usize,
    sqlite_home: Option<&Path>,
    child_pid: Option<u32>,
) -> Result<(), String> {
    // Until spawn succeeds, the marker cannot establish child liveness.
    let index = serde_json::to_string(&sqlite_home.and_then(Path::to_str))
        .map_err(|err| err.to_string())?;
    write_atomic_private(
        &pane_dir.join(PANE_PID_MARKER_FILE),
        format!("{pid}\n{hook_index}\n{index}\n{}\n", child_pid.unwrap_or(0)).as_bytes(),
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

fn read_pane_pid_marker(pane_dir: &Path, expected_uid: u32) -> Result<Option<PaneMarker>, ()> {
    let pid_path = pane_dir.join(PANE_PID_MARKER_FILE);
    let meta = match fs::symlink_metadata(&pid_path) {
        Ok(m) => m,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(_) => return Err(()),
    };
    if meta.file_type().is_symlink() || !meta.is_file() || !meta_owned_by_uid(&meta, expected_uid) {
        return Err(());
    }
    if meta.len() > 16 * 1024 {
        return Err(());
    }
    let Ok(raw) = fs::read_to_string(&pid_path) else {
        return Err(());
    };
    let mut lines = raw.lines();
    let pid = lines
        .next()
        .and_then(|line| line.parse::<u32>().ok())
        .filter(|pid| *pid > 0)
        .ok_or(())?;
    let hook_index = lines.next().map(str::parse).transpose().map_err(|_| ())?;
    let sqlite_home = lines
        .next()
        .map(serde_json::from_str::<Option<PathBuf>>)
        .transpose()
        .map_err(|_| ())?
        .flatten()
        .filter(|dir| dir.is_absolute());
    let child_pid = lines.next().map(str::parse).transpose().map_err(|_| ())?;
    Ok(Some(PaneMarker {
        pid,
        hook_index,
        sqlite_home,
        child_pid: child_pid.filter(|pid| *pid > 0),
    }))
}

#[cfg(unix)]
pub fn record_pane_child(pane_dir: &Path, child_pid: u32) {
    if let Ok(Some(marker)) = read_pane_pid_marker(pane_dir, current_uid()) {
        if let Some(index) = marker.hook_index {
            let _ = write_pane_pid_marker(
                pane_dir,
                marker.pid,
                index,
                marker.sqlite_home.as_deref(),
                Some(child_pid),
            );
        }
    }
}

pub(super) fn managed_pane_hook_keys(pane_dir: &Path) -> Option<[String; 2]> {
    if !pane_dir.file_name()?.to_str()?.starts_with("pane-") {
        return None;
    }
    let index = read_pane_pid_marker(pane_dir, current_uid())
        .ok()??
        .hook_index?;
    let hook_file = pane_dir.join("hooks.json");
    let meta = fs::symlink_metadata(&hook_file).ok()?;
    if !meta.is_file() || is_link(&meta) {
        return None;
    }
    let canonical = hook_file.canonicalize().ok()?;
    Some([hook_file, canonical].map(|path| {
        format!(
            "{}:session_start:{index}:0",
            normalize_path(&path.to_string_lossy())
        )
    }))
}

pub(super) fn is_managed_pane_hook(key: &str, managed_keys: &[String; 2]) -> bool {
    let normalized = normalize_path(key);
    managed_keys.contains(&normalized)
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

fn is_owned_directory(path: &Path, uid: u32) -> bool {
    fs::symlink_metadata(path)
        .is_ok_and(|meta| meta.is_dir() && !is_link(&meta) && meta_owned_by_uid(&meta, uid))
}

pub(crate) fn pane_process_is_alive(pid: u32) -> bool {
    #[cfg(unix)]
    {
        let Ok(pid) = i32::try_from(pid) else {
            return true;
        };
        // A permission failure can still indicate a live process. Only ESRCH
        // establishes that the process is gone.
        (unsafe { libc::kill(pid, 0) == 0 })
            || std::io::Error::last_os_error().raw_os_error() != Some(libc::ESRCH)
    }
    #[cfg(not(unix))]
    {
        let _ = pid;
        true
    }
}

/// Identify dead panes before checking SQLite. A live or untracked Codex
/// child may still write into its pane even after its launcher has exited.
pub fn sweep_orphaned_codex_pane_dirs_with<F, R, S>(
    runtime_root: &Path,
    current_pane_dir: Option<&Path>,
    same_index: impl Fn(&Path) -> bool,
    is_pid_alive: F,
    repair: R,
    dispose: S,
) -> usize
where
    F: Fn(u32) -> bool,
    R: FnOnce() -> RolloutRepairReport,
    S: Fn(&Path, bool) -> bool,
{
    let uid = current_uid();
    let is_orphan = |path: &Path| {
        let name = path
            .file_name()
            .and_then(|name| name.to_str())
            .unwrap_or_default();
        if name.strip_prefix("pane-").is_none_or(str::is_empty)
            || current_pane_dir.and_then(Path::file_name) == path.file_name()
            || !is_owned_directory(path, uid)
        {
            return false;
        }
        read_pane_pid_marker(path, uid)
            .ok()
            .flatten()
            .is_some_and(|marker| {
                marker.sqlite_home.as_deref().is_some_and(&same_index)
                    && !is_pid_alive(marker.pid)
                    && marker.child_pid.is_some_and(|pid| !is_pid_alive(pid))
            })
    };
    let candidates: Vec<_> = if cfg!(unix) && is_owned_directory(runtime_root, uid) {
        fs::read_dir(runtime_root)
            .into_iter()
            .flatten()
            .filter_map(Result::ok)
            .map(|entry| entry.path())
            .filter(|path| is_orphan(path))
            .collect()
    } else {
        Vec::new()
    };
    let report = repair();
    candidates
        .into_iter()
        .filter(|path| {
            report.can_remove_pane(path)
                && is_orphan(path)
                && dispose(path, pane_dir_has_app_server_artifacts(path))
                && fs::remove_dir_all(path).is_ok()
        })
        .count()
}

/// Verifies `user_codex_home/<bucket>/<rel>` is an existing regular non-symlink
/// file with no symlinked components under `user_codex_home` and whose canonical
/// path stays inside canonical `user_codex_home`.
fn is_safe_durable_rollout_file(user_codex_home: &Path, bucket: &str, rel: &str) -> bool {
    let Ok(user_meta) = fs::symlink_metadata(user_codex_home) else {
        return false;
    };
    if is_link(&user_meta) || !user_meta.is_dir() {
        return false;
    }
    let Ok(canon_home) = fs::canonicalize(user_codex_home) else {
        return false;
    };

    let mut cur = user_codex_home.join(bucket);
    let Ok(bucket_meta) = fs::symlink_metadata(&cur) else {
        return false;
    };
    if is_link(&bucket_meta) || !bucket_meta.is_dir() {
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
        if is_link(&meta) {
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

fn discover_state_sqlite_files(sqlite_dir: &Path) -> std::io::Result<(Vec<PathBuf>, bool)> {
    let dir_meta = fs::symlink_metadata(sqlite_dir)?;
    if !dir_meta.is_dir() || is_link(&dir_meta) {
        return Ok((Vec::new(), false));
    }

    let mut clean = true;
    let mut files = Vec::new();
    for entry in fs::read_dir(sqlite_dir)? {
        match entry {
            Ok(entry) => {
                let name = entry.file_name();
                let name = name.to_string_lossy();
                if name.starts_with("state_") && name.ends_with(".sqlite") {
                    files.push(entry.path());
                }
            }
            Err(_) => clean = false,
        }
    }
    files.sort();
    Ok((files, clean))
}

fn is_link(meta: &fs::Metadata) -> bool {
    #[cfg(windows)]
    {
        use std::os::windows::fs::MetadataExt;
        const FILE_ATTRIBUTE_REPARSE_POINT: u32 = 0x0400;
        meta.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT != 0
    }
    #[cfg(not(windows))]
    {
        meta.file_type().is_symlink()
    }
}

fn open_state_db(path: &Path, access: OpenFlags) -> rusqlite::Result<Connection> {
    if !fs::symlink_metadata(path).is_ok_and(|m| m.is_file() && !is_link(&m)) {
        return Err(rusqlite::Error::InvalidPath(path.to_path_buf()));
    }
    for suffix in ["-wal", "-shm", "-journal"] {
        let mut sidecar = path.as_os_str().to_owned();
        sidecar.push(suffix);
        match fs::symlink_metadata(&sidecar) {
            Ok(meta) if meta.is_file() && !is_link(&meta) => {}
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => {}
            _ => return Err(rusqlite::Error::InvalidPath(PathBuf::from(sidecar))),
        }
    }

    let conn = Connection::open_with_flags(
        path,
        access | OpenFlags::SQLITE_OPEN_NO_MUTEX | OpenFlags::SQLITE_OPEN_NOFOLLOW,
    )?;
    conn.busy_timeout(Duration::from_millis(SQLITE_BUSY_TIMEOUT_MS))?;
    Ok(conn)
}

#[derive(Clone, Copy)]
enum RolloutTable {
    Threads,
    Migration,
    MigrationPathOnly,
}

impl RolloutTable {
    fn rows(self, conn: &Connection) -> rusqlite::Result<Vec<(Value, String)>> {
        let sql = match self {
            Self::Threads => "SELECT id, rollout_path FROM threads WHERE rollout_path IS NOT NULL ORDER BY id, rollout_path",
            Self::Migration => "SELECT migration_id, rollout_path FROM rollout_migration_skipped_rollouts WHERE rollout_path IS NOT NULL ORDER BY migration_id, rollout_path",
            Self::MigrationPathOnly => "SELECT DISTINCT NULL, rollout_path FROM rollout_migration_skipped_rollouts WHERE rollout_path IS NOT NULL ORDER BY rollout_path",
        };
        let mut stmt = conn.prepare(sql)?;
        let rows = stmt.query_map([], |row| Ok((row.get(0)?, row.get(1)?)))?;
        rows.collect()
    }

    fn update(self, conn: &Connection, row: &PlannedUpdate) -> rusqlite::Result<usize> {
        let sql = match self {
            Self::Threads => "UPDATE threads SET rollout_path = ?1 WHERE rollout_path = ?2 AND id IS ?3",
            Self::Migration => "UPDATE OR IGNORE rollout_migration_skipped_rollouts SET rollout_path = ?1 WHERE rollout_path = ?2 AND migration_id IS ?3",
            Self::MigrationPathOnly => "UPDATE OR IGNORE rollout_migration_skipped_rollouts SET rollout_path = ?1 WHERE rollout_path = ?2",
        };
        let mut stmt = conn.prepare_cached(sql)?;
        match self {
            Self::MigrationPathOnly => stmt.execute(params![row.new_path, row.old_path]),
            _ => stmt.execute(params![row.new_path, row.old_path, row.id]),
        }
    }
}

fn rollout_tables(conn: &Connection) -> rusqlite::Result<Vec<RolloutTable>> {
    let mut tables = vec![RolloutTable::Threads];
    let mut stmt = conn.prepare("PRAGMA table_info(rollout_migration_skipped_rollouts)")?;
    let columns = stmt.query_map([], |row| row.get::<_, String>(1))?;
    let columns = columns.collect::<rusqlite::Result<HashSet<_>>>()?;
    if !columns.is_empty() {
        tables.push(if columns.contains("migration_id") {
            RolloutTable::Migration
        } else {
            RolloutTable::MigrationPathOnly
        });
    }
    Ok(tables)
}

fn sqlite_value_to_display_id(val: Value) -> String {
    match val {
        Value::Text(s) => s,
        Value::Integer(i) => i.to_string(),
        Value::Real(f) => f.to_string(),
        Value::Null => String::new(),
        Value::Blob(b) => hex::encode(b),
    }
}

struct PlannedUpdate {
    table: RolloutTable,
    id: Value,
    old_path: String,
    new_path: String,
}

impl RolloutRepairReport {
    fn new(clean: bool) -> Self {
        Self {
            clean,
            ..Default::default()
        }
    }

    fn mark_incomplete(&mut self) {
        self.clean = false;
    }

    fn note_reference(&mut self, path: &str) {
        let normalized = normalize_path(path);
        for part in normalized.split('/') {
            let name = part.trim_end_matches(['.', ' ']).to_ascii_lowercase();
            if name.starts_with("pane-") {
                self.referenced_panes.insert(name);
            }
        }
    }

    pub fn can_remove_pane(&self, path: &Path) -> bool {
        self.clean
            && path
                .file_name()
                .and_then(|name| name.to_str())
                .is_some_and(|name| !self.referenced_panes.contains(&name.to_ascii_lowercase()))
    }

    fn record_write(&mut self, update: PlannedUpdate, changed: usize) {
        let id = sqlite_value_to_display_id(update.id);
        let old_path = update.old_path;
        let new_path = update.new_path;
        match update.table {
            RolloutTable::Threads if changed != 0 => {
                self.repaired += changed;
                self.updates.push(RolloutUpdate {
                    id,
                    old_path,
                    new_path,
                });
            }
            RolloutTable::Threads => self.skipped += 1,
            _ if changed != 0 => {
                self.skipped_rollouts_repaired += changed;
                self.skipped_rollout_updates.push(SkippedRolloutUpdate {
                    migration_id: id,
                    old_path,
                    new_path,
                });
            }
            _ => {}
        }
    }

    fn extend(&mut self, report: Self) {
        self.clean &= report.clean;
        self.scanned += report.scanned;
        self.skipped += report.skipped;
        self.repaired += report.repaired;
        self.skipped_rollouts_repaired += report.skipped_rollouts_repaired;
        self.updates.extend(report.updates);
        self.skipped_rollout_updates
            .extend(report.skipped_rollout_updates);
        self.referenced_panes.extend(report.referenced_panes);
    }

    fn repair_one_sqlite_db(
        db_path: &Path,
        user_codex_home: &Path,
        runtime_root: Option<&Path>,
        active_runtime_dirs: &[PathBuf],
    ) -> rusqlite::Result<Self> {
        let mut report = Self::new(true);
        let mut read = open_state_db(db_path, OpenFlags::SQLITE_OPEN_READ_ONLY)?;
        if !read.is_readonly(rusqlite::DatabaseName::Main)? {
            return Err(rusqlite::Error::InvalidQuery);
        }
        let snapshot = read.transaction()?;
        let mut updates = Vec::new();
        for table in rollout_tables(&snapshot)? {
            let rows = table.rows(&snapshot)?;
            let thread = matches!(table, RolloutTable::Threads);
            let mut migration_paths: HashMap<String, Vec<Value>> = HashMap::new();
            if !thread {
                for (id, path) in &rows {
                    migration_paths
                        .entry(path.clone())
                        .or_default()
                        .push(id.clone());
                }
            }
            for (id, old_path) in rows {
                report.scanned += usize::from(thread);
                let result = canonicalize_rollout_path_with_checker(
                    &old_path,
                    user_codex_home,
                    runtime_root,
                    active_runtime_dirs,
                    |_, bucket, rel| is_safe_durable_rollout_file(user_codex_home, bucket, rel),
                );
                let new_path = result.target_path.filter(|path| {
                    if thread {
                        return true;
                    }
                    let claims = migration_paths.entry(path.clone()).or_default();
                    if claims.contains(&id) {
                        return false;
                    }
                    claims.push(id.clone());
                    true
                });
                if let Some(new_path) = new_path {
                    updates.push(PlannedUpdate {
                        table,
                        id,
                        old_path,
                        new_path,
                    });
                } else {
                    report.skipped += usize::from(thread);
                    report.note_reference(&old_path);
                }
            }
        }
        snapshot.commit()?;
        drop(read);
        if updates.is_empty() {
            return Ok(report);
        }

        let mut write = open_state_db(db_path, OpenFlags::SQLITE_OPEN_READ_WRITE)?;
        let tx = write.transaction_with_behavior(TransactionBehavior::Immediate)?;
        for update in updates {
            let changed = update.table.update(&tx, &update)?;
            report.clean &= changed != 0;
            report.record_write(update, changed);
        }

        // Include conflicts, concurrent changes between connections, and untouched
        // rows from either table before making the pane eligible for removal.
        report.referenced_panes.clear();
        for table in rollout_tables(&tx)? {
            for (_, path) in table.rows(&tx)? {
                report.note_reference(&path);
            }
        }
        tx.commit()?;
        Ok(report)
    }
}

pub fn repair_codex_sqlite_rollout_paths(
    user_codex_home: &Path,
    sqlite_home: Option<&Path>,
    runtime_root: Option<&Path>,
    active_runtime_dirs: &[PathBuf],
) -> RolloutRepairReport {
    let sqlite_dir = sqlite_home.unwrap_or(user_codex_home);
    let Ok((files, clean)) = discover_state_sqlite_files(sqlite_dir) else {
        return RolloutRepairReport::default();
    };
    let mut report = RolloutRepairReport::new(clean && !files.is_empty());
    for path in files {
        match RolloutRepairReport::repair_one_sqlite_db(
            &path,
            user_codex_home,
            runtime_root,
            active_runtime_dirs,
        ) {
            Ok(db_report) => report.extend(db_report),
            Err(_) => report.mark_incomplete(),
        }
    }
    report
}

/// Codex applies an explicit setting before its environment fallback. Keep
/// panes when a named profile might choose an index we cannot identify.
pub(crate) fn resolve_codex_sqlite_home_dir(
    user_home: &Path,
    config: Option<&str>,
    args: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Option<PathBuf> {
    let mut explicit = None;
    let mut named_profile = false;
    let mut launch_cwd = cwd.to_path_buf();
    let mut args = args.iter().map(String::as_str);
    while let Some(arg) = args.next() {
        let expression = match arg {
            "--" => break,
            "-C" | "--cd" => {
                launch_cwd = cwd.join(args.next()?);
                continue;
            }
            "-p" | "--profile" => {
                args.next()?;
                named_profile = true;
                continue;
            }
            "-c" | "--config" => Some(args.next()?),
            _ => {
                if let Some(dir) = arg.strip_prefix("--cd=").or_else(|| arg.strip_prefix("-C")) {
                    launch_cwd = cwd.join(dir);
                } else if arg.starts_with("--profile=")
                    || (arg.starts_with("-p") && !arg.starts_with("--"))
                {
                    named_profile = true;
                }
                arg.strip_prefix("--config=")
                    .or_else(|| arg.strip_prefix("-c"))
            }
        };
        if let Some((key, value)) = expression.and_then(|expression| expression.split_once('=')) {
            match key.trim().trim_matches(['"', '\'']) {
                "sqlite_home" => explicit = Some(value.trim()),
                "profile" => named_profile = true,
                _ => {}
            }
        }
    }

    if let Some(value) = explicit {
        // The CLI accepts raw strings as well as TOML string literals.
        let home = if value.starts_with(['"', '\'']) {
            let parsed = toml::from_str::<toml::Table>(&format!("path = {value}")).ok()?;
            PathBuf::from(parsed.get("path")?.as_str()?)
        } else {
            PathBuf::from(value)
        };
        return home.is_absolute().then_some(home);
    }

    let config = toml::from_str::<toml::Table>(config.unwrap_or_default()).ok()?;
    if named_profile || config.contains_key("profile") {
        return None;
    }
    if let Some(home) = config.get("sqlite_home") {
        // Codex resolves a relative value against the opened config file,
        // which can be the temporary overlay instead of the durable home.
        let home = PathBuf::from(home.as_str()?);
        return home.is_absolute().then_some(home);
    }
    if let Some(home) = env
        .get("CODEX_SQLITE_HOME")
        .map(|home| home.trim())
        .filter(|home| !home.is_empty())
    {
        if has_control_or_nul(home) {
            return None;
        }
        return Some(launch_cwd.join(home));
    }
    Some(user_home.to_path_buf())
}

pub(crate) struct CodexHistory<'a> {
    pub user_home: &'a Path,
    pub runtime_root: &'a Path,
    pub sqlite_home: Option<PathBuf>,
}

impl CodexHistory<'_> {
    pub fn repair(&self, active_runtime_dirs: &[PathBuf]) -> RolloutRepairReport {
        let Some(sqlite_home) = self.sqlite_home.as_deref() else {
            return RolloutRepairReport::default();
        };
        repair_codex_sqlite_rollout_paths(
            self.user_home,
            Some(sqlite_home),
            Some(self.runtime_root),
            active_runtime_dirs,
        )
    }
}

#[cfg(test)]
#[path = "codex_rollout_repair_tests.rs"]
mod tests;

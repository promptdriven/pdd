// Prompt: prompts/cli/codex-rollout-repair.prompt.md

//! Canonicalizes temporary PDD Codex runtime rollout paths back to the user's
//! durable `~/.codex/sessions/` and `~/.codex/archived_sessions/` files and
//! atomically repairs `threads.rollout_path` rows in Codex `state*.sqlite` DBs.

use rusqlite::{params, Connection, OpenFlags, TransactionBehavior};
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

const SQLITE_BUSY_TIMEOUT_MS: u64 = 2000;
const BUCKETS: [&str; 2] = ["sessions", "archived_sessions"];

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

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RolloutRepairReport {
    pub scanned: usize,
    pub repaired: usize,
    pub skipped: usize,
    pub updates: Vec<RolloutUpdate>,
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

fn extract_runtime_match<'a>(
    norm_path: &'a str,
    runtime_prefixes: &[String],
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

    // 3. Fallback `codex-runtime/<child>/<bucket>/<rel>` anywhere in path
    //    (heals dead pane paths across macOS /var vs /private/var or moved state roots).
    let mut search_from = 0usize;
    while let Some(rel_idx) = norm_path[search_from..].find("codex-runtime/") {
        let abs_idx = search_from + rel_idx;
        let boundary_ok = abs_idx == 0 || norm_path.as_bytes()[abs_idx - 1] == b'/';
        if boundary_ok {
            let after_marker = &norm_path[abs_idx + "codex-runtime/".len()..];
            if let Some((child, bucket, tail)) = split_child_bucket_and_tail(after_marker) {
                return Some((child, bucket, tail));
            }
        }
        search_from = abs_idx + "codex-runtime/".len();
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

/// Pure canonicalization decision for one recorded `threads.rollout_path` value.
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
    if let Some(root) = runtime_root {
        let p = path_to_norm_prefix(root);
        if !p.is_empty() {
            runtime_prefixes.push(p);
        }
        if let Ok(canon) = fs::canonicalize(root) {
            let c = path_to_norm_prefix(&canon);
            if !c.is_empty() && !runtime_prefixes.contains(&c) {
                runtime_prefixes.push(c);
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

    let Some((child, bucket, rel)) =
        extract_runtime_match(&norm_path, &runtime_prefixes, &active_prefixes)
    else {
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
    let mut report = RolloutRepairReport {
        scanned: rows.len(),
        repaired: 0,
        skipped: 0,
        updates: Vec::new(),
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
    report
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
            _ => {}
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

fn threads_table_has_rollout_columns(conn: &Connection) -> bool {
    let Ok(mut stmt) = conn.prepare("PRAGMA table_info(threads)") else {
        return false;
    };
    let Ok(rows) = stmt.query_map([], |row| row.get::<_, String>(1)) else {
        return false;
    };
    let mut has_id = false;
    let mut has_rollout = false;
    for col in rows.flatten() {
        if col == "id" {
            has_id = true;
        } else if col == "rollout_path" {
            has_rollout = true;
        }
    }
    has_id && has_rollout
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

    if !threads_table_has_rollout_columns(&conn) {
        return;
    }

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

    let mut planned: Vec<(rusqlite::types::Value, String, String, String)> = Vec::new();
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
                planned.push((id_val, id_str, old_path, new_path));
                continue;
            }
        }
        report.skipped += 1;
    }

    if planned.is_empty() {
        return;
    }

    let Ok(tx) = conn.transaction_with_behavior(TransactionBehavior::Immediate) else {
        report.skipped += planned.len();
        return;
    };
    let mut applied = Vec::new();
    let mut skipped_cas = 0usize;
    {
        let Ok(mut upd) =
            tx.prepare("UPDATE threads SET rollout_path = ?1 WHERE id = ?2 AND rollout_path = ?3")
        else {
            report.skipped += planned.len();
            return;
        };
        for (id_val, id_str, old_path, new_path) in &planned {
            match upd.execute(params![new_path, id_val, old_path]) {
                Ok(changed) if changed > 0 => {
                    applied.push(RolloutUpdate {
                        id: id_str.clone(),
                        old_path: old_path.clone(),
                        new_path: new_path.clone(),
                    });
                }
                Ok(_) => {
                    skipped_cas += 1;
                }
                Err(_) => {
                    report.skipped += planned.len();
                    return;
                }
            }
        }
    }
    if tx.commit().is_ok() {
        report.repaired += applied.len();
        report.skipped += skipped_cas;
        report.updates.extend(applied);
    } else {
        report.skipped += planned.len();
    }
}

/// Discovers regular non-symlink `state*.sqlite` files in `sqlite_home`
/// (defaulting to `user_codex_home`) and atomically rewrites temporary PDD
/// runtime `threads.rollout_path` rows whose durable target file exists under
/// `user_codex_home`. Fails open on missing, busy, or non-matching databases.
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
mod tests {
    use super::*;
    use tempfile::tempdir;

    fn create_threads_db(db_path: &Path, rows: &[(&str, &str, &str)]) {
        let conn = Connection::open(db_path).unwrap();
        conn.execute_batch(
            "CREATE TABLE threads (
                id TEXT PRIMARY KEY,
                rollout_path TEXT NOT NULL,
                title TEXT NOT NULL
            );",
        )
        .unwrap();
        for (id, rollout_path, title) in rows {
            conn.execute(
                "INSERT INTO threads (id, rollout_path, title) VALUES (?1, ?2, ?3)",
                params![id, rollout_path, title],
            )
            .unwrap();
        }
    }

    fn read_threads_rows(db_path: &Path) -> Vec<(String, String, String)> {
        let conn = Connection::open(db_path).unwrap();
        let mut stmt = conn
            .prepare("SELECT id, rollout_path, title FROM threads ORDER BY id")
            .unwrap();
        stmt.query_map([], |row| Ok((row.get(0)?, row.get(1)?, row.get(2)?)))
            .unwrap()
            .map(Result::unwrap)
            .collect()
    }

    #[test]
    fn canonicalize_matches_story_cases() {
        let user_home = Path::new("home/.codex");
        let rt_root = Path::new("state/codex-runtime");
        let active = vec![PathBuf::from("state/codex-runtime/pane-ab12c")];
        let mut existing = HashSet::new();
        existing.insert("home/.codex/sessions/2026/12/19/rollout-1.jsonl".to_string());
        existing.insert("home/.codex/sessions/2026/12/18/rollout-a.jsonl".to_string());
        existing.insert("home/.codex/archived_sessions/2026/12/17/rollout-b.jsonl".to_string());

        // 1. Herdr pane rollout -> rewritten
        let r1 = canonicalize_rollout_path_with_checker(
            "state/codex-runtime/pane-ab12c/sessions/2026/12/19/rollout-1.jsonl",
            user_home,
            Some(rt_root),
            &active,
            |p, _, _| existing.contains(&normalize_slashes(&p.to_string_lossy())),
        );
        assert!(r1.rewritten);
        assert_eq!(r1.reason, CanonicalizeReason::Rewritten);
        assert_eq!(
            r1.target_path.as_deref().map(normalize_slashes).as_deref(),
            Some("home/.codex/sessions/2026/12/19/rollout-1.jsonl")
        );

        // 2. Batch auto-heal: dead pane + pin archived + already durable
        let batch = plan_codex_rollout_repairs(
            user_home,
            Some(rt_root),
            &[],
            &[
                RolloutRow {
                    id: "thr-pane".into(),
                    rollout_path:
                        "old-state/codex-runtime/pane-dead9/sessions/2026/12/18/rollout-a.jsonl"
                            .into(),
                },
                RolloutRow {
                    id: "thr-pin".into(),
                    rollout_path:
                        "state/codex-runtime/pdd-codex-pin-77/archived_sessions/2026/12/17/rollout-b.jsonl"
                            .into(),
                },
                RolloutRow {
                    id: "thr-ok".into(),
                    rollout_path: "home/.codex/sessions/2026/12/19/rollout-1.jsonl".into(),
                },
            ],
            &existing,
        );
        assert_eq!(batch.scanned, 3);
        assert_eq!(batch.repaired, 2);
        assert_eq!(batch.skipped, 1);
        assert_eq!(batch.updates[0].id, "thr-pane");
        assert_eq!(
            normalize_slashes(&batch.updates[0].new_path),
            "home/.codex/sessions/2026/12/18/rollout-a.jsonl"
        );
        assert_eq!(batch.updates[1].id, "thr-pin");
        assert_eq!(
            normalize_slashes(&batch.updates[1].new_path),
            "home/.codex/archived_sessions/2026/12/17/rollout-b.jsonl"
        );

        // 3. Missing durable file -> missing_target
        let r3 = canonicalize_rollout_path_with_checker(
            "state/codex-runtime/pane-ab12c/sessions/2026/12/19/missing.jsonl",
            user_home,
            Some(rt_root),
            &active,
            |p, _, _| existing.contains(&normalize_slashes(&p.to_string_lossy())),
        );
        assert!(!r3.rewritten);
        assert_eq!(r3.reason, CanonicalizeReason::MissingTarget);

        // 4. Traversal -> unsafe_path
        let r4 = canonicalize_rollout_path_with_checker(
            "state/codex-runtime/pane-ab12c/sessions/../../etc/passwd",
            user_home,
            Some(rt_root),
            &active,
            |_, _, _| true,
        );
        assert!(!r4.rewritten);
        assert_eq!(r4.reason, CanonicalizeReason::UnsafePath);

        // 5. Unrelated path -> not_runtime_path
        let r5 = canonicalize_rollout_path_with_checker(
            "custom/other/sessions/rollout-9.jsonl",
            user_home,
            Some(rt_root),
            &active,
            |_, _, _| true,
        );
        assert!(!r5.rewritten);
        assert_eq!(r5.reason, CanonicalizeReason::NotRuntimePath);

        // 6. Control chars -> unsafe_path
        let r6 = canonicalize_rollout_path_with_checker(
            "state/codex-runtime/pane-ab12c/sessions/rollout\0.jsonl",
            user_home,
            Some(rt_root),
            &active,
            |_, _, _| true,
        );
        assert!(!r6.rewritten);
        assert_eq!(r6.reason, CanonicalizeReason::UnsafePath);
    }

    #[test]
    fn sqlite_repair_heals_dead_panes_preserves_titles_and_is_idempotent() {
        let tmp = tempdir().unwrap();
        let user_home = tmp.path().join(".codex");
        let rt_root = tmp.path().join("state").join("codex-runtime");
        fs::create_dir_all(
            user_home
                .join("sessions")
                .join("2026")
                .join("12")
                .join("19"),
        )
        .unwrap();
        fs::create_dir_all(
            user_home
                .join("archived_sessions")
                .join("2026")
                .join("12")
                .join("17"),
        )
        .unwrap();

        let durable_active = user_home
            .join("sessions")
            .join("2026")
            .join("12")
            .join("19")
            .join("rollout-1.jsonl");
        let durable_archived = user_home
            .join("archived_sessions")
            .join("2026")
            .join("12")
            .join("17")
            .join("rollout-2.jsonl");
        fs::write(&durable_active, "{\"msg\":\"hello\"}\n").unwrap();
        fs::write(&durable_archived, "{\"msg\":\"archived\"}\n").unwrap();

        let db_path = user_home.join("state_5.sqlite");
        let dead_pane = rt_root
            .join("pane-dead99")
            .join("sessions/2026/12/19/rollout-1.jsonl");
        let dead_pin = rt_root
            .join("pdd-codex-pin-77")
            .join("archived_sessions/2026/12/17/rollout-2.jsonl");
        let missing = rt_root
            .join("pane-gone")
            .join("sessions/2026/12/19/does-not-exist.jsonl");
        let unrelated = tmp.path().join("other/sessions/rollout-9.jsonl");

        create_threads_db(
            &db_path,
            &[
                ("t1", &dead_pane.to_string_lossy(), "Herdr Pane Chat"),
                ("t2", &dead_pin.to_string_lossy(), "Pinned Archived Chat"),
                ("t3", &missing.to_string_lossy(), "Missing Target Chat"),
                ("t4", &unrelated.to_string_lossy(), "Unrelated Chat"),
            ],
        );

        let report = repair_codex_sqlite_rollout_paths(&user_home, None, Some(&rt_root), &[]);
        assert_eq!(report.scanned, 4);
        assert_eq!(report.repaired, 2);
        assert_eq!(report.skipped, 2);

        let rows = read_threads_rows(&db_path);
        assert_eq!(
            rows,
            vec![
                (
                    "t1".to_string(),
                    durable_active.to_string_lossy().into_owned(),
                    "Herdr Pane Chat".to_string()
                ),
                (
                    "t2".to_string(),
                    durable_archived.to_string_lossy().into_owned(),
                    "Pinned Archived Chat".to_string()
                ),
                (
                    "t3".to_string(),
                    missing.to_string_lossy().into_owned(),
                    "Missing Target Chat".to_string()
                ),
                (
                    "t4".to_string(),
                    unrelated.to_string_lossy().into_owned(),
                    "Unrelated Chat".to_string()
                ),
            ]
        );

        // Second run is a clean idempotent no-op.
        let report2 = repair_codex_sqlite_rollout_paths(&user_home, None, Some(&rt_root), &[]);
        assert_eq!(report2.scanned, 4);
        assert_eq!(report2.repaired, 0);
        assert_eq!(report2.skipped, 4);
    }

    #[cfg(unix)]
    #[test]
    fn sqlite_repair_refuses_symlinked_db_and_symlinked_rollout_target() {
        use std::os::unix::fs::symlink;

        let tmp = tempdir().unwrap();
        let user_home = tmp.path().join(".codex");
        let rt_root = tmp.path().join("state").join("codex-runtime");
        fs::create_dir_all(user_home.join("sessions/2026/12/19")).unwrap();

        let outside = tmp.path().join("outside-secret.jsonl");
        fs::write(&outside, "secret").unwrap();
        let symlink_rollout = user_home.join("sessions/2026/12/19/evil.jsonl");
        symlink(&outside, &symlink_rollout).unwrap();

        // Real DB with row pointing at symlinked target -> must NOT rewrite
        let real_db = user_home.join("state_5.sqlite");
        let evil_pane = rt_root
            .join("pane-abc")
            .join("sessions/2026/12/19/evil.jsonl");
        create_threads_db(
            &real_db,
            &[("t-evil", &evil_pane.to_string_lossy(), "Evil")],
        );

        // Symlinked DB -> must NOT open or modify
        let ext_db = tmp.path().join("external.sqlite");
        let ok_rollout = user_home.join("sessions/2026/12/19/ok.jsonl");
        fs::write(&ok_rollout, "{}").unwrap();
        let ok_pane = rt_root
            .join("pane-abc")
            .join("sessions/2026/12/19/ok.jsonl");
        create_threads_db(&ext_db, &[("t-ext", &ok_pane.to_string_lossy(), "Ext")]);
        symlink(&ext_db, user_home.join("state_9.sqlite")).unwrap();

        let report = repair_codex_sqlite_rollout_paths(&user_home, None, Some(&rt_root), &[]);
        assert_eq!(report.scanned, 1);
        assert_eq!(report.repaired, 0);
        assert_eq!(report.skipped, 1);

        // Neither DB was modified
        assert_eq!(
            read_threads_rows(&real_db)[0].1,
            evil_pane.to_string_lossy()
        );
        assert_eq!(read_threads_rows(&ext_db)[0].1, ok_pane.to_string_lossy());
    }

    #[test]
    fn sqlite_repair_fails_open_on_missing_or_unrelated_sqlite_db() {
        let tmp = tempdir().unwrap();
        let user_home = tmp.path().join(".codex");
        fs::create_dir_all(&user_home).unwrap();

        // Missing DB -> zero errors, zero files created
        let r0 = repair_codex_sqlite_rollout_paths(&user_home, None, None, &[]);
        assert_eq!(r0, RolloutRepairReport::default());
        assert!(!user_home.join("state_5.sqlite").exists());

        // DB without `threads` table -> skipped cleanly
        let db_path = user_home.join("state_1.sqlite");
        let conn = Connection::open(&db_path).unwrap();
        conn.execute("CREATE TABLE other (k TEXT)", []).unwrap();
        drop(conn);

        let r1 = repair_codex_sqlite_rollout_paths(&user_home, None, None, &[]);
        assert_eq!(r1, RolloutRepairReport::default());
    }

    #[test]
    fn sqlite_repair_respects_custom_sqlite_home_env_and_config() {
        let tmp = tempdir().unwrap();
        let user_home = tmp.path().join(".codex");
        let custom_env_sq = tmp.path().join("env-sqlite");
        let custom_cfg_sq = tmp.path().join("cfg-sqlite");
        let rt_root = tmp.path().join("state").join("codex-runtime");
        fs::create_dir_all(
            user_home
                .join("sessions")
                .join("2026")
                .join("12")
                .join("19"),
        )
        .unwrap();
        fs::create_dir_all(&custom_env_sq).unwrap();
        fs::create_dir_all(&custom_cfg_sq).unwrap();

        let durable = user_home
            .join("sessions")
            .join("2026")
            .join("12")
            .join("19")
            .join("rollout-custom.jsonl");
        fs::write(&durable, "{}\n").unwrap();
        let pane_path = rt_root
            .join("pane-custom")
            .join("sessions/2026/12/19/rollout-custom.jsonl");

        // 1. CODEX_SQLITE_HOME env var takes precedence
        let env_db = custom_env_sq.join("state_5.sqlite");
        create_threads_db(&env_db, &[("t-env", &pane_path.to_string_lossy(), "Env")]);
        let mut env = BTreeMap::new();
        env.insert(
            "CODEX_SQLITE_HOME".to_string(),
            custom_env_sq.to_string_lossy().into_owned(),
        );
        let r_env = repair_codex_rollouts_for_env(&user_home, None, &env, Some(&rt_root), &[]);
        assert_eq!(r_env.repaired, 1);
        assert_eq!(read_threads_rows(&env_db)[0].1, durable.to_string_lossy());

        // 2. config.toml sqlite_home is respected when env var is unset
        let cfg_db = custom_cfg_sq.join("state_5.sqlite");
        create_threads_db(&cfg_db, &[("t-cfg", &pane_path.to_string_lossy(), "Cfg")]);
        let cfg_text = format!(
            "sqlite_home = {}\n",
            serde_json::to_string(&custom_cfg_sq.to_string_lossy()).unwrap()
        );
        let empty_env = BTreeMap::new();
        let r_cfg = repair_codex_rollouts_for_env(
            &user_home,
            Some(&cfg_text),
            &empty_env,
            Some(&rt_root),
            &[],
        );
        assert_eq!(r_cfg.repaired, 1);
        assert_eq!(read_threads_rows(&cfg_db)[0].1, durable.to_string_lossy());
    }

    #[test]
    fn sqlite_repair_works_safely_with_wal_mode_concurrent_reader() {
        let tmp = tempdir().unwrap();
        let user_home = tmp.path().join(".codex");
        let rt_root = tmp.path().join("state").join("codex-runtime");
        fs::create_dir_all(
            user_home
                .join("sessions")
                .join("2026")
                .join("12")
                .join("19"),
        )
        .unwrap();
        let durable = user_home
            .join("sessions")
            .join("2026")
            .join("12")
            .join("19")
            .join("rollout-wal.jsonl");
        fs::write(&durable, "{}\n").unwrap();

        let db_path = user_home.join("state_5.sqlite");
        let pane_path = rt_root
            .join("pane-wal")
            .join("sessions/2026/12/19/rollout-wal.jsonl");
        create_threads_db(
            &db_path,
            &[("t-wal", &pane_path.to_string_lossy(), "WAL Chat")],
        );

        let reader = Connection::open(&db_path).unwrap();
        reader.pragma_update(None, "journal_mode", "WAL").unwrap();
        // Hold an open read statement while repair commits its IMMEDIATE write tx.
        let count: i64 = reader
            .query_row("SELECT COUNT(*) FROM threads", [], |r| r.get(0))
            .unwrap();
        assert_eq!(count, 1);

        let report = repair_codex_sqlite_rollout_paths(&user_home, None, Some(&rt_root), &[]);
        assert_eq!(report.repaired, 1);
        assert_eq!(read_threads_rows(&db_path)[0].1, durable.to_string_lossy());
    }

    #[cfg(unix)]
    #[test]
    fn sqlite_repair_refuses_symlinked_intermediate_directory() {
        use std::os::unix::fs::symlink;

        let tmp = tempdir().unwrap();
        let user_home = tmp.path().join(".codex");
        let rt_root = tmp.path().join("state").join("codex-runtime");
        fs::create_dir_all(user_home.join("sessions")).unwrap();
        let outside_dir = tmp.path().join("outside-year");
        fs::create_dir_all(&outside_dir).unwrap();
        fs::write(outside_dir.join("rollout-escape.jsonl"), "{}").unwrap();
        symlink(&outside_dir, user_home.join("sessions/2026")).unwrap();

        let db_path = user_home.join("state_5.sqlite");
        let escape_path = rt_root
            .join("pane-esc")
            .join("sessions/2026/rollout-escape.jsonl");
        create_threads_db(
            &db_path,
            &[("t-esc", &escape_path.to_string_lossy(), "Escape")],
        );

        let report = repair_codex_sqlite_rollout_paths(&user_home, None, Some(&rt_root), &[]);
        assert_eq!(report.repaired, 0);
        assert_eq!(
            read_threads_rows(&db_path)[0].1,
            escape_path.to_string_lossy()
        );
    }
}

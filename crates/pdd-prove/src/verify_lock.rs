//! Per-worktree advisory lock that coordinates concurrent `pdd prove` runs.
//!
//! `pdd prove` executes candidate commands in place inside the checkout
//! (`verify.paths` recipes, formal verification, the repository test suite), so
//! two runs in the same worktree can corrupt each other's build caches, test
//! databases or generated files. This module serializes those runs with an
//! operating-system advisory file lock on `<git-dir>/pdd-prove.lock`:
//!
//! - The lock identity is the *per-worktree* Git directory
//!   (`git rev-parse --absolute-git-dir`), so linked worktrees never block each
//!   other while every path inside one worktree (including subdirectories)
//!   shares that worktree's lock. A nested repository or submodule has its own
//!   Git directory and therefore its own lock.
//! - The OS owns liveness. The kernel releases the lock when the holder exits,
//!   panics, is cancelled or is killed, so there is no PID file to go stale and
//!   no heartbeat to maintain.
//! - Waiters poll with a bounded deadline (`PDD_PROVE_LOCK_WAIT_SECS` from the
//!   prove request environment) and report who holds the lock instead of
//!   hanging forever. `pdd-prove.owner.json` is best-effort diagnostics only;
//!   it never decides whether the lock is free.
//! - The lock handle is not inherited by child processes (std opens files with
//!   close-on-exec / non-inheritable handles), so a long-lived test child does
//!   not keep the worktree locked after `pdd prove` itself is gone.
//!
//! This is an advisory lock between PDD processes. It cannot stop someone from
//! running Gradle, Cargo or pytest directly in the same worktree.

use pdd_infra::git::git_exec;
use serde_json::json;
use std::collections::BTreeMap;
use std::fmt;
use std::fs::{self, File, OpenOptions, TryLockError};
use std::io;
use std::path::{Path, PathBuf};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

/// Lock file kept inside the per-worktree Git directory.
pub const LOCK_FILE_NAME: &str = "pdd-prove.lock";
/// Best-effort holder diagnostics written next to the lock file.
pub const OWNER_FILE_NAME: &str = "pdd-prove.owner.json";
/// Seconds a run waits for a busy worktree before failing closed.
pub const LOCK_WAIT_ENV: &str = "PDD_PROVE_LOCK_WAIT_SECS";
/// Default bounded wait: long enough for a normal verify run, short enough to
/// surface a wedged holder.
pub const DEFAULT_LOCK_WAIT: Duration = Duration::from_secs(600);

const POLL_INTERVAL: Duration = Duration::from_millis(50);

/// Holder details recorded for contention diagnostics.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LockOwner {
    pub pid: u32,
    pub worktree: String,
    pub started_at_ms: u64,
}

/// Why a verification lock could not be taken.
#[derive(Debug)]
pub enum VerifyLockError {
    /// The worktree has no resolvable Git directory to key the lock on.
    NoGitDir { worktree: PathBuf },
    /// The lock file could not be opened or locked by this filesystem.
    Io { path: PathBuf, source: io::Error },
    /// Another live process held the lock for the whole bounded wait.
    Busy {
        lock_path: PathBuf,
        waited: Duration,
        owner: Option<LockOwner>,
    },
    /// `PDD_PROVE_LOCK_WAIT_SECS` is not a whole number of seconds.
    InvalidWait { value: String },
}

impl fmt::Display for VerifyLockError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            VerifyLockError::NoGitDir { worktree } => write!(
                f,
                "pdd prove could not locate the Git directory for \"{}\", so concurrent runs cannot be coordinated. Fix: run it inside a Git worktree.",
                display_path(worktree)
            ),
            VerifyLockError::Io { path, source } => write!(
                f,
                "pdd prove could not take the verification lock \"{}\": {source}. Fix: make sure the Git directory is writable and supports file locking, then rerun.",
                display_path(path)
            ),
            VerifyLockError::Busy {
                lock_path,
                waited,
                owner,
            } => {
                write!(
                    f,
                    "pdd prove is already verifying in this worktree; waited {} before giving up.\nLock: {}",
                    format_secs(*waited),
                    display_path(lock_path)
                )?;
                match owner {
                    Some(owner) => {
                        write!(
                            f,
                            "\nHolder: pid {} in \"{}\"",
                            owner.pid,
                            display_path(Path::new(&owner.worktree))
                        )?;
                        if owner.started_at_ms > 0 {
                            let held = epoch_ms().saturating_sub(owner.started_at_ms);
                            write!(f, " (holding for ~{})", format_secs(Duration::from_millis(held)))?;
                        }
                    }
                    None => write!(
                        f,
                        "\nHolder: another pdd process (holder details unavailable)"
                    )?,
                }
                write!(
                    f,
                    "\nFix: wait for that pdd process to finish or stop it, then rerun. If it is already gone, the operating system has released the lock; rerun now.\nRerun: `pdd prove`"
                )
            }
            VerifyLockError::InvalidWait { value } => write!(
                f,
                "pdd prove could not use {LOCK_WAIT_ENV}=\"{value}\": expected a whole number of seconds. Fix: unset it or set a number (0 does not wait), then rerun."
            ),
        }
    }
}

impl std::error::Error for VerifyLockError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            VerifyLockError::Io { source, .. } => Some(source),
            _ => None,
        }
    }
}

/// Held for the lifetime of a `pdd prove` run; dropping it releases the lock.
pub struct VerifyLock {
    // Holding the open file is what holds the OS lock; the field must stay
    // alive until Drop, and closing it also releases the lock on every platform.
    file: File,
    owner_path: PathBuf,
}

impl fmt::Debug for VerifyLock {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VerifyLock").finish_non_exhaustive()
    }
}

impl Drop for VerifyLock {
    fn drop(&mut self) {
        // Remove diagnostics while the lock is still held, then release. A
        // crashed holder leaves the file behind, but the OS lock is already
        // free, so the next holder simply overwrites it.
        let _ = fs::remove_file(&self.owner_path);
        let _ = self.file.unlock();
    }
}

/// Resolve the per-worktree Git directory that identifies this checkout.
///
/// `--absolute-git-dir` returns `.git` for the main worktree and
/// `.git/worktrees/<name>` for a linked one, so separate worktrees get separate
/// locks while every subdirectory of one worktree shares a lock.
pub fn git_dir_for_worktree(worktree: &Path) -> Option<PathBuf> {
    let out = git_exec(worktree, &["rev-parse", "--absolute-git-dir"]);
    let raw = if out.ok() {
        out.stdout_utf8()
    } else {
        // `--absolute-git-dir` needs Git 2.13+; fall back to the relative form.
        let fallback = git_exec(worktree, &["rev-parse", "--git-dir"]);
        if !fallback.ok() {
            return None;
        }
        fallback.stdout_utf8()
    };
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return None;
    }
    let path = PathBuf::from(trimmed);
    let path = if path.is_absolute() {
        path
    } else {
        worktree.join(path)
    };
    Some(fs::canonicalize(&path).unwrap_or(path))
}

/// Bounded wait from the prove request environment
/// (`PDD_PROVE_LOCK_WAIT_SECS`, `0` fails fast, empty means unset).
pub fn wait_timeout_from_env(env: &BTreeMap<String, String>) -> Result<Duration, VerifyLockError> {
    let Some(raw) = env.get(LOCK_WAIT_ENV) else {
        return Ok(DEFAULT_LOCK_WAIT);
    };
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Ok(DEFAULT_LOCK_WAIT);
    }
    trimmed
        .parse::<u64>()
        .map(Duration::from_secs)
        .map_err(|_| VerifyLockError::InvalidWait { value: raw.clone() })
}

/// Take the verification lock for `worktree`, waiting at most `wait`.
pub fn acquire_for_worktree(
    worktree: &Path,
    wait: Duration,
) -> Result<VerifyLock, VerifyLockError> {
    let git_dir = git_dir_for_worktree(worktree).ok_or_else(|| VerifyLockError::NoGitDir {
        worktree: worktree.to_path_buf(),
    })?;
    acquire_at(&git_dir, worktree, wait)
}

/// Take the verification lock keyed by an already resolved Git directory.
pub fn acquire_at(
    git_dir: &Path,
    worktree: &Path,
    wait: Duration,
) -> Result<VerifyLock, VerifyLockError> {
    let lock_path = git_dir.join(LOCK_FILE_NAME);
    let owner_path = git_dir.join(OWNER_FILE_NAME);
    let file = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        // The file is only a lock handle; its content is never read or written.
        .truncate(false)
        .open(&lock_path)
        .map_err(|source| VerifyLockError::Io {
            path: lock_path.clone(),
            source,
        })?;

    let started = Instant::now();
    loop {
        match file.try_lock() {
            Ok(()) => break,
            Err(TryLockError::WouldBlock) => {
                let waited = started.elapsed();
                if waited >= wait {
                    return Err(VerifyLockError::Busy {
                        lock_path,
                        waited,
                        owner: read_owner(&owner_path),
                    });
                }
                thread::sleep(POLL_INTERVAL.min(wait - waited));
            }
            Err(TryLockError::Error(source)) => {
                return Err(VerifyLockError::Io {
                    path: lock_path,
                    source,
                })
            }
        }
    }

    let guard = VerifyLock { file, owner_path };
    guard.write_owner(worktree);
    Ok(guard)
}

impl VerifyLock {
    /// Record the holder for waiters. Diagnostics only: failures are ignored
    /// and no correctness decision ever reads this file.
    fn write_owner(&self, worktree: &Path) {
        let body = json!({
            "pid": std::process::id(),
            "worktree": worktree.to_string_lossy(),
            "startedAtMs": epoch_ms(),
        })
        .to_string();
        let tmp = self
            .owner_path
            .with_extension(format!("{}.tmp", std::process::id()));
        if fs::write(&tmp, body).is_ok() {
            let _ = fs::rename(&tmp, &self.owner_path);
        }
    }
}

fn read_owner(owner_path: &Path) -> Option<LockOwner> {
    let raw = fs::read_to_string(owner_path).ok()?;
    let value: serde_json::Value = serde_json::from_str(&raw).ok()?;
    let pid = value.get("pid")?.as_u64()?;
    let pid = u32::try_from(pid).ok().filter(|pid| *pid > 0)?;
    Some(LockOwner {
        pid,
        worktree: value
            .get("worktree")
            .and_then(serde_json::Value::as_str)
            .unwrap_or("")
            .to_string(),
        started_at_ms: value
            .get("startedAtMs")
            .and_then(serde_json::Value::as_u64)
            .unwrap_or(0),
    })
}

fn format_secs(waited: Duration) -> String {
    let secs = waited.as_secs_f64();
    if secs < 1.0 {
        format!("{} ms", waited.as_millis())
    } else {
        format!("{secs:.1} s")
    }
}

fn epoch_ms() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis() as u64)
        .unwrap_or(0)
}

fn display_path(path: &Path) -> String {
    let text = path.display().to_string();
    match text.strip_prefix(r"\\?\") {
        Some(stripped) => stripped.to_string(),
        None => text,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn display_strips_windows_verbatim_prefix() {
        assert_eq!(
            display_path(Path::new(r"\\?\C:\repo\.git")),
            r"C:\repo\.git"
        );
        assert_eq!(display_path(Path::new("/repo/.git")), "/repo/.git");
    }

    #[test]
    fn wait_timeout_reads_only_the_given_map() {
        let mut env = BTreeMap::new();
        assert_eq!(wait_timeout_from_env(&env).unwrap(), DEFAULT_LOCK_WAIT);
        env.insert(LOCK_WAIT_ENV.to_string(), "0".to_string());
        assert_eq!(wait_timeout_from_env(&env).unwrap(), Duration::ZERO);
        env.insert(LOCK_WAIT_ENV.to_string(), " 12 ".to_string());
        assert_eq!(
            wait_timeout_from_env(&env).unwrap(),
            Duration::from_secs(12)
        );
        env.insert(LOCK_WAIT_ENV.to_string(), "  ".to_string());
        assert_eq!(wait_timeout_from_env(&env).unwrap(), DEFAULT_LOCK_WAIT);
        env.insert(LOCK_WAIT_ENV.to_string(), "soon".to_string());
        let err = wait_timeout_from_env(&env).unwrap_err();
        assert!(err.to_string().contains(LOCK_WAIT_ENV), "{err}");
    }

    #[test]
    fn owner_roundtrip_survives_missing_fields() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join(OWNER_FILE_NAME);
        fs::write(&path, r#"{"pid":42,"worktree":"C:\\repo"}"#).unwrap();
        let owner = read_owner(&path).unwrap();
        assert_eq!(owner.pid, 42);
        assert_eq!(owner.worktree, r"C:\repo");
        assert_eq!(owner.started_at_ms, 0);
        fs::write(&path, "not json").unwrap();
        assert!(read_owner(&path).is_none());
        assert!(read_owner(&dir.path().join("missing.json")).is_none());
    }
}

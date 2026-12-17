// Prompt: prompts/cli/login-pool.prompt.md

//! Cross-process directory and file locking primitives matching `src/shared/file-lock.mjs`.

use super::types::{now_epoch_ms, CloudAccountsError};
use pdd_infra::fs_safe::{
    create_private_dir_atomic, open_options_mode, open_options_nofollow, read_json_object_quiet,
};
use regex::Regex;
use serde_json::json;
use std::fs::{self, OpenOptions};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::thread;
use std::time::{Duration, UNIX_EPOCH};
use uuid::Uuid;

fn open_options_nofollow_nonblock(opts: &mut OpenOptions) -> &mut OpenOptions {
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
    }
    #[cfg(not(unix))]
    {
        opts
    }
}

/// Check whether an OS process owned by the current user is alive (`kill(pid, 0) == 0`).
pub(crate) fn default_is_pid_alive(pid: u32) -> bool {
    if pid == 0 || pid > i32::MAX as u32 {
        return false;
    }
    #[cfg(unix)]
    {
        unsafe { libc::kill(pid as libc::pid_t, 0) == 0 }
    }
    #[cfg(not(unix))]
    {
        true
    }
}

pub const DEFAULT_LOCK_TIMEOUT_MS: i64 = 25_000;
pub const DEFAULT_STALE_LOCK_MS: i64 = 30_000;
const DEAD_LOCK_GRACE_MS: i64 = 1_500;

fn valid_lock_token(value: &str) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| Regex::new(r"^[A-Za-z0-9._-]{1,128}$").expect("valid regex"));
    re.is_match(value)
}

fn read_exclusive_lock(lock_path: &Path) -> Result<(u32, String), CloudAccountsError> {
    let mut ropts = OpenOptions::new();
    ropts.read(true);
    open_options_nofollow_nonblock(&mut ropts);
    let mut f = ropts.open(lock_path).map_err(|_| lock_busy_error(None))?;
    let mut raw = String::new();
    f.read_to_string(&mut raw)
        .map_err(|_| lock_busy_error(None))?;
    let val: serde_json::Value = serde_json::from_str(&raw).map_err(|_| lock_busy_error(None))?;
    let obj = val.as_object().ok_or_else(|| lock_busy_error(None))?;
    if obj.keys().any(|k| k != "pid" && k != "token") {
        return Err(lock_busy_error(None));
    }
    let pid = obj
        .get("pid")
        .and_then(|v| v.as_u64())
        .filter(|&p| p >= 1 && p <= u32::MAX as u64)
        .ok_or_else(|| lock_busy_error(None))? as u32;
    let token = obj
        .get("token")
        .and_then(|v| v.as_str())
        .filter(|s| valid_lock_token(s))
        .ok_or_else(|| lock_busy_error(None))?
        .to_string();
    Ok((pid, token))
}

fn is_owner_dead_strict(pid: u32) -> Result<bool, CloudAccountsError> {
    if pid == 0 || pid > i32::MAX as u32 {
        return Err(lock_busy_error(None));
    }
    #[cfg(unix)]
    {
        let rc = unsafe { libc::kill(pid as libc::pid_t, 0) };
        if rc == 0 {
            return Ok(false);
        }
        let err = std::io::Error::last_os_error();
        if err.raw_os_error() == Some(libc::ESRCH) {
            Ok(true)
        } else {
            Err(lock_busy_error(None))
        }
    }
    #[cfg(not(unix))]
    {
        let _ = pid;
        Ok(false)
    }
}

fn lock_busy_error(detail: Option<&str>) -> CloudAccountsError {
    let suffix = detail.map(|d| format!(" ({d})")).unwrap_or_default();
    CloudAccountsError::new(
        format!(
            "Run lock is currently held by another active process{suffix}. Wait for the other pdd command to finish or remove a stale lock after verifying its PID is dead, then rerun."
        ),
        "run_busy",
    )
}

/// Guard releasing an acquired exclusive run lock when dropped.
pub struct RunLockGuard {
    lock_path: PathBuf,
    pid: u32,
    token: String,
    released: bool,
}

impl RunLockGuard {
    pub fn release(&mut self) {
        if self.released {
            return;
        }
        self.released = true;
        if let Ok((p, t)) = read_exclusive_lock(&self.lock_path) {
            if p == self.pid && t == self.token {
                let _ = fs::remove_file(&self.lock_path);
            }
        }
    }
}

impl Drop for RunLockGuard {
    fn drop(&mut self) {
        self.release();
    }
}

/// Acquire an exclusive file lock inside `run_dir` using `O_CREAT|O_EXCL` + `sync_all`,
/// with atomic dead-PID recovery via a `.claim` file and owner-verified release.
pub fn acquire_run_lock(
    run_dir: &Path,
    filename: &str,
) -> Result<RunLockGuard, CloudAccountsError> {
    let lock_path = run_dir.join(filename);
    let claim_path = PathBuf::from(format!("{}.claim", lock_path.display()));
    let pid = std::process::id();
    let token = Uuid::new_v4().to_string();
    let owner_json = json!({ "pid": pid, "token": token }).to_string();

    let create_lock = || -> std::io::Result<()> {
        let mut lopts = OpenOptions::new();
        lopts.write(true).create_new(true);
        open_options_mode(&mut lopts, 0o600);
        open_options_nofollow(&mut lopts);
        let mut f = lopts.open(&lock_path)?;
        f.write_all(owner_json.as_bytes())?;
        let _ = f.sync_all();
        Ok(())
    };

    if let Err(err) = create_lock() {
        if err.kind() != std::io::ErrorKind::AlreadyExists {
            return Err(lock_busy_error(Some(&err.to_string())));
        }
        let prior = read_exclusive_lock(&lock_path)?;
        if !is_owner_dead_strict(prior.0)? {
            return Err(lock_busy_error(None));
        }
        let mut copts = OpenOptions::new();
        copts.write(true).create_new(true);
        open_options_mode(&mut copts, 0o600);
        open_options_nofollow(&mut copts);
        let claim_res = copts.open(&claim_path);
        let Ok(claim_file) = claim_res else {
            return Err(lock_busy_error(None));
        };
        let recover = (|| -> Result<(), CloudAccountsError> {
            let recheck = read_exclusive_lock(&lock_path)?;
            if recheck != prior || !is_owner_dead_strict(prior.0)? {
                return Err(lock_busy_error(None));
            }
            fs::remove_file(&lock_path).map_err(|_| lock_busy_error(None))?;
            create_lock().map_err(|_| lock_busy_error(None))?;
            Ok(())
        })();
        drop(claim_file);
        let _ = fs::remove_file(&claim_path);
        recover?;
    }

    Ok(RunLockGuard {
        lock_path,
        pid,
        token,
        released: false,
    })
}

pub struct DirectoryLockOptions<'a> {
    pub lock_name: &'a str,
    pub pid: u32,
    pub lock_timeout_ms: i64,
    pub stale_lock_ms: i64,
    pub timeout_code: &'a str,
    pub label: &'a str,
    pub now_fn: &'a dyn Fn() -> i64,
    pub is_pid_alive: &'a dyn Fn(u32) -> bool,
}

impl<'a> DirectoryLockOptions<'a> {
    pub fn standard(lock_name: &'a str, timeout_code: &'a str, label: &'a str) -> Self {
        Self {
            lock_name,
            pid: std::process::id(),
            lock_timeout_ms: DEFAULT_LOCK_TIMEOUT_MS,
            stale_lock_ms: DEFAULT_STALE_LOCK_MS,
            timeout_code,
            label,
            now_fn: &now_epoch_ms,
            is_pid_alive: &default_is_pid_alive,
        }
    }
}

fn try_break_dir_lock_atomically(runtime_dir: &Path, lock_dir: &Path, owner_pid: u32) -> bool {
    let unique = &Uuid::new_v4().simple().to_string()[..8];
    let stale_dir = runtime_dir.join(format!(".lock-stale-{owner_pid}-{unique}"));
    if fs::rename(lock_dir, &stale_dir).is_err() {
        return false;
    }
    let _ = fs::remove_dir_all(&stale_dir);
    true
}

/// Acquire an atomic `mkdir` directory lock inside `runtime_dir` with dead-owner grace recovery,
/// atomic stale-lock rename-and-remove recovery, jittered backoff, and owner-token-verified unlock.
pub fn with_directory_lock<T, F>(
    runtime_dir: &Path,
    opts: &DirectoryLockOptions<'_>,
    f: F,
) -> Result<T, CloudAccountsError>
where
    F: FnOnce() -> Result<T, CloudAccountsError>,
{
    let lock_dir = runtime_dir.join(opts.lock_name);
    let owner_path = lock_dir.join("owner.json");
    let lock_token = Uuid::new_v4().simple().to_string()[..24].to_string();
    let deadline = (opts.now_fn)() + opts.lock_timeout_ms;
    let mut acquired = false;
    let mut wrote_owner = false;

    loop {
        match create_private_dir_atomic(&lock_dir, false) {
            Ok(()) => {
                acquired = true;
                let acquired_at = (opts.now_fn)();
                let owner_body = json!({
                    "pid": opts.pid,
                    "token": lock_token,
                    "lockToken": lock_token,
                    "acquired_at": acquired_at,
                    "acquiredAt": acquired_at,
                })
                .to_string();
                let mut opts = OpenOptions::new();
                opts.write(true).create(true).truncate(true);
                open_options_mode(&mut opts, 0o600);
                if let Ok(mut file) = opts.open(&owner_path) {
                    if file.write_all(owner_body.as_bytes()).is_ok() {
                        wrote_owner = true;
                    }
                }
                break;
            }
            Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => {
                if let Ok(st) = fs::symlink_metadata(&lock_dir) {
                    let owner = read_json_object_quiet(&owner_path);
                    let mtime_ms = st
                        .modified()
                        .ok()
                        .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
                        .map(|d| d.as_millis() as i64);
                    let acquired_at = owner
                        .as_ref()
                        .and_then(|o| {
                            o.get("acquiredAt")
                                .and_then(|v| v.as_i64())
                                .or_else(|| o.get("acquired_at").and_then(|v| v.as_i64()))
                        })
                        .or(mtime_ms);
                    let age_ms = acquired_at.map(|a| (opts.now_fn)() - a).unwrap_or(0);
                    let owner_pid = owner
                        .as_ref()
                        .and_then(|o| o.get("pid").and_then(|v| v.as_u64()))
                        .and_then(|p| u32::try_from(p).ok());
                    let owner_dead = owner_pid.is_some_and(|p| p > 0 && !(opts.is_pid_alive)(p))
                        && age_ms >= DEAD_LOCK_GRACE_MS;
                    if (owner_dead || age_ms >= opts.stale_lock_ms)
                        && try_break_dir_lock_atomically(runtime_dir, &lock_dir, opts.pid)
                    {
                        continue;
                    }
                }
                if (opts.now_fn)() >= deadline {
                    break;
                }
                let jitter = (Uuid::new_v4().as_bytes()[0] as u64) % 25;
                thread::sleep(Duration::from_millis(15 + jitter));
            }
            Err(err) => {
                return Err(CloudAccountsError::new(
                    format!(
                        "Failed to create lock directory \"{}\": {err}",
                        lock_dir.display()
                    ),
                    opts.timeout_code,
                ));
            }
        }
    }

    if !acquired {
        return Err(CloudAccountsError::new(
            format!(
                "Timed out waiting for {} lock in \"{}\".",
                opts.label,
                runtime_dir.display()
            ),
            opts.timeout_code,
        ));
    }

    let result = f();

    let current_owner = read_json_object_quiet(&owner_path);
    let current_token = current_owner.as_ref().and_then(|o| {
        o.get("token")
            .and_then(|v| v.as_str())
            .or_else(|| o.get("lockToken").and_then(|v| v.as_str()))
    });
    let owns_lock = if wrote_owner {
        current_token == Some(lock_token.as_str())
    } else {
        current_owner.is_none()
    };
    if owns_lock {
        let _ = fs::remove_dir_all(&lock_dir);
    }

    result
}

// Prompt: prompts/cli/pdd-agy.prompt.md

use super::super::agy_proxy::is_loopback_url;
use super::launch_policy::{should_sweep_session_dir, ORPHAN_METADATA_LESS_GRACE_MS};
use super::{clean, clear_shared_group, io_error, is_valid_session_name, write_json, CLEANUP_FLAG};
use crate::cloud::state::{AgySessionMetadata, AGY_SESSION_METADATA_FILE};
use crate::core::types::CloudAccountsError;
use crate::wrappers::session::{
    is_safe_readable_dir, metadata_uid, read_safe_json_regular_file, sweep_live_pids,
    WrapperInvocation,
};
use pdd_infra::fs_safe::{create_private_dir_atomic, current_uid};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use url::Url;
use uuid::Uuid;

pub(super) struct CleanupProcess<'a> {
    child: Child,
    root: &'a Path,
    session: &'a Path,
    cwd: &'a Path,
    env: &'a BTreeMap<String, String>,
}

impl<'a> CleanupProcess<'a> {
    pub(super) fn start(
        session_id: &str,
        root: &'a Path,
        session: &'a Path,
        cwd: &'a Path,
        env: &'a BTreeMap<String, String>,
        invocation: WrapperInvocation,
    ) -> io::Result<Self> {
        let mut command = Command::new(std::env::current_exe()?);
        if invocation == WrapperInvocation::Subcommand {
            command.arg("agy");
        }
        command
            .args([CLEANUP_FLAG, session_id])
            .current_dir(cwd)
            .env_clear()
            .envs(env)
            .env("PDD_AGY_CLEANUP_PROCESS", "1")
            .stdin(Stdio::piped())
            .stdout(Stdio::null())
            .stderr(Stdio::null());
        #[cfg(unix)]
        {
            use std::os::unix::process::CommandExt;
            command.process_group(0);
        }
        Ok(Self {
            child: command.spawn()?,
            root,
            session,
            cwd,
            env,
        })
    }
}

impl Drop for CleanupProcess<'_> {
    fn drop(&mut self) {
        let already_exited = matches!(self.child.try_wait(), Ok(Some(_)));
        drop(self.child.stdin.take());
        if already_exited || !self.child.wait().is_ok_and(|status| status.success()) {
            let _ = clean(self.root, self.session, self.cwd, self.env);
        }
    }
}

#[cfg(unix)]
pub(super) struct LauncherWatch {
    cancel: Option<std::sync::mpsc::Sender<()>>,
    thread: Option<std::thread::JoinHandle<()>>,
}

#[cfg(unix)]
impl LauncherWatch {
    pub(super) fn start(env: &BTreeMap<String, String>) -> io::Result<Option<Self>> {
        let Some(pid) = env
            .get("PDD_AGY_LAUNCHER_PID")
            .and_then(|value| value.parse::<libc::pid_t>().ok())
        else {
            return Ok(None);
        };
        if unsafe { libc::getppid() } != pid {
            return Err(io::Error::other("The pdd-agy launcher already exited."));
        }
        let (cancel, wake) = std::sync::mpsc::channel();
        let thread = std::thread::Builder::new()
            .name("pdd-agy-launcher-watch".into())
            .spawn(move || {
                while wake.recv_timeout(std::time::Duration::from_millis(100))
                    == Err(std::sync::mpsc::RecvTimeoutError::Timeout)
                {
                    if unsafe { libc::getppid() } != pid {
                        unsafe { libc::kill(libc::getpid(), libc::SIGTERM) };
                        break;
                    }
                }
            })?;
        Ok(Some(Self {
            cancel: Some(cancel),
            thread: Some(thread),
        }))
    }
}

#[cfg(unix)]
impl Drop for LauncherWatch {
    fn drop(&mut self) {
        drop(self.cancel.take());
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
    }
}

fn extract_pid_from_json_file(path: &Path, expected_uid: Option<u32>) -> Option<u32> {
    let obj = read_safe_json_regular_file(path, expected_uid)?;
    let pid = obj.get("pid").and_then(Value::as_u64)?;
    (pid > 0 && pid <= u64::from(u32::MAX)).then_some(pid as u32)
}

pub(super) fn sweep_orphaned_session_dir(
    dir: &Path,
    current_session_name: Option<&str>,
    expected_uid: Option<u32>,
    is_pid_alive: &dyn Fn(u32) -> bool,
) {
    sweep_orphaned_session_dir_at(
        dir,
        current_session_name,
        expected_uid,
        is_pid_alive,
        std::time::SystemTime::now(),
        ORPHAN_METADATA_LESS_GRACE_MS,
    );
}

pub(super) fn sweep_orphaned_session_dir_at(
    dir: &Path,
    current_session_name: Option<&str>,
    expected_uid: Option<u32>,
    is_pid_alive: &dyn Fn(u32) -> bool,
    now: std::time::SystemTime,
    grace_window_ms: u64,
) {
    if !is_safe_readable_dir(dir, expected_uid) {
        return;
    }
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        let valid_name = is_valid_session_name(&name);
        let is_current = current_session_name == Some(name.as_str());
        if !valid_name || is_current {
            continue;
        }
        let path = dir.join(&name);
        let safe_dir = is_safe_readable_dir(&path, expected_uid);
        if !safe_dir {
            continue;
        }
        let mut pids = Vec::with_capacity(2);
        if let Some(pid) =
            extract_pid_from_json_file(&path.join(AGY_SESSION_METADATA_FILE), expected_uid)
        {
            pids.push(pid);
        }
        if let Some(pid) = extract_pid_from_json_file(&path.join("membership.json"), expected_uid) {
            pids.push(pid);
        }
        let any_alive = pids.iter().any(|&pid| is_pid_alive(pid));
        let dir_age_ms = if pids.is_empty() {
            fs::symlink_metadata(&path)
                .ok()
                .and_then(|meta| meta.modified().ok())
                .and_then(|mtime| now.duration_since(mtime).ok())
                .map(|dur| dur.as_millis().min(u128::from(u64::MAX)) as u64)
        } else {
            None
        };
        if should_sweep_session_dir(
            valid_name,
            is_current,
            safe_dir,
            pids.len(),
            any_alive,
            dir_age_ms,
            grace_window_ms,
        )
        .sweep
        {
            let _ = fs::remove_dir_all(&path);
        }
    }
}

/// Caller must hold the runtime lock on `root`.
pub(super) fn sweep_orphaned_runtime_dirs(
    root: &Path,
    sessions_dir: Option<&Path>,
    current_session_name: Option<&str>,
    is_pid_alive: &dyn Fn(u32) -> bool,
) {
    let expected_uid = Some(current_uid());
    if let Some(sessions_dir) = sessions_dir {
        sweep_orphaned_session_dir(
            sessions_dir,
            current_session_name,
            expected_uid,
            is_pid_alive,
        );
    }
    if !is_safe_readable_dir(root, expected_uid) {
        return;
    }
    sweep_orphaned_session_dir(root, current_session_name, expected_uid, is_pid_alive);
    let Ok(entries) = fs::read_dir(root) else {
        return;
    };
    for entry in entries.flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        let path = root.join(&name);
        if let Some(suffix) = name.strip_prefix("lease-") {
            let Ok(group) = Uuid::parse_str(suffix) else {
                continue;
            };
            if !is_safe_readable_dir(&path, expected_uid) {
                continue;
            }
            let pids_dir = path.join("pids");
            match fs::symlink_metadata(&pids_dir) {
                Ok(meta) => {
                    if meta.file_type().is_symlink()
                        || !meta.file_type().is_dir()
                        || expected_uid.is_some_and(|u| metadata_uid(&meta) != u)
                    {
                        continue;
                    }
                    if !sweep_live_pids(&pids_dir, false, is_pid_alive).is_empty() {
                        continue;
                    }
                }
                Err(err) if err.kind() == io::ErrorKind::NotFound => {}
                Err(_) => continue,
            }
            clear_shared_group(root, group);
            let _ = fs::remove_dir_all(&path);
        }
    }
}

pub(super) fn allocate_short_session_dir(
    sessions_dir: &Path,
    canonical_personal: &Path,
) -> Result<(String, PathBuf), CloudAccountsError> {
    for _ in 0..16 {
        let hex = Uuid::new_v4().simple().to_string();
        let name = format!("s-{}", &hex[..8]);
        let path = sessions_dir.join(&name);
        match create_private_dir_atomic(&path, false) {
            Ok(()) => {
                let meta = AgySessionMetadata::new(canonical_personal, std::process::id());
                if let Err(error) = write_json(&path.join(AGY_SESSION_METADATA_FILE), &meta) {
                    let _ = fs::remove_dir_all(&path);
                    return Err(error);
                }
                return Ok((name, path));
            }
            Err(err) if err.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(err) => return Err(io_error(err)),
        }
    }
    Err(io_error(
        "Could not allocate a unique Antigravity session directory.",
    ))
}

pub(super) fn agy_pid_record(
    pid: u32,
    env: &BTreeMap<String, String>,
    record_herdr_pane: bool,
) -> Value {
    let mut rec = json!({ "pid": pid });
    if record_herdr_pane {
        if let Some(pane_id) = env
            .get("HERDR_PANE_ID")
            .map(|s| s.trim())
            .filter(|s| !s.is_empty())
        {
            rec["herdr_pane_id"] = Value::String(pane_id.to_string());
        }
    }
    rec
}

pub(super) fn workspace_resume_keys(cwd: &Path, env: &BTreeMap<String, String>) -> Vec<String> {
    let mut keys = Vec::with_capacity(3);
    let canonical_cwd = fs::canonicalize(cwd).ok();
    if let Some(ref canon) = canonical_cwd {
        if let Some(canon_str) = canon.to_str() {
            keys.push(canon_str.to_string());
        }
    }
    if let Some(raw_str) = cwd.to_str() {
        if !keys.iter().any(|existing| existing == raw_str) {
            keys.push(raw_str.to_string());
        }
    }
    if let Some(ref canon) = canonical_cwd {
        if let Some(pwd) = env.get("PWD").map(String::as_str).filter(|s| !s.is_empty()) {
            let pwd_path = Path::new(pwd);
            if pwd_path.is_absolute() && fs::canonicalize(pwd_path).ok().as_ref() == Some(canon) {
                let normalized = pwd.trim_end_matches('/');
                let candidate = if normalized.is_empty() {
                    "/"
                } else {
                    normalized
                };
                if !keys.iter().any(|existing| existing == candidate) {
                    keys.push(candidate.to_string());
                }
            }
        }
    }
    keys
}

pub(super) fn lookup_workspace_conversation<'a>(
    index: &'a BTreeMap<String, String>,
    workspace_keys: &[String],
) -> Option<&'a str> {
    workspace_keys
        .iter()
        .find_map(|key| index.get(key).map(String::as_str))
}

pub(super) fn changed_workspace_conversation<'a>(
    previous: &BTreeMap<String, String>,
    latest: &'a BTreeMap<String, String>,
    workspace_keys: &[String],
) -> Option<&'a str> {
    workspace_keys.iter().find_map(|key| {
        let new_id = latest.get(key).map(String::as_str)?;
        let old_id = previous.get(key).map(String::as_str);
        (old_id != Some(new_id)).then_some(new_id)
    })
}

pub(super) fn remove_session_dir(session: &Path) -> Result<(), CloudAccountsError> {
    match fs::remove_dir_all(session) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(io_error(e)),
    }
}

pub(super) fn parse_direct_upstream_override(
    env: &BTreeMap<String, String>,
) -> Result<Option<Url>, CloudAccountsError> {
    let Some(raw) = env
        .get("PDD_AGY_DIRECT_UPSTREAM_URL")
        .map(|value| value.trim())
        .filter(|value| !value.is_empty())
    else {
        return Ok(None);
    };
    let invalid = || {
        CloudAccountsError::new(
            "Invalid PDD_AGY_DIRECT_UPSTREAM_URL: expected a loopback http(s) origin with a loopback Cloud Accounts endpoint.",
            "invalid_direct_upstream",
        )
    };
    let accounts_raw = env
        .get("PDD_ACCOUNTS_URL")
        .or_else(|| env.get("PDD_CLOUD_URL"))
        .map(|value| value.trim())
        .filter(|value| !value.is_empty())
        .ok_or_else(invalid)?;
    let accounts_url = Url::parse(accounts_raw).map_err(|_| invalid())?;
    if !is_loopback_url(&accounts_url) {
        return Err(invalid());
    }
    let url = Url::parse(raw).map_err(|_| invalid())?;
    if !matches!(url.scheme(), "http" | "https")
        || !is_loopback_url(&url)
        || !url.username().is_empty()
        || url.password().is_some()
        || url.query().is_some()
        || url.fragment().is_some()
    {
        return Err(invalid());
    }
    Ok(Some(url))
}

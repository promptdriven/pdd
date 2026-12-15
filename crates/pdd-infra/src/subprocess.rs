use crate::redact::scrub_child_env;
use std::collections::BTreeMap;
use std::io::{self, Read, Write};
#[cfg(unix)]
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

const MAX_OUTPUT_BYTES: usize = 16 * 1024 * 1024;

#[derive(Debug, Clone)]
pub struct ExecResult {
    exit_code: Option<i32>,
    signal: Option<String>,
    timed_out: bool,
    spawn_error_code: Option<String>,
    spawn_error: Option<String>,
    stdout: String,
    stderr: String,
    duration_ms: u64,
}

impl ExecResult {
    pub fn ok(&self) -> bool {
        self.exit_code == Some(0)
            && self.signal.is_none()
            && !self.timed_out
            && self.spawn_error.is_none()
    }

    pub fn exit_code(&self) -> Option<i32> {
        self.exit_code
    }

    pub fn signal(&self) -> Option<&str> {
        self.signal.as_deref()
    }

    pub fn timed_out(&self) -> bool {
        self.timed_out
    }

    pub fn spawn_error_code(&self) -> Option<&str> {
        self.spawn_error_code.as_deref()
    }

    pub fn spawn_error(&self) -> Option<&str> {
        self.spawn_error.as_deref()
    }

    pub fn stdout(&self) -> &str {
        &self.stdout
    }

    pub fn stderr(&self) -> &str {
        &self.stderr
    }

    pub fn duration_ms(&self) -> u64 {
        self.duration_ms
    }
}

#[cfg(unix)]
fn signal_name(sig: i32) -> String {
    match sig {
        libc::SIGHUP => "SIGHUP".to_string(),
        libc::SIGINT => "SIGINT".to_string(),
        libc::SIGQUIT => "SIGQUIT".to_string(),
        libc::SIGILL => "SIGILL".to_string(),
        libc::SIGABRT => "SIGABRT".to_string(),
        libc::SIGKILL => "SIGKILL".to_string(),
        libc::SIGSEGV => "SIGSEGV".to_string(),
        libc::SIGPIPE => "SIGPIPE".to_string(),
        libc::SIGALRM => "SIGALRM".to_string(),
        libc::SIGTERM => "SIGTERM".to_string(),
        other => format!("SIG{other}"),
    }
}

pub fn run_shell_command(
    command: &str,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    timeout_ms: u64,
    pre_scrubbed: bool,
) -> ExecResult {
    let eff_env = if pre_scrubbed {
        env.clone()
    } else {
        scrub_child_env(env)
    };
    run_command_impl(
        "/bin/sh",
        &["-c".to_string(), command.to_string()],
        cwd,
        &eff_env,
        None,
        timeout_ms,
    )
}

pub fn run_direct_command(
    bin: &str,
    args: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    timeout_ms: u64,
) -> ExecResult {
    run_command_impl(bin, args, cwd, env, None, timeout_ms)
}

pub fn run_command_with_stdin(
    bin: &str,
    args: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    stdin_data: Option<&[u8]>,
    timeout_ms: u64,
) -> ExecResult {
    run_command_impl(bin, args, cwd, env, stdin_data, timeout_ms)
}

fn read_bounded<R: Read + Send + 'static>(mut reader: R) -> thread::JoinHandle<Vec<u8>> {
    thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = reader
            .by_ref()
            .take(MAX_OUTPUT_BYTES as u64)
            .read_to_end(&mut buf);
        let mut sink = [0u8; 4096];
        while let Ok(n) = reader.read(&mut sink) {
            if n == 0 {
                break;
            }
        }
        buf
    })
}

fn spawn_isolated_child(
    bin: &str,
    args: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    pipe_stdin: bool,
) -> io::Result<std::process::Child> {
    let mut cmd = Command::new(bin);
    cmd.args(args)
        .current_dir(cwd)
        .env_clear()
        .envs(env)
        .stdin(if pipe_stdin {
            Stdio::piped()
        } else {
            Stdio::null()
        })
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    #[cfg(unix)]
    cmd.process_group(0);
    cmd.spawn()
}

fn feed_child_stdin(child: &mut std::process::Child, stdin_data: Option<&[u8]>) {
    if let (Some(bytes), Some(mut child_stdin)) = (stdin_data, child.stdin.take()) {
        let owned = bytes.to_vec();
        thread::spawn(move || {
            let _ = child_stdin.write_all(&owned);
            let _ = child_stdin.flush();
        });
    }
}

#[cfg(unix)]
fn kill_process_group(pid: libc::pid_t) {
    unsafe {
        libc::kill(-pid, libc::SIGTERM);
    }
    thread::sleep(Duration::from_millis(100));
    unsafe {
        libc::kill(-pid, libc::SIGKILL);
    }
}

fn wait_child_with_deadline(
    child: &mut std::process::Child,
    deadline: Option<Instant>,
) -> (Option<std::process::ExitStatus>, bool) {
    #[cfg(unix)]
    let pid = child.id() as libc::pid_t;
    loop {
        match child.try_wait() {
            Ok(Some(st)) => return (Some(st), false),
            Ok(None) => {
                if let Some(dl) = deadline {
                    if Instant::now() >= dl {
                        #[cfg(unix)]
                        kill_process_group(pid);
                        let _ = child.kill();
                        return (child.wait().ok(), true);
                    }
                }
                thread::sleep(Duration::from_millis(10));
            }
            Err(_) => return (None, false),
        }
    }
}

fn run_command_impl(
    bin: &str,
    args: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    stdin_data: Option<&[u8]>,
    timeout_ms: u64,
) -> ExecResult {
    let started = Instant::now();
    let mut child = match spawn_isolated_child(bin, args, cwd, env, stdin_data.is_some()) {
        Ok(c) => c,
        Err(err) => {
            let code = if err.kind() == io::ErrorKind::NotFound {
                Some("ENOENT".to_string())
            } else {
                None
            };
            return ExecResult {
                exit_code: None,
                signal: None,
                timed_out: false,
                spawn_error_code: code,
                spawn_error: Some(err.to_string()),
                stdout: String::new(),
                stderr: String::new(),
                duration_ms: started.elapsed().as_millis() as u64,
            };
        }
    };

    feed_child_stdin(&mut child, stdin_data);
    let out_handle = child.stdout.take().map(read_bounded);
    let err_handle = child.stderr.take().map(read_bounded);
    let deadline = if timeout_ms > 0 {
        Some(started + Duration::from_millis(timeout_ms))
    } else {
        None
    };

    let (status, timed_out) = wait_child_with_deadline(&mut child, deadline);
    let stdout_bytes = out_handle.and_then(|h| h.join().ok()).unwrap_or_default();
    let stderr_bytes = err_handle.and_then(|h| h.join().ok()).unwrap_or_default();
    let (exit_code, signal) = match status {
        Some(st) => (st.code(), exit_status_signal_name(&st)),
        None => (None, None),
    };

    ExecResult {
        exit_code,
        signal,
        timed_out,
        spawn_error_code: if timed_out {
            Some("ETIMEDOUT".to_string())
        } else {
            None
        },
        spawn_error: None,
        stdout: String::from_utf8_lossy(&stdout_bytes).into_owned(),
        stderr: String::from_utf8_lossy(&stderr_bytes).into_owned(),
        duration_ms: started.elapsed().as_millis() as u64,
    }
}

pub fn current_env_map() -> BTreeMap<String, String> {
    std::env::vars().collect()
}

/// Ignore SIGPIPE so piped commands (`pdd files | head -1`, `pdd status | head -1`)
/// exit cleanly with code 0 instead of dying with signal 13.
/// Spawn `/bin/sh -c <command>` in its own process group with piped stdout/stderr
/// and null stdin so callers can stream output and terminate the entire process tree.
pub fn spawn_shell_isolated(
    command: &str,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> io::Result<std::process::Child> {
    spawn_isolated_child(
        "/bin/sh",
        &["-c".to_string(), command.to_string()],
        cwd,
        env,
        false,
    )
}

/// Send SIGTERM (or SIGKILL when `force_kill` is true) to a process group led by `pid`.
pub fn signal_process_group(pid: u32, force_kill: bool) {
    #[cfg(unix)]
    {
        if pid == 0 || pid > i32::MAX as u32 {
            return;
        }
        let sig = if force_kill {
            libc::SIGKILL
        } else {
            libc::SIGTERM
        };
        unsafe {
            let _ = libc::kill(-(pid as libc::pid_t), sig);
        }
    }
    #[cfg(not(unix))]
    let _ = (pid, force_kill);
}

/// Return the canonical POSIX signal name if `status` terminated due to a signal.
fn exit_status_signal_name(status: &std::process::ExitStatus) -> Option<String> {
    #[cfg(unix)]
    {
        status.signal().map(signal_name)
    }
    #[cfg(not(unix))]
    {
        let _ = status;
        None
    }
}

pub fn install_sigpipe_ignore() {
    #[cfg(unix)]
    unsafe {
        libc::signal(libc::SIGPIPE, libc::SIG_IGN);
    }
}

pub fn write_stdout_epipe_safe(text: &str) -> bool {
    let mut out = io::stdout().lock();
    match out.write_all(text.as_bytes()).and_then(|()| out.flush()) {
        Ok(()) => true,
        Err(err) if err.kind() == io::ErrorKind::BrokenPipe => false,
        Err(_) => false,
    }
}

pub fn write_stderr_safe(text: &str) {
    let mut err = io::stderr().lock();
    let _ = err.write_all(text.as_bytes());
    let _ = err.flush();
}

/// Look up an environment variable case-insensitively (exact match first).
pub fn lookup_env_ci<'a>(env: &'a BTreeMap<String, String>, key: &str) -> Option<&'a str> {
    if let Some(val) = env.get(key) {
        return Some(val.as_str());
    }
    env.iter()
        .find(|(k, _)| k.eq_ignore_ascii_case(key))
        .map(|(_, v)| v.as_str())
}

/// Look up `PATH` (or `Path` on Windows) from an env map case-insensitively.
pub fn lookup_path_env(env: &BTreeMap<String, String>) -> Option<&str> {
    lookup_env_ci(env, "PATH")
}

/// Return true if `path` exists as a regular file and is executable (Unix mode bit or file on non-Unix).
pub fn is_executable_file(path: &Path) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::metadata(path)
            .map(|m| m.is_file() && (m.permissions().mode() & 0o111) != 0)
            .unwrap_or(false)
    }
    #[cfg(not(unix))]
    {
        std::fs::metadata(path)
            .map(|m| m.is_file())
            .unwrap_or(false)
    }
}

/// Candidate executable filenames for `command` on the target platform (handling Windows `PATHEXT`).
pub fn executable_candidate_names(
    command: &str,
    env: &BTreeMap<String, String>,
    is_windows: bool,
) -> Vec<String> {
    if !is_windows {
        return vec![command.to_string()];
    }
    let mut exts: Vec<String> = Vec::new();
    let mut push_ext = |raw: &str| {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            return;
        }
        let normalized = if trimmed.starts_with('.') {
            trimmed.to_ascii_lowercase()
        } else {
            format!(".{}", trimmed.to_ascii_lowercase())
        };
        if !exts.contains(&normalized) {
            exts.push(normalized);
        }
    };
    if let Some(pathext) = lookup_env_ci(env, "PATHEXT") {
        for part in pathext.split(';') {
            push_ext(part);
        }
    }
    for default_ext in [".exe", ".cmd", ".bat", ".com"] {
        push_ext(default_ext);
    }

    let lower_cmd = command.to_ascii_lowercase();
    let has_known_ext = exts.iter().any(|ext| lower_cmd.ends_with(ext.as_str()));
    let mut out = Vec::new();
    if has_known_ext {
        out.push(command.to_string());
    } else {
        for ext in &exts {
            out.push(format!("{command}{ext}"));
        }
        out.push(command.to_string());
    }
    out
}

/// Search `PATH`/`Path` in `env` for an executable `command` using `std::env::split_paths`
/// and Windows `PATHEXT` handling.
pub fn find_executable_on_path(command: &str, env: &BTreeMap<String, String>) -> Option<PathBuf> {
    let trimmed = command.trim();
    if trimmed.is_empty() {
        return None;
    }
    if Path::new(trimmed).is_absolute() || trimmed.contains('/') || trimmed.contains('\\') {
        let p = PathBuf::from(trimmed);
        return is_executable_file(&p).then_some(p);
    }
    let path_val = lookup_path_env(env)?;
    let candidates = executable_candidate_names(trimmed, env, cfg!(windows));
    for dir in std::env::split_paths(path_val) {
        if dir.as_os_str().is_empty() {
            continue;
        }
        for name in &candidates {
            let cand = dir.join(name);
            if is_executable_file(&cand) {
                return Some(cand);
            }
        }
    }
    None
}

/// Conservatively determine whether `ENOENT` means `command` has no installed candidate on PATH.
pub fn executable_missing(command: &str, cwd: &Path, env: &BTreeMap<String, String>) -> bool {
    if !cwd.is_dir() {
        return false;
    }
    let qualified =
        Path::new(command).is_absolute() || command.contains('/') || command.contains('\\');
    let candidates = executable_candidate_names(command, env, cfg!(windows));
    if qualified {
        for name in &candidates {
            let cand = cwd.join(name);
            match std::fs::symlink_metadata(&cand) {
                Ok(_) => return false,
                Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
                Err(_) => return false,
            }
        }
        return true;
    }
    let default_search = if cfg!(windows) { "" } else { "/usr/bin:/bin" };
    let search = lookup_path_env(env).unwrap_or(default_search);
    for folder in std::env::split_paths(search) {
        let dir = if folder.as_os_str().is_empty() {
            cwd.to_path_buf()
        } else {
            cwd.join(&folder)
        };
        for name in &candidates {
            let cand = dir.join(name);
            match std::fs::symlink_metadata(&cand) {
                Ok(_) => return false,
                Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
                Err(_) => return false,
            }
        }
    }
    true
}

#[cfg(test)]
mod path_probe_tests {
    use super::*;

    #[test]
    fn lookup_path_env_is_case_insensitive_and_windows_candidates_cover_pathext() {
        let mut env = BTreeMap::new();
        env.insert("Path".to_string(), "/custom/bin".to_string());
        env.insert("Pathext".to_string(), ".COM;.EXE;.CMD".to_string());
        assert_eq!(lookup_path_env(&env), Some("/custom/bin"));

        let win_names = executable_candidate_names("npm", &env, true);
        assert_eq!(
            win_names,
            vec!["npm.com", "npm.exe", "npm.cmd", "npm.bat", "npm"]
        );
        assert_eq!(
            executable_candidate_names("npm.cmd", &env, true),
            vec!["npm.cmd"]
        );
        assert_eq!(executable_candidate_names("npm", &env, false), vec!["npm"]);
    }

    #[test]
    fn find_executable_and_executable_missing_honor_case_insensitive_path() {
        let tmp = tempfile::tempdir().unwrap();
        let bin = tmp.path().join("bin");
        std::fs::create_dir_all(&bin).unwrap();
        let tool = bin.join("sample-tool");
        std::fs::write(&tool, "#!/bin/sh\nexit 0\n").unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            std::fs::set_permissions(&tool, std::fs::Permissions::from_mode(0o755)).unwrap();
        }
        let mut env = BTreeMap::new();
        env.insert("Path".to_string(), bin.to_string_lossy().into_owned());
        assert_eq!(find_executable_on_path("sample-tool", &env), Some(tool));
        assert!(!executable_missing("sample-tool", tmp.path(), &env));
        assert!(executable_missing("no-such-pdd-tool-xyz", tmp.path(), &env));
    }
}

/// Defer termination while a command owns disposable resources. The handler only
/// records a signal. Normal control flow can then reap children and run destructors.
#[cfg(unix)]
pub mod termination {
    use std::sync::{
        atomic::{AtomicI32, Ordering},
        Mutex,
    };

    static SIGNAL: AtomicI32 = AtomicI32::new(0);
    static HANDLERS: Mutex<(usize, [libc::sigaction; 2])> =
        Mutex::new((0, unsafe { std::mem::zeroed() }));
    const SIGNALS: [i32; 2] = [libc::SIGINT, libc::SIGTERM];

    extern "C" fn notify(signal: i32) {
        SIGNAL.store(signal, Ordering::Relaxed);
    }

    pub struct Guard(());
    impl Guard {
        pub fn install() -> std::io::Result<Self> {
            let mut state = HANDLERS.lock().unwrap_or_else(|e| e.into_inner());
            if state.0 == 0 {
                SIGNAL.store(0, Ordering::Relaxed);
                // SAFETY: sigaction receives initialized storage and the callback only
                // writes a lock-free atomic. The mutex serializes install and restore.
                unsafe {
                    let mut action: libc::sigaction = std::mem::zeroed();
                    action.sa_sigaction = notify as *const () as libc::sighandler_t;
                    libc::sigemptyset(&mut action.sa_mask);
                    action.sa_flags = libc::SA_RESTART;
                    for (i, signal) in SIGNALS.into_iter().enumerate() {
                        if libc::sigaction(signal, &action, &mut state.1[i]) != 0 {
                            let err = std::io::Error::last_os_error();
                            if i > 0 {
                                libc::sigaction(SIGNALS[0], &state.1[0], std::ptr::null_mut());
                            }
                            return Err(err);
                        }
                    }
                }
            }
            state.0 += 1;
            Ok(Self(()))
        }
    }
    impl Drop for Guard {
        fn drop(&mut self) {
            let mut state = HANDLERS.lock().unwrap_or_else(|e| e.into_inner());
            state.0 -= 1;
            if state.0 == 0 {
                for (signal, old) in SIGNALS.into_iter().zip(&state.1) {
                    // SAFETY: the saved actions outlive both restoration calls.
                    unsafe {
                        libc::sigaction(signal, old, std::ptr::null_mut());
                    }
                }
                SIGNAL.store(0, Ordering::Relaxed);
            }
        }
    }
    pub fn pending() -> Option<i32> {
        let sig = SIGNAL.load(Ordering::Relaxed);
        (sig != 0).then_some(sig)
    }
}

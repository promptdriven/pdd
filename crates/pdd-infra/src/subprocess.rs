use crate::redact::scrub_child_env;
use std::collections::BTreeMap;
use std::io::{self, Read, Write};
#[cfg(unix)]
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::Path;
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

pub fn signal_to_exit_code(signal: &str) -> i32 {
    match signal {
        "SIGINT" => 130,
        "SIGTERM" => 143,
        "SIGHUP" => 129,
        _ => 1,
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

pub fn exit_status_is_sigint(status: &std::process::ExitStatus) -> bool {
    #[cfg(unix)]
    {
        status.signal() == Some(libc::SIGINT)
    }
    #[cfg(not(unix))]
    {
        let _ = status;
        false
    }
}

pub fn terminate_child_pid(pid: u32) {
    #[cfg(unix)]
    {
        if pid > 0 && pid <= i32::MAX as u32 {
            unsafe {
                let _ = libc::kill(pid as libc::pid_t, libc::SIGTERM);
            }
        }
    }
    #[cfg(not(unix))]
    let _ = pid;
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

/// Check whether an OS process owned by the current user is alive (`kill(pid, 0) == 0`).
pub fn default_is_pid_alive(pid: u32) -> bool {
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

/// Conservatively determine whether `ENOENT` means `command` has no installed candidate.
///
/// Resolution follows `std::process::Command`, not a shell. On Windows `PATH`
/// splits on `;`, empty entries are ignored, `.exe` is appended following
/// `std`'s rules (`PATHEXT` is never modeled), and a relative program path
/// resolves against the parent process cwd rather than `cwd`; the supplied
/// `cwd` is probed too, as a conservative superset. The Windows
/// search list models `Command`: the child `PATH` when supplied, the current
/// executable's directory, the system and Windows directories, and the parent
/// process `PATH`. On Unix the child `PATH` is searched, an empty entry means
/// `cwd`, and a missing `PATH` falls back to the POSIX default.
///
/// Whenever a search location or a candidate cannot be established we answer
/// `false` (uncertain); `true` is only returned when every candidate at every
/// establishable location is definitely absent and no location was left
/// unresolved. UNC and device-namespace entries are never probed: they can be
/// an unavailable network share where `NotFound` would not prove absence.
pub fn executable_missing(command: &str, cwd: &Path, env: &BTreeMap<String, String>) -> bool {
    if command.is_empty() || !cwd.is_dir() {
        return false;
    }
    let command_path = Path::new(command);
    let qualified = command_path.is_absolute()
        || command.contains('/')
        || has_prefix(command_path)
        || (cfg!(windows) && command.contains('\\'));
    if qualified {
        return qualified_executable_missing(command_path, cwd);
    }
    path_executable_missing(command, cwd, env)
}

fn has_prefix(path: &Path) -> bool {
    matches!(
        path.components().next(),
        Some(std::path::Component::Prefix(_))
    )
}

/// A path in the UNC or device namespace: probing it can reach a network
/// share or a device, and `NotFound` there does not prove absence.
#[cfg(windows)]
fn has_unprobeable_prefix(path: &Path) -> bool {
    matches!(
        path.components().next(),
        Some(std::path::Component::Prefix(prefix))
            if matches!(
                prefix.kind(),
                std::path::Prefix::UNC(..)
                    | std::path::Prefix::VerbatimUNC(..)
                    | std::path::Prefix::DeviceNS(..)
            )
    )
}

#[cfg(windows)]
fn ends_with_separator(path: &Path) -> bool {
    matches!(
        path.as_os_str().as_encoded_bytes().last(),
        Some(b'/') | Some(b'\\')
    )
}

/// `std` appends `.exe` unless the path already ends with `.exe` (ASCII
/// case-insensitive), regardless of any other extension.
#[cfg(windows)]
fn has_exe_suffix(path: &Path) -> bool {
    let bytes = path.as_os_str().as_encoded_bytes();
    bytes.len() >= 4 && bytes[bytes.len() - 4..].eq_ignore_ascii_case(b".exe")
}

#[cfg(windows)]
fn append_exe(path: &Path) -> std::path::PathBuf {
    let mut name = path.as_os_str().to_os_string();
    name.push(".exe");
    std::path::PathBuf::from(name)
}

/// A command with a separator or a path prefix; it is not searched on PATH.
fn qualified_executable_missing(command: &Path, cwd: &Path) -> bool {
    #[cfg(windows)]
    {
        // `std` rejects these with InvalidInput before touching the filesystem.
        if command.as_os_str().is_empty() || ends_with_separator(command) {
            return false;
        }
        if has_unprobeable_prefix(command) {
            return false;
        }
        // `C:foo` is drive-relative: Windows resolves it against the
        // per-drive current directory, which cannot be derived from `cwd`.
        if has_prefix(command) && !command.is_absolute() {
            return false;
        }
    }
    #[cfg(windows)]
    let bases = {
        let mut bases = vec![cwd.to_path_buf()];
        if !command.is_absolute() {
            // Rust resolves a relative program path in the parent process,
            // before the child is created; `current_dir` does not apply.
            match std::env::current_dir() {
                Ok(parent) => {
                    if parent != cwd {
                        bases.push(parent);
                    }
                }
                Err(_) => return false,
            }
        }
        bases
    };
    #[cfg(unix)]
    let bases = [cwd.to_path_buf()];
    for base in bases {
        let cand = base.join(command);
        #[cfg(windows)]
        if !windows_qualified_path_absent(&cand) {
            return false;
        }
        #[cfg(unix)]
        match std::fs::symlink_metadata(&cand) {
            Ok(_) => return false,
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(_) => return false,
        }
    }
    true
}

/// `true` only when both the exact path and `std`'s appended-`.exe` candidate
/// are definitely absent.
///
/// Observed with real `Command`: a qualified path that does not end in `.exe`
/// is probed first with `.exe` appended (even after another extension or a
/// trailing dot), then the exact path is passed on as a fallback. Order does
/// not matter for presence, so both are checked here.
#[cfg(windows)]
fn windows_qualified_path_absent(cand: &Path) -> bool {
    match std::fs::symlink_metadata(cand) {
        Ok(_) => return false,
        Err(e) if e.kind() == io::ErrorKind::NotFound => {}
        Err(_) => return false,
    }
    if has_exe_suffix(cand) {
        return true;
    }
    match std::fs::symlink_metadata(append_exe(cand)) {
        Ok(_) => false,
        Err(e) if e.kind() == io::ErrorKind::NotFound => true,
        Err(_) => false,
    }
}

/// The single effective `PATH` value, or `None` when it cannot be established.
#[cfg(windows)]
fn windows_path_value(env: &BTreeMap<String, String>) -> Option<&str> {
    let mut values = env
        .iter()
        .filter(|(key, _)| key.eq_ignore_ascii_case("PATH"))
        .map(|(_, value)| value.as_str());
    let first = values.next()?;
    if values.any(|value| value != first) {
        // Duplicate keys differing only by case disagree; the value used at
        // spawn time is not determinable from this map.
        return None;
    }
    Some(first)
}

#[cfg(unix)]
fn path_executable_missing(command: &str, cwd: &Path, env: &BTreeMap<String, String>) -> bool {
    let search = env
        .get("PATH")
        .map(String::as_str)
        .unwrap_or("/usr/bin:/bin");
    for folder in std::env::split_paths(std::ffi::OsStr::new(search)) {
        let dir = if folder.as_os_str().is_empty() {
            cwd.to_path_buf()
        } else {
            cwd.join(&folder)
        };
        let cand = dir.join(command);
        match std::fs::symlink_metadata(&cand) {
            Ok(_) => return false,
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(_) => return false,
        }
    }
    true
}

#[cfg(windows)]
#[derive(Clone, Copy, PartialEq, Eq)]
enum Presence {
    Present,
    Absent,
    Uncertain,
}

/// Whether `dir` holds a spawn candidate for `command`.
///
/// For a bare command `std` probes exactly one name per directory: the name
/// unchanged when it contains a dot, otherwise only `<name>.exe` (it never
/// resolves an extensionless name as-is). `PATHEXT` is not involved.
#[cfg(windows)]
fn candidate_presence(dir: &Path, command: &str, has_extension: bool) -> Presence {
    let cand = if has_extension {
        dir.join(command)
    } else {
        // `set_extension("exe")` on a name without any dot is `<name>.exe`.
        dir.join(command).with_extension("exe")
    };
    match std::fs::symlink_metadata(&cand) {
        Ok(_) => Presence::Present,
        Err(e) if e.kind() == io::ErrorKind::NotFound => Presence::Absent,
        Err(_) => Presence::Uncertain,
    }
}

#[cfg(windows)]
fn path_entries_presence(search: &std::ffi::OsStr, command: &str, has_extension: bool) -> Presence {
    for folder in std::env::split_paths(search) {
        // Unlike Unix, an empty Windows PATH entry does not mean cwd.
        if folder.as_os_str().is_empty() {
            continue;
        }
        // Relative and drive-relative entries resolve against the parent
        // process cwd (or per-drive cwd), which we do not model here.
        if !folder.is_absolute() || has_unprobeable_prefix(&folder) {
            return Presence::Uncertain;
        }
        match candidate_presence(&folder, command, has_extension) {
            Presence::Absent => {}
            other => return other,
        }
    }
    Presence::Absent
}

/// The directories `std` searches after the child `PATH`: the current
/// executable's directory, the system directory and the Windows directory.
///
/// `GetSystemDirectoryW` is not exposed by `std`, so the directories are
/// derived from `SystemRoot`, covering the native, WOW64 and Sysnative views.
/// `None` when they cannot be established.
#[cfg(windows)]
fn windows_extra_search_dirs() -> Option<Vec<std::path::PathBuf>> {
    let app_dir = std::env::current_exe().ok()?.parent()?.to_path_buf();
    if has_unprobeable_prefix(&app_dir) {
        return None;
    }
    let root = std::env::var_os("SystemRoot").or_else(|| std::env::var_os("windir"))?;
    let root = std::path::PathBuf::from(root);
    if !root.is_absolute() || has_unprobeable_prefix(&root) {
        return None;
    }
    let mut dirs = vec![app_dir, root.clone()];
    for sub in ["System32", "SysWOW64", "Sysnative"] {
        dirs.push(root.join(sub));
    }
    dirs.sort();
    dirs.dedup();
    Some(dirs)
}

#[cfg(windows)]
fn path_executable_missing(command: &str, _cwd: &Path, env: &BTreeMap<String, String>) -> bool {
    let Some(search) = windows_path_value(env) else {
        // The child PATH is not established; the caller's environment does
        // not describe the effective search path.
        return false;
    };
    let has_extension = command.contains('.');
    if path_entries_presence(std::ffi::OsStr::new(search), command, has_extension)
        != Presence::Absent
    {
        return false;
    }
    let Some(extra) = windows_extra_search_dirs() else {
        return false;
    };
    for dir in extra {
        if candidate_presence(&dir, command, has_extension) != Presence::Absent {
            return false;
        }
    }
    // `Command` searches the parent process PATH last, even when the child
    // PATH is explicitly set.
    if let Some(parent) = std::env::var_os("PATH") {
        if path_entries_presence(&parent, command, has_extension) != Presence::Absent {
            return false;
        }
    }
    true
}

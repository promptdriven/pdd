// Prompt: prompts/cli/prove.prompt.md

//! Cross-platform isolated shell execution with explicit wall-clock timeouts,
//! process-group SIGTERM->SIGKILL teardown, secret redaction, and exact exit/signal
//! classification (zero `/proc`, `/bin/ps`, idle timers, or repeat-line heuristics).

use pdd_infra::redact::{cause_text, known_secret_values, redact_secrets, scrub_child_env};
use pdd_infra::subprocess::write_stderr_safe;
#[cfg(unix)]
use pdd_infra::subprocess::{signal_process_group, spawn_shell_isolated};
use regex::Regex;
use std::collections::BTreeMap;
use std::io::Read;
#[cfg(unix)]
use std::os::unix::process::ExitStatusExt;
use std::path::Path;
use std::process::Child;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{mpsc, Arc, OnceLock};
use std::thread;
use std::time::{Duration, Instant};

pub const DEFAULT_TIMEOUT_MS: u64 = 10 * 60_000;
pub const MAX_CAPTURE_BYTES: usize = 16 * 1024 * 1024;
pub const TAIL_CAPTURE_BYTES: usize = 2 * 1024 * 1024;
pub const KILL_GRACE_MS: u64 = 2_000;
pub const TAIL_REPORT_LINES: usize = 15;
const PROGRESS_INTERVAL: Duration = Duration::from_secs(15);

#[derive(Debug, Clone)]
pub struct ExecConfig {
    pub timeout_ms: u64,
    pub pre_scrubbed: bool,
}

impl Default for ExecConfig {
    fn default() -> Self {
        Self {
            timeout_ms: DEFAULT_TIMEOUT_MS,
            pre_scrubbed: false,
        }
    }
}

impl ExecConfig {
    pub fn with_timeout_ms(timeout_ms: u64, pre_scrubbed: bool) -> Self {
        Self {
            timeout_ms: timeout_ms.max(1),
            pre_scrubbed,
        }
    }
}

#[derive(Debug, Clone)]
pub struct CommandResult {
    pub ok: bool,
    pub exit_code: Option<i32>,
    pub signal: Option<String>,
    pub timed_out: bool,
    pub signal_terminated: bool,
    pub missing_runner: bool,
    pub duration_ms: u64,
    pub stdout: String,
    pub stderr: String,
    pub setup_error: String,
    pub summary: String,
    pub tail_lines: Vec<String>,
}

impl CommandResult {
    /// Human label for a signal termination, such as `SIGINT (exit 130)` or `SIGKILL`.
    pub fn signal_label(&self) -> String {
        match (self.signal.as_deref(), self.exit_code) {
            (Some(sig), _) => sig.to_string(),
            (None, Some(code)) if (129..=192).contains(&code) => {
                format!("{} (exit {code})", signal_name_for_number(code - 128))
            }
            (None, Some(code)) => format!("exit {code}"),
            (None, None) => "unknown signal".to_string(),
        }
    }
}

pub fn signal_name_for_number(sig: i32) -> String {
    match sig {
        1 => "SIGHUP".to_string(),
        2 => "SIGINT".to_string(),
        3 => "SIGQUIT".to_string(),
        4 => "SIGILL".to_string(),
        6 => "SIGABRT".to_string(),
        9 => "SIGKILL".to_string(),
        11 => "SIGSEGV".to_string(),
        13 => "SIGPIPE".to_string(),
        14 => "SIGALRM".to_string(),
        15 => "SIGTERM".to_string(),
        other => format!("SIG{other}"),
    }
}

fn exit_status_signal(status: &std::process::ExitStatus) -> Option<String> {
    #[cfg(unix)]
    {
        status.signal().map(signal_name_for_number)
    }
    #[cfg(not(unix))]
    {
        let _ = status;
        None
    }
}

fn spawn_shell(
    command: &str,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> std::io::Result<Child> {
    #[cfg(unix)]
    {
        spawn_shell_isolated(command, cwd, env)
    }
    #[cfg(windows)]
    {
        use std::process::{Command, Stdio};
        let mut cmd = Command::new("cmd");
        cmd.args(["/C", command])
            .current_dir(cwd)
            .env_clear()
            .envs(env)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        cmd.spawn()
    }
}

fn read_bounded_stream<R: Read + Send + 'static>(
    mut reader: R,
    eof_flag: Arc<AtomicBool>,
) -> mpsc::Receiver<String> {
    let (tx, rx) = mpsc::channel();
    thread::spawn(move || {
        let mut buf = Vec::new();
        let mut chunk = [0u8; 8192];
        loop {
            match reader.read(&mut chunk) {
                Ok(0) | Err(_) => break,
                Ok(n) => {
                    buf.extend_from_slice(&chunk[..n]);
                    if buf.len() > MAX_CAPTURE_BYTES {
                        let cut = buf.len() - TAIL_CAPTURE_BYTES;
                        buf.drain(..cut);
                    }
                }
            }
        }
        eof_flag.store(true, Ordering::Release);
        let _ = tx.send(String::from_utf8_lossy(&buf).into_owned());
    });
    rx
}

fn pipes_closed(out_eof: &AtomicBool, err_eof: &AtomicBool) -> bool {
    out_eof.load(Ordering::Acquire) && err_eof.load(Ordering::Acquire)
}

#[cfg(any(windows, test))]
const JOB_OBJECT_EXTENDED_LIMIT_INFORMATION_CLASS: i32 = 9;
#[cfg(any(windows, test))]
const JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE: u32 = 0x0000_2000;

#[cfg(any(windows, test))]
#[allow(dead_code)]
#[repr(C)]
#[derive(Default)]
struct JobObjectBasicLimitInformation {
    per_process_user_time_limit: i64,
    per_job_user_time_limit: i64,
    limit_flags: u32,
    minimum_working_set_size: usize,
    maximum_working_set_size: usize,
    active_process_limit: u32,
    affinity: usize,
    priority_class: u32,
    scheduling_class: u32,
}

#[cfg(any(windows, test))]
#[allow(dead_code)]
#[repr(C)]
#[derive(Default)]
struct IoCounters {
    read_operation_count: u64,
    write_operation_count: u64,
    other_operation_count: u64,
    read_transfer_count: u64,
    write_transfer_count: u64,
    other_transfer_count: u64,
}

#[cfg(any(windows, test))]
#[allow(dead_code)]
#[repr(C)]
#[derive(Default)]
struct JobObjectExtendedLimitInformation {
    basic_limit_information: JobObjectBasicLimitInformation,
    io_info: IoCounters,
    process_memory_limit: usize,
    job_memory_limit: usize,
    peak_process_memory_used: usize,
    peak_job_memory_used: usize,
}

#[cfg(windows)]
#[link(name = "kernel32")]
extern "system" {
    fn CreateJobObjectW(
        lp_job_attributes: *const std::ffi::c_void,
        lp_name: *const u16,
    ) -> *mut std::ffi::c_void;
    fn SetInformationJobObject(
        h_job: *mut std::ffi::c_void,
        job_object_information_class: i32,
        lp_job_object_information: *const std::ffi::c_void,
        cb_job_object_information_length: u32,
    ) -> i32;
    fn AssignProcessToJobObject(
        h_job: *mut std::ffi::c_void,
        h_process: *mut std::ffi::c_void,
    ) -> i32;
    fn TerminateJobObject(h_job: *mut std::ffi::c_void, u_exit_code: u32) -> i32;
    fn CloseHandle(h_object: *mut std::ffi::c_void) -> i32;
}

#[cfg(windows)]
struct WindowsJobObject(*mut std::ffi::c_void);

#[cfg(windows)]
impl WindowsJobObject {
    fn attach(child: &Child) -> Option<Self> {
        use std::os::windows::io::AsRawHandle;

        let job = unsafe { CreateJobObjectW(std::ptr::null(), std::ptr::null()) };
        if job.is_null() {
            return None;
        }
        let info = JobObjectExtendedLimitInformation {
            basic_limit_information: JobObjectBasicLimitInformation {
                limit_flags: JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE,
                ..Default::default()
            },
            ..Default::default()
        };
        let ok_info = unsafe {
            SetInformationJobObject(
                job,
                JOB_OBJECT_EXTENDED_LIMIT_INFORMATION_CLASS,
                (&info as *const JobObjectExtendedLimitInformation).cast(),
                std::mem::size_of::<JobObjectExtendedLimitInformation>() as u32,
            )
        };
        if ok_info == 0 {
            unsafe {
                let _ = CloseHandle(job);
            }
            return None;
        }
        let ok_assign = unsafe { AssignProcessToJobObject(job, child.as_raw_handle()) };
        if ok_assign == 0 {
            unsafe {
                let _ = CloseHandle(job);
            }
            return None;
        }
        Some(Self(job))
    }

    fn terminate(&self) {
        unsafe {
            let _ = TerminateJobObject(self.0, 1);
        }
    }
}

#[cfg(windows)]
impl Drop for WindowsJobObject {
    fn drop(&mut self) {
        unsafe {
            let _ = CloseHandle(self.0);
        }
    }
}

struct ProcessGroupGuard {
    pgid: u32,
    #[cfg(windows)]
    job: Option<WindowsJobObject>,
}

impl ProcessGroupGuard {
    fn attach(child: &Child) -> Self {
        Self {
            pgid: child.id(),
            #[cfg(windows)]
            job: WindowsJobObject::attach(child),
        }
    }

    /// Release platform process-group resources (on Windows, drops the Job Object handle so
    /// `JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE` terminates any remaining detached descendants).
    fn close(self) {
        #[cfg(windows)]
        drop(self.job);
    }
}

#[cfg(windows)]
fn kill_windows_process_tree(pid: u32) {
    let _ = std::process::Command::new("taskkill")
        .args(["/F", "/T", "/PID", &pid.to_string()])
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status();
}

/// Tear down the entire process group / tree on timeout.
///
/// On Unix, sends `SIGTERM` to `-pgid`, waits up to `KILL_GRACE_MS` for all pipes to close
/// WITHOUT reaping the leader first (pinning `pgid` against PID reuse), then sends `SIGKILL`
/// to `-pgid` to guarantee even silent `SIGTERM`-ignoring grandchildren are terminated before
/// reaping the leader. On Windows, terminates the attached Win32 Job Object (or falls back to
/// `taskkill /F /T /PID <pid>` while `child` is still unreaped) before `child.kill()`.
fn terminate_process_group(
    child: &mut Child,
    guard: &ProcessGroupGuard,
    out_eof: &AtomicBool,
    err_eof: &AtomicBool,
) -> Option<std::process::ExitStatus> {
    #[cfg(unix)]
    {
        signal_process_group(guard.pgid, false);
        let grace = Instant::now() + Duration::from_millis(KILL_GRACE_MS);
        while Instant::now() < grace {
            if pipes_closed(out_eof, err_eof) {
                // Brief pause so cleanly-exiting descendants finish teardown, then SIGKILL
                // any silent surviving member while the unreaped leader still pins `pgid`.
                thread::sleep(Duration::from_millis(25));
                break;
            }
            thread::sleep(Duration::from_millis(15));
        }
        signal_process_group(guard.pgid, true);
        let _ = child.kill();
    }
    #[cfg(windows)]
    {
        let _ = (out_eof, err_eof);
        if let Some(ref job) = guard.job {
            job.terminate();
        } else {
            kill_windows_process_tree(guard.pgid);
        }
        let _ = child.kill();
    }
    let final_deadline = Instant::now() + Duration::from_millis(1_000);
    loop {
        match child.try_wait() {
            Ok(Some(st)) => return Some(st),
            Ok(None) if Instant::now() < final_deadline => thread::sleep(Duration::from_millis(15)),
            _ => return None,
        }
    }
}

/// If the leader shell exited normally while an orphaned grandchild still holds stdout/stderr
/// open in the same process group / job, clean up the lingering group after a brief drain window.
fn cleanup_lingering_group(guard: &ProcessGroupGuard, out_eof: &AtomicBool, err_eof: &AtomicBool) {
    let drain_deadline = Instant::now() + Duration::from_millis(150);
    while !pipes_closed(out_eof, err_eof) && Instant::now() < drain_deadline {
        thread::sleep(Duration::from_millis(10));
    }
    if pipes_closed(out_eof, err_eof) {
        return;
    }
    #[cfg(unix)]
    {
        signal_process_group(guard.pgid, false);
        let grace = Instant::now() + Duration::from_millis(250);
        while !pipes_closed(out_eof, err_eof) && Instant::now() < grace {
            thread::sleep(Duration::from_millis(10));
        }
        if !pipes_closed(out_eof, err_eof) {
            signal_process_group(guard.pgid, true);
        }
    }
    #[cfg(windows)]
    {
        // Terminate the attached Win32 Job Object (safe after `cmd.exe` has already been reaped
        // by `try_wait()`, with zero PID-reuse hazard). Never invoke `taskkill /PID` against an
        // already-reaped PID if Job Object attachment was unavailable.
        if let Some(ref job) = guard.job {
            job.terminate();
        }
    }
}

fn test_runner_started_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?m)(?:^|\n)(?:not ok \d+|ok \d+|#\s*(?:tests|pass|fail)\s+\d+|===+\s+test session starts\s+===+|collected \d+ items?|(?:ok|FAIL)\s+\S+\s+[\d.]+s|test result:\s+(?:ok|FAILED)\.|Test (?:Files|Suites:)\s+\d+)").expect("re")
    })
}

fn missing_runner_line_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r#"(?i)^(?:(?:[^\n:]*python[^\n:]*:\s*)?No module named ['"]?(?:pytest|unittest)['"]?|(?:\/[\w/.-]*sh|bash|zsh|dash|ash|ksh|fish|sh):\s*(?:line\s+\d+:\s*|\d+:\s*)?[^:\n]+:\s*(?:command )?not found\b|'[^']+'\s+is not recognized as an internal or external command\b|exec:\s*"[^"]+":\s*executable file not found in \$PATH\b|error:\s*Failed to spawn:\s*`[^`]+`)"#).expect("re")
    })
}

fn separator_line_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[=\-*_~#\s]+$").expect("re"))
}

fn warning_line_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)^(?:[A-Za-z0-9_.-]*Warning:|\[?WARN(?:ING)?\]?[:\s]|WARNING\b|DeprecationWarning:|UserWarning:|RuntimeWarning:|FutureWarning:|Pytest[A-Za-z]*Warning:)").expect("re")
    })
}

fn canonical_summary_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)(?:^=+\s+.*\b\d+\s+(?:passed|failed|error(?:s)?|skipped)\b.*=+$|\b\d+\s+(?:passed|failed|passing|failing|errors?|skipped)\b|^#\s*(?:tests|pass|fail)\s+\d+\b|^test result:\s+(?:ok|FAILED)\.|^(?:ok|FAIL)\s+\S+(?:\s+[\d.]+s|\s+\[)|^(?:Test Files|Tests|Test Suites:)\s+\d+|\b\d+\s+examples?,\s+\d+\s+failures?\b|\bTests run:\s*\d+,\s*Failures:\s*\d+)").expect("re")
    })
}

pub fn has_missing_runner_output(stderr: &str, stdout: &str) -> bool {
    if test_runner_started_re().is_match(stdout) {
        return false;
    }
    let target = if !stderr.trim().is_empty() {
        stderr
    } else {
        stdout
    };
    target
        .lines()
        .map(str::trim)
        .any(|line| !line.is_empty() && missing_runner_line_re().is_match(line))
}

pub fn summarize_output(
    stdout: &str,
    stderr: &str,
    setup_error: &str,
    timed_out: bool,
    secrets: &[String],
) -> String {
    let combined: Vec<&str> = stdout
        .lines()
        .chain(stderr.lines())
        .map(str::trim)
        .filter(|l| !l.is_empty() && !separator_line_re().is_match(l))
        .collect();
    let non_warn: Vec<&str> = combined
        .iter()
        .copied()
        .filter(|l| !warning_line_re().is_match(l))
        .collect();
    if let Some(line) = non_warn
        .iter()
        .rev()
        .find(|l| canonical_summary_re().is_match(l))
    {
        return cause_text(line, secrets);
    }
    if let Some(last) = non_warn.last().or_else(|| combined.last()) {
        return cause_text(last, secrets);
    }
    let fallback = if !setup_error.is_empty() {
        setup_error
    } else if timed_out {
        "command timed out"
    } else {
        ""
    };
    cause_text(fallback, secrets)
}

fn collect_tail_lines(stdout: &str, stderr: &str, secrets: &[String]) -> Vec<String> {
    let mut lines: Vec<String> = stdout
        .lines()
        .chain(stderr.lines())
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(|l| cause_text(&l.chars().take(500).collect::<String>(), secrets))
        .collect();
    if lines.len() > TAIL_REPORT_LINES {
        lines.drain(..lines.len() - TAIL_REPORT_LINES);
    }
    lines
}

pub fn format_tail_snippet(tail_lines: &[String]) -> String {
    if tail_lines.is_empty() {
        return "(no output captured)".to_string();
    }
    let start = tail_lines.len().saturating_sub(5);
    tail_lines[start..].join(" | ")
}

/// Execute `command` in an isolated process group with an explicit wall-clock timeout,
/// secret redaction, and exact exit `126`/`127` + signal (`128+N`) classification.
pub fn exec_shell(
    command: &str,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    cfg: &ExecConfig,
) -> CommandResult {
    exec_shell_with_label(command, cwd, env, cfg, "command")
}

pub(crate) fn exec_shell_with_label(
    command: &str,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    cfg: &ExecConfig,
    label: &'static str,
) -> CommandResult {
    let started = Instant::now();
    let secrets = known_secret_values(env, &[]);
    let eff_env = if cfg.pre_scrubbed {
        env.clone()
    } else {
        scrub_child_env(env)
    };

    #[cfg(unix)]
    if let Some(sig) = pdd_infra::subprocess::termination::pending() {
        let name = signal_name_for_number(sig);
        return CommandResult {
            ok: false,
            exit_code: None,
            signal: Some(name.clone()),
            timed_out: false,
            signal_terminated: true,
            missing_runner: false,
            duration_ms: 0,
            stdout: String::new(),
            stderr: String::new(),
            summary: format!("Interrupted by {name}"),
            setup_error: String::new(),
            tail_lines: Vec::new(),
        };
    }
    let mut child = match spawn_shell(command, cwd, &eff_env) {
        Ok(c) => c,
        Err(err) => {
            let setup_error = cause_text(&err.to_string(), &secrets);
            return CommandResult {
                ok: false,
                exit_code: None,
                signal: None,
                timed_out: false,
                signal_terminated: false,
                missing_runner: true,
                duration_ms: started.elapsed().as_millis() as u64,
                stdout: String::new(),
                stderr: String::new(),
                summary: setup_error.clone(),
                setup_error,
                tail_lines: Vec::new(),
            };
        }
    };

    let guard = ProcessGroupGuard::attach(&child);
    let out_eof = Arc::new(AtomicBool::new(false));
    let err_eof = Arc::new(AtomicBool::new(false));
    let out_rx = child
        .stdout
        .take()
        .map(|r| read_bounded_stream(r, Arc::clone(&out_eof)));
    if out_rx.is_none() {
        out_eof.store(true, Ordering::Release);
    }
    let err_rx = child
        .stderr
        .take()
        .map(|r| read_bounded_stream(r, Arc::clone(&err_eof)));
    if err_rx.is_none() {
        err_eof.store(true, Ordering::Release);
    }
    let deadline = started + Duration::from_millis(cfg.timeout_ms);
    let mut next_progress = started + PROGRESS_INTERVAL;

    let mut timed_out = false;
    let status = loop {
        #[cfg(unix)]
        if pdd_infra::subprocess::termination::pending().is_some() {
            break terminate_process_group(&mut child, &guard, &out_eof, &err_eof);
        }
        match child.try_wait() {
            Ok(Some(st)) => break Some(st),
            Ok(None) => {
                let now = Instant::now();
                if now >= deadline {
                    timed_out = true;
                    break terminate_process_group(&mut child, &guard, &out_eof, &err_eof);
                }
                if now >= next_progress {
                    // Static step labels avoid exposing shell arguments or partial child output.
                    write_stderr_safe(&format!(
                        "pdd prove: {label} still running ({}s elapsed)\n",
                        (now - started).as_secs()
                    ));
                    next_progress = now + PROGRESS_INTERVAL;
                }
                let rem = deadline - now;
                thread::sleep(rem.min(Duration::from_millis(15)));
            }
            Err(_) => break None,
        }
    };

    if !timed_out {
        cleanup_lingering_group(&guard, &out_eof, &err_eof);
    }

    let recv_timeout = Duration::from_millis(if timed_out { 500 } else { 2_000 });
    let raw_stdout = out_rx
        .and_then(|rx| rx.recv_timeout(recv_timeout).ok())
        .unwrap_or_default();
    let raw_stderr = err_rx
        .and_then(|rx| rx.recv_timeout(recv_timeout).ok())
        .unwrap_or_default();
    // Explicitly close the guard after output capture so Windows Job Objects configured with
    // `JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE` terminate any remaining detached silent descendants.
    guard.close();

    let stdout = redact_secrets(&raw_stdout, &secrets);
    let stderr = redact_secrets(&raw_stderr, &secrets);
    let (exit_code, signal) = match status {
        Some(st) => (st.code(), exit_status_signal(&st)),
        None => (None, None),
    };

    #[cfg(unix)]
    let (exit_code, signal) = match pdd_infra::subprocess::termination::pending() {
        Some(sig) => (None, Some(signal_name_for_number(sig))),
        None => (exit_code, signal),
    };
    let ok = exit_code == Some(0) && signal.is_none() && !timed_out;
    let signal_terminated =
        !timed_out && (signal.is_some() || exit_code.is_some_and(|c| (129..=192).contains(&c)));
    let missing_runner = !ok
        && !timed_out
        && !signal_terminated
        && (matches!(exit_code, Some(126 | 127)) || has_missing_runner_output(&stderr, &stdout));

    let setup_error = if timed_out {
        String::new()
    } else if let Some(sig) = signal.as_deref() {
        format!("Process terminated by signal {sig}")
    } else if let Some(c) = exit_code.filter(|c| (129..=192).contains(c)) {
        format!(
            "Command terminated by {} (exit {c})",
            signal_name_for_number(c - 128)
        )
    } else if let Some(c) = exit_code.filter(|&c| c == 126 || c == 127) {
        format!("Command exited {c}")
    } else if missing_runner {
        summarize_output(&stdout, &stderr, "runner unavailable", false, &secrets)
    } else {
        String::new()
    };

    let summary = summarize_output(&stdout, &stderr, &setup_error, timed_out, &secrets);
    let tail_lines = collect_tail_lines(&stdout, &stderr, &secrets);

    CommandResult {
        ok,
        exit_code,
        signal,
        timed_out,
        signal_terminated,
        missing_runner,
        duration_ms: started.elapsed().as_millis() as u64,
        stdout,
        stderr,
        setup_error,
        summary,
        tail_lines,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::TempDir;

    fn base_env() -> BTreeMap<String, String> {
        std::env::vars().collect()
    }

    #[test]
    fn classifies_exit_126_and_127_as_missing_runner() {
        let dir = TempDir::new().unwrap();
        let env = base_env();
        let cfg = ExecConfig::with_timeout_ms(10_000, false);

        let r127 = exec_shell("definitely_missing_cmd_pdd_xyz_987", dir.path(), &env, &cfg);
        assert!(!r127.ok);
        assert_eq!(r127.exit_code, Some(127));
        assert!(r127.missing_runner);
        assert!(!r127.signal_terminated);

        let r126 = exec_shell("exit 126", dir.path(), &env, &cfg);
        assert!(!r126.ok);
        assert_eq!(r126.exit_code, Some(126));
        assert!(r126.missing_runner);
        assert!(!r126.signal_terminated);
    }

    #[test]
    fn classifies_shell_signal_128_plus_n_separately_from_missing_runner() {
        let dir = TempDir::new().unwrap();
        let env = base_env();
        let cfg = ExecConfig::with_timeout_ms(10_000, false);

        let r130 = exec_shell("exit 130", dir.path(), &env, &cfg);
        assert!(!r130.ok);
        assert!(r130.signal_terminated);
        assert!(!r130.missing_runner);
        assert_eq!(r130.signal_label(), "SIGINT (exit 130)");

        let r143 = exec_shell("exit 143", dir.path(), &env, &cfg);
        assert!(r143.signal_terminated);
        assert!(!r143.missing_runner);
        assert_eq!(r143.signal_label(), "SIGTERM (exit 143)");
    }

    #[test]
    fn enforces_wall_clock_timeout_and_kills_process_group() {
        let dir = TempDir::new().unwrap();
        let env = base_env();
        let cfg = ExecConfig::with_timeout_ms(200, false);
        let marker = dir.path().join("child_survived.txt");

        let cmd = format!("(sleep 5 && echo alive > '{}') & sleep 5", marker.display());
        let res = exec_shell(&cmd, dir.path(), &env, &cfg);
        assert!(!res.ok);
        assert!(res.timed_out);
        assert!(!res.signal_terminated);
        assert!(!res.missing_runner);
        assert!(
            res.duration_ms < 4_500,
            "teardown took {}ms",
            res.duration_ms
        );
        assert!(!marker.exists(), "background descendant should be killed");
    }

    #[cfg(unix)]
    #[test]
    fn timeout_kills_sigterm_ignoring_silent_grandchild_even_when_shell_exits_on_sigterm() {
        let dir = TempDir::new().unwrap();
        let env = base_env();
        let cfg = ExecConfig::with_timeout_ms(200, false);
        let marker = dir.path().join("silent_grandchild_survived.txt");

        // Grandchild ignores SIGTERM AND closes stdout/stderr so pipes close when shell dies
        // on SIGTERM. `terminate_process_group` must still SIGKILL `-pgid` before reaping.
        let cmd = format!(
            "(trap '' TERM; sleep 1; echo survived > '{}') >/dev/null 2>&1 & sleep 10",
            marker.display()
        );
        let res = exec_shell(&cmd, dir.path(), &env, &cfg);
        assert!(res.timed_out);
        thread::sleep(Duration::from_millis(1_200));
        assert!(
            !marker.exists(),
            "SIGTERM-ignoring silent grandchild must be killed by SIGKILL to -pgid"
        );
    }

    #[test]
    fn windows_job_object_struct_sizes_match_win32_abi() {
        assert_eq!(JOB_OBJECT_EXTENDED_LIMIT_INFORMATION_CLASS, 9);
        assert_eq!(JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE, 0x2000);
        assert_eq!(std::mem::size_of::<IoCounters>(), 48);
        if std::mem::size_of::<usize>() == 8 {
            assert_eq!(std::mem::size_of::<JobObjectBasicLimitInformation>(), 64);
            assert_eq!(
                std::mem::size_of::<JobObjectExtendedLimitInformation>(),
                144
            );
        } else if std::mem::size_of::<usize>() == 4 {
            assert_eq!(std::mem::size_of::<JobObjectBasicLimitInformation>(), 48);
            assert_eq!(
                std::mem::size_of::<JobObjectExtendedLimitInformation>(),
                112
            );
        }
    }

    #[test]
    fn redacts_secrets_from_stdout_stderr_and_summary() {
        let dir = TempDir::new().unwrap();
        let mut env = base_env();
        env.insert(
            "MY_API_TOKEN".to_string(),
            "super_secret_token_value_12345".to_string(),
        );
        let cfg = ExecConfig::with_timeout_ms(10_000, false);

        // Even if the command prints a secret literal matching an env token or GitHub PAT pattern,
        // stdout, stderr, and summary must scrub it.
        let res = exec_shell(
            "echo leaked super_secret_token_value_12345; echo ghp_abcdefghijklmnopqrstuvwxyz0123456789 >&2; exit 1",
            dir.path(),
            &env,
            &cfg,
        );
        assert!(!res.ok);
        assert!(!res.stdout.contains("super_secret_token_value_12345"));
        assert!(!res
            .stderr
            .contains("ghp_abcdefghijklmnopqrstuvwxyz0123456789"));
        assert!(!res.summary.contains("super_secret_token_value_12345"));
    }
}

//! Streaming shell runner with idle/repeat-loop stuck detection and honest
//! missing-runner classification (PR #3750).

use pdd_infra::redact::{cause_text, scrub_child_env};
use pdd_infra::subprocess::{signal_process_group, spawn_shell_isolated};
use regex::Regex;
use std::collections::{BTreeMap, VecDeque};
use std::io::Read;
use std::path::Path;
use std::sync::mpsc::{self, RecvTimeoutError};
use std::sync::OnceLock;
use std::thread;
use std::time::{Duration, Instant};

pub const DEFAULT_IDLE_WINDOW_MS: u64 = 5 * 60_000;
pub const DEFAULT_REPEAT_LOOP_THRESHOLD: usize = 50;
pub const DEFAULT_OFFLINE_REPEAT_FLOOR: usize = 200;
pub const MAX_CAPTURE_BYTES: usize = 16 * 1024 * 1024;
pub const TAIL_CAPTURE_BYTES: usize = 2 * 1024 * 1024;
pub const STUCK_CHECK_TAIL_LINES: usize = 50;
pub const FROZEN_TAIL_REPORT_LINES: usize = 15;
pub const KILL_GRACE_MS: u64 = 2000;

fn setup_failure_line_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)^(?:(?:Error:\s*Cannot find module\b|Error \[ERR_MODULE_NOT_FOUND\]|ERR_MODULE_NOT_FOUND\b|Cannot find package\b|ModuleNotFoundError:|ImportError:|No module named\b|SyntaxError:|FileNotFoundError:|Error:\s*ENOENT\b|ENOENT:|ERROR collecting\b|command not found\b|not recognized as an internal\b|cannot find package\b|no Go files\b|error\[E\d+\]:|failed to compile\b)|.*\[build failed\])").expect("re")
    })
}

fn test_runner_execution_re() -> &'static Regex {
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

fn diag_prefix_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^\s*(?:#\s*|E\s+)?").expect("re"))
}

fn targetable_error_class_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)^(SyntaxError|ImportError|FileNotFoundError):").expect("re"))
}

fn separator_line_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[=\-*_~#\s]+$").expect("re"))
}

fn warning_line_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)^(?:[A-Za-z0-9_.-]*Warning:|\[?WARN(?:ING)?\]?[:\s]|WARNING\b|DeprecationWarning:|PendingDeprecationWarning:|UserWarning:|RuntimeWarning:|ResourceWarning:|FutureWarning:|Pytest[A-Za-z]*Warning:)|\b(?:Pytest[A-Za-z]*Warning|DeprecationWarning|PendingDeprecationWarning|UserWarning|ResourceWarning|FutureWarning|RuntimeWarning):").expect("re")
    })
}

fn canonical_summary_line_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)(?:^=+\s+.*\b\d+\s+(?:passed|failed|error(?:s)?|skipped|xfailed|xpassed|deselected|warnings?)\b.*=+$|\b\d+\s+(?:passed|failed|passing|failing|errors?|skipped)\b|^#\s*(?:tests|pass|fail)\s+\d+\b|^test result:\s+(?:ok|FAILED)\.|^(?:ok|FAIL)\s+\S+(?:\s+[\d.]+s|\s+\[)|^(?:Test Files|Tests|Test Suites:)\s+\d+|\b\d+\s+examples?,\s+\d+\s+failures?\b|\bTests run:\s*\d+,\s*Failures:\s*\d+|\b\d+%\s+tests passed,\s+\d+\s+tests failed out of\s+\d+|\bExecuted\s+\d+\s+tests?,\s+with\s+\d+\s+failures?\b)").expect("re")
    })
}

fn generic_summary_line_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?:\b(?:tests?\s+\d+|fail\s+\d+|pass\s+\d+|test result:)|\bFAILED\b|\bERROR\b|^(?:ok|FAIL)\s+\S+)").expect("re")
    })
}

fn timestamp_prefix_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"^(?:\[?\d{4}-\d{2}-\d{2}[T ]\d{2}:\d{2}:\d{2}(?:\.\d+)?Z?\]?\s*|\[\d{2}:\d{2}:\d{2}(?:\.\d+)?\]\s*|\d{2}:\d{2}:\d{2}(?:\.\d+)?\s+)").expect("re")
    })
}

fn dots_or_spinner_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[.\s|/\\-]+$").expect("re"))
}

#[derive(Debug, Clone)]
pub struct SetupFailureInfo {
    normalized_line: String,
    error_class: Option<String>,
}

impl SetupFailureInfo {
    pub fn normalized_line(&self) -> &str {
        &self.normalized_line
    }

    pub fn error_class(&self) -> Option<&str> {
        self.error_class.as_deref()
    }
}

pub fn find_setup_failure_line(stderr: &str, stdout: &str) -> Option<SetupFailureInfo> {
    for stream in [stderr, stdout] {
        for raw_line in stream.lines() {
            let normalized_line = diag_prefix_re().replace(raw_line, "").trim().to_string();
            if normalized_line.is_empty() {
                continue;
            }
            if setup_failure_line_re().is_match(&normalized_line) {
                let error_class = targetable_error_class_re()
                    .captures(&normalized_line)
                    .map(|c| c[1].to_string());
                return Some(SetupFailureInfo {
                    normalized_line,
                    error_class,
                });
            }
        }
    }
    None
}

pub fn has_missing_runner_output(stderr: &str, stdout: &str) -> bool {
    if test_runner_execution_re().is_match(stdout) {
        return false;
    }
    let target = if !stderr.trim().is_empty() {
        stderr
    } else {
        stdout
    };
    for raw_line in target.lines() {
        let line = raw_line.trim();
        if !line.is_empty() && missing_runner_line_re().is_match(line) {
            return true;
        }
    }
    false
}

pub fn summarize_test_output(
    stdout: &str,
    stderr: &str,
    setup_error: &str,
    timed_out: bool,
    stuck_reason: &str,
) -> String {
    let combined: Vec<&str> = stdout
        .lines()
        .chain(stderr.lines())
        .map(str::trim)
        .filter(|l| !l.is_empty() && !separator_line_re().is_match(l))
        .collect();
    let non_warning: Vec<&str> = combined
        .iter()
        .copied()
        .filter(|l| !warning_line_re().is_match(l))
        .collect();
    for line in non_warning.iter().rev() {
        if canonical_summary_line_re().is_match(line) {
            return cause_text(line, &[]);
        }
    }
    for line in non_warning.iter().rev() {
        if generic_summary_line_re().is_match(line) {
            return cause_text(line, &[]);
        }
    }
    if let Some(last) = non_warning.last() {
        return cause_text(last, &[]);
    }
    if let Some(last) = combined.last() {
        return cause_text(last, &[]);
    }
    let fallback = if !stuck_reason.is_empty() {
        stuck_reason
    } else if !setup_error.is_empty() {
        setup_error
    } else if timed_out {
        "command timed out"
    } else {
        ""
    };
    cause_text(fallback, &[])
}

pub fn normalize_progress_line(line: &str) -> String {
    let trimmed = line.trim();
    if trimmed.len() < 4
        || separator_line_re().is_match(trimmed)
        || dots_or_spinner_re().is_match(trimmed)
    {
        return String::new();
    }
    timestamp_prefix_re()
        .replace(trimmed, "")
        .trim()
        .to_string()
}

pub fn format_duration_brief(ms: u64) -> String {
    let total_sec = (ms + 500) / 1000;
    if total_sec < 60 {
        return format!("{total_sec}s");
    }
    let mins = total_sec / 60;
    let secs = total_sec % 60;
    if secs > 0 {
        format!("{mins}m {secs}s")
    } else {
        format!("{mins}m")
    }
}

pub fn format_frozen_tail(frozen_tail: &[String]) -> String {
    if frozen_tail.is_empty() {
        return "(no output captured)".to_string();
    }
    let start = frozen_tail.len().saturating_sub(5);
    cause_text(&frozen_tail[start..].join(" | "), &[])
}

#[derive(Debug, Clone)]
pub struct StuckWatchConfig {
    timeout_ms: Option<u64>,
    idle_timeout_ms: u64,
    repeat_loop_threshold: usize,
    explicit_repeat_threshold: bool,
    pre_scrubbed: bool,
}

impl Default for StuckWatchConfig {
    fn default() -> Self {
        Self {
            timeout_ms: None,
            idle_timeout_ms: DEFAULT_IDLE_WINDOW_MS,
            repeat_loop_threshold: DEFAULT_REPEAT_LOOP_THRESHOLD,
            explicit_repeat_threshold: false,
            pre_scrubbed: false,
        }
    }
}

impl StuckWatchConfig {
    pub fn new(
        timeout_ms: Option<u64>,
        idle_timeout_ms: Option<u64>,
        repeat_loop_threshold: Option<usize>,
        pre_scrubbed: bool,
    ) -> Self {
        let idle = idle_timeout_ms
            .filter(|&v| v > 0)
            .unwrap_or(DEFAULT_IDLE_WINDOW_MS)
            .max(25);
        let explicit_repeat = repeat_loop_threshold.is_some();
        let repeat = repeat_loop_threshold
            .filter(|&v| v > 0)
            .unwrap_or(DEFAULT_REPEAT_LOOP_THRESHOLD)
            .max(2);
        Self {
            timeout_ms: timeout_ms.filter(|&v| v > 0),
            idle_timeout_ms: idle,
            repeat_loop_threshold: repeat,
            explicit_repeat_threshold: explicit_repeat,
            pre_scrubbed,
        }
    }
}

#[derive(Debug, Clone)]
pub struct WatchedShellPhase {
    ok: bool,
    exit_code: Option<i32>,
    signal: Option<String>,
    timed_out: bool,
    stuck: bool,
    stuck_reason: String,
    stuck_trigger: Option<String>,
    stuck_source: Option<String>,
    frozen_tail: Vec<String>,
    duration_ms: u64,
    stdout: String,
    stderr: String,
    setup_error: String,
    setup_failure: Option<SetupFailureInfo>,
    hard_setup_failure: bool,
    missing_runner_failure: bool,
    expected_found: bool,
    summary: String,
}

impl WatchedShellPhase {
    pub fn ok(&self) -> bool {
        self.ok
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
    pub fn stuck(&self) -> bool {
        self.stuck
    }
    pub fn stuck_reason(&self) -> &str {
        &self.stuck_reason
    }
    pub fn stuck_trigger(&self) -> Option<&str> {
        self.stuck_trigger.as_deref()
    }
    pub fn stuck_source(&self) -> Option<&str> {
        self.stuck_source.as_deref()
    }
    pub fn frozen_tail(&self) -> &[String] {
        &self.frozen_tail
    }
    pub fn duration_ms(&self) -> u64 {
        self.duration_ms
    }
    pub fn stdout(&self) -> &str {
        &self.stdout
    }
    pub fn stderr(&self) -> &str {
        &self.stderr
    }
    pub fn setup_error(&self) -> &str {
        &self.setup_error
    }
    pub fn setup_failure(&self) -> Option<&SetupFailureInfo> {
        self.setup_failure.as_ref()
    }
    pub fn hard_setup_failure(&self) -> bool {
        self.hard_setup_failure
    }
    pub fn missing_runner_failure(&self) -> bool {
        self.missing_runner_failure
    }
    pub fn expected_found(&self) -> bool {
        self.expected_found
    }
    pub fn set_expected_found(&mut self, found: bool) {
        self.expected_found = found;
    }
    pub fn clear_setup_error(&mut self) {
        self.setup_error.clear();
    }
    pub fn summary(&self) -> &str {
        &self.summary
    }
}

enum StreamChunk {
    Stdout(Vec<u8>),
    Stderr(Vec<u8>),
    Eof,
}

fn append_bounded(buf: &mut String, chunk: &str) {
    buf.push_str(chunk);
    if buf.len() > MAX_CAPTURE_BYTES {
        let mut cut = buf.len() - TAIL_CAPTURE_BYTES;
        while !buf.is_char_boundary(cut) && cut < buf.len() {
            cut += 1;
        }
        buf.drain(..cut);
    }
}

fn truncate_chars(text: &str, max_chars: usize) -> String {
    text.chars().take(max_chars).collect()
}

fn collect_tail_lines(
    recent_lines: &VecDeque<String>,
    stdout_carry: &str,
    stderr_carry: &str,
    max_lines: usize,
) -> Vec<String> {
    let mut merged: Vec<String> = recent_lines.iter().cloned().collect();
    for carry in [stdout_carry, stderr_carry] {
        let t = carry.trim();
        if !t.is_empty() {
            merged.push(truncate_chars(t, 500));
        }
    }
    if merged.len() > max_lines {
        merged.drain(..merged.len() - max_lines);
    }
    merged
}

struct StreamTracker {
    stdout: String,
    stderr: String,
    stdout_carry: String,
    stderr_carry: String,
    recent_lines: VecDeque<String>,
    last_activity_at: Instant,
    last_norm_line: String,
    repeat_count: usize,
}

impl StreamTracker {
    fn new(now: Instant) -> Self {
        Self {
            stdout: String::new(),
            stderr: String::new(),
            stdout_carry: String::new(),
            stderr_carry: String::new(),
            recent_lines: VecDeque::with_capacity(81),
            last_activity_at: now,
            last_norm_line: String::new(),
            repeat_count: 0,
        }
    }

    fn ingest(&mut self, is_stdout: bool, bytes: &[u8]) {
        let text = String::from_utf8_lossy(bytes);
        if text.is_empty() {
            return;
        }
        if is_stdout {
            append_bounded(&mut self.stdout, &text);
        } else {
            append_bounded(&mut self.stderr, &text);
        }
        let carry = if is_stdout {
            &mut self.stdout_carry
        } else {
            &mut self.stderr_carry
        };
        carry.push_str(&text);
        let mut parts: Vec<String> = carry.split('\n').map(String::from).collect();
        let next_carry = parts.pop().unwrap_or_default();
        *carry = next_carry;

        if parts.is_empty() {
            // Inline progress (e.g. pytest dots without trailing newline) counts as activity.
            self.last_activity_at = Instant::now();
            return;
        }
        for raw in parts {
            let trimmed = raw.trim_end_matches('\r').trim();
            if trimmed.is_empty() {
                continue;
            }
            self.recent_lines.push_back(truncate_chars(trimmed, 500));
            if self.recent_lines.len() > 80 {
                self.recent_lines.pop_front();
            }
            let norm = normalize_progress_line(trimmed);
            if !norm.is_empty() {
                if norm == self.last_norm_line {
                    self.repeat_count += 1;
                } else {
                    self.last_norm_line = norm;
                    self.repeat_count = 1;
                    self.last_activity_at = Instant::now();
                }
            } else {
                self.last_activity_at = Instant::now();
            }
        }
    }

    fn repeat_count(&self) -> usize {
        self.repeat_count
    }

    fn idle_ms(&self) -> u64 {
        self.last_activity_at.elapsed().as_millis() as u64
    }

    fn frozen_tail(&self, max_lines: usize) -> Vec<String> {
        collect_tail_lines(
            &self.recent_lines,
            &self.stdout_carry,
            &self.stderr_carry,
            max_lines,
        )
    }

    fn into_streams(self) -> (String, String) {
        (self.stdout, self.stderr)
    }
}

fn spawn_pipe_reader<R: Read + Send + 'static>(
    mut reader: R,
    is_stdout: bool,
    tx: mpsc::Sender<StreamChunk>,
) {
    thread::spawn(move || {
        let mut buf = [0u8; 4096];
        loop {
            match reader.read(&mut buf) {
                Ok(0) => break,
                Ok(n) => {
                    let msg = if is_stdout {
                        StreamChunk::Stdout(buf[..n].to_vec())
                    } else {
                        StreamChunk::Stderr(buf[..n].to_vec())
                    };
                    if tx.send(msg).is_err() {
                        break;
                    }
                }
                Err(_) => break,
            }
        }
        let _ = tx.send(StreamChunk::Eof);
    });
}

fn terminate_child_group(child: &mut std::process::Child) -> Option<std::process::ExitStatus> {
    let pid = child.id();
    signal_process_group(pid, false);
    let grace_deadline = Instant::now() + Duration::from_millis(KILL_GRACE_MS);
    loop {
        match child.try_wait() {
            Ok(Some(st)) => return Some(st),
            Ok(None) if Instant::now() < grace_deadline => {
                thread::sleep(Duration::from_millis(20));
            }
            _ => break,
        }
    }
    signal_process_group(pid, true);
    let _ = child.kill();
    let final_deadline = Instant::now() + Duration::from_millis(1000);
    loop {
        match child.try_wait() {
            Ok(Some(st)) => return Some(st),
            Ok(None) if Instant::now() < final_deadline => {
                thread::sleep(Duration::from_millis(20));
            }
            _ => return None,
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn build_watched_result(
    stdout: String,
    stderr: String,
    exit_code: Option<i32>,
    signal: Option<String>,
    proc_error: Option<String>,
    timed_out: bool,
    stuck: bool,
    stuck_reason: String,
    stuck_trigger: Option<String>,
    stuck_source: Option<String>,
    frozen_tail: Vec<String>,
    duration_ms: u64,
) -> WatchedShellPhase {
    let ok =
        exit_code == Some(0) && proc_error.is_none() && signal.is_none() && !timed_out && !stuck;
    let hard_setup_failure = (proc_error.is_some() && !timed_out && !stuck)
        || (signal.is_some() && !timed_out && !stuck)
        || exit_code.is_some_and(|c| (129..=192).contains(&c) || c == 126 || c == 127);
    let missing_runner_failure = !ok
        && !timed_out
        && !stuck
        && (hard_setup_failure || has_missing_runner_output(&stderr, &stdout));
    let setup_failure = if exit_code != Some(0) && !hard_setup_failure && !timed_out && !stuck {
        find_setup_failure_line(&stderr, &stdout)
    } else {
        None
    };
    let setup_error = if let Some(err) = proc_error.as_deref().filter(|_| !timed_out && !stuck) {
        cause_text(err, &[])
    } else if let Some(sig) = signal.as_deref().filter(|_| !timed_out && !stuck) {
        format!("Process terminated by signal {sig}")
    } else if let Some(c) = exit_code.filter(|c| (129..=192).contains(c)) {
        format!("Command terminated by signal (exit {c})")
    } else if let Some(c) = exit_code.filter(|&c| c == 126 || c == 127) {
        format!("Command exited {c}")
    } else if let Some(ref sf) = setup_failure {
        cause_text(&sf.normalized_line, &[])
    } else {
        String::new()
    };
    let summary = summarize_test_output(&stdout, &stderr, &setup_error, timed_out, &stuck_reason);
    WatchedShellPhase {
        ok,
        exit_code,
        signal,
        timed_out,
        stuck,
        stuck_reason,
        stuck_trigger,
        stuck_source,
        frozen_tail,
        duration_ms,
        stdout,
        stderr,
        setup_error,
        setup_failure,
        hard_setup_failure,
        missing_runner_failure,
        expected_found: false,
        summary,
    }
}

/// Run a shell command with streaming stdout/stderr capture and either an explicit
/// hard wall-clock timeout or an offline idle + repeat-loop stuck watcher.
pub fn exec_shell_watched(
    command: &str,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    cfg: &StuckWatchConfig,
) -> WatchedShellPhase {
    let run_env = if cfg.pre_scrubbed {
        env.clone()
    } else {
        scrub_child_env(env)
    };
    let started = Instant::now();
    let mut child = match spawn_shell_isolated(command, cwd, &run_env) {
        Ok(c) => c,
        Err(err) => {
            return build_watched_result(
                String::new(),
                String::new(),
                None,
                None,
                Some(err.to_string()),
                false,
                false,
                String::new(),
                None,
                None,
                Vec::new(),
                started.elapsed().as_millis() as u64,
            );
        }
    };

    let (tx, rx) = mpsc::channel();
    let mut eofs_expected = 0usize;
    if let Some(out) = child.stdout.take() {
        eofs_expected += 1;
        spawn_pipe_reader(out, true, tx.clone());
    }
    if let Some(err) = child.stderr.take() {
        eofs_expected += 1;
        spawn_pipe_reader(err, false, tx.clone());
    }
    drop(tx);

    let mut tracker = StreamTracker::new(started);
    let offline_repeat_kill = if cfg.explicit_repeat_threshold {
        cfg.repeat_loop_threshold
    } else {
        cfg.repeat_loop_threshold.max(DEFAULT_OFFLINE_REPEAT_FLOOR)
    };

    let mut timed_out = false;
    let mut stuck = false;
    let mut stuck_reason = String::new();
    let mut stuck_trigger: Option<String> = None;
    let mut stuck_source: Option<String> = None;
    let status: Option<std::process::ExitStatus>;
    let mut eofs_seen = 0usize;

    loop {
        match rx.recv_timeout(Duration::from_millis(25)) {
            Ok(StreamChunk::Stdout(bytes)) => tracker.ingest(true, &bytes),
            Ok(StreamChunk::Stderr(bytes)) => tracker.ingest(false, &bytes),
            Ok(StreamChunk::Eof) => eofs_seen += 1,
            Err(RecvTimeoutError::Timeout) => {}
            Err(RecvTimeoutError::Disconnected) => eofs_seen = eofs_expected,
        }

        // Drain any immediately queued chunks before evaluating timers.
        while let Ok(chunk) = rx.try_recv() {
            match chunk {
                StreamChunk::Stdout(bytes) => tracker.ingest(true, &bytes),
                StreamChunk::Stderr(bytes) => tracker.ingest(false, &bytes),
                StreamChunk::Eof => eofs_seen += 1,
            }
        }

        if let Ok(Some(st)) = child.try_wait() {
            status = Some(st);
            let drain_until = Instant::now() + Duration::from_millis(250);
            while eofs_seen < eofs_expected && Instant::now() < drain_until {
                match rx.recv_timeout(Duration::from_millis(20)) {
                    Ok(StreamChunk::Stdout(bytes)) => tracker.ingest(true, &bytes),
                    Ok(StreamChunk::Stderr(bytes)) => tracker.ingest(false, &bytes),
                    Ok(StreamChunk::Eof) => eofs_seen += 1,
                    Err(RecvTimeoutError::Timeout) => continue,
                    Err(RecvTimeoutError::Disconnected) => break,
                }
            }
            break;
        }

        if let Some(limit_ms) = cfg.timeout_ms {
            if started.elapsed() >= Duration::from_millis(limit_ms) {
                timed_out = true;
                status = terminate_child_group(&mut child);
                break;
            }
        } else {
            if tracker.repeat_count() >= offline_repeat_kill {
                stuck = true;
                stuck_trigger = Some("repeat-loop".to_string());
                stuck_source = Some("offline-repeat".to_string());
                stuck_reason = format!(
                    "repeated identical output line {} times",
                    tracker.repeat_count()
                );
                status = terminate_child_group(&mut child);
                break;
            }
            let idle_ms = tracker.idle_ms();
            if idle_ms >= cfg.idle_timeout_ms {
                stuck = true;
                stuck_trigger = Some("idle".to_string());
                stuck_source = Some("offline-idle".to_string());
                stuck_reason = format!("no output for {}", format_duration_brief(idle_ms));
                status = terminate_child_group(&mut child);
                break;
            }
        }
    }

    let (exit_code, signal) = match status {
        Some(st) => (st.code(), exit_status_signal_name(&st)),
        None => (
            None,
            if timed_out || stuck {
                Some("SIGKILL".to_string())
            } else {
                None
            },
        ),
    };
    let frozen_tail = if timed_out || stuck {
        tracker.frozen_tail(FROZEN_TAIL_REPORT_LINES)
    } else {
        Vec::new()
    };
    let (stdout, stderr) = tracker.into_streams();

    build_watched_result(
        stdout,
        stderr,
        exit_code,
        signal,
        None,
        timed_out,
        stuck,
        stuck_reason,
        stuck_trigger,
        stuck_source,
        frozen_tail,
        started.elapsed().as_millis() as u64,
    )
}

fn exit_status_signal_name(status: &std::process::ExitStatus) -> Option<String> {
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        status.signal().map(|sig| match sig {
            1 => "SIGHUP".to_string(),
            2 => "SIGINT".to_string(),
            3 => "SIGQUIT".to_string(),
            9 => "SIGKILL".to_string(),
            15 => "SIGTERM".to_string(),
            other => format!("SIG{other}"),
        })
    }
    #[cfg(not(unix))]
    {
        let _ = status;
        None
    }
}

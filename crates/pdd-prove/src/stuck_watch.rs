//! Streaming shell runner with idle/repeat-loop stuck detection and honest
//! missing-runner classification (PR #3750).

use pdd_infra::redact::{cause_text, scrub_child_env};
use pdd_infra::subprocess::{signal_process_group, spawn_shell_isolated};
use regex::Regex;
use std::collections::{BTreeMap, HashMap, VecDeque};
use std::io::Read;
use std::path::Path;
use std::sync::mpsc::{self, RecvTimeoutError};
use std::sync::OnceLock;
use std::thread;
use std::time::{Duration, Instant};

pub const DEFAULT_IDLE_WINDOW_MS: u64 = 5 * 60_000;
/// A silent command whose process group keeps using CPU earns more idle windows,
/// up to this many in a row, before the offline watcher declares it stuck (#3972).
pub const MAX_CPU_ACTIVE_IDLE_WINDOWS: u64 = 6;
/// Minimum CPU share (percent of wall time since the last probe) that counts as activity.
const CPU_ACTIVE_MIN_PERCENT: u64 = 5;
/// Absolute floor for CPU activity, so process start-up noise does not count.
const CPU_ACTIVE_FLOOR_MS: u64 = 20;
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
    signal_terminated: bool,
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
    /// True when the command ended by a signal (or a shell `128 + N` exit) that
    /// pdd prove did not send itself, such as `SIGINT` (exit 130) or `SIGTERM` (exit 143).
    pub fn signal_terminated(&self) -> bool {
        self.signal_terminated
    }
    /// Human label for a signal termination, such as `SIGINT (exit 130)`.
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

    fn last_activity_at(&self) -> Instant {
        self.last_activity_at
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
    // A signal (or a shell `128 + N` exit) that pdd prove did not send is an
    // interruption, not a missing runner (#3972). It stays a hard failure so
    // `--expect` can never clear it, but it is never `[test-runner-unavailable]`.
    let signal_terminated = !timed_out
        && !stuck
        && proc_error.is_none()
        && (signal.is_some() || exit_code.is_some_and(|c| (129..=192).contains(&c)));
    let hard_setup_failure = (proc_error.is_some() && !timed_out && !stuck)
        || signal_terminated
        || exit_code.is_some_and(|c| (129..=192).contains(&c) || c == 126 || c == 127);
    let missing_runner_failure = !ok
        && !timed_out
        && !stuck
        && !signal_terminated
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
        signal_terminated,
        expected_found: false,
        summary,
    }
}

fn drain_queued(
    rx: &mpsc::Receiver<StreamChunk>,
    tracker: &mut StreamTracker,
    eofs_seen: &mut usize,
) {
    while let Ok(chunk) = rx.try_recv() {
        match chunk {
            StreamChunk::Stdout(bytes) => tracker.ingest(true, &bytes),
            StreamChunk::Stderr(bytes) => tracker.ingest(false, &bytes),
            StreamChunk::Eof => *eofs_seen += 1,
        }
    }
}

/// What changed while the CPU probe ran.
#[derive(Debug, PartialEq, Eq)]
enum PostProbe {
    /// The command already exited; report its real status.
    Exited,
    /// New stdout/stderr arrived; the command is not idle.
    NewOutput,
    StillQuiet,
}

/// Recheck the command after a CPU probe and before any stuck verdict (#3972).
fn recheck_after_probe(
    child: &mut std::process::Child,
    rx: &mpsc::Receiver<StreamChunk>,
    tracker: &mut StreamTracker,
    eofs_seen: &mut usize,
    activity_before_probe: Instant,
) -> PostProbe {
    drain_queued(rx, tracker, eofs_seen);
    if matches!(child.try_wait(), Ok(Some(_))) {
        return PostProbe::Exited;
    }
    if tracker.last_activity_at() > activity_before_probe {
        return PostProbe::NewOutput;
    }
    PostProbe::StillQuiet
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
    // The CPU probe only serves the offline idle watcher. An explicit --timeout
    // replaces that watcher, so it never samples CPU (and never runs `ps`).
    let mut cpu_probe = cfg
        .timeout_ms
        .is_none()
        .then(|| CpuActivityProbe::new(child.id()));
    let rebaseline_every = Duration::from_millis((cfg.idle_timeout_ms / 4).max(1));
    let cpu_sample_every = cpu_sample_interval(cfg.idle_timeout_ms);
    // Start of the current quiet window. CPU activity in the process group
    // moves it forward, the same way new output does (#3972).
    let mut quiet_anchor = started;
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
        drain_queued(&rx, &mut tracker, &mut eofs_seen);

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
            // Keep the CPU baseline near the start of any silence while output flows.
            if let Some(probe) = cpu_probe.as_mut() {
                if tracker.last_activity_at() > probe.baseline_at()
                    && probe.baseline_at().elapsed() >= rebaseline_every
                {
                    probe.rebaseline();
                }
            }
            let idle_ms = tracker.idle_ms();
            let quiet_ms = idle_ms.min(quiet_anchor.elapsed().as_millis() as u64);
            // Sample during silence too, so short-lived workers that start and
            // exit inside one idle window still count as CPU activity.
            if let Some(probe) = cpu_probe.as_mut() {
                if quiet_ms >= cpu_sample_every.as_millis() as u64
                    && quiet_ms < cfg.idle_timeout_ms
                    && probe.last_sample_at().elapsed() >= cpu_sample_every
                {
                    probe.sample();
                }
            }
            if quiet_ms >= cfg.idle_timeout_ms {
                let cpu_ceiling_ms = cfg
                    .idle_timeout_ms
                    .saturating_mul(MAX_CPU_ACTIVE_IDLE_WINDOWS);
                let activity_before_probe = tracker.last_activity_at();
                let cpu_active = cpu_probe
                    .as_mut()
                    .is_some_and(CpuActivityProbe::active_since_baseline);
                // The probe can take a while (`ps` on macOS). Do not kill a
                // command that exited or printed while it ran.
                match recheck_after_probe(
                    &mut child,
                    &rx,
                    &mut tracker,
                    &mut eofs_seen,
                    activity_before_probe,
                ) {
                    PostProbe::Exited | PostProbe::NewOutput => {
                        quiet_anchor = Instant::now();
                        continue;
                    }
                    PostProbe::StillQuiet => {}
                }
                if cpu_active && idle_ms < cpu_ceiling_ms {
                    // Quiet but busy (for example a runner that buffers output
                    // until the end): grant another idle window. The probe
                    // already moved its baseline to this sample.
                    quiet_anchor = Instant::now();
                    continue;
                }
                stuck = true;
                stuck_trigger = Some("idle".to_string());
                stuck_source = Some("offline-idle".to_string());
                stuck_reason = if cpu_active {
                    format!(
                        "no output for {} while still using CPU; pass --timeout MIN to allow longer silent runs",
                        format_duration_brief(idle_ms)
                    )
                } else {
                    format!(
                        "no output and no CPU activity for {}",
                        format_duration_brief(idle_ms)
                    )
                };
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

pub(crate) fn signal_name_for_number(sig: i32) -> String {
    match sig {
        1 => "SIGHUP".to_string(),
        2 => "SIGINT".to_string(),
        3 => "SIGQUIT".to_string(),
        6 => "SIGABRT".to_string(),
        9 => "SIGKILL".to_string(),
        11 => "SIGSEGV".to_string(),
        13 => "SIGPIPE".to_string(),
        15 => "SIGTERM".to_string(),
        other => format!("SIG{other}"),
    }
}

/// CPU time (ms) of one live process. `reaped_ms` is CPU of children it already
/// waited for (Linux `cutime + cstime`; 0 where `ps` cannot report it).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
struct ProcCpu {
    own_ms: u64,
    reaped_ms: u64,
}

/// Samples the CPU time used by a process group, so the offline idle watcher can
/// tell a quiet-but-busy runner from a hung one (#3972).
///
/// It keeps the last CPU time of each PID and sums only forward progress, so a
/// worker that exits (or a pool that rotates workers) never makes the group look
/// idle because the group total dropped. The watcher also samples on a short
/// cadence during silence, so a worker that starts and exits between the window
/// edges is still seen (on macOS `ps` cannot report reaped-child CPU).
struct CpuActivityProbe {
    pgid: u32,
    /// Start of the current measurement window.
    baseline_at: Instant,
    /// Last per-PID sample (`None` when it could not be read).
    last: Option<HashMap<u32, ProcCpu>>,
    last_sample_at: Instant,
    /// Positive CPU growth summed over all samples in the current window.
    accumulated_ms: u64,
    /// True once two consecutive samples in this window were readable.
    measured: bool,
}

impl CpuActivityProbe {
    fn new(pgid: u32) -> Self {
        Self::with_sample(pgid, process_group_cpu(pgid))
    }

    fn with_sample(pgid: u32, first: Option<HashMap<u32, ProcCpu>>) -> Self {
        let now = Instant::now();
        Self {
            pgid,
            baseline_at: now,
            last: first,
            last_sample_at: now,
            accumulated_ms: 0,
            measured: false,
        }
    }

    fn baseline_at(&self) -> Instant {
        self.baseline_at
    }

    fn last_sample_at(&self) -> Instant {
        self.last_sample_at
    }

    /// Start a new window from a fresh sample.
    fn rebaseline(&mut self) {
        let now = process_group_cpu(self.pgid);
        self.reset_window(now);
    }

    fn reset_window(&mut self, now: Option<HashMap<u32, ProcCpu>>) {
        self.baseline_at = Instant::now();
        self.last_sample_at = self.baseline_at;
        self.last = now;
        self.accumulated_ms = 0;
        self.measured = false;
    }

    /// Take an intermediate sample and add its forward progress to the window.
    fn sample(&mut self) {
        let now = process_group_cpu(self.pgid);
        self.observe(now);
    }

    fn observe(&mut self, now: Option<HashMap<u32, ProcCpu>>) {
        if let (Some(before), Some(after)) = (self.last.as_ref(), now.as_ref()) {
            self.accumulated_ms += cpu_progress_ms(before, after);
            self.measured = true;
        }
        self.last_sample_at = Instant::now();
        // A failed read keeps the last good sample, so the next good one still
        // measures progress across the gap.
        if now.is_some() {
            self.last = now;
        }
    }

    /// True when the group used a real share of CPU since the window start. A
    /// final sample is taken, then a new window starts from it. Fails closed (not
    /// active) when CPU time could never be read in this window.
    fn active_since_baseline(&mut self) -> bool {
        let now = process_group_cpu(self.pgid);
        self.finish_window(now)
    }

    fn finish_window(&mut self, now: Option<HashMap<u32, ProcCpu>>) -> bool {
        let wall_ms = self.baseline_at.elapsed().as_millis() as u64;
        self.observe(now);
        let (measured, used_ms) = (self.measured, self.accumulated_ms);
        let last = self.last.take();
        self.reset_window(last);
        if !measured {
            return false;
        }
        let needed = (wall_ms * CPU_ACTIVE_MIN_PERCENT / 100).max(CPU_ACTIVE_FLOOR_MS);
        used_ms >= needed
    }
}

/// How often the watcher samples group CPU during silence: every tenth of the
/// idle window, between 50ms and 10s.
fn cpu_sample_interval(idle_timeout_ms: u64) -> Duration {
    Duration::from_millis((idle_timeout_ms / 10).clamp(50, 10_000))
}

/// CPU used between two per-PID samples. Each surviving PID adds its positive
/// growth; a new PID adds all of its CPU (it started after the earlier sample, or
/// its PID was reused). A PID that exited adds nothing and subtracts nothing. A
/// child reaped by a surviving member shows up as growth in that member's
/// `reaped_ms`; the part already seen while the child was alive is removed so it
/// is not counted twice.
fn cpu_progress_ms(before: &HashMap<u32, ProcCpu>, after: &HashMap<u32, ProcCpu>) -> u64 {
    let mut own = 0u64;
    let mut reaped = 0u64;
    for (pid, now) in after {
        match before.get(pid) {
            Some(prev) => {
                own += now.own_ms.saturating_sub(prev.own_ms);
                reaped += now.reaped_ms.saturating_sub(prev.reaped_ms);
            }
            None => {
                own += now.own_ms;
                reaped += now.reaped_ms;
            }
        }
    }
    let gone_seen: u64 = before
        .iter()
        .filter(|(pid, _)| !after.contains_key(pid))
        .map(|(_, p)| p.own_ms + p.reaped_ms)
        .sum();
    own + reaped.saturating_sub(gone_seen)
}

/// Per-PID CPU time of the live members of process group `pgid`.
#[cfg(target_os = "linux")]
fn process_group_cpu(pgid: u32) -> Option<HashMap<u32, ProcCpu>> {
    // SAFETY: sysconf has no preconditions.
    let ticks = unsafe { libc::sysconf(libc::_SC_CLK_TCK) };
    let ticks = if ticks > 0 { ticks as u64 } else { 100 };
    let to_ms = |t: u64| t * 1000 / ticks;
    let mut procs = HashMap::new();
    for entry in std::fs::read_dir("/proc").ok()?.flatten() {
        let Some(pid) = entry
            .file_name()
            .to_str()
            .and_then(|n| n.parse::<u32>().ok())
        else {
            continue;
        };
        let Ok(stat) = std::fs::read_to_string(entry.path().join("stat")) else {
            continue;
        };
        let Some(rest) = stat.rfind(')').map(|i| &stat[i + 1..]) else {
            continue;
        };
        let fields: Vec<&str> = rest.split_whitespace().collect();
        // After the command name: state(0) ppid(1) pgrp(2) ... utime(11) stime(12) cutime(13) cstime(14).
        if fields.len() < 15 || fields[2].parse::<u32>().ok() != Some(pgid) {
            continue;
        }
        let num = |i: usize| fields[i].parse::<u64>().unwrap_or(0);
        procs.insert(
            pid,
            ProcCpu {
                own_ms: to_ms(num(11) + num(12)),
                reaped_ms: to_ms(num(13) + num(14)),
            },
        );
    }
    (!procs.is_empty()).then_some(procs)
}

/// Absolute path, so a `ps` earlier on the inherited PATH can never shadow it.
#[cfg(all(unix, not(target_os = "linux")))]
const PS_BIN: &str = "/bin/ps";
/// A hung `ps` is killed after this long, so it can never stall the watcher.
#[cfg(all(unix, not(target_os = "linux")))]
const PS_TIMEOUT: Duration = Duration::from_secs(2);

#[cfg(all(unix, not(target_os = "linux")))]
fn process_group_cpu(pgid: u32) -> Option<HashMap<u32, ProcCpu>> {
    let text = run_ps_bounded(&["-A", "-o", "pid=,pgid=,time="])?;
    let mut procs = HashMap::new();
    for line in text.lines() {
        let mut cols = line.split_whitespace();
        let (Some(pid), Some(group), Some(time)) = (cols.next(), cols.next(), cols.next()) else {
            continue;
        };
        if group.parse::<u32>().ok() != Some(pgid) {
            continue;
        }
        let Ok(pid) = pid.parse::<u32>() else {
            continue;
        };
        procs.insert(
            pid,
            ProcCpu {
                own_ms: parse_ps_cpu_time_ms(time).unwrap_or(0),
                reaped_ms: 0,
            },
        );
    }
    (!procs.is_empty()).then_some(procs)
}

/// Run `/bin/ps` with a hard deadline. Returns stdout on success, `None` on any
/// failure or timeout (the caller then fails closed).
#[cfg(all(unix, not(target_os = "linux")))]
fn run_ps_bounded(args: &[&str]) -> Option<String> {
    let mut child = std::process::Command::new(PS_BIN)
        .args(args)
        .env_clear()
        .env("LC_ALL", "C")
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::null())
        .spawn()
        .ok()?;
    // Read on a thread so a large process table cannot fill the pipe and block `ps`.
    let mut out = child.stdout.take()?;
    let (tx, rx) = mpsc::channel();
    thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = out.read_to_end(&mut buf);
        let _ = tx.send(buf);
    });
    let deadline = Instant::now() + PS_TIMEOUT;
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) if Instant::now() < deadline => thread::sleep(Duration::from_millis(10)),
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return None;
            }
        }
    };
    let buf = rx
        .recv_timeout(
            deadline.saturating_duration_since(Instant::now()) + Duration::from_millis(100),
        )
        .ok()?;
    status
        .success()
        .then(|| String::from_utf8_lossy(&buf).into_owned())
}

#[cfg(not(unix))]
fn process_group_cpu(_pgid: u32) -> Option<HashMap<u32, ProcCpu>> {
    None
}

/// Parse `ps` CPU time such as `0:01.23`, `12:03.45`, `1:02:03` or `2-01:02:03`.
#[cfg_attr(target_os = "linux", allow(dead_code))]
fn parse_ps_cpu_time_ms(raw: &str) -> Option<u64> {
    let (days, clock) = match raw.split_once('-') {
        Some((d, c)) => (d.parse::<u64>().ok()?, c),
        None => (0, raw),
    };
    let mut parts: Vec<&str> = clock.split(':').collect();
    let secs_part = parts.pop()?;
    let (whole, frac) = secs_part.split_once('.').unwrap_or((secs_part, ""));
    let mut ms = whole.parse::<u64>().ok()? * 1000;
    if !frac.is_empty() {
        let digits: String = frac.chars().take(3).collect();
        let scale = 10u64.pow(3 - digits.len() as u32);
        ms += digits.parse::<u64>().ok()? * scale;
    }
    let mut unit = 60_000u64;
    for p in parts.iter().rev() {
        ms += p.parse::<u64>().ok()? * unit;
        unit *= 60;
    }
    Some(ms + days * 86_400_000)
}

fn exit_status_signal_name(status: &std::process::ExitStatus) -> Option<String> {
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        status.signal().map(signal_name_for_number)
    }
    #[cfg(not(unix))]
    {
        let _ = status;
        None
    }
}

#[cfg(test)]
mod tests {
    use super::{
        cpu_progress_ms, cpu_sample_interval, parse_ps_cpu_time_ms, recheck_after_probe,
        CpuActivityProbe, PostProbe, ProcCpu, StreamChunk, StreamTracker,
    };
    use std::collections::HashMap;
    use std::sync::mpsc;
    use std::time::{Duration, Instant};

    fn sample(rows: &[(u32, u64, u64)]) -> HashMap<u32, ProcCpu> {
        rows.iter()
            .map(|&(pid, own_ms, reaped_ms)| (pid, ProcCpu { own_ms, reaped_ms }))
            .collect()
    }

    #[test]
    fn cpu_progress_ignores_exited_workers_and_counts_new_ones() {
        // Worker 11 (5s of CPU) exits; worker 12 starts and uses 300ms.
        let before = sample(&[(10, 100, 0), (11, 5_000, 0)]);
        let after = sample(&[(10, 150, 0), (12, 300, 0)]);
        assert_eq!(cpu_progress_ms(&before, &after), 350);
        // Everyone idle; a worker exits: no progress, never negative.
        let idle = sample(&[(10, 150, 0)]);
        assert_eq!(cpu_progress_ms(&after, &idle), 0);
    }

    #[test]
    fn cpu_progress_does_not_double_count_reaped_children() {
        // Child 11 had 900ms when sampled, used 100ms more, then was reaped by 10.
        let before = sample(&[(10, 100, 0), (11, 900, 0)]);
        let after = sample(&[(10, 100, 1_000)]);
        assert_eq!(cpu_progress_ms(&before, &after), 100);
    }

    #[test]
    fn parses_ps_cpu_time_formats() {
        assert_eq!(parse_ps_cpu_time_ms("0:01.23"), Some(1_230));
        assert_eq!(parse_ps_cpu_time_ms("12:03.45"), Some(723_450));
        assert_eq!(parse_ps_cpu_time_ms("1:02:03"), Some(3_723_000));
        assert_eq!(parse_ps_cpu_time_ms("2-01:02:03"), Some(176_523_000));
        assert_eq!(parse_ps_cpu_time_ms("00:00:05"), Some(5_000));
        assert_eq!(parse_ps_cpu_time_ms("garbage"), None);
    }

    #[test]
    fn probe_accumulates_rotating_workers_across_samples() {
        // Leader 10 stays idle. Worker 11 runs and exits, then worker 12 runs
        // and exits, all between the window edges. The edge samples alone show
        // no growth; the intermediate samples see both workers.
        let mut probe = CpuActivityProbe::with_sample(1, Some(sample(&[(10, 100, 0)])));
        probe.observe(Some(sample(&[(10, 100, 0), (11, 200, 0)])));
        probe.observe(Some(sample(&[(10, 100, 0), (12, 300, 0)])));
        assert!(probe.finish_window(Some(sample(&[(10, 100, 0)]))));

        // Same edges without intermediate samples: idle.
        let mut edges_only = CpuActivityProbe::with_sample(1, Some(sample(&[(10, 100, 0)])));
        assert!(!edges_only.finish_window(Some(sample(&[(10, 100, 0)]))));
    }

    #[test]
    fn probe_window_resets_and_fails_closed() {
        let mut probe = CpuActivityProbe::with_sample(1, Some(sample(&[(10, 0, 0)])));
        probe.observe(Some(sample(&[(10, 500, 0)])));
        assert!(probe.finish_window(Some(sample(&[(10, 500, 0)]))));
        // The next window starts empty: no growth means not active.
        assert!(!probe.finish_window(Some(sample(&[(10, 500, 0)]))));
        // A failed read in the middle keeps the last good sample.
        probe.observe(None);
        assert!(probe.finish_window(Some(sample(&[(10, 900, 0)]))));
        // Never readable: fails closed.
        let mut blind = CpuActivityProbe::with_sample(1, None);
        blind.observe(None);
        assert!(!blind.finish_window(None));
    }

    #[test]
    fn cpu_sample_interval_is_bounded() {
        assert_eq!(cpu_sample_interval(100), Duration::from_millis(50));
        assert_eq!(cpu_sample_interval(2_000), Duration::from_millis(200));
        assert_eq!(cpu_sample_interval(5 * 60_000), Duration::from_secs(10));
    }

    #[cfg(unix)]
    #[test]
    fn recheck_after_probe_sees_exit_and_new_output() {
        let before = Instant::now();
        let mut tracker = StreamTracker::new(before);
        let mut eofs = 0usize;

        // Output that arrived during the probe spares the command.
        let mut live = std::process::Command::new("sleep")
            .arg("5")
            .spawn()
            .unwrap();
        let (tx, rx) = mpsc::channel();
        std::thread::sleep(Duration::from_millis(5));
        tx.send(StreamChunk::Stdout(b"progress\n".to_vec()))
            .unwrap();
        assert_eq!(
            recheck_after_probe(&mut live, &rx, &mut tracker, &mut eofs, before),
            PostProbe::NewOutput
        );
        // Nothing new: still quiet.
        let after = tracker.last_activity_at();
        assert_eq!(
            recheck_after_probe(&mut live, &rx, &mut tracker, &mut eofs, after),
            PostProbe::StillQuiet
        );
        let _ = live.kill();
        let _ = live.wait();

        // A command that exited during the probe is never marked stuck.
        let mut done = std::process::Command::new("true").spawn().unwrap();
        std::thread::sleep(Duration::from_millis(300));
        assert_eq!(
            recheck_after_probe(&mut done, &rx, &mut tracker, &mut eofs, after),
            PostProbe::Exited
        );
    }
}

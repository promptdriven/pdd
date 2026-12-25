// Prompt: prompts/cli/codex-limits.prompt.md

//! Codex 5-hour and weekly rate-limit parsing and bounded stdio JSON-RPC app-server reader
//! matching `src/codex-limits.mjs`.

use crate::core::types::iso_from_epoch_ms;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::io::{Read, Write};
#[cfg(unix)]
use std::os::unix::io::AsRawFd;
#[cfg(unix)]
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

const MAX_STDIO_BYTES: usize = 1024 * 1024;
const MAX_RESET_SECS: f64 = 8.64e12;

#[derive(Debug, Clone, PartialEq)]
pub struct CodexLimitsResult {
    state: String,
    reset_at: Option<i64>,
    used_percent: Option<f64>,
}

impl CodexLimitsResult {
    pub fn unknown() -> Self {
        Self {
            state: "unknown".to_string(),
            reset_at: None,
            used_percent: None,
        }
    }

    pub fn state(&self) -> &str {
        &self.state
    }

    pub fn reset_at(&self) -> Option<i64> {
        self.reset_at
    }

    pub fn used_percent(&self) -> Option<f64> {
        self.used_percent
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct CodexUsageWindows {
    state: String,
    reset_at: Option<i64>,
    used_percent: Option<f64>,
    five_hour_used_percent: Option<f64>,
    five_hour_reset_at: Option<String>,
    weekly_used_percent: Option<f64>,
    weekly_reset_at: Option<String>,
    limit_reached: bool,
}

impl CodexUsageWindows {
    pub fn unknown() -> Self {
        Self {
            state: "unknown".to_string(),
            reset_at: None,
            used_percent: None,
            five_hour_used_percent: None,
            five_hour_reset_at: None,
            weekly_used_percent: None,
            weekly_reset_at: None,
            limit_reached: false,
        }
    }

    pub fn state(&self) -> &str {
        &self.state
    }

    pub fn reset_at(&self) -> Option<i64> {
        self.reset_at
    }

    pub fn used_percent(&self) -> Option<f64> {
        self.used_percent
    }

    pub fn five_hour_used_percent(&self) -> Option<f64> {
        self.five_hour_used_percent
    }

    pub fn five_hour_reset_at(&self) -> Option<&str> {
        self.five_hour_reset_at.as_deref()
    }

    pub fn weekly_used_percent(&self) -> Option<f64> {
        self.weekly_used_percent
    }

    pub fn weekly_reset_at(&self) -> Option<&str> {
        self.weekly_reset_at.as_deref()
    }

    pub fn limit_reached(&self) -> bool {
        self.limit_reached
    }

    pub fn to_json_value(&self) -> Value {
        json!({
            "state": self.state,
            "resetAt": self.reset_at,
            "usedPercent": self.used_percent,
            "five_hour_used_percent": self.five_hour_used_percent,
            "five_hour_reset_at": self.five_hour_reset_at,
            "weekly_used_percent": self.weekly_used_percent,
            "weekly_reset_at": self.weekly_reset_at,
            "limit_reached": self.limit_reached,
        })
    }
}

fn stop_threshold(value: Option<f64>, fallback: f64) -> f64 {
    match value {
        Some(v) if v.is_finite() && v > 0.0 && v <= 100.0 => v,
        _ => fallback,
    }
}

fn valid_window(row: &Value) -> bool {
    let Some(obj) = row.as_object() else {
        return false;
    };
    let Some(used) = obj.get("usedPercent").and_then(Value::as_f64) else {
        return false;
    };
    if !used.is_finite() || used < 0.0 {
        return false;
    }
    match obj.get("resetsAt") {
        None | Some(Value::Null) => true,
        Some(v) => v
            .as_f64()
            .is_some_and(|s| s.is_finite() && (0.0..=MAX_RESET_SECS).contains(&s)),
    }
}

fn iso_of_seconds(sec: Option<f64>) -> Option<String> {
    let s = sec.filter(|v| v.is_finite() && (0.0..=MAX_RESET_SECS).contains(v))?;
    Some(iso_from_epoch_ms((s * 1000.0) as i64))
}

struct ParsedBucket<'a> {
    state: &'static str,
    reset_at: Option<i64>,
    used_percent: Option<f64>,
    five_hour: Option<&'a Value>,
    weekly: Option<&'a Value>,
    limited: bool,
}

fn inspect_codex_bucket(reply: &Value, weekly_stop: f64) -> Option<ParsedBucket<'_>> {
    let bucket = reply
        .pointer("/rateLimitsByLimitId/codex")
        .or_else(|| reply.get("rateLimits"))?
        .as_object()?;

    let primary_val = bucket.get("primary").filter(|v| !v.is_null());
    let secondary_val = bucket.get("secondary").filter(|v| !v.is_null());

    let primary_mins = primary_val
        .and_then(|p| p.get("windowDurationMins"))
        .and_then(Value::as_f64);
    let primary_is_weekly = match primary_mins {
        Some(m) if m.is_finite() => m >= 1440.0,
        _ => {
            if secondary_val.is_some() {
                false
            } else {
                let plan_pro = bucket
                    .get("planType")
                    .or_else(|| reply.get("planType"))
                    .and_then(Value::as_str)
                    .is_some_and(|s| s.eq_ignore_ascii_case("pro"));
                let has_credits = bucket
                    .get("credits")
                    .and_then(|c| c.get("hasCredits"))
                    .and_then(Value::as_bool)
                    == Some(true)
                    || reply
                        .pointer("/credits/hasCredits")
                        .and_then(Value::as_bool)
                        == Some(true);
                plan_pro || has_credits
            }
        }
    };

    let mut entries: Vec<(&Value, f64)> = Vec::new();
    if let Some(p) = primary_val {
        entries.push((
            p,
            if primary_is_weekly {
                weekly_stop
            } else {
                100.0
            },
        ));
    }
    if let Some(s) = secondary_val {
        entries.push((s, weekly_stop));
    }

    let reached = bucket
        .get("rateLimitReachedType")
        .and_then(Value::as_str)
        .is_some_and(|s| !s.trim().is_empty())
        || bucket.get("spendControlReached").and_then(Value::as_bool) == Some(true)
        || reply.get("spendControlReached").and_then(Value::as_bool) == Some(true);

    if (entries.is_empty() && !reached) || entries.iter().any(|(row, _)| !valid_window(row)) {
        return None;
    }

    let blocked: Vec<&Value> = entries
        .iter()
        .filter(|(row, limit)| {
            row.get("usedPercent")
                .and_then(Value::as_f64)
                .is_some_and(|u| u >= *limit)
        })
        .map(|(row, _)| *row)
        .collect();
    let limited = !blocked.is_empty() || reached;
    let resets: Vec<&Value> = if !blocked.is_empty() {
        blocked
    } else if reached {
        entries.iter().map(|(r, _)| *r).collect()
    } else {
        Vec::new()
    };

    let reset_at = if !resets.is_empty()
        && resets
            .iter()
            .all(|r| r.get("resetsAt").and_then(Value::as_f64).is_some())
    {
        resets
            .iter()
            .filter_map(|r| r.get("resetsAt").and_then(Value::as_f64))
            .map(|secs| (secs * 1000.0) as i64)
            .max()
    } else {
        None
    };

    let used_percent = if entries.is_empty() {
        None
    } else {
        entries
            .iter()
            .filter_map(|(r, _)| r.get("usedPercent").and_then(Value::as_f64))
            .fold(None, |acc: Option<f64>, x| {
                Some(match acc {
                    Some(prev) => prev.max(x),
                    None => x,
                })
            })
    };

    let five_hour = if primary_is_weekly { None } else { primary_val };
    let weekly = if primary_is_weekly {
        primary_val
    } else {
        secondary_val
    };

    Some(ParsedBucket {
        state: if limited { "limited" } else { "healthy" },
        reset_at,
        used_percent,
        five_hour,
        weekly,
        limited,
    })
}

pub fn parse_codex_limits(reply: &Value, weekly_stop_percent: Option<f64>) -> CodexLimitsResult {
    let Some(parsed) = inspect_codex_bucket(reply, stop_threshold(weekly_stop_percent, 97.0))
    else {
        return CodexLimitsResult::unknown();
    };
    CodexLimitsResult {
        state: parsed.state.to_string(),
        reset_at: parsed.reset_at,
        used_percent: parsed.used_percent,
    }
}

pub fn parse_codex_usage_windows(
    reply: &Value,
    weekly_stop_percent: Option<f64>,
) -> CodexUsageWindows {
    let Some(parsed) = inspect_codex_bucket(reply, stop_threshold(weekly_stop_percent, 100.0))
    else {
        return CodexUsageWindows::unknown();
    };
    CodexUsageWindows {
        state: parsed.state.to_string(),
        reset_at: parsed.reset_at,
        used_percent: parsed.used_percent,
        five_hour_used_percent: parsed
            .five_hour
            .and_then(|w| w.get("usedPercent").and_then(Value::as_f64)),
        five_hour_reset_at: parsed
            .five_hour
            .and_then(|w| iso_of_seconds(w.get("resetsAt").and_then(Value::as_f64))),
        weekly_used_percent: parsed
            .weekly
            .and_then(|w| w.get("usedPercent").and_then(Value::as_f64)),
        weekly_reset_at: parsed
            .weekly
            .and_then(|w| iso_of_seconds(w.get("resetsAt").and_then(Value::as_f64))),
        limit_reached: parsed.limited,
    }
}

#[cfg(unix)]
fn bounded_cleanup_child(mut child: Child) {
    let pid = child.id() as libc::pid_t;
    unsafe {
        libc::kill(pid, libc::SIGTERM);
    }
    let term_deadline = Instant::now() + Duration::from_millis(500);
    while Instant::now() < term_deadline {
        if let Ok(Some(_)) = child.try_wait() {
            return;
        }
        thread::sleep(Duration::from_millis(10));
    }
    if let Ok(None) = child.try_wait() {
        unsafe {
            libc::kill(pid, libc::SIGKILL);
        }
        let kill_deadline = Instant::now() + Duration::from_millis(500);
        while Instant::now() < kill_deadline {
            if let Ok(Some(_)) = child.try_wait() {
                return;
            }
            thread::sleep(Duration::from_millis(10));
        }
    }
}

#[cfg(not(unix))]
fn exchange_codex_rate_limits(
    _command: &str,
    _cwd: &Path,
    _env: &BTreeMap<String, String>,
    _timeout_ms: u64,
) -> Option<Value> {
    None
}

#[cfg(unix)]
fn exchange_codex_rate_limits(
    command: &str,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    timeout_ms: u64,
) -> Option<Value> {
    let limit_ms = if timeout_ms > 0 { timeout_ms } else { 10_000 };
    let deadline = Instant::now() + Duration::from_millis(limit_ms);

    let mut child_env = env.clone();
    crate::wrappers::session::remove_herdr_pdd_wrapper(&mut child_env);
    let mut cmd = Command::new(command);
    cmd.args(["app-server", "--listen", "stdio://"])
        .current_dir(cwd)
        .env_clear()
        .envs(&child_env)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .process_group(0);

    let mut child = {
        let mut spawned = None;
        for attempt in 0..8 {
            match cmd.spawn() {
                Ok(c) => {
                    spawned = Some(c);
                    break;
                }
                Err(e) if e.raw_os_error() == Some(libc::ETXTBSY) && attempt < 7 => {
                    std::thread::sleep(Duration::from_millis(15 * (attempt + 1)));
                }
                Err(_) => return None,
            }
        }
        spawned?
    };
    let mut stdin = child.stdin.take()?;
    let mut stdout = child.stdout.take()?;
    let mut stderr = child.stderr.take()?;

    unsafe {
        for fd in [stdout.as_raw_fd(), stderr.as_raw_fd()] {
            let fl = libc::fcntl(fd, libc::F_GETFL);
            libc::fcntl(fd, libc::F_SETFL, fl | libc::O_NONBLOCK);
        }
    }

    let init_msg = format!(
        "{}\n",
        json!({
            "method": "initialize",
            "id": 1,
            "params": { "clientInfo": { "name": "pdd_health", "title": "PDD health", "version": "1" } }
        })
    );
    if stdin.write_all(init_msg.as_bytes()).is_err() || stdin.flush().is_err() {
        drop(stdin);
        drop(stdout);
        drop(stderr);
        bounded_cleanup_child(child);
        return None;
    }

    let mut out_buf = String::new();
    let mut total_bytes = 0usize;
    let mut initialized = false;
    let mut result: Option<Value> = None;
    let mut chunk = [0u8; 8192];

    'exchange: while Instant::now() < deadline {
        let remaining = deadline
            .saturating_duration_since(Instant::now())
            .as_millis()
            .min(50) as libc::c_int;
        let mut pfds = [
            libc::pollfd {
                fd: stdout.as_raw_fd(),
                events: libc::POLLIN,
                revents: 0,
            },
            libc::pollfd {
                fd: stderr.as_raw_fd(),
                events: libc::POLLIN,
                revents: 0,
            },
        ];
        let rc = unsafe { libc::poll(pfds.as_mut_ptr(), 2, remaining) };
        if rc < 0 {
            continue;
        }

        if pfds[1].revents & libc::POLLIN != 0 {
            match stderr.read(&mut chunk) {
                Ok(n) if n > 0 => {
                    total_bytes += n;
                    if total_bytes > MAX_STDIO_BYTES {
                        break 'exchange;
                    }
                }
                _ => {}
            }
        }

        if pfds[0].revents & (libc::POLLIN | libc::POLLHUP) != 0 {
            match stdout.read(&mut chunk) {
                Ok(0) => break 'exchange,
                Ok(n) => {
                    total_bytes += n;
                    if total_bytes > MAX_STDIO_BYTES {
                        break 'exchange;
                    }
                    out_buf.push_str(&String::from_utf8_lossy(&chunk[..n]));
                    while let Some(nl) = out_buf.find('\n') {
                        let line = out_buf[..nl].to_string();
                        out_buf.drain(..=nl);
                        let Ok(row) = serde_json::from_str::<Value>(&line) else {
                            break 'exchange;
                        };
                        let Some(obj) = row.as_object() else {
                            break 'exchange;
                        };
                        let id = obj.get("id").and_then(Value::as_i64);
                        if id == Some(1) && !initialized {
                            if obj.get("error").is_some_and(|e| !e.is_null())
                                || !obj.get("result").is_some_and(Value::is_object)
                            {
                                break 'exchange;
                            }
                            initialized = true;
                            let follow = format!(
                                "{}\n{}\n",
                                json!({ "method": "initialized" }),
                                json!({ "method": "account/rateLimits/read", "id": 2 })
                            );
                            if stdin.write_all(follow.as_bytes()).is_err() || stdin.flush().is_err()
                            {
                                break 'exchange;
                            }
                        } else if id == Some(2) && initialized {
                            if obj.get("error").is_none() || obj.get("error") == Some(&Value::Null)
                            {
                                result = obj.get("result").cloned();
                            }
                            break 'exchange;
                        }
                    }
                }
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {}
                Err(_) => break 'exchange,
            }
        }

        if let Ok(Some(_)) = child.try_wait() {
            if pfds[0].revents & libc::POLLIN == 0 {
                break 'exchange;
            }
        }
    }

    drop(stdin);
    drop(stdout);
    drop(stderr);
    bounded_cleanup_child(child);
    result
}

pub fn read_codex_limits(
    command: &str,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    weekly_stop_percent: Option<f64>,
    timeout_ms: u64,
) -> CodexLimitsResult {
    match exchange_codex_rate_limits(command, cwd, env, timeout_ms) {
        Some(reply) => parse_codex_limits(&reply, weekly_stop_percent),
        None => CodexLimitsResult::unknown(),
    }
}

pub fn read_codex_usage_windows(
    command: &str,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    weekly_stop_percent: Option<f64>,
    timeout_ms: u64,
) -> CodexUsageWindows {
    match exchange_codex_rate_limits(command, cwd, env, timeout_ms) {
        Some(reply) => parse_codex_usage_windows(&reply, weekly_stop_percent),
        None => CodexUsageWindows::unknown(),
    }
}

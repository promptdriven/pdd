// Prompt: prompts/cli/doctor.prompt.md

use super::checks::DoctorFinding;
use crate::install::path_diag::clean_diag_text;
use pdd_accounts::cloud::client::resolve_cloud_accounts_raw_url;
use pdd_accounts::cloud::state::read_cloud_accounts_state;
use pdd_infra::http::{
    canonicalize_hostname, diagnose_cloud_transport_error_with_signals,
    probe_cloud_accounts_url_with_deadline, validate_cloud_accounts_endpoint, CloudProbeOutcome,
    CloudTransportErrorKind, MAX_CLOUD_PROBE_TIMEOUT_MS,
};
use pdd_infra::redact::{known_secret_values, redact_secrets};
use pdd_infra::subprocess::lookup_env_var;
use serde::Serialize;
use std::collections::BTreeMap;
use std::fs::File;
use std::io::{self, BufRead, BufReader};
use std::net::{IpAddr, Ipv6Addr};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{mpsc, Arc, Mutex};
use std::time::{Duration, Instant};
use url::Url;

const DEFAULT_RUNTIME_URL: &str = "https://runtime.promptdriven.ai";
const REDACTED_INVALID_URL: &str = "[redacted]";
// DNS hostnames are <= 255 bytes and IP literals are <= 64 bytes; any single token longer than
// 512 bytes cannot match either, keeping working memory strictly O(1) for arbitrarily long lines.
const MAX_HOSTS_TOKEN_BYTES: usize = 512;

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DoctorHostsOverrideEntry {
    pub line: usize,
    pub address: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DoctorHostsOverride {
    pub path: String,
    pub host: String,
    pub entries: Vec<DoctorHostsOverrideEntry>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DoctorCloudReachability {
    pub status: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub kind: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub message: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub next_step: Option<String>,
}

impl DoctorCloudReachability {
    pub fn ok() -> Self {
        Self {
            status: "ok".to_string(),
            kind: None,
            message: None,
            next_step: None,
        }
    }

    pub fn skipped() -> Self {
        Self {
            status: "skipped".to_string(),
            kind: None,
            message: None,
            next_step: None,
        }
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct DoctorCloudAccessCheck {
    pub status: String,
    pub ready: bool,
    pub gh_authenticated: bool,
    pub runtime_url: String,
    pub accounts_url: String,
    pub accounts_host: String,
    pub enrolled_accounts: usize,
    pub hosts_override: Option<DoctorHostsOverride>,
    pub reachability: DoctorCloudReachability,
    pub advisory: Option<String>,
    pub remediation: Option<String>,
}

fn non_blank_env<'a>(env: &'a BTreeMap<String, String>, key: &str) -> Option<&'a str> {
    lookup_env_var(env, key)
}

fn non_blank_env_ci<'a>(env: &'a BTreeMap<String, String>, key: &str) -> Option<&'a str> {
    non_blank_env(env, key).or_else(|| {
        env.iter()
            .find(|(k, _)| k.eq_ignore_ascii_case(key))
            .map(|(_, v)| v.trim())
            .filter(|s| !s.is_empty())
    })
}

fn is_safe_windows_system_root(raw: &str) -> bool {
    let trimmed = raw.trim();
    if trimmed.is_empty()
        || trimmed.starts_with("\\")
        || trimmed.starts_with("//")
        || trimmed.chars().any(char::is_control)
        || trimmed.contains('\u{FFFD}')
        || trimmed.split(['\\', '/']).any(|seg| seg == "..")
    {
        return false;
    }
    let bytes = trimmed.as_bytes();
    bytes.len() >= 2
        && bytes[0].is_ascii_alphabetic()
        && bytes[1] == b':'
        && (bytes.len() == 2 || matches!(bytes[2], b'\\' | b'/'))
}

/// Resolves the OS hosts-file path for the given target platform (`is_windows`), honoring
/// blank-safe local drive-root `SystemRoot` -> `WINDIR` -> `C:\Windows` fallback on Windows
/// (rejecting UNC/device paths and `..` segments) and `/etc/hosts` on Unix/macOS.
pub fn resolve_hosts_file_path_for_platform(
    env: &BTreeMap<String, String>,
    is_windows: bool,
) -> (PathBuf, String) {
    if is_windows {
        let base = non_blank_env_ci(env, "SystemRoot")
            .filter(|v| is_safe_windows_system_root(v))
            .or_else(|| non_blank_env_ci(env, "WINDIR").filter(|v| is_safe_windows_system_root(v)))
            .unwrap_or(r"C:\Windows")
            .trim_end_matches(['\\', '/']);
        let display = format!(r"{base}\System32\drivers\etc\hosts");
        let fs_path = if cfg!(windows) {
            PathBuf::from(&display)
        } else {
            Path::new(base)
                .join("System32")
                .join("drivers")
                .join("etc")
                .join("hosts")
        };
        (fs_path, display)
    } else {
        (PathBuf::from("/etc/hosts"), "/etc/hosts".to_string())
    }
}

/// Resolves the OS hosts-file path for the compiled host platform (`cfg!(windows)`).
/// Never allows `OS=Windows_NT` in a Unix environment to redirect reads to a relative path.
pub fn resolve_hosts_file_path(env: &BTreeMap<String, String>) -> (PathBuf, String) {
    resolve_hosts_file_path_for_platform(env, cfg!(windows))
}

fn validate_runtime_url_origin(raw: &str) -> Result<String, String> {
    let endpoint = validate_cloud_accounts_endpoint(raw).map_err(str::to_string)?;
    let parsed = Url::parse(&endpoint.request_url).map_err(|_| "invalid URL".to_string())?;
    if !parsed.path().is_empty() && parsed.path() != "/" {
        return Err("path segments are not allowed".to_string());
    }
    let host = parsed
        .host_str()
        .filter(|h| !h.is_empty())
        .ok_or_else(|| "missing host".to_string())?;
    let mut origin = format!("{}://{host}", parsed.scheme());
    if let Some(port) = parsed.port() {
        origin.push_str(&format!(":{port}"));
    }
    Ok(origin)
}

fn is_valid_hosts_ip(token: &str) -> bool {
    if token.parse::<IpAddr>().is_ok() {
        return true;
    }
    if let Some((addr_part, zone)) = token.split_once('%') {
        return !zone.is_empty() && !zone.contains('%') && addr_part.parse::<Ipv6Addr>().is_ok();
    }
    false
}

fn candidate_matches_canonical_target(token: &str, canonical_target: &str) -> bool {
    let candidate = if token.ends_with('.') && !token.ends_with("..") {
        &token[..token.len() - 1]
    } else {
        token
    };
    candidate.eq_ignore_ascii_case(canonical_target)
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum HostsScanOutcome {
    Done(Option<DoctorHostsOverride>),
    TimedOut(Option<DoctorHostsOverride>),
}

fn build_hosts_override(
    display_path: &str,
    display_host: &str,
    entries: Vec<DoctorHostsOverrideEntry>,
) -> Option<DoctorHostsOverride> {
    if entries.is_empty() {
        None
    } else {
        Some(DoctorHostsOverride {
            path: clean_diag_text(display_path),
            host: clean_diag_text(display_host),
            entries,
        })
    }
}

/// Streams a hosts file token by token in O(1) working memory without arbitrary line-length or
/// file-size truncation limits, honoring an optional wall-clock deadline and cancellation flag so
/// slow filesystems never exceed the doctor budget while preserving already-confirmed matches.
#[allow(clippy::too_many_arguments)]
fn inspect_hosts_reader_streaming<R: BufRead>(
    reader: &mut R,
    display_path: &str,
    canonical_target: &str,
    display_host: &str,
    env_secrets: &[String],
    deadline: Option<Instant>,
    shared_entries: Option<&Mutex<Vec<DoctorHostsOverrideEntry>>>,
    cancel: Option<&AtomicBool>,
) -> HostsScanOutcome {
    if canonical_target.is_empty() {
        return HostsScanOutcome::Done(None);
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum State {
        ExpectAddr,
        InAddr,
        ExpectHost,
        InHost,
        SkipLine,
    }

    let mut entries = Vec::new();
    let mut state = State::ExpectAddr;
    let mut line_no: usize = 1;
    let mut at_file_start = true;
    let mut bom_matched = 0usize;
    let mut addr_buf: Vec<u8> = Vec::with_capacity(64);
    let mut tok_buf: Vec<u8> = Vec::with_capacity(128);
    let mut tok_overflow = false;
    let mut valid_addr = false;
    let mut line_matched = false;

    let finish_addr = |addr_buf: &mut Vec<u8>, tok_overflow: &mut bool, valid_addr: &mut bool| {
        if !*tok_overflow {
            if let Ok(s) = std::str::from_utf8(addr_buf) {
                *valid_addr = is_valid_hosts_ip(s);
            } else {
                *valid_addr = false;
            }
        } else {
            *valid_addr = false;
        }
        *tok_overflow = false;
    };

    let finish_host = |tok_buf: &mut Vec<u8>,
                       tok_overflow: &mut bool,
                       valid_addr: bool,
                       line_matched: &mut bool,
                       addr_buf: &[u8],
                       line_no: usize,
                       entries: &mut Vec<DoctorHostsOverrideEntry>| {
        if !*tok_overflow && valid_addr && !*line_matched {
            if let Ok(tok) = std::str::from_utf8(tok_buf) {
                if candidate_matches_canonical_target(tok, canonical_target) {
                    *line_matched = true;
                    let addr_str = String::from_utf8_lossy(addr_buf);
                    let entry = DoctorHostsOverrideEntry {
                        line: line_no,
                        address: clean_diag_text(&redact_secrets(&addr_str, env_secrets)),
                    };
                    if let Some(shared) = shared_entries {
                        if let Ok(mut guard) = shared.lock() {
                            guard.push(entry.clone());
                        }
                    }
                    entries.push(entry);
                }
            }
        }
        tok_buf.clear();
        *tok_overflow = false;
    };

    loop {
        if cancel.is_some_and(|c| c.load(Ordering::Relaxed))
            || deadline.is_some_and(|dl| Instant::now() >= dl)
        {
            return HostsScanOutcome::TimedOut(build_hosts_override(
                display_path,
                display_host,
                entries,
            ));
        }
        let buf = match reader.fill_buf() {
            Ok(b) => b,
            Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
            Err(_) => {
                return HostsScanOutcome::Done(build_hosts_override(
                    display_path,
                    display_host,
                    entries,
                ));
            }
        };
        if buf.is_empty() {
            // Flush any trailing host token at EOF without trailing newline.
            if state == State::InHost {
                finish_host(
                    &mut tok_buf,
                    &mut tok_overflow,
                    valid_addr,
                    &mut line_matched,
                    &addr_buf,
                    line_no,
                    &mut entries,
                );
            }
            break;
        }

        let consumed = buf.len();

        for &b in buf {
            // Handle optional UTF-8 BOM (0xEF 0xBB 0xBF) at byte 0 of line 1.
            if at_file_start {
                const BOM: [u8; 3] = [0xEF, 0xBB, 0xBF];
                if b == BOM[bom_matched] {
                    bom_matched += 1;
                    if bom_matched == 3 {
                        at_file_start = false;
                    }
                    continue;
                } else {
                    at_file_start = false;
                    if bom_matched > 0 {
                        // Partial non-BOM bytes at start of file are not a valid IP address.
                        state = State::SkipLine;
                    }
                }
            }

            if b == b'\n' {
                if state == State::InHost {
                    finish_host(
                        &mut tok_buf,
                        &mut tok_overflow,
                        valid_addr,
                        &mut line_matched,
                        &addr_buf,
                        line_no,
                        &mut entries,
                    );
                }
                line_no += 1;
                state = State::ExpectAddr;
                addr_buf.clear();
                tok_buf.clear();
                tok_overflow = false;
                valid_addr = false;
                line_matched = false;
                continue;
            }

            match state {
                State::SkipLine => {}
                State::ExpectAddr => {
                    if b == b'#' {
                        state = State::SkipLine;
                    } else if !b.is_ascii_whitespace() {
                        addr_buf.push(b);
                        state = State::InAddr;
                    }
                }
                State::InAddr => {
                    if b == b'#' {
                        state = State::SkipLine;
                    } else if b.is_ascii_whitespace() {
                        finish_addr(&mut addr_buf, &mut tok_overflow, &mut valid_addr);
                        state = if valid_addr {
                            State::ExpectHost
                        } else {
                            State::SkipLine
                        };
                    } else if addr_buf.len() < MAX_HOSTS_TOKEN_BYTES {
                        addr_buf.push(b);
                    } else {
                        tok_overflow = true;
                    }
                }
                State::ExpectHost => {
                    if b == b'#' {
                        state = State::SkipLine;
                    } else if !b.is_ascii_whitespace() {
                        tok_buf.push(b);
                        state = State::InHost;
                    }
                }
                State::InHost => {
                    if b == b'#' {
                        finish_host(
                            &mut tok_buf,
                            &mut tok_overflow,
                            valid_addr,
                            &mut line_matched,
                            &addr_buf,
                            line_no,
                            &mut entries,
                        );
                        state = State::SkipLine;
                    } else if b.is_ascii_whitespace() {
                        finish_host(
                            &mut tok_buf,
                            &mut tok_overflow,
                            valid_addr,
                            &mut line_matched,
                            &addr_buf,
                            line_no,
                            &mut entries,
                        );
                        state = if line_matched {
                            State::SkipLine
                        } else {
                            State::ExpectHost
                        };
                    } else if tok_buf.len() < MAX_HOSTS_TOKEN_BYTES {
                        tok_buf.push(b);
                    } else {
                        tok_overflow = true;
                    }
                }
            }
        }

        reader.consume(consumed);
    }

    HostsScanOutcome::Done(build_hosts_override(display_path, display_host, entries))
}

/// Parses hosts-file text strictly read-only for active exact-hostname overrides of
/// `accounts_host`, ignoring full-line and inline `#` comments, malformed non-IP lines, and
/// partial/subdomain names.
pub fn parse_hosts_overrides(
    content: &str,
    path_display: &str,
    accounts_host: &str,
) -> Option<DoctorHostsOverride> {
    let target = canonicalize_hostname(accounts_host);
    if target.is_empty() {
        return None;
    }
    let mut cursor = std::io::Cursor::new(content.as_bytes());
    match inspect_hosts_reader_streaming(
        &mut cursor,
        path_display,
        &target,
        &target,
        &[],
        None,
        None,
        None,
    ) {
        HostsScanOutcome::Done(ov) | HostsScanOutcome::TimedOut(ov) => ov,
    }
}

#[cfg(unix)]
fn open_hosts_file_readonly(path: &Path) -> Option<File> {
    use rustix::fs::{open, Mode, OFlags};
    let fd = open(
        path,
        OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
        Mode::empty(),
    )
    .ok()?;
    let file = File::from(fd);
    let meta = file.metadata().ok()?;
    if !meta.is_file() {
        return None;
    }
    Some(file)
}

#[cfg(windows)]
fn open_hosts_file_readonly(path: &Path) -> Option<File> {
    use std::fs::OpenOptions;
    use std::os::windows::fs::{MetadataExt, OpenOptionsExt};
    use windows_sys::Win32::Storage::FileSystem::{
        FILE_ATTRIBUTE_REPARSE_POINT, FILE_FLAG_OPEN_REPARSE_POINT,
    };

    // Open atomically without following symlinks/junctions, then verify handle metadata.
    let file = OpenOptions::new()
        .read(true)
        .custom_flags(FILE_FLAG_OPEN_REPARSE_POINT)
        .open(path)
        .ok()?;
    let meta = file.metadata().ok()?;
    if !meta.file_type().is_file() || (meta.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT) != 0 {
        return None;
    }
    Some(file)
}

#[cfg(not(any(unix, windows)))]
fn open_hosts_file_readonly(path: &Path) -> Option<File> {
    let lmeta = std::fs::symlink_metadata(path).ok()?;
    if !lmeta.file_type().is_file() {
        return None;
    }
    let file = File::open(path).ok()?;
    let meta = file.metadata().ok()?;
    if !meta.is_file() {
        return None;
    }
    Some(file)
}

fn inspect_hosts_file_with_deadline(
    path: &Path,
    display_path: &str,
    canonical_target: &str,
    display_host: &str,
    env_secrets: &[String],
    deadline: Option<Instant>,
) -> HostsScanOutcome {
    let Some(dl) = deadline else {
        let Some(file) = open_hosts_file_readonly(path) else {
            return HostsScanOutcome::Done(None);
        };
        let mut reader = BufReader::new(file);
        return inspect_hosts_reader_streaming(
            &mut reader,
            display_path,
            canonical_target,
            display_host,
            env_secrets,
            None,
            None,
            None,
        );
    };

    if dl
        .checked_duration_since(Instant::now())
        .is_none_or(|rem| rem.is_zero())
    {
        return HostsScanOutcome::TimedOut(None);
    }

    // Bound potentially blocking open/metadata/read syscalls (e.g. stalled network mounts or
    // huge hosts files) to the single absolute deadline while preserving any confirmed matches.
    // Never fall back to unbounded synchronous I/O if worker thread creation fails.
    let (tx, rx) = mpsc::sync_channel::<HostsScanOutcome>(1);
    let shared_entries = Arc::new(Mutex::new(Vec::<DoctorHostsOverrideEntry>::new()));
    let shared_entries_c = Arc::clone(&shared_entries);
    let cancel = Arc::new(AtomicBool::new(false));
    let cancel_c = Arc::clone(&cancel);
    let path_owned = path.to_path_buf();
    let display_owned = display_path.to_string();
    let target_owned = canonical_target.to_string();
    let display_host_owned = display_host.to_string();
    let secrets_owned = env_secrets.to_vec();

    let spawn_res = std::thread::Builder::new()
        .name("pdd-doctor-hosts".to_string())
        .spawn(move || {
            let outcome = match open_hosts_file_readonly(&path_owned) {
                None => HostsScanOutcome::Done(None),
                Some(file) => {
                    let mut reader = BufReader::new(file);
                    inspect_hosts_reader_streaming(
                        &mut reader,
                        &display_owned,
                        &target_owned,
                        &display_host_owned,
                        &secrets_owned,
                        Some(dl),
                        Some(&shared_entries_c),
                        Some(&cancel_c),
                    )
                }
            };
            let _ = tx.send(outcome);
        });
    if spawn_res.is_err() {
        return HostsScanOutcome::TimedOut(None);
    }

    let Some(wait_remaining) = dl.checked_duration_since(Instant::now()) else {
        cancel.store(true, Ordering::Relaxed);
        let partial = shared_entries
            .lock()
            .map(|guard| guard.clone())
            .unwrap_or_default();
        return HostsScanOutcome::TimedOut(build_hosts_override(
            display_path,
            display_host,
            partial,
        ));
    };
    if wait_remaining.is_zero() {
        cancel.store(true, Ordering::Relaxed);
        let partial = shared_entries
            .lock()
            .map(|guard| guard.clone())
            .unwrap_or_default();
        return HostsScanOutcome::TimedOut(build_hosts_override(
            display_path,
            display_host,
            partial,
        ));
    }

    match rx.recv_timeout(wait_remaining) {
        Ok(outcome) => outcome,
        Err(mpsc::RecvTimeoutError::Timeout) => {
            cancel.store(true, Ordering::Relaxed);
            let partial = shared_entries
                .lock()
                .map(|guard| guard.clone())
                .unwrap_or_default();
            HostsScanOutcome::TimedOut(build_hosts_override(display_path, display_host, partial))
        }
        Err(mpsc::RecvTimeoutError::Disconnected) => {
            let partial = shared_entries
                .lock()
                .map(|guard| guard.clone())
                .unwrap_or_default();
            HostsScanOutcome::Done(build_hosts_override(display_path, display_host, partial))
        }
    }
}

/// Reads the OS hosts file strictly read-only, atomically refusing symlinks/reparse points and
/// non-regular files (including FIFOs without blocking) and streaming tokens in O(1) memory.
pub fn inspect_hosts_file_readonly(
    path: &Path,
    display_path: &str,
    accounts_host: &str,
) -> Option<DoctorHostsOverride> {
    let target = canonicalize_hostname(accounts_host);
    match inspect_hosts_file_with_deadline(path, display_path, &target, &target, &[], None) {
        HostsScanOutcome::Done(ov) | HostsScanOutcome::TimedOut(ov) => ov,
    }
}

fn format_hosts_override_message(ov: &DoctorHostsOverride) -> String {
    if ov.entries.len() == 1 {
        let entry = &ov.entries[0];
        format!(
            "{} line {} overrides {} to {}",
            ov.path, entry.line, ov.host, entry.address
        )
    } else {
        let list = ov
            .entries
            .iter()
            .map(|e| format!("{}: {}", e.line, e.address))
            .collect::<Vec<_>>()
            .join(", ");
        format!("{} overrides {} (lines {})", ov.path, ov.host, list)
    }
}

pub(super) fn providers_with_local_account(
    env: &BTreeMap<String, String>,
    home: &Path,
) -> Vec<String> {
    let mut env_copy = env.clone();
    if !home.as_os_str().is_empty() {
        env_copy
            .entry("HOME".to_string())
            .or_insert_with(|| home.to_string_lossy().into_owned());
    }
    read_cloud_accounts_state(&env_copy).providers().to_vec()
}

pub fn check_cloud_access_health(
    env: &BTreeMap<String, String>,
    home: &str,
    gh_authenticated: bool,
    probe_timeout_ms: u64,
) -> (DoctorCloudAccessCheck, Vec<DoctorFinding>) {
    check_cloud_access_health_with_hooks(env, home, gh_authenticated, probe_timeout_ms, None, None)
}

pub type CloudProbeFn<'a> = &'a dyn Fn(&str, u64) -> CloudProbeOutcome;

/// Testable entry point allowing callers to inject a hosts-file path and/or reachability probe
/// without touching the host's real `/etc/hosts` or requiring external network access.
pub fn check_cloud_access_health_with_hooks(
    env: &BTreeMap<String, String>,
    home: &str,
    gh_authenticated: bool,
    probe_timeout_ms: u64,
    hosts_override_path: Option<(&Path, Option<&str>)>,
    probe_override: Option<CloudProbeFn<'_>>,
) -> (DoctorCloudAccessCheck, Vec<DoctorFinding>) {
    let (check, findings, _) = check_cloud_access_health_with_providers(
        env,
        home,
        gh_authenticated,
        probe_timeout_ms,
        hosts_override_path,
        probe_override,
    );
    (check, findings)
}

pub(super) fn check_cloud_access_health_with_providers(
    env: &BTreeMap<String, String>,
    home: &str,
    gh_authenticated: bool,
    probe_timeout_ms: u64,
    hosts_override_path: Option<(&Path, Option<&str>)>,
    probe_override: Option<CloudProbeFn<'_>>,
) -> (DoctorCloudAccessCheck, Vec<DoctorFinding>, Vec<String>) {
    let budget_ms = if probe_timeout_ms == 0 {
        MAX_CLOUD_PROBE_TIMEOUT_MS
    } else {
        probe_timeout_ms.min(MAX_CLOUD_PROBE_TIMEOUT_MS)
    };
    let deadline = Instant::now() + Duration::from_millis(budget_ms);
    let env_secrets = known_secret_values(env, &[]);

    let raw_runtime_url = non_blank_env(env, "PDD_RUNTIME_URL").unwrap_or(DEFAULT_RUNTIME_URL);
    let raw_accounts_url = resolve_cloud_accounts_raw_url(env);

    // Bound local state loading to the same single overall deadline so a stalled filesystem
    // holding `accounts-state.json` cannot push `pdd doctor` past its 1,500 ms budget, and return
    // the loaded provider list so `doctor_next_steps` reuses it without a second unbounded read.
    let (local_providers, local_timed_out) = {
        let env_cloned = env.clone();
        let home_owned = PathBuf::from(home);
        if deadline
            .checked_duration_since(Instant::now())
            .is_none_or(|rem| rem.is_zero())
        {
            (Vec::new(), true)
        } else {
            let (tx, rx) = mpsc::sync_channel::<Vec<String>>(1);
            let spawn_res = std::thread::Builder::new()
                .name("pdd-doctor-state".to_string())
                .spawn(move || {
                    let providers = providers_with_local_account(&env_cloned, &home_owned);
                    let _ = tx.send(providers);
                });
            match spawn_res {
                Ok(_) => match deadline.checked_duration_since(Instant::now()) {
                    Some(wait_rem) if !wait_rem.is_zero() => match rx.recv_timeout(wait_rem) {
                        Ok(providers) => (providers, false),
                        Err(mpsc::RecvTimeoutError::Timeout) => (Vec::new(), true),
                        Err(mpsc::RecvTimeoutError::Disconnected) => (Vec::new(), false),
                    },
                    _ => (Vec::new(), true),
                },
                Err(_) => (Vec::new(), true),
            }
        }
    };
    let enrolled_accounts = local_providers.len();
    let mut findings = Vec::new();
    let mut has_accounts_url_error = false;

    let runtime_url = match validate_runtime_url_origin(raw_runtime_url) {
        Ok(origin) => clean_diag_text(&redact_secrets(&origin, &env_secrets)),
        Err(reason) => {
            // Never serialize rejected URLs verbatim (even after generic text redaction) so
            // uppercase schemes, exotic schemes, or malformed credentials can never leak.
            let msg = format!("Invalid PDD_RUNTIME_URL ({reason})");
            let rem = "Unset PDD_RUNTIME_URL or set it to a valid https:// origin";
            findings.push(DoctorFinding {
                check: "cloud_access".to_string(),
                severity: "warn".to_string(),
                code: "cloud-runtime-url-invalid".to_string(),
                message: msg,
                path: None,
                remediation: Some(rem.to_string()),
            });
            REDACTED_INVALID_URL.to_string()
        }
    };

    let validated_accounts = validate_cloud_accounts_endpoint(&raw_accounts_url);
    let (accounts_url, accounts_host, hosts_override, reachability) = match validated_accounts {
        Err(reason) => {
            has_accounts_url_error = true;
            let msg = format!("Invalid Cloud Accounts URL ({reason})");
            let rem =
                "Unset PDD_ACCOUNTS_URL (and PDD_CLOUD_URL) or set it to a valid https:// origin";
            findings.push(DoctorFinding {
                check: "cloud_access".to_string(),
                severity: "warn".to_string(),
                code: "cloud-accounts-url-invalid".to_string(),
                message: msg,
                path: None,
                remediation: Some(rem.to_string()),
            });
            (
                REDACTED_INVALID_URL.to_string(),
                String::new(),
                None,
                DoctorCloudReachability::skipped(),
            )
        }
        Ok(endpoint) => {
            let safe_accounts_url =
                clean_diag_text(&redact_secrets(&endpoint.request_url, &env_secrets));
            let safe_accounts_host = clean_diag_text(&redact_secrets(&endpoint.host, &env_secrets));

            let (hosts_override, hosts_timed_out) = if endpoint.is_loopback_or_ip {
                (None, false)
            } else {
                let (fs_path, display_path) = match hosts_override_path {
                    Some((p, Some(display))) => (p.to_path_buf(), display.to_string()),
                    Some((p, None)) => (p.to_path_buf(), p.to_string_lossy().into_owned()),
                    None => resolve_hosts_file_path(env),
                };
                if hosts_override_path.is_none() && !fs_path.is_absolute() {
                    (None, false)
                } else {
                    // Fixed OS hosts path constants never carry user secrets; only redact dynamic
                    // env-derived or injected display paths so short env secrets like `etc` cannot
                    // mangle `/etc/hosts`.
                    let safe_display_path = if display_path == "/etc/hosts"
                        || display_path
                            .eq_ignore_ascii_case(r"C:\Windows\System32\drivers\etc\hosts")
                    {
                        display_path
                    } else {
                        clean_diag_text(&redact_secrets(&display_path, &env_secrets))
                    };
                    match inspect_hosts_file_with_deadline(
                        &fs_path,
                        &safe_display_path,
                        &endpoint.host,
                        &safe_accounts_host,
                        &env_secrets,
                        Some(deadline),
                    ) {
                        HostsScanOutcome::Done(ov) => (ov, false),
                        HostsScanOutcome::TimedOut(partial_ov) => (partial_ov, true),
                    }
                }
            };

            if let Some(ref ov) = hosts_override {
                // `ov.path`, `ov.host`, and each `entry.address` are already sanitized & redacted
                // independently; assemble the fixed English message/remediation without a second
                // pass that could corrupt static prose with short env secrets.
                let msg = format_hosts_override_message(ov);
                let rem = format!(
                    "Remove the {} line from {} so PDD reaches the real Cloud Accounts server.",
                    ov.host, ov.path
                );
                findings.push(DoctorFinding {
                    check: "cloud_access".to_string(),
                    severity: "warn".to_string(),
                    code: "cloud-accounts-hosts-override".to_string(),
                    message: msg,
                    path: Some(ov.path.clone()),
                    remediation: Some(rem),
                });
            }

            let remaining = deadline.saturating_duration_since(Instant::now());
            let outcome = if local_timed_out || hosts_timed_out || remaining.is_zero() {
                CloudProbeOutcome::failed(Vec::new(), true)
            } else {
                match probe_override {
                    Some(hook) => {
                        let remaining_ms = remaining
                            .as_millis()
                            .clamp(1, MAX_CLOUD_PROBE_TIMEOUT_MS as u128)
                            as u64;
                        hook(&endpoint.request_url, remaining_ms)
                    }
                    None => probe_cloud_accounts_url_with_deadline(&endpoint.request_url, deadline),
                }
            };

            let reachability = match outcome {
                CloudProbeOutcome::Reachable { .. } => DoctorCloudReachability::ok(),
                CloudProbeOutcome::Failed {
                    error_chain,
                    is_timeout,
                    mut signals,
                } => {
                    if is_timeout {
                        signals.is_timeout = true;
                    }
                    let diag = diagnose_cloud_transport_error_with_signals(
                        &endpoint.request_url,
                        &error_chain,
                        signals,
                        &env_secrets,
                    );
                    let (status_str, severity, code) = match diag.kind {
                        CloudTransportErrorKind::Certificate => {
                            ("tls_error", "warn", "cloud-accounts-tls-error")
                        }
                        CloudTransportErrorKind::Timeout => {
                            ("timeout", "advisory", "cloud-accounts-unreachable")
                        }
                        CloudTransportErrorKind::Dns => {
                            ("dns_error", "advisory", "cloud-accounts-unreachable")
                        }
                        CloudTransportErrorKind::ConnectionRefused
                        | CloudTransportErrorKind::Network => {
                            ("network_error", "advisory", "cloud-accounts-unreachable")
                        }
                    };
                    findings.push(DoctorFinding {
                        check: "cloud_access".to_string(),
                        severity: severity.to_string(),
                        code: code.to_string(),
                        message: diag.message.clone(),
                        path: None,
                        remediation: Some(diag.next_step.to_string()),
                    });
                    DoctorCloudReachability {
                        status: status_str.to_string(),
                        kind: Some(diag.kind.as_str().to_string()),
                        message: Some(diag.message),
                        next_step: Some(diag.next_step.to_string()),
                    }
                }
            };

            (
                safe_accounts_url,
                safe_accounts_host,
                hosts_override,
                reachability,
            )
        }
    };

    if !gh_authenticated {
        let advisory =
            "GitHub CLI not signed in (needed for Prompt Interpreter access and live runs)";
        let rem = "gh auth login && pdd request-access";
        findings.push(DoctorFinding {
            check: "cloud_access".to_string(),
            severity: "advisory".to_string(),
            code: "cloud-access-unauthenticated".to_string(),
            message: advisory.to_string(),
            path: None,
            remediation: Some(rem.to_string()),
        });
    } else if enrolled_accounts == 0
        && !has_accounts_url_error
        && hosts_override.is_none()
        && reachability.status == "ok"
    {
        let advisory = "gh signed in — run `pdd request-access --status` to check PDD Cloud access";
        let rem = "pdd request-access --status";
        findings.push(DoctorFinding {
            check: "cloud_access".to_string(),
            severity: "advisory".to_string(),
            code: "cloud-access-unverified".to_string(),
            message: advisory.to_string(),
            path: None,
            remediation: Some(rem.to_string()),
        });
    }

    let first_warn = findings.iter().find(|f| f.severity == "warn");
    let first_advisory = findings.iter().find(|f| f.severity == "advisory");

    let (status, ready, advisory, remediation) = if let Some(warn) = first_warn {
        ("warn".to_string(), false, None, warn.remediation.clone())
    } else if let Some(adv) = first_advisory {
        let adv_msg = if !matches!(reachability.status.as_str(), "ok" | "skipped") {
            reachability
                .message
                .clone()
                .or_else(|| Some(adv.message.clone()))
        } else {
            Some(adv.message.clone())
        };
        let adv_rem = if !matches!(reachability.status.as_str(), "ok" | "skipped") {
            reachability
                .next_step
                .clone()
                .or_else(|| adv.remediation.clone())
        } else {
            adv.remediation.clone()
        };
        ("advisory".to_string(), false, adv_msg, adv_rem)
    } else {
        ("ok".to_string(), true, None, None)
    };

    (
        DoctorCloudAccessCheck {
            status,
            ready,
            gh_authenticated,
            runtime_url,
            accounts_url,
            accounts_host,
            enrolled_accounts,
            hosts_override,
            reachability,
            advisory,
            remediation,
        },
        findings,
        local_providers,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    #[test]
    fn hosts_parser_strips_comments_validates_ips_matches_exact_host_and_ignores_partials() {
        let text = "\u{feff}127.0.0.1 localhost\n\
            # 198.51.100.1 accounts.promptdriven.ai\n\
            203.0.113.42 accounts.promptdriven.ai#inline-no-space-comment\n\
            203.0.113.9 my-accounts.promptdriven.ai\n\
            203.0.113.10 sub.accounts.promptdriven.ai accounts.promptdriven.ai.evil.com\n\
            2001:db8::42 ACCOUNTS.PROMPTDRIVEN.AI.\n\
            203.0.113.99 accounts.promptdriven.ai..\n\
            198.51.100.88 alias1 accounts.promptdriven.ai accounts.promptdriven.ai\n\
            not-an-ip accounts.promptdriven.ai\n\
            fe80::1%en0 accounts.promptdriven.ai\n";
        let ov = parse_hosts_overrides(text, "/etc/hosts", "accounts.promptdriven.ai")
            .expect("expected hosts override");
        assert_eq!(ov.path, "/etc/hosts");
        assert_eq!(ov.host, "accounts.promptdriven.ai");
        assert_eq!(
            ov.entries,
            vec![
                DoctorHostsOverrideEntry {
                    line: 3,
                    address: "203.0.113.42".to_string(),
                },
                DoctorHostsOverrideEntry {
                    line: 6,
                    address: "2001:db8::42".to_string(),
                },
                DoctorHostsOverrideEntry {
                    line: 8,
                    address: "198.51.100.88".to_string(),
                },
                DoctorHostsOverrideEntry {
                    line: 10,
                    address: "fe80::1%en0".to_string(),
                },
            ]
        );
        assert_eq!(
            format_hosts_override_message(&ov),
            "/etc/hosts overrides accounts.promptdriven.ai (lines 3: 203.0.113.42, 6: 2001:db8::42, 8: 198.51.100.88, 10: fe80::1%en0)"
        );
    }

    #[test]
    fn resolves_windows_hosts_path_with_blank_safe_systemroot_windir_default_fallback() {
        let mut env = BTreeMap::new();
        env.insert("SystemRoot".to_string(), r"C:\Windows\".to_string());
        assert_eq!(
            resolve_hosts_file_path_for_platform(&env, true).1,
            r"C:\Windows\System32\drivers\etc\hosts"
        );

        env.insert("SystemRoot".to_string(), "   ".to_string());
        env.insert("WINDIR".to_string(), r"D:\Win\".to_string());
        assert_eq!(
            resolve_hosts_file_path_for_platform(&env, true).1,
            r"D:\Win\System32\drivers\etc\hosts"
        );

        env.insert("WINDIR".to_string(), " \t ".to_string());
        assert_eq!(
            resolve_hosts_file_path_for_platform(&env, true).1,
            r"C:\Windows\System32\drivers\etc\hosts"
        );
    }

    #[cfg(unix)]
    #[test]
    fn os_windows_nt_in_unix_env_does_not_escape_etc_hosts() {
        let mut env = BTreeMap::new();
        env.insert("OS".to_string(), "Windows_NT".to_string());
        env.insert("SystemRoot".to_string(), r"C:\Windows".to_string());
        let (path, display) = resolve_hosts_file_path(&env);
        assert_eq!(path, Path::new("/etc/hosts"));
        assert_eq!(display, "/etc/hosts");
    }

    #[test]
    fn skips_hosts_check_for_exact_loopback_and_ip_literals_and_rejects_query_double_dot_or_dotted_loopback(
    ) {
        for raw in [
            "http://127.0.0.1:8080",
            "http://localhost:8080",
            "http://[::1]:8080",
            "https://203.0.113.42",
            "https://[2001:db8::1]",
        ] {
            let ep = validate_cloud_accounts_endpoint(raw).expect("valid endpoint");
            assert!(ep.is_loopback_or_ip, "expected skip_hosts_check for {raw}");
        }
        assert!(validate_cloud_accounts_endpoint("http://localhost.:8080").is_err());
        assert!(validate_cloud_accounts_endpoint("http://localhost...:8080").is_err());
        assert!(validate_cloud_accounts_endpoint("https://accounts.promptdriven.ai..").is_err());
        assert!(
            validate_cloud_accounts_endpoint("https://accounts.promptdriven.ai/?token=secret")
                .is_err()
        );
        assert!(
            validate_cloud_accounts_endpoint("https://accounts.promptdriven.ai/#frag").is_err()
        );

        let ep = validate_cloud_accounts_endpoint("https://accounts.promptdriven.ai.").unwrap();
        assert!(!ep.is_loopback_or_ip);
        assert_eq!(ep.host, "accounts.promptdriven.ai");
    }

    #[test]
    fn streaming_token_scanner_handles_large_files_and_very_long_alias_lines_in_constant_memory() {
        // 1. Entry beyond 4 MiB is found cleanly.
        let padding = "127.0.0.1 ad-block-host-entry.example.invalid\n".repeat(100_000);
        assert!(padding.len() > 4 * 1024 * 1024);
        let full = format!("{padding}203.0.113.77 accounts.promptdriven.ai\n");
        let mut cursor = Cursor::new(full.as_bytes());
        let outcome = inspect_hosts_reader_streaming(
            &mut cursor,
            "/etc/hosts",
            "accounts.promptdriven.ai",
            "accounts.promptdriven.ai",
            &[],
            None,
            None,
            None,
        );
        let HostsScanOutcome::Done(Some(ov)) = outcome else {
            panic!("expected override past 4 MiB, got {outcome:?}");
        };
        assert_eq!(ov.entries.len(), 1);
        assert_eq!(ov.entries[0].line, 100_001);
        assert_eq!(ov.entries[0].address, "203.0.113.77");

        // 2. Single line > 128 KiB with matching target after 10,000 aliases AND an adjacent `#`
        //    comment with no intervening whitespace is still matched accurately.
        let aliases = "a1234567890.ex ".repeat(10_000);
        assert!(aliases.len() > 128 * 1024);
        let long_line = format!(
            "203.0.113.55 {aliases}accounts.promptdriven.ai#long-comment-{}",
            "x".repeat(80_000)
        );
        let mut long_cursor = Cursor::new(long_line.as_bytes());
        let outcome2 = inspect_hosts_reader_streaming(
            &mut long_cursor,
            "/etc/hosts",
            "accounts.promptdriven.ai",
            "accounts.promptdriven.ai",
            &[],
            None,
            None,
            None,
        );
        let HostsScanOutcome::Done(Some(ov2)) = outcome2 else {
            panic!("expected override in >128 KiB line, got {outcome2:?}");
        };
        assert_eq!(ov2.entries.len(), 1);
        assert_eq!(ov2.entries[0].line, 1);
        assert_eq!(ov2.entries[0].address, "203.0.113.55");
    }

    #[test]
    fn rejects_non_regular_hosts_path_without_error() {
        let dir = tempfile::tempdir().unwrap();
        assert!(
            inspect_hosts_file_readonly(dir.path(), "/etc/hosts", "accounts.promptdriven.ai")
                .is_none()
        );
        assert!(inspect_hosts_file_readonly(
            &dir.path().join("missing"),
            "/etc/hosts",
            "accounts.promptdriven.ai"
        )
        .is_none());
    }

    #[cfg(unix)]
    #[test]
    fn rejects_symlink_and_fifo_hosts_paths_without_blocking() {
        use std::os::unix::fs::symlink;
        let dir = tempfile::tempdir().unwrap();
        let target = dir.path().join("real-hosts");
        std::fs::write(&target, "203.0.113.42 accounts.promptdriven.ai\n").unwrap();
        let link = dir.path().join("hosts-link");
        symlink(&target, &link).unwrap();
        assert!(
            inspect_hosts_file_readonly(&link, "/etc/hosts", "accounts.promptdriven.ai").is_none(),
            "symlink hosts path must be rejected"
        );

        let fifo = dir.path().join("hosts-fifo");
        let status = std::process::Command::new("mkfifo")
            .arg(&fifo)
            .status()
            .expect("mkfifo");
        assert!(status.success());
        let start = Instant::now();
        assert!(
            inspect_hosts_file_readonly(&fifo, "/etc/hosts", "accounts.promptdriven.ai").is_none(),
            "FIFO hosts path must be rejected"
        );
        assert!(
            start.elapsed() < Duration::from_secs(1),
            "FIFO inspection blocked"
        );
    }

    struct ScriptedReader {
        chunks: Vec<Result<Vec<u8>, io::ErrorKind>>,
        idx: usize,
        delay_on_idx: Option<(usize, Duration)>,
    }

    impl std::io::Read for ScriptedReader {
        fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
            if let Some((target_idx, delay)) = self.delay_on_idx {
                if self.idx == target_idx {
                    std::thread::sleep(delay);
                }
            }
            if self.idx >= self.chunks.len() {
                return Ok(0);
            }
            let item = self.chunks[self.idx].clone();
            self.idx += 1;
            match item {
                Ok(bytes) => {
                    let n = bytes.len().min(buf.len());
                    buf[..n].copy_from_slice(&bytes[..n]);
                    Ok(n)
                }
                Err(kind) => Err(io::Error::new(kind, "scripted read error")),
            }
        }
    }

    #[test]
    fn streaming_hosts_scan_preserves_confirmed_line_1_match_on_timeout() {
        let reader = ScriptedReader {
            chunks: vec![
                Ok(b"203.0.113.42 accounts.promptdriven.ai\n".to_vec()),
                Ok(b"127.0.0.1 localhost\n".to_vec()),
                Ok(b"127.0.0.1 still-reading.example.invalid\n".to_vec()),
            ],
            idx: 0,
            delay_on_idx: Some((1, Duration::from_millis(40))),
        };
        let mut buf_reader = BufReader::with_capacity(64, reader);
        let dl = Instant::now() + Duration::from_millis(20);
        let outcome = inspect_hosts_reader_streaming(
            &mut buf_reader,
            "/etc/hosts",
            "accounts.promptdriven.ai",
            "accounts.promptdriven.ai",
            &[],
            Some(dl),
            None,
            None,
        );
        match outcome {
            HostsScanOutcome::TimedOut(Some(ov)) => {
                assert_eq!(ov.entries.len(), 1);
                assert_eq!(ov.entries[0].line, 1);
                assert_eq!(ov.entries[0].address, "203.0.113.42");
            }
            other => panic!("expected TimedOut with preserved match, got {other:?}"),
        }
    }

    #[test]
    fn streaming_hosts_scan_retries_interrupted_and_preserves_matches_on_hard_error() {
        let reader = ScriptedReader {
            chunks: vec![
                Err(io::ErrorKind::Interrupted),
                Ok(b"203.0.113.42 accounts.promptdriven.ai\n".to_vec()),
                Err(io::ErrorKind::PermissionDenied),
            ],
            idx: 0,
            delay_on_idx: None,
        };
        let mut buf_reader = BufReader::with_capacity(64, reader);
        let outcome = inspect_hosts_reader_streaming(
            &mut buf_reader,
            "/etc/hosts",
            "accounts.promptdriven.ai",
            "accounts.promptdriven.ai",
            &[],
            None,
            None,
            None,
        );
        match outcome {
            HostsScanOutcome::Done(Some(ov)) => {
                assert_eq!(ov.entries.len(), 1);
                assert_eq!(ov.entries[0].line, 1);
                assert_eq!(ov.entries[0].address, "203.0.113.42");
            }
            other => panic!("expected Done with preserved match, got {other:?}"),
        }
    }
}

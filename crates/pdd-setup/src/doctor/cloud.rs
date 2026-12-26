// Prompt: prompts/cli/doctor.prompt.md

use super::checks::DoctorFinding;
use crate::install::path_diag::clean_diag_text;
use pdd_accounts::cloud::client::resolve_cloud_accounts_raw_url;
use pdd_accounts::cloud::state::read_cloud_accounts_state;
use pdd_infra::http::{
    canonicalize_hostname, diagnose_cloud_transport_error_with_signals, is_loopback_host,
    probe_cloud_accounts_url, CloudProbeOutcome, CloudTransportErrorKind,
    MAX_CLOUD_PROBE_TIMEOUT_MS,
};
use pdd_infra::redact::{known_secret_values, redact_secrets};
use serde::Serialize;
use std::collections::BTreeMap;
use std::fs::File;
use std::io::{BufRead, BufReader};
use std::net::{IpAddr, Ipv6Addr};
use std::path::{Path, PathBuf};
use std::time::Instant;
use url::{Host, Url};

const DEFAULT_RUNTIME_URL: &str = "https://runtime.promptdriven.ai";
const MAX_HOSTS_FILE_BYTES: u64 = 32 * 1024 * 1024;
const MAX_HOSTS_LINE_BYTES: usize = 64 * 1024;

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
    env.get(key).map(|s| s.trim()).filter(|s| !s.is_empty())
}

fn non_blank_env_ci<'a>(env: &'a BTreeMap<String, String>, key: &str) -> Option<&'a str> {
    non_blank_env(env, key).or_else(|| {
        env.iter()
            .find(|(k, _)| k.eq_ignore_ascii_case(key))
            .map(|(_, v)| v.trim())
            .filter(|s| !s.is_empty())
    })
}

/// Resolves the OS hosts-file path for the given target platform (`is_windows`), honoring
/// blank-safe `SystemRoot` -> `WINDIR` -> `C:\Windows` fallback on Windows and `/etc/hosts` on
/// Unix/macOS.
pub fn resolve_hosts_file_path_for_platform(
    env: &BTreeMap<String, String>,
    is_windows: bool,
) -> (PathBuf, String) {
    if is_windows {
        let base = non_blank_env_ci(env, "SystemRoot")
            .or_else(|| non_blank_env_ci(env, "WINDIR"))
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

fn is_loopback_or_ip_literal(parsed: &Url, host: &str) -> bool {
    if is_loopback_host(host) {
        return true;
    }
    if matches!(parsed.host(), Some(Host::Ipv4(_) | Host::Ipv6(_))) {
        return true;
    }
    let bare = host.trim().trim_matches(|c| c == '[' || c == ']');
    bare.parse::<IpAddr>().is_ok()
}

fn validate_runtime_url_origin(raw: &str) -> Result<String, String> {
    let trimmed = raw.trim();
    let parsed = Url::parse(trimmed).map_err(|_| "invalid URL".to_string())?;
    if !parsed.username().is_empty() || parsed.password().is_some() {
        return Err("embedded credentials are not allowed".to_string());
    }
    if parsed.query().is_some() || parsed.fragment().is_some() {
        return Err("query strings and fragments are not allowed".to_string());
    }
    if !parsed.path().is_empty() && parsed.path() != "/" {
        return Err("path segments are not allowed".to_string());
    }
    let host = parsed
        .host_str()
        .ok_or_else(|| "missing host".to_string())?;
    let loopback = is_loopback_host(host);
    if parsed.scheme() != "https" && !(parsed.scheme() == "http" && loopback) {
        return Err("only https:// or loopback http:// is allowed".to_string());
    }
    let mut origin = format!("{}://{host}", parsed.scheme());
    if let Some(port) = parsed.port() {
        origin.push_str(&format!(":{port}"));
    }
    Ok(origin)
}

struct ValidatedAccountsEndpoint {
    request_url: String,
    host: String,
    skip_hosts_check: bool,
}

fn validate_accounts_url(raw: &str) -> Result<ValidatedAccountsEndpoint, String> {
    let normalized = raw.trim().trim_end_matches('/').to_string();
    let parsed = Url::parse(&normalized).map_err(|_| "invalid URL".to_string())?;
    if !parsed.username().is_empty() || parsed.password().is_some() {
        return Err("embedded credentials are not allowed".to_string());
    }
    if parsed.query().is_some() || parsed.fragment().is_some() {
        return Err("query strings and fragments are not allowed".to_string());
    }
    let raw_host = parsed
        .host_str()
        .filter(|h| !h.is_empty())
        .ok_or_else(|| "missing host".to_string())?;
    // Match `pdd-accounts` client loopback predicate strictly before canonicalizing dots so
    // `http://localhost.:8080` is rejected identically by both doctor and the client.
    let loopback = is_loopback_host(raw_host);
    if parsed.scheme() != "https" && !(parsed.scheme() == "http" && loopback) {
        return Err("only https:// or loopback http:// is allowed".to_string());
    }
    let host = canonicalize_hostname(raw_host);
    if host.is_empty() {
        return Err("missing host".to_string());
    }
    let skip_hosts_check = is_loopback_or_ip_literal(&parsed, &host);
    Ok(ValidatedAccountsEndpoint {
        request_url: normalized,
        host,
        skip_hosts_check,
    })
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

fn parse_hosts_line(
    raw_line: &str,
    line_no: usize,
    canonical_target: &str,
) -> Option<DoctorHostsOverrideEntry> {
    let line = if line_no == 1 {
        raw_line.trim_start_matches('\u{feff}')
    } else {
        raw_line
    };
    let active = line.split('#').next().unwrap_or("");
    let mut tokens = active.split_ascii_whitespace();
    let raw_addr = tokens.next()?;
    if !is_valid_hosts_ip(raw_addr) {
        return None;
    }
    let matched = tokens.any(|tok| {
        let candidate = tok.strip_suffix('.').unwrap_or(tok);
        candidate.eq_ignore_ascii_case(canonical_target)
    });
    if matched {
        Some(DoctorHostsOverrideEntry {
            line: line_no,
            address: clean_diag_text(raw_addr),
        })
    } else {
        None
    }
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

    let mut entries = Vec::new();
    for (idx, raw_line) in content.lines().enumerate() {
        if let Some(entry) = parse_hosts_line(raw_line, idx + 1, &target) {
            entries.push(entry);
        }
    }

    if entries.is_empty() {
        None
    } else {
        Some(DoctorHostsOverride {
            path: clean_diag_text(path_display),
            host: target,
            entries,
        })
    }
}

/// Streams a hosts file line by line with bounded memory and explicit truncation safety:
/// - Lines exceeding `max_line_bytes` drop any incomplete trailing token before draining to `\n`.
/// - If `max_file_bytes` is reached mid-line (before `\n` and before true EOF), that incomplete
///   line is discarded so a cut hostname can never produce a false-positive exact match.
fn inspect_hosts_reader_with_limits<R: BufRead>(
    reader: &mut R,
    display_path: &str,
    accounts_host: &str,
    max_file_bytes: u64,
    max_line_bytes: usize,
) -> Option<DoctorHostsOverride> {
    let target = canonicalize_hostname(accounts_host);
    if target.is_empty() || max_file_bytes == 0 || max_line_bytes == 0 {
        return None;
    }

    let mut entries = Vec::new();
    let mut line_buf: Vec<u8> = Vec::new();
    let mut total_bytes: u64 = 0;
    let mut line_no: usize = 0;

    loop {
        line_buf.clear();
        let mut saw_any_byte = false;
        let mut hit_newline = false;
        let mut line_truncated = false;
        let mut line_trunc_delimited = false;
        let mut file_truncated = false;

        loop {
            if total_bytes >= max_file_bytes {
                // Check whether we landed on true EOF or actually truncated mid-line.
                let more_bytes = match reader.fill_buf() {
                    Ok(b) => !b.is_empty(),
                    Err(_) => return None,
                };
                if more_bytes {
                    file_truncated = true;
                }
                break;
            }
            let buf = match reader.fill_buf() {
                Ok(b) => b,
                Err(_) => return None,
            };
            if buf.is_empty() {
                break;
            }
            saw_any_byte = true;

            let remaining_file = (max_file_bytes - total_bytes) as usize;
            let window_len = buf.len().min(remaining_file);
            let window = &buf[..window_len];

            let (consume_len, found_nl) = match window.iter().position(|&b| b == b'\n') {
                Some(pos) => (pos + 1, true),
                None => (window_len, false),
            };

            let slice = &window[..consume_len];
            let content_slice = if found_nl {
                &slice[..slice.len() - 1]
            } else {
                slice
            };

            if !line_truncated {
                let space = max_line_bytes.saturating_sub(line_buf.len());
                if content_slice.len() <= space {
                    line_buf.extend_from_slice(content_slice);
                } else {
                    line_buf.extend_from_slice(&content_slice[..space]);
                    let next_byte = content_slice[space];
                    line_trunc_delimited = next_byte.is_ascii_whitespace() || next_byte == b'#';
                    line_truncated = true;
                }
            }

            reader.consume(consume_len);
            total_bytes += consume_len as u64;

            if found_nl {
                hit_newline = true;
                break;
            }
        }

        if !saw_any_byte {
            break;
        }
        line_no += 1;

        if file_truncated && !hit_newline {
            // Do not evaluate a line cut mid-stream by the total-file byte budget.
            break;
        }

        if line_truncated && !line_trunc_delimited {
            // Drop any incomplete trailing token split across `max_line_bytes`.
            if let Some(last_ws) = line_buf.iter().rposition(|b| b.is_ascii_whitespace()) {
                line_buf.truncate(last_ws);
            } else {
                line_buf.clear();
            }
        }

        if line_buf.last() == Some(&b'\r') {
            line_buf.pop();
        }
        let line_str = String::from_utf8_lossy(&line_buf);
        if let Some(entry) = parse_hosts_line(&line_str, line_no, &target) {
            entries.push(entry);
        }

        if file_truncated {
            break;
        }
    }

    if entries.is_empty() {
        None
    } else {
        Some(DoctorHostsOverride {
            path: clean_diag_text(display_path),
            host: target,
            entries,
        })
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
    use std::fs;
    use std::os::windows::fs::MetadataExt;
    const FILE_ATTRIBUTE_REPARSE_POINT: u32 = 0x0400;

    let lmeta = fs::symlink_metadata(path).ok()?;
    if !lmeta.file_type().is_file() || (lmeta.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT) != 0
    {
        return None;
    }
    let file = File::open(path).ok()?;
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

/// Reads the OS hosts file strictly read-only, atomically refusing symlinks and non-regular files
/// (including FIFOs without blocking) and streaming lines with bounded memory.
pub fn inspect_hosts_file_readonly(
    path: &Path,
    display_path: &str,
    accounts_host: &str,
) -> Option<DoctorHostsOverride> {
    let file = open_hosts_file_readonly(path)?;
    let mut reader = BufReader::new(file);
    inspect_hosts_reader_with_limits(
        &mut reader,
        display_path,
        accounts_host,
        MAX_HOSTS_FILE_BYTES,
        MAX_HOSTS_LINE_BYTES,
    )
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
    let started = Instant::now();
    let budget_ms = if probe_timeout_ms == 0 {
        MAX_CLOUD_PROBE_TIMEOUT_MS
    } else {
        probe_timeout_ms.min(MAX_CLOUD_PROBE_TIMEOUT_MS)
    };
    let env_secrets = known_secret_values(env, &[]);

    let raw_runtime_url = non_blank_env(env, "PDD_RUNTIME_URL").unwrap_or(DEFAULT_RUNTIME_URL);
    let raw_accounts_url = resolve_cloud_accounts_raw_url(env);

    let enrolled_accounts = providers_with_local_account(env, Path::new(home)).len();
    let mut findings = Vec::new();
    let mut has_accounts_url_error = false;

    let runtime_url = match validate_runtime_url_origin(raw_runtime_url) {
        Ok(origin) => clean_diag_text(&redact_secrets(&origin, &env_secrets)),
        Err(reason) => {
            let safe_raw = clean_diag_text(&redact_secrets(raw_runtime_url, &env_secrets));
            let msg = format!("Invalid PDD_RUNTIME_URL \"{safe_raw}\" ({reason})");
            let rem = "Unset PDD_RUNTIME_URL or set it to a valid https:// origin";
            findings.push(DoctorFinding {
                check: "cloud_access".to_string(),
                severity: "warn".to_string(),
                code: "cloud-runtime-url-invalid".to_string(),
                message: msg,
                path: None,
                remediation: Some(rem.to_string()),
            });
            safe_raw
        }
    };

    let validated_accounts = validate_accounts_url(&raw_accounts_url);
    let (accounts_url, accounts_host, hosts_override, reachability) = match validated_accounts {
        Err(reason) => {
            has_accounts_url_error = true;
            let safe_raw = clean_diag_text(&redact_secrets(&raw_accounts_url, &env_secrets));
            let msg = format!("Invalid Cloud Accounts URL \"{safe_raw}\" ({reason})");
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
                safe_raw,
                String::new(),
                None,
                DoctorCloudReachability::skipped(),
            )
        }
        Ok(endpoint) => {
            let safe_accounts_url =
                clean_diag_text(&redact_secrets(&endpoint.request_url, &env_secrets));
            let hosts_override = if endpoint.skip_hosts_check {
                None
            } else {
                let (fs_path, display_path) = match hosts_override_path {
                    Some((p, Some(display))) => (p.to_path_buf(), display.to_string()),
                    Some((p, None)) => (p.to_path_buf(), p.to_string_lossy().into_owned()),
                    None => resolve_hosts_file_path(env),
                };
                if hosts_override_path.is_none() && !fs_path.is_absolute() {
                    None
                } else {
                    inspect_hosts_file_readonly(&fs_path, &display_path, &endpoint.host)
                }
            };

            if let Some(ref ov) = hosts_override {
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

            let elapsed_ms = started.elapsed().as_millis().min(u64::MAX as u128) as u64;
            let remaining_ms = budget_ms.saturating_sub(elapsed_ms);
            let outcome = if remaining_ms == 0 {
                CloudProbeOutcome::failed(Vec::new(), true)
            } else {
                match probe_override {
                    Some(hook) => hook(&endpoint.request_url, remaining_ms),
                    None => probe_cloud_accounts_url(&endpoint.request_url, remaining_ms),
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
                endpoint.host,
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
            203.0.113.42 accounts.promptdriven.ai # old test server\n\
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

        // Blank SystemRoot must fall back to WINDIR, not C:\Windows.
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
    fn skips_hosts_check_for_exact_loopback_and_ip_literals_and_rejects_query_or_dotted_loopback() {
        for raw in [
            "http://127.0.0.1:8080",
            "http://localhost:8080",
            "http://[::1]:8080",
            "https://203.0.113.42",
            "https://[2001:db8::1]",
        ] {
            let ep = validate_accounts_url(raw).expect("valid endpoint");
            assert!(ep.skip_hosts_check, "expected skip_hosts_check for {raw}");
        }
        // Trailing-dot loopback and query/fragment URLs must be rejected.
        assert!(validate_accounts_url("http://localhost.:8080").is_err());
        assert!(validate_accounts_url("http://localhost...:8080").is_err());
        assert!(validate_accounts_url("https://accounts.promptdriven.ai/?token=secret").is_err());
        assert!(validate_accounts_url("https://accounts.promptdriven.ai/#frag").is_err());

        // Single trailing dot on an HTTPS FQDN canonicalizes consistently.
        let ep = validate_accounts_url("https://accounts.promptdriven.ai.").unwrap();
        assert!(!ep.skip_hosts_check);
        assert_eq!(ep.host, "accounts.promptdriven.ai");
    }

    #[test]
    fn streaming_reader_handles_large_hosts_files_and_never_false_matches_truncated_tokens() {
        // 1. Entry beyond 2 MiB is found cleanly when streaming up to 32 MiB.
        let padding = "127.0.0.1 ad-block-host-entry.example.invalid\n".repeat(60_000);
        assert!(padding.len() > 2 * 1024 * 1024);
        let full = format!("{padding}203.0.113.77 accounts.promptdriven.ai\n");
        let mut cursor = Cursor::new(full.as_bytes());
        let ov = inspect_hosts_reader_with_limits(
            &mut cursor,
            "/etc/hosts",
            "accounts.promptdriven.ai",
            MAX_HOSTS_FILE_BYTES,
            MAX_HOSTS_LINE_BYTES,
        )
        .expect("override past 2 MiB must be detected");
        assert_eq!(ov.entries.len(), 1);
        assert_eq!(ov.entries[0].line, 60_001);
        assert_eq!(ov.entries[0].address, "203.0.113.77");

        // 2. If total file cap slices `accounts.promptdriven.ai.evil.com` right after `.ai`,
        //    the incomplete line must be discarded with zero false positive.
        let line = "203.0.113.10 accounts.promptdriven.ai.evil.com\n";
        let cut_at = "203.0.113.10 accounts.promptdriven.ai".len() as u64;
        let mut cut_cursor = Cursor::new(line.as_bytes());
        assert!(
            inspect_hosts_reader_with_limits(
                &mut cut_cursor,
                "/etc/hosts",
                "accounts.promptdriven.ai",
                cut_at,
                MAX_HOSTS_LINE_BYTES,
            )
            .is_none(),
            "truncated final token must never produce a false-positive match"
        );

        // 3. Per-line cap slicing a token drops the partial token without corrupting next line.
        let long_and_next = format!(
            "203.0.113.10 {} accounts.promptdriven.ai.evil.com\n203.0.113.55 accounts.promptdriven.ai\n",
            "alias-a"
        );
        let line_cap = "203.0.113.10 alias-a accounts.promptdriven.ai".len();
        let mut lc_cursor = Cursor::new(long_and_next.as_bytes());
        let ov2 = inspect_hosts_reader_with_limits(
            &mut lc_cursor,
            "/etc/hosts",
            "accounts.promptdriven.ai",
            MAX_HOSTS_FILE_BYTES,
            line_cap,
        )
        .expect("subsequent line 2 must still be detected");
        assert_eq!(ov2.entries.len(), 1);
        assert_eq!(ov2.entries[0].line, 2);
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

        // Create a real FIFO (named pipe) and confirm it returns None immediately without hanging.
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
            start.elapsed() < std::time::Duration::from_secs(1),
            "FIFO inspection blocked"
        );
    }
}

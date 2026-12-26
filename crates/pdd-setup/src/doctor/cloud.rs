// Prompt: prompts/cli/doctor.prompt.md

use super::checks::DoctorFinding;
use crate::install::path_diag::clean_diag_text;
use pdd_accounts::cloud::client::DEFAULT_CLOUD_URL;
use pdd_accounts::cloud::state::read_cloud_accounts_state;
use pdd_infra::http::{
    diagnose_cloud_transport_error, probe_cloud_accounts_url, CloudProbeOutcome,
    CloudTransportErrorKind,
};
use pdd_infra::redact::redact_secrets;
use serde::Serialize;
use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::Read;
use std::net::IpAddr;
use std::path::{Path, PathBuf};
use url::{Host, Url};

const DEFAULT_RUNTIME_URL: &str = "https://runtime.promptdriven.ai";
const MAX_HOSTS_FILE_BYTES: u64 = 2 * 1024 * 1024;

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

fn env_get_ci<'a>(env: &'a BTreeMap<String, String>, key: &str) -> Option<&'a str> {
    env.get(key).map(String::as_str).or_else(|| {
        env.iter()
            .find(|(k, _)| k.eq_ignore_ascii_case(key))
            .map(|(_, v)| v.as_str())
    })
}

pub fn resolve_hosts_file_path(env: &BTreeMap<String, String>) -> (PathBuf, String) {
    #[cfg(any(test, debug_assertions))]
    if let Some(test_path) = env
        .get("PDD_TEST_HOSTS_FILE")
        .map(String::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        return (PathBuf::from(test_path), test_path.to_string());
    }

    let is_windows = cfg!(windows)
        || env_get_ci(env, "OS")
            .map(str::trim)
            .is_some_and(|v| v.eq_ignore_ascii_case("Windows_NT"));

    if is_windows {
        let base = env_get_ci(env, "SystemRoot")
            .or_else(|| env_get_ci(env, "WINDIR"))
            .map(str::trim)
            .filter(|s| !s.is_empty())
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

fn is_loopback_host(host: &str) -> bool {
    let bare = host
        .trim()
        .trim_matches(|c| c == '[' || c == ']')
        .trim_end_matches('.');
    bare.eq_ignore_ascii_case("localhost") || matches!(bare, "127.0.0.1" | "::1")
}

fn is_loopback_or_ip_literal(parsed: &Url, host: &str) -> bool {
    if is_loopback_host(host) {
        return true;
    }
    if matches!(parsed.host(), Some(Host::Ipv4(_) | Host::Ipv6(_))) {
        return true;
    }
    let bare = host
        .trim()
        .trim_matches(|c| c == '[' || c == ']')
        .trim_end_matches('.');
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
    url: String,
    host: String,
    skip_hosts_check: bool,
}

fn validate_accounts_url(raw: &str) -> Result<ValidatedAccountsEndpoint, String> {
    let normalized = raw.trim().trim_end_matches('/').to_string();
    let parsed = Url::parse(&normalized).map_err(|_| "invalid URL".to_string())?;
    if !parsed.username().is_empty() || parsed.password().is_some() {
        return Err("embedded credentials are not allowed".to_string());
    }
    let host = parsed
        .host_str()
        .map(|h| h.to_ascii_lowercase())
        .filter(|h| !h.is_empty())
        .ok_or_else(|| "missing host".to_string())?;
    let loopback = is_loopback_host(&host);
    if parsed.scheme() != "https" && !(parsed.scheme() == "http" && loopback) {
        return Err("only https:// or loopback http:// is allowed".to_string());
    }
    let skip_hosts_check = is_loopback_or_ip_literal(&parsed, &host);
    Ok(ValidatedAccountsEndpoint {
        url: normalized,
        host,
        skip_hosts_check,
    })
}

/// Parses hosts-file text strictly read-only for active exact-hostname overrides of
/// `accounts_host`, ignoring full-line and inline `#` comments and partial/subdomain names.
pub fn parse_hosts_overrides(
    content: &str,
    path_display: &str,
    accounts_host: &str,
) -> Option<DoctorHostsOverride> {
    let target = accounts_host
        .trim()
        .strip_suffix('.')
        .unwrap_or(accounts_host.trim())
        .to_ascii_lowercase();
    if target.is_empty() {
        return None;
    }

    let mut entries = Vec::new();
    for (idx, raw_line) in content.lines().enumerate() {
        let line = if idx == 0 {
            raw_line.trim_start_matches('\u{feff}')
        } else {
            raw_line
        };
        let active = line.split('#').next().unwrap_or("");
        let mut tokens = active.split_ascii_whitespace();
        let Some(raw_addr) = tokens.next() else {
            continue;
        };
        let matched = tokens.any(|tok| {
            let candidate = tok.strip_suffix('.').unwrap_or(tok);
            candidate.eq_ignore_ascii_case(&target)
        });
        if matched {
            entries.push(DoctorHostsOverrideEntry {
                line: idx + 1,
                address: clean_diag_text(raw_addr),
            });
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

/// Reads the OS hosts file strictly read-only, rejecting missing, empty, unreadable, or
/// non-regular files and bounding reads to `MAX_HOSTS_FILE_BYTES`.
pub fn inspect_hosts_file_readonly(
    path: &Path,
    display_path: &str,
    accounts_host: &str,
) -> Option<DoctorHostsOverride> {
    let meta = fs::metadata(path).ok()?;
    if !meta.is_file() {
        return None;
    }
    let file = File::open(path).ok()?;
    let opened_meta = file.metadata().ok()?;
    if !opened_meta.is_file() {
        return None;
    }
    let mut buf = Vec::new();
    file.take(MAX_HOSTS_FILE_BYTES).read_to_end(&mut buf).ok()?;
    if buf.is_empty() {
        return None;
    }
    let content = String::from_utf8_lossy(&buf);
    parse_hosts_overrides(&content, display_path, accounts_host)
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
    let raw_runtime_url = env
        .get("PDD_RUNTIME_URL")
        .map(String::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or(DEFAULT_RUNTIME_URL);
    let raw_accounts_url = env
        .get("PDD_ACCOUNTS_URL")
        .or_else(|| env.get("PDD_CLOUD_URL"))
        .map(String::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or(DEFAULT_CLOUD_URL);

    let enrolled_accounts = providers_with_local_account(env, Path::new(home)).len();
    let mut findings = Vec::new();
    let mut has_url_error = false;

    let runtime_url = match validate_runtime_url_origin(raw_runtime_url) {
        Ok(origin) => origin,
        Err(reason) => {
            has_url_error = true;
            let safe_raw = clean_diag_text(&redact_secrets(raw_runtime_url, &[]));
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

    let validated_accounts = validate_accounts_url(raw_accounts_url);
    let (accounts_url, accounts_host, hosts_override, reachability) = match validated_accounts {
        Err(reason) => {
            has_url_error = true;
            let safe_raw = clean_diag_text(&redact_secrets(raw_accounts_url, &[]));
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
            let hosts_override = if endpoint.skip_hosts_check {
                None
            } else {
                let (fs_path, display_path) = match hosts_override_path {
                    Some((p, Some(display))) => (p.to_path_buf(), display.to_string()),
                    Some((p, None)) => (p.to_path_buf(), p.to_string_lossy().into_owned()),
                    None => resolve_hosts_file_path(env),
                };
                inspect_hosts_file_readonly(&fs_path, &display_path, &endpoint.host)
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

            let outcome = match probe_override {
                Some(hook) => hook(&endpoint.url, probe_timeout_ms),
                None => probe_cloud_accounts_url(&endpoint.url, probe_timeout_ms),
            };

            let reachability = match outcome {
                CloudProbeOutcome::Reachable { .. } => DoctorCloudReachability::ok(),
                CloudProbeOutcome::Failed {
                    error_chain,
                    is_timeout,
                } => {
                    let diag = diagnose_cloud_transport_error(
                        &endpoint.url,
                        &error_chain,
                        is_timeout,
                        &[],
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

            (endpoint.url, endpoint.host, hosts_override, reachability)
        }
    };

    if !gh_authenticated && !has_url_error {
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
    } else if gh_authenticated
        && enrolled_accounts == 0
        && !has_url_error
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

    #[test]
    fn hosts_parser_strips_comments_matches_exact_host_and_ignores_partials() {
        let text = "\u{feff}127.0.0.1 localhost\n\
            # 198.51.100.1 accounts.promptdriven.ai\n\
            203.0.113.42 accounts.promptdriven.ai # old test server\n\
            203.0.113.9 my-accounts.promptdriven.ai\n\
            203.0.113.10 sub.accounts.promptdriven.ai accounts.promptdriven.ai.evil.com\n\
            2001:db8::42 ACCOUNTS.PROMPTDRIVEN.AI.\n\
            203.0.113.99 accounts.promptdriven.ai..\n\
            198.51.100.88 alias1 accounts.promptdriven.ai accounts.promptdriven.ai\n";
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
            ]
        );
        assert_eq!(
            format_hosts_override_message(&ov),
            "/etc/hosts overrides accounts.promptdriven.ai (lines 3: 203.0.113.42, 6: 2001:db8::42, 8: 198.51.100.88)"
        );
    }

    #[test]
    fn resolves_windows_hosts_path_from_systemroot_windir_or_default() {
        let mut env = BTreeMap::new();
        env.insert("OS".to_string(), "Windows_NT".to_string());
        env.insert("SystemRoot".to_string(), r"C:\Windows\".to_string());
        assert_eq!(
            resolve_hosts_file_path(&env).1,
            r"C:\Windows\System32\drivers\etc\hosts"
        );

        env.remove("SystemRoot");
        env.insert("WINDIR".to_string(), r"D:\Win\".to_string());
        assert_eq!(
            resolve_hosts_file_path(&env).1,
            r"D:\Win\System32\drivers\etc\hosts"
        );

        env.remove("WINDIR");
        assert_eq!(
            resolve_hosts_file_path(&env).1,
            r"C:\Windows\System32\drivers\etc\hosts"
        );
    }

    #[test]
    fn skips_hosts_check_for_loopback_and_ip_literals() {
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
        let ep = validate_accounts_url("https://accounts.promptdriven.ai").unwrap();
        assert!(!ep.skip_hosts_check);
        assert_eq!(ep.host, "accounts.promptdriven.ai");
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
}

// Prompt: prompts/cli/login-pool.prompt.md

use crate::redact::{redact_secrets, strip_ansi};
use percent_encoding::percent_decode_str;
use regex::Regex;
use std::collections::HashSet;
use std::error::Error as StdError;
use std::io;
use std::net::IpAddr;
use std::net::SocketAddr;
use std::sync::{Condvar, Mutex, OnceLock};
use std::time::{Duration, Instant};
use url::Url;

pub const DEFAULT_CLOUD_ACCOUNTS_HOST: &str = "accounts.promptdriven.ai";
pub const MAX_CLOUD_PROBE_TIMEOUT_MS: u64 = 1_500;
pub const MAX_TRANSPORT_DETAIL_CHARS: usize = 300;

/// Returns `true` when `host` is an exact loopback host permitted for `http://` endpoints.
pub fn is_loopback_host(host: &str) -> bool {
    matches!(
        host.trim().to_ascii_lowercase().as_str(),
        "127.0.0.1" | "localhost" | "[::1]" | "::1"
    )
}

/// Idempotently canonicalizes a hostname by trimming whitespace, stripping a single trailing dot
/// (only when the host does not end with `..`), and lowercasing ASCII characters.
pub fn canonicalize_hostname(host: &str) -> String {
    let trimmed = host.trim();
    if trimmed.ends_with('.') && !trimmed.ends_with("..") {
        trimmed[..trimmed.len() - 1].to_ascii_lowercase()
    } else {
        trimmed.to_ascii_lowercase()
    }
}

/// Validated Cloud Accounts endpoint shared across `pdd-accounts`, `pdd doctor`, and
/// `probe_cloud_accounts_url`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedCloudAccountsEndpoint {
    /// Trimmed URL with trailing slashes removed.
    pub request_url: String,
    /// Canonicalized lowercase host with at most one trailing dot removed.
    pub host: String,
    /// `true` when the raw host was an exact loopback host (`localhost`, `127.0.0.1`, `::1`, `[::1]`).
    pub is_loopback: bool,
    /// `true` when the host is loopback or an IPv4/IPv6 literal (skip OS hosts-file lookup).
    pub is_loopback_or_ip: bool,
}

/// Validates a Cloud Accounts endpoint URL identically across the Accounts client,
/// standalone reachability probe, and `pdd doctor`.
pub fn validate_cloud_accounts_endpoint(
    raw: &str,
) -> Result<ValidatedCloudAccountsEndpoint, &'static str> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err("invalid URL");
    }
    if trimmed.contains('\u{FFFD}') || trimmed.chars().any(char::is_control) {
        return Err("invalid non-UTF-8 or control characters in URL");
    }
    let normalized = trimmed.trim_end_matches('/');
    let parsed = Url::parse(normalized).map_err(|_| "invalid URL")?;
    if !parsed.username().is_empty() || parsed.password().is_some() {
        return Err("embedded credentials are not allowed");
    }
    if parsed.query().is_some() || parsed.fragment().is_some() {
        return Err("query strings and fragments are not allowed");
    }
    let raw_host = parsed
        .host_str()
        .filter(|h| !h.is_empty())
        .ok_or("missing host")?;
    if raw_host.ends_with("..") {
        return Err("invalid trailing dots in host");
    }
    // Extract the untouched authority host substring from `normalized` BEFORE `Url::parse`
    // IPv4 canonicalization so abbreviated or trailing-dot IPv4 forms (`http://127.1`,
    // `http://127.0.0.1.`, `http://0x7f.0.0.1`) and `http://localhost.` are rejected identically.
    let raw_input_host = normalized
        .split_once("://")
        .map(|(_, rest)| rest.split(['/', '?', '#']).next().unwrap_or(""))
        .map(|auth| auth.rsplit_once('@').map_or(auth, |(_, h)| h))
        .map(|host_port| {
            if let Some(after_open) = host_port.strip_prefix('[') {
                after_open
                    .split_once(']')
                    .map(|(ipv6, _)| format!("[{ipv6}]"))
                    .unwrap_or_else(|| host_port.to_string())
            } else {
                host_port
                    .split_once(':')
                    .map_or(host_port, |(h, _)| h)
                    .to_string()
            }
        })
        .unwrap_or_default();
    let is_loopback = is_loopback_host(&raw_input_host) && is_loopback_host(raw_host);
    if parsed.scheme() != "https" && !(parsed.scheme() == "http" && is_loopback) {
        return Err("only https:// or loopback http:// is allowed");
    }
    let host = canonicalize_hostname(raw_host);
    if host.is_empty() {
        return Err("missing host");
    }
    let is_ip = matches!(parsed.host(), Some(url::Host::Ipv4(_) | url::Host::Ipv6(_)))
        || host
            .trim_matches(|c| c == '[' || c == ']')
            .parse::<IpAddr>()
            .is_ok();
    let is_loopback_or_ip = is_loopback || host == "localhost" || is_ip;
    Ok(ValidatedCloudAccountsEndpoint {
        request_url: normalized.to_string(),
        host,
        is_loopback,
        is_loopback_or_ip,
    })
}

/// Structured transport failure signals extracted directly from typed Rust errors in a
/// `std::error::Error::source()` / `io::Error::get_ref()` chain.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct TransportErrorSignals {
    pub is_certificate: bool,
    pub is_timeout: bool,
    pub is_connection_refused: bool,
}

/// Transport failure category for pre-response Cloud Accounts requests, ordered by
/// classification priority.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CloudTransportErrorKind {
    Certificate,
    Timeout,
    Dns,
    ConnectionRefused,
    Network,
}

impl CloudTransportErrorKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Certificate => "certificate",
            Self::Timeout => "timeout",
            Self::Dns => "dns",
            Self::ConnectionRefused => "connection_refused",
            Self::Network => "network",
        }
    }

    pub const fn code(self) -> &'static str {
        match self {
            Self::Certificate => "tls_error",
            Self::Timeout => "timeout",
            Self::Dns | Self::ConnectionRefused | Self::Network => "network_error",
        }
    }

    pub const fn retryable(self) -> bool {
        !matches!(self, Self::Certificate)
    }

    pub const fn next_step(self) -> &'static str {
        match self {
            Self::Certificate => {
                "This computer reached the wrong server. Check /etc/hosts, your VPN, or your Wi-Fi sign-in page."
            }
            Self::Timeout => "The server did not answer in time. Try again.",
            Self::Dns => "This computer cannot find the server. Check your internet connection.",
            Self::ConnectionRefused => {
                "The server refused the connection. Check /etc/hosts, your VPN, or proxy settings and try again."
            }
            Self::Network => "Check your internet connection, VPN, or firewall and try again.",
        }
    }
}

/// Redacted, user-facing diagnosis of a pre-response Cloud Accounts transport failure.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CloudTransportDiagnosis {
    pub code: &'static str,
    pub kind: CloudTransportErrorKind,
    pub retryable: bool,
    pub message: String,
    pub next_step: &'static str,
}

/// Outcome of a bounded, read-only, strict-TLS Cloud Accounts reachability probe.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CloudProbeOutcome {
    Reachable {
        status: u16,
    },
    Failed {
        error_chain: Vec<String>,
        is_timeout: bool,
        signals: TransportErrorSignals,
    },
}

impl CloudProbeOutcome {
    pub fn failed(error_chain: Vec<String>, is_timeout: bool) -> Self {
        Self::Failed {
            error_chain,
            is_timeout,
            signals: TransportErrorSignals {
                is_timeout,
                ..Default::default()
            },
        }
    }
}

const CERTIFICATE_MARKERS: &[&str] = &[
    "not valid for name",
    "no alternative certificate subject name matches",
    "certificate subject name",
    "hostname mismatch",
    "wrong host",
    "notvalidforname",
    "unknown issuer",
    "unknownissuer",
    "self-signed",
    "self signed",
    "unable to get local issuer",
    "invalid peer certificate",
    "certificate verify failed",
    "certificate has expired",
    "certificate expired",
    "certificateexpired",
    "cert expired",
    "certificate is not yet valid",
    "notvalidyet",
    "invalid certificate",
    "bad certificate",
    "badcertificate",
    "badcertificatestatusresponse",
    "badcertificatehashvalue",
    "certificate unknown",
    "certificateunknown",
    "certificate revoked",
    "certificaterevoked",
    "unsupported certificate",
    "unsupportedcertificate",
    "certificate required",
    "certificaterequired",
    "no certificate",
    "nocertificate",
    "certificate unobtainable",
    "certificateunobtainable",
    "unknownca",
    "unrecognized name",
    "unrecognizedname",
    "unrecognised name",
    "unrecognisedname",
    "x509:",
    "ssl certificate problem",
];

const TIMEOUT_MARKERS: &[&str] = &["timed out", "timeout", "deadline has elapsed"];

const DNS_MARKERS: &[&str] = &[
    "dns error",
    "failed to lookup address information",
    "name or service not known",
    "nodename nor servname provided",
    "no such host",
    "nxdomain",
    "temporary failure in name resolution",
    "enotfound",
    "eai_again",
    "could not resolve host",
    "getaddrinfo",
];

const CONNECTION_REFUSED_MARKERS: &[&str] =
    &["connection refused", "econnrefused", "actively refused"];

fn is_rustls_certificate_error(err: &rustls::Error) -> bool {
    matches!(
        err,
        rustls::Error::InvalidCertificate(_)
            | rustls::Error::AlertReceived(
                rustls::AlertDescription::NoCertificate
                    | rustls::AlertDescription::BadCertificate
                    | rustls::AlertDescription::UnsupportedCertificate
                    | rustls::AlertDescription::CertificateRevoked
                    | rustls::AlertDescription::CertificateExpired
                    | rustls::AlertDescription::CertificateUnknown
                    | rustls::AlertDescription::UnknownCA
                    | rustls::AlertDescription::CertificateUnobtainable
                    | rustls::AlertDescription::UnrecognisedName
                    | rustls::AlertDescription::BadCertificateStatusResponse
                    | rustls::AlertDescription::BadCertificateHashValue
                    | rustls::AlertDescription::CertificateRequired
            )
    )
}

/// Walks the entire finite error chain without arbitrary depth truncation.
///
/// - Inspects `io::Error::get_ref()` before `source()` because `std::io::Error::source()` skips
///   the contained custom error itself (such as `rustls::Error` wrapped by `tokio-rustls`).
/// - Tracks full fat-pointer identity (`*const (dyn StdError + 'static)`) so arbitrarily deep
///   nested zero-offset wrapper structs traverse completely while true pointer cycles terminate.
fn walk_error_chain_inner<'a>(
    err: &'a (dyn StdError + 'static),
    mut visit: impl FnMut(&'a (dyn StdError + 'static)),
) -> bool {
    let mut seen: HashSet<*const (dyn StdError + 'static)> = HashSet::new();
    let mut current: Option<&'a (dyn StdError + 'static)> = Some(err);
    while let Some(node) = current {
        let ptr: *const (dyn StdError + 'static) = node;
        if !seen.insert(ptr) {
            return true;
        }
        visit(node);
        current = node
            .downcast_ref::<io::Error>()
            .and_then(|io_err| io_err.get_ref().map(|e| e as &(dyn StdError + 'static)))
            .or_else(|| node.source());
    }
    false
}

fn source_chain_is_acyclic(err: &(dyn StdError + 'static)) -> bool {
    let mut seen: HashSet<*const (dyn StdError + 'static)> = HashSet::new();
    let mut current: Option<&(dyn StdError + 'static)> = Some(err);
    while let Some(node) = current {
        let ptr: *const (dyn StdError + 'static) = node;
        if !seen.insert(ptr) {
            return false;
        }
        current = node.source();
    }
    true
}

pub fn walk_error_chain<'a>(
    err: &'a (dyn StdError + 'static),
    visit: impl FnMut(&'a (dyn StdError + 'static)),
) {
    let _ = walk_error_chain_inner(err, visit);
}

/// Walks the full `std::error::Error::source()` / `io::Error::get_ref()` chain from outermost to
/// innermost error.
pub fn collect_error_chain(err: &(dyn StdError + 'static)) -> Vec<String> {
    let mut chain = Vec::new();
    walk_error_chain(err, |node| {
        chain.push(node.to_string());
    });
    chain
}

/// Extracts structured certificate, timeout, and connection-refused signals from the full
/// error chain (including inner errors stored inside `io::Error::get_ref()`).
///
/// Only invokes `reqwest::Error::is_timeout()` after verifying the underlying `source()` chain is
/// acyclic, since reqwest traverses `source()` without cycle tracking.
pub fn collect_structured_transport_signals(
    err: &(dyn StdError + 'static),
) -> TransportErrorSignals {
    let mut signals = TransportErrorSignals::default();
    let mut reqwest_errors: Vec<&reqwest::Error> = Vec::new();
    let saw_cycle = walk_error_chain_inner(err, |node| {
        if let Some(tls_err) = node.downcast_ref::<rustls::Error>() {
            if is_rustls_certificate_error(tls_err) {
                signals.is_certificate = true;
            }
        }
        if let Some(req_err) = node.downcast_ref::<reqwest::Error>() {
            reqwest_errors.push(req_err);
        }
        if let Some(io_err) = node.downcast_ref::<io::Error>() {
            match io_err.kind() {
                io::ErrorKind::TimedOut => signals.is_timeout = true,
                io::ErrorKind::ConnectionRefused => signals.is_connection_refused = true,
                _ => {}
            }
        }
    });
    if !saw_cycle {
        for req_err in reqwest_errors {
            if source_chain_is_acyclic(req_err) && req_err.is_timeout() {
                signals.is_timeout = true;
            }
        }
    }
    signals
}

/// Returns `true` when any error in the full chain reports a timeout.
pub fn error_chain_has_timeout(err: &(dyn StdError + 'static)) -> bool {
    collect_structured_transport_signals(err).is_timeout
}

fn sanitize_single_line(raw: &str) -> String {
    let stripped = strip_ansi(raw);
    let mut cleaned = String::with_capacity(stripped.len());
    for ch in stripped.chars() {
        let code = ch as u32;
        if code <= 0x1f || (0x7f..=0x9f).contains(&code) {
            cleaned.push(' ');
        } else {
            cleaned.push(ch);
        }
    }
    cleaned.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn truncate_chars(text: &str, max_chars: usize) -> String {
    if text.chars().count() <= max_chars {
        return text.to_string();
    }
    if max_chars <= 3 {
        return text.chars().take(max_chars).collect();
    }
    let prefix: String = text.chars().take(max_chars - 3).collect();
    format!("{}...", prefix.trim_end())
}

fn is_reqwest_url_wrapper(entry: &str) -> bool {
    entry
        .trim()
        .to_ascii_lowercase()
        .starts_with("error sending request for url")
}

/// Removes parenthesized HTTP(S) URLs from `entry` using balanced parenthesis tracking (and exact
/// removal of `known_url` when wrapped in parens), so paths containing parentheses such as
/// `(https://h/seat(alpha)timeout)` are stripped completely while trailing diagnostic text after
/// the closing parenthesis is preserved.
pub fn strip_wrapper_urls(entry: &str, known_url: &str) -> String {
    let mut working = entry.to_string();
    let trimmed_url = known_url.trim();
    if !trimmed_url.is_empty() {
        let wrapped = format!("({trimmed_url})");
        if working.contains(&wrapped) {
            working = working.replace(&wrapped, "");
        }
        if let Ok(parsed) = Url::parse(trimmed_url) {
            let normalized = parsed.as_str();
            if normalized != trimmed_url {
                let wrapped_norm = format!("({normalized})");
                if working.contains(&wrapped_norm) {
                    working = working.replace(&wrapped_norm, "");
                }
            }
            let normalized_no_slash = normalized.trim_end_matches('/');
            if normalized_no_slash != normalized && normalized_no_slash != trimmed_url {
                let wrapped_no_slash = format!("({normalized_no_slash})");
                if working.contains(&wrapped_no_slash) {
                    working = working.replace(&wrapped_no_slash, "");
                }
            }
        }
    }

    let bytes = working.as_bytes();
    let mut out = String::with_capacity(working.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'(' {
            let mut j = i + 1;
            while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            let rest = &working[j..];
            let lower_prefix: String = rest
                .chars()
                .take(8)
                .collect::<String>()
                .to_ascii_lowercase();
            if lower_prefix.starts_with("http://") || lower_prefix.starts_with("https://") {
                let mut depth = 1usize;
                let mut k = j;
                let mut matched_end = None;
                while k < bytes.len() {
                    let b = bytes[k];
                    if b.is_ascii_whitespace() {
                        break;
                    }
                    if b == b'(' {
                        depth += 1;
                    } else if b == b')' {
                        depth -= 1;
                        if depth == 0 {
                            matched_end = Some(k + 1);
                            break;
                        }
                    }
                    k += 1;
                }
                if let Some(end_idx) = matched_end {
                    i = end_idx;
                    continue;
                }
            }
        }
        let ch = working[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

fn extract_target_host(raw_url: &str) -> String {
    let trimmed = raw_url.trim();
    if trimmed.is_empty() {
        return DEFAULT_CLOUD_ACCOUNTS_HOST.to_string();
    }
    if let Ok(parsed) = Url::parse(trimmed) {
        if let Some(host) = parsed.host_str() {
            let clean = canonicalize_hostname(&sanitize_single_line(host));
            if !clean.is_empty() {
                return clean;
            }
        }
    }
    // Fallback for malformed URLs: strip scheme, userinfo, path, query, fragment, and port.
    let without_scheme = trimmed.split_once("://").map_or(trimmed, |(_, rest)| rest);
    let authority = without_scheme.split(['/', '?', '#']).next().unwrap_or("");
    let host_port = authority
        .rsplit_once('@')
        .map_or(authority, |(_, rest)| rest);
    let host = if let Some(rest) = host_port.strip_prefix('[') {
        rest.split_once(']')
            .map(|(ipv6, _)| format!("[{ipv6}]"))
            .unwrap_or_else(|| host_port.to_string())
    } else {
        host_port
            .split_once(':')
            .map_or(host_port, |(h, _)| h)
            .to_string()
    };
    let clean = canonicalize_hostname(&sanitize_single_line(&host));
    if clean.is_empty() {
        DEFAULT_CLOUD_ACCOUNTS_HOST.to_string()
    } else {
        clean
    }
}

fn push_raw_and_decoded(out: &mut Vec<String>, raw: &str) {
    if raw.is_empty() {
        return;
    }
    out.push(raw.to_string());
    let decoded = percent_decode_str(raw).decode_utf8_lossy();
    if !decoded.is_empty() && decoded.as_ref() != raw {
        out.push(decoded.into_owned());
    }
}

fn collect_url_embedded_secrets(raw_url: &str) -> Vec<String> {
    static QUERY_SECRET_KEY_RE: OnceLock<Regex> = OnceLock::new();
    let key_re = QUERY_SECRET_KEY_RE.get_or_init(|| {
        Regex::new(
            r"(?i)token|password|secret|api[_-]?key|authorization|cookie|credential|^(?:key|auth|signature|sig)$",
        )
        .expect("valid regex")
    });
    let trimmed = raw_url.trim();
    let mut out = Vec::new();
    if let Ok(parsed) = Url::parse(trimmed) {
        if !parsed.username().is_empty() {
            push_raw_and_decoded(&mut out, parsed.username());
        }
        if let Some(pass) = parsed.password() {
            push_raw_and_decoded(&mut out, pass);
        }
        for (k, v) in parsed.query_pairs() {
            if !v.is_empty() && key_re.is_match(&k) {
                out.push(v.into_owned());
            }
        }
        // Decode query keys before applying the secret-key matcher, then register both raw
        // (percent-encoded) and percent-decoded values.
        if let Some(raw_query) = parsed.query() {
            for pair in raw_query.split('&') {
                if let Some((raw_k, raw_v)) = pair.split_once('=') {
                    let decoded_k = percent_decode_str(raw_k).decode_utf8_lossy();
                    if key_re.is_match(raw_k) || key_re.is_match(&decoded_k) {
                        push_raw_and_decoded(&mut out, raw_v);
                    }
                }
            }
        }
    } else {
        // Syntactic fallback for malformed URLs so credentials and secret query values that also
        // appear independently in diagnostic details are still registered for redaction.
        if let Some((_, after_scheme)) = trimmed.split_once("://") {
            let auth_end = after_scheme
                .find(['/', '?', '#'])
                .unwrap_or(after_scheme.len());
            let authority = &after_scheme[..auth_end];
            if let Some((userinfo, _)) = authority.rsplit_once('@') {
                if let Some((user, pass)) = userinfo.split_once(':') {
                    push_raw_and_decoded(&mut out, user);
                    push_raw_and_decoded(&mut out, pass);
                } else {
                    push_raw_and_decoded(&mut out, userinfo);
                }
            }
        }
        if let Some((_, after_q)) = trimmed.split_once('?') {
            let raw_query = after_q.split_once('#').map_or(after_q, |(q, _)| q);
            for pair in raw_query.split('&') {
                if let Some((raw_k, raw_v)) = pair.split_once('=') {
                    let decoded_k = percent_decode_str(raw_k).decode_utf8_lossy();
                    if key_re.is_match(raw_k) || key_re.is_match(&decoded_k) {
                        push_raw_and_decoded(&mut out, raw_v);
                    }
                }
            }
        }
    }
    out
}

fn any_matches(entries: &[String], markers: &[&str]) -> bool {
    entries.iter().any(|entry| {
        let lower = entry.to_ascii_lowercase();
        markers.iter().any(|marker| lower.contains(marker))
    })
}

fn matches_certificate_markers(entries: &[String]) -> bool {
    static UNKNOWN_CA_RE: OnceLock<Regex> = OnceLock::new();
    let unknown_ca_re =
        UNKNOWN_CA_RE.get_or_init(|| Regex::new(r"(?i)\bunknown\s+ca\b").expect("valid regex"));
    any_matches(entries, CERTIFICATE_MARKERS)
        || entries.iter().any(|entry| unknown_ca_re.is_match(entry))
}

/// Inspects the full outer-and-inner `error_chain` plus structured transport signals of a
/// pre-response Cloud Accounts transport failure, classifies it in strict priority order, and
/// returns a redacted plain-English diagnosis
/// (`prompts/cli/login-pool.prompt.md#diagnose_cloud_transport_error`).
pub fn diagnose_cloud_transport_error_with_signals(
    url: &str,
    error_chain: &[String],
    signals: TransportErrorSignals,
    secrets: &[String],
) -> CloudTransportDiagnosis {
    let raw_host = extract_target_host(url);
    let mut effective_secrets: Vec<String> =
        secrets.iter().filter(|s| !s.is_empty()).cloned().collect();
    effective_secrets.extend(collect_url_embedded_secrets(url));

    let non_blank: Vec<(&str, String)> = error_chain
        .iter()
        .filter_map(|raw| {
            let cleaned = sanitize_single_line(raw);
            if cleaned.is_empty() {
                None
            } else {
                Some((raw.as_str(), cleaned))
            }
        })
        .collect();

    // Strip parenthesized URLs from every entry before classification so hostnames or paths
    // inside `(https://...)` never trigger false markers, while diagnostic text appended to a
    // wrapper still participates in full-chain classification priority.
    let scan_entries: Vec<String> = non_blank
        .iter()
        .map(|(_, cleaned)| strip_wrapper_urls(cleaned, url))
        .collect();

    let kind = if signals.is_certificate || matches_certificate_markers(&scan_entries) {
        CloudTransportErrorKind::Certificate
    } else if signals.is_timeout || any_matches(&scan_entries, TIMEOUT_MARKERS) {
        CloudTransportErrorKind::Timeout
    } else if any_matches(&scan_entries, DNS_MARKERS) {
        CloudTransportErrorKind::Dns
    } else if signals.is_connection_refused
        || any_matches(&scan_entries, CONNECTION_REFUSED_MARKERS)
    {
        CloudTransportErrorKind::ConnectionRefused
    } else {
        CloudTransportErrorKind::Network
    };

    // Select raw un-collapsed display detail so secrets containing multi-space or tab runs match
    // during redaction before whitespace normalization and final 300-character truncation.
    let raw_detail: String = if let Some((raw, _)) = non_blank
        .iter()
        .rev()
        .find(|(_, cleaned)| !is_reqwest_url_wrapper(cleaned))
    {
        (*raw).to_string()
    } else if let Some((raw, _)) = non_blank.last() {
        strip_wrapper_urls(raw, url)
    } else {
        String::new()
    };
    // Strip ANSI escape sequences and turn non-whitespace control bytes (e.g. NUL) into spaces
    // BEFORE `redact_secrets` (whose control-char stripper would otherwise remove ESC before
    // `strip_ansi` sees CSI sequences), while preserving spaces/tabs/newlines so multi-whitespace
    // secrets still match during redaction.
    let pre_redacted_detail: String = strip_ansi(&raw_detail)
        .chars()
        .map(|ch| {
            let code = ch as u32;
            if (code <= 0x1f && !matches!(ch, '\t' | '\n' | '\r')) || (0x7f..=0x9f).contains(&code)
            {
                ' '
            } else {
                ch
            }
        })
        .collect();
    let collapsed_detail =
        sanitize_single_line(&redact_secrets(&pre_redacted_detail, &effective_secrets));
    // Re-redact after whitespace normalization so newline/tab-split multi-word secrets
    // (e.g. `correct horse\nbattery staple`) are caught before truncation.
    let redacted_detail = redact_secrets(&collapsed_detail, &effective_secrets);
    let trimmed_detail = redacted_detail.trim_end_matches('.').trim();
    let detail = truncate_chars(trimmed_detail, MAX_TRANSPORT_DETAIL_CHARS);

    // Redact dynamic fields (`host` and `detail`) independently so fixed English prose and
    // `next_step` are never corrupted by short URL credentials and the 300-char detail cap holds.
    let collapsed_host = sanitize_single_line(&redact_secrets(&raw_host, &effective_secrets));
    let safe_host = redact_secrets(&collapsed_host, &effective_secrets);
    let host = if safe_host.is_empty() {
        DEFAULT_CLOUD_ACCOUNTS_HOST.to_string()
    } else {
        safe_host
    };

    let next_step = kind.next_step();
    let message = match kind {
        CloudTransportErrorKind::Certificate => {
            if detail.is_empty() {
                format!(
                    "Cloud Accounts unreachable (wrong TLS certificate for {host}). {next_step}"
                )
            } else {
                format!(
                    "Cloud Accounts unreachable (wrong TLS certificate for {host}): {detail}. {next_step}"
                )
            }
        }
        CloudTransportErrorKind::Timeout => {
            format!("Cloud Accounts request timed out for {host}. {next_step}")
        }
        CloudTransportErrorKind::Dns => {
            if detail.is_empty() {
                format!("Cloud Accounts unreachable (DNS lookup failed for {host}). {next_step}")
            } else {
                format!(
                    "Cloud Accounts unreachable (DNS lookup failed for {host}): {detail}. {next_step}"
                )
            }
        }
        CloudTransportErrorKind::ConnectionRefused => {
            if detail.is_empty() {
                format!("Cloud Accounts unreachable (connection refused for {host}). {next_step}")
            } else {
                format!(
                    "Cloud Accounts unreachable (connection refused for {host}): {detail}. {next_step}"
                )
            }
        }
        CloudTransportErrorKind::Network => {
            if detail.is_empty() {
                format!("Cloud Accounts unreachable (network error for {host}). {next_step}")
            } else {
                format!(
                    "Cloud Accounts unreachable (network error for {host}): {detail}. {next_step}"
                )
            }
        }
    };

    CloudTransportDiagnosis {
        code: kind.code(),
        kind,
        retryable: kind.retryable(),
        message,
        next_step,
    }
}

/// Inspects the full outer-and-inner `error_chain` of a pre-response Cloud Accounts transport
/// failure, classifies it in strict priority order, and returns a redacted plain-English
/// diagnosis (`prompts/cli/login-pool.prompt.md#diagnose_cloud_transport_error`).
pub fn diagnose_cloud_transport_error(
    url: &str,
    error_chain: &[String],
    is_timeout: bool,
    secrets: &[String],
) -> CloudTransportDiagnosis {
    diagnose_cloud_transport_error_with_signals(
        url,
        error_chain,
        TransportErrorSignals {
            is_timeout,
            ..Default::default()
        },
        secrets,
    )
}

/// Diagnoses a `reqwest::Error` by walking its full error chain.
pub fn diagnose_reqwest_error(
    url: &str,
    err: &reqwest::Error,
    secrets: &[String],
) -> CloudTransportDiagnosis {
    let chain = collect_error_chain(err);
    let signals = collect_structured_transport_signals(err);
    diagnose_cloud_transport_error_with_signals(url, &chain, signals, secrets)
}

/// Diagnoses an `io::Error` from response-body reading by walking its full error chain.
pub fn diagnose_io_error(
    url: &str,
    err: &io::Error,
    secrets: &[String],
) -> CloudTransportDiagnosis {
    let chain = collect_error_chain(err);
    let mut signals = collect_structured_transport_signals(err);
    if err.kind() == io::ErrorKind::TimedOut {
        signals.is_timeout = true;
    }
    if err.kind() == io::ErrorKind::ConnectionRefused {
        signals.is_connection_refused = true;
    }
    diagnose_cloud_transport_error_with_signals(url, &chain, signals, secrets)
}

/// Starts a blocking client that leaves redirect responses with the original caller, disables
/// reqwest's internal HTTP/2 protocol retries so application retry budgets stay exact, and
/// enables automatic gzip request advertising and transparent decompression.
pub fn no_redirect_client_builder() -> reqwest::blocking::ClientBuilder {
    reqwest::blocking::Client::builder()
        .redirect(reqwest::redirect::Policy::none())
        .retry(reqwest::retry::never())
        .gzip(true)
}

/// Lazily initializes a process-wide blocking client without caching transient initialization
/// failures or calling `unreachable!()`.
fn get_or_build_shared_client(
    cell: &'static OnceLock<reqwest::blocking::Client>,
    init_lock: &'static Mutex<()>,
    build: impl FnOnce() -> Result<reqwest::blocking::Client, reqwest::Error>,
) -> Result<&'static reqwest::blocking::Client, reqwest::Error> {
    if let Some(client) = cell.get() {
        return Ok(client);
    }
    let _guard = init_lock.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(client) = cell.get() {
        return Ok(client);
    }
    let built = build()?;
    let _ = cell.set(built);
    Ok(cell.get().expect("client initialized"))
}

/// Process-wide pooled blocking HTTP client for Cloud Accounts calls (HTTP/2 + TLS keep-alive,
/// gzip enabled, redirects disabled, internal retries disabled, proxy disabled). Callers apply
/// per-request timeouts on each `RequestBuilder`.
pub fn shared_cloud_client() -> Result<&'static reqwest::blocking::Client, reqwest::Error> {
    static CLIENT: OnceLock<reqwest::blocking::Client> = OnceLock::new();
    static INIT_LOCK: Mutex<()> = Mutex::new(());
    get_or_build_shared_client(&CLIENT, &INIT_LOCK, || {
        no_redirect_client_builder().no_proxy().build()
    })
}

enum ProbeClientInitError {
    TimedOut,
    Build(Vec<String>),
}

struct ProbeClientInitState {
    in_flight: bool,
    last_error: Option<Vec<String>>,
}

/// Process-wide non-pooling blocking HTTP client dedicated to `pdd doctor` reachability probes.
/// Keeping this client alive for the process lifetime ensures `probe_cloud_accounts_url` never
/// blocks in `Client::drop` waiting on a stuck `getaddrinfo` `spawn_blocking` task after the
/// request timeout fires, and bounding first initialization via `Condvar::wait_timeout` keeps
/// cold-start client construction within the caller's single absolute `deadline`.
fn shared_probe_client_with_deadline(
    deadline: Instant,
) -> Result<&'static reqwest::blocking::Client, ProbeClientInitError> {
    static CLIENT: OnceLock<reqwest::blocking::Client> = OnceLock::new();
    static INIT_STATE: Mutex<ProbeClientInitState> = Mutex::new(ProbeClientInitState {
        in_flight: false,
        last_error: None,
    });
    static INIT_CONDVAR: Condvar = Condvar::new();

    if let Some(client) = CLIENT.get() {
        return Ok(client);
    }
    let mut state = INIT_STATE.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(client) = CLIENT.get() {
        return Ok(client);
    }
    if !state.in_flight {
        let Some(remaining) = deadline.checked_duration_since(Instant::now()) else {
            return Err(ProbeClientInitError::TimedOut);
        };
        if remaining.is_zero() {
            return Err(ProbeClientInitError::TimedOut);
        }
        state.in_flight = true;
        state.last_error = None;
        let spawn_res = std::thread::Builder::new()
            .name("pdd-probe-client-init".to_string())
            .spawn(|| {
                struct ResetInFlightGuard {
                    armed: bool,
                }
                impl Drop for ResetInFlightGuard {
                    fn drop(&mut self) {
                        if !self.armed {
                            return;
                        }
                        let mut guard = INIT_STATE.lock().unwrap_or_else(|e| e.into_inner());
                        if guard.in_flight {
                            guard.in_flight = false;
                            if guard.last_error.is_none() && CLIENT.get().is_none() {
                                guard.last_error =
                                    Some(vec!["probe HTTP client initialization panicked".into()]);
                            }
                            INIT_CONDVAR.notify_all();
                        }
                    }
                }
                let mut reset_guard = ResetInFlightGuard { armed: true };
                let res = no_redirect_client_builder()
                    .no_proxy()
                    .pool_max_idle_per_host(0)
                    .build();
                let mut guard = INIT_STATE.lock().unwrap_or_else(|e| e.into_inner());
                match res {
                    Ok(built) => {
                        let _ = CLIENT.set(built);
                        guard.last_error = None;
                    }
                    Err(err) => {
                        guard.last_error = Some(collect_error_chain(&err));
                    }
                }
                guard.in_flight = false;
                // Disarm BEFORE releasing `guard` so normal completion never races with a
                // subsequent caller's initialization attempt.
                reset_guard.armed = false;
                INIT_CONDVAR.notify_all();
            });
        if let Err(err) = spawn_res {
            state.in_flight = false;
            return Err(ProbeClientInitError::Build(vec![err.to_string()]));
        }
    }
    while state.in_flight {
        let Some(remaining) = deadline.checked_duration_since(Instant::now()) else {
            return Err(ProbeClientInitError::TimedOut);
        };
        if remaining.is_zero() {
            return Err(ProbeClientInitError::TimedOut);
        }
        let (next_state, wait_res) = INIT_CONDVAR
            .wait_timeout(state, remaining)
            .unwrap_or_else(|e| e.into_inner());
        state = next_state;
        if let Some(client) = CLIENT.get() {
            return Ok(client);
        }
        if wait_res.timed_out() {
            return Err(ProbeClientInitError::TimedOut);
        }
    }
    if let Some(client) = CLIENT.get() {
        Ok(client)
    } else {
        Err(ProbeClientInitError::Build(
            state
                .last_error
                .clone()
                .unwrap_or_else(|| vec!["failed to initialize probe HTTP client".to_string()]),
        ))
    }
}

fn execute_probe_with_client_deadline(
    client: &reqwest::blocking::Client,
    url: &str,
    deadline: Instant,
) -> CloudProbeOutcome {
    let endpoint = match validate_cloud_accounts_endpoint(url) {
        Ok(ep) => ep,
        Err(reason) => return CloudProbeOutcome::failed(vec![reason.to_string()], false),
    };
    let Some(remaining) = deadline.checked_duration_since(Instant::now()) else {
        return CloudProbeOutcome::failed(Vec::new(), true);
    };
    if remaining.is_zero() {
        return CloudProbeOutcome::failed(Vec::new(), true);
    }
    let bounded = remaining.min(Duration::from_millis(MAX_CLOUD_PROBE_TIMEOUT_MS));
    match client.head(&endpoint.request_url).timeout(bounded).send() {
        Ok(resp) => CloudProbeOutcome::Reachable {
            status: resp.status().as_u16(),
        },
        Err(err) => {
            let signals = collect_structured_transport_signals(&err);
            CloudProbeOutcome::Failed {
                error_chain: collect_error_chain(&err),
                is_timeout: signals.is_timeout,
                signals,
            }
        }
    }
}

#[cfg(test)]
fn execute_probe_with_client(
    client: &reqwest::blocking::Client,
    url: &str,
    timeout_ms: u64,
) -> CloudProbeOutcome {
    let bounded = Duration::from_millis(timeout_ms.clamp(1, MAX_CLOUD_PROBE_TIMEOUT_MS));
    execute_probe_with_client_deadline(client, url, Instant::now() + bounded)
}

/// Performs one bounded, read-only, strict-TLS reachability probe against `url` within a single
/// absolute `deadline` (capped at `MAX_CLOUD_PROBE_TIMEOUT_MS`, 1,500 ms) covering endpoint
/// validation, shared client initialization, and request execution.
pub fn probe_cloud_accounts_url_with_deadline(url: &str, deadline: Instant) -> CloudProbeOutcome {
    if let Err(reason) = validate_cloud_accounts_endpoint(url) {
        return CloudProbeOutcome::failed(vec![reason.to_string()], false);
    }
    let max_deadline = Instant::now() + Duration::from_millis(MAX_CLOUD_PROBE_TIMEOUT_MS);
    let capped_deadline = deadline.min(max_deadline);
    let client = match shared_probe_client_with_deadline(capped_deadline) {
        Ok(c) => c,
        Err(ProbeClientInitError::TimedOut) => {
            return CloudProbeOutcome::failed(Vec::new(), true);
        }
        Err(ProbeClientInitError::Build(chain)) => {
            return CloudProbeOutcome::failed(chain, false);
        }
    };
    execute_probe_with_client_deadline(client, url, capped_deadline)
}

/// Performs one bounded, read-only, strict-TLS reachability probe against `url` with
/// redirects disabled, internal retries disabled, no connection pooling reuse, zero auth headers
/// (rejecting any URL userinfo before building a request), and zero retries.
/// `timeout_ms` is strictly capped at `MAX_CLOUD_PROBE_TIMEOUT_MS` (1,500 ms), and uses a
/// non-dropping shared client so a hanging DNS lookup never blocks teardown past the deadline.
pub fn probe_cloud_accounts_url(url: &str, timeout_ms: u64) -> CloudProbeOutcome {
    let bounded = Duration::from_millis(timeout_ms.clamp(1, MAX_CLOUD_PROBE_TIMEOUT_MS));
    probe_cloud_accounts_url_with_deadline(url, Instant::now() + bounded)
}

/// Response returned by `forward_pinned_http_request`.
#[derive(Debug, Clone)]
pub struct PinnedHttpResponse {
    pub status: u16,
    pub reason: String,
    pub headers: Vec<(String, String)>,
    pub body: Vec<u8>,
}

/// Forward one HTTP/HTTPS request strictly to an already-validated `resolved_addr`
/// with redirects disabled (`Policy::none()`) and real `rustls` certificate verification
/// on `https` URLs. Never performs a second DNS lookup (eliminating DNS rebinding TOCTOU).
#[allow(clippy::too_many_arguments)]
pub fn forward_pinned_http_request(
    scheme: &str,
    host: &str,
    port: u16,
    resolved_addr: SocketAddr,
    method: &str,
    path: &str,
    headers: &[(String, String)],
    body: &[u8],
    timeout_ms: u64,
) -> Result<PinnedHttpResponse, String> {
    let client = no_redirect_client_builder()
        .no_gzip()
        .no_proxy()
        .resolve(host, resolved_addr)
        .timeout(Duration::from_millis(timeout_ms))
        .build()
        .map_err(|e| format!("Failed to build HTTP client: {e}"))?;

    let req_method = reqwest::Method::from_bytes(method.as_bytes())
        .map_err(|e| format!("Invalid HTTP method: {e}"))?;

    let authority = if (scheme == "https" && port == 443) || (scheme == "http" && port == 80) {
        host.to_string()
    } else {
        format!("{host}:{port}")
    };
    let clean_path = if path.starts_with('/') {
        path.to_string()
    } else {
        format!("/{path}")
    };
    let url = format!("{scheme}://{authority}{clean_path}");

    let mut req = client.request(req_method, &url);
    for (k, v) in headers {
        if k.eq_ignore_ascii_case("host") {
            continue;
        }
        req = req.header(k.as_str(), v.as_str());
    }
    if !body.is_empty() {
        req = req.body(body.to_vec());
    }

    let resp = req
        .send()
        .map_err(|e| format!("Upstream request failed: {e}"))?;
    let status = resp.status();
    let status_code = status.as_u16();
    let reason = status.canonical_reason().unwrap_or("OK").to_string();
    let mut out_headers = Vec::new();
    for (k, v) in resp.headers() {
        if let Ok(val) = v.to_str() {
            out_headers.push((k.as_str().to_string(), val.to_string()));
        }
    }
    let resp_body = resp
        .bytes()
        .map_err(|e| format!("Failed to read upstream body: {e}"))?
        .to_vec();

    Ok(PinnedHttpResponse {
        status: status_code,
        reason,
        headers: out_headers,
        body: resp_body,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fmt;
    use std::sync::Arc;
    use std::time::Instant;

    #[derive(Debug)]
    struct DeepWrapper {
        label: String,
        source: Option<Box<dyn StdError + Send + Sync>>,
    }

    impl fmt::Display for DeepWrapper {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str(&self.label)
        }
    }

    impl StdError for DeepWrapper {
        fn source(&self) -> Option<&(dyn StdError + 'static)> {
            self.source
                .as_deref()
                .map(|e| e as &(dyn StdError + 'static))
        }
    }

    #[derive(Debug)]
    struct ZeroOffsetWrap<T>(T);

    impl<T: StdError + 'static> fmt::Display for ZeroOffsetWrap<T> {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str("outer zero-offset wrapper")
        }
    }

    impl<T: StdError + 'static> StdError for ZeroOffsetWrap<T> {
        fn source(&self) -> Option<&(dyn StdError + 'static)> {
            Some(&self.0)
        }
    }

    #[derive(Debug)]
    struct SelfCyclicError;

    impl fmt::Display for SelfCyclicError {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str("self-cyclic error")
        }
    }

    impl StdError for SelfCyclicError {
        fn source(&self) -> Option<&(dyn StdError + 'static)> {
            static INSTANCE: SelfCyclicError = SelfCyclicError;
            Some(&INSTANCE)
        }
    }

    #[derive(Debug)]
    struct HangingDnsResolver;

    impl reqwest::dns::Resolve for HangingDnsResolver {
        fn resolve(&self, _name: reqwest::dns::Name) -> reqwest::dns::Resolving {
            Box::pin(async {
                std::thread::sleep(Duration::from_secs(5));
                let empty: Box<dyn Iterator<Item = SocketAddr> + Send> =
                    Box::new(std::iter::empty());
                Ok(empty)
            })
        }
    }

    #[test]
    fn diagnoses_certificate_mismatch_priority_and_redacts_secrets() {
        let diag = diagnose_cloud_transport_error(
            "https://accounts.promptdriven.ai/v1/accounts?refresh=true",
            &[
                "error sending request for url (https://accounts.promptdriven.ai/v1/accounts?refresh=true)".into(),
                "client error (Connect)".into(),
                "invalid peer certificate: certificate not valid for name \"accounts.promptdriven.ai\" (token fixture-cert-secret-4388)".into(),
            ],
            false,
            &["fixture-cert-secret-4388".into()],
        );
        assert_eq!(diag.code, "tls_error");
        assert_eq!(diag.kind, CloudTransportErrorKind::Certificate);
        assert!(!diag.retryable);
        assert_eq!(
            diag.next_step,
            "This computer reached the wrong server. Check /etc/hosts, your VPN, or your Wi-Fi sign-in page."
        );
        assert!(diag
            .message
            .contains("wrong TLS certificate for accounts.promptdriven.ai"));
        assert!(diag.message.contains("not valid for name"));
        assert!(diag.message.contains(diag.next_step));
        assert!(!diag.message.contains("fixture-cert-secret-4388"));
        assert!(!diag.message.contains("error sending request for url"));
    }

    #[test]
    fn tls_close_notify_eof_and_handshake_eof_classify_as_retryable_network_error() {
        for raw in [
            "peer closed connection without sending TLS close_notify: https://docs.rs/rustls/latest/rustls/manual/_03_howto/index.html#unexpected-eof",
            "tls handshake eof",
            "SSL: unexpected eof while reading",
            "webpki generic io wrapper",
        ] {
            let diag = diagnose_cloud_transport_error(
                "https://accounts.promptdriven.ai/v1/accounts",
                &[
                    "error sending request for url (https://accounts.promptdriven.ai/v1/accounts)"
                        .into(),
                    raw.into(),
                ],
                false,
                &[],
            );
            assert_eq!(
                diag.kind,
                CloudTransportErrorKind::Network,
                "must NOT misclassify `{raw}` as certificate"
            );
            assert_eq!(diag.code, "network_error", "raw={raw}");
            assert!(diag.retryable, "raw={raw}");
        }
    }

    #[test]
    fn wrapper_with_appended_certificate_error_beats_separate_timeout_entry() {
        let diag = diagnose_cloud_transport_error(
            "https://accounts.promptdriven.ai/v1/accounts",
            &[
                "error sending request for url (https://accounts.promptdriven.ai/v1/accounts): invalid peer certificate: UnknownIssuer".into(),
                "operation timed out".into(),
            ],
            true,
            &[],
        );
        assert_eq!(diag.kind, CloudTransportErrorKind::Certificate);
        assert_eq!(diag.code, "tls_error");
        assert!(!diag.retryable);
    }

    #[test]
    fn wrapper_url_with_parentheses_does_not_leak_markers_into_classification() {
        let diag = diagnose_cloud_transport_error(
            "https://accounts.promptdriven.ai/seat(alpha)timeout",
            &[
                "error sending request for url (https://accounts.promptdriven.ai/seat(alpha)timeout)".into(),
                "tcp connect error: Connection refused (os error 111)".into(),
            ],
            false,
            &[],
        );
        assert_eq!(diag.kind, CloudTransportErrorKind::ConnectionRefused);
        assert_eq!(diag.code, "network_error");
    }

    #[test]
    fn extracts_rustls_alerts_wrapped_inside_io_error_get_ref() {
        for alert in [
            rustls::AlertDescription::UnrecognisedName,
            rustls::AlertDescription::CertificateExpired,
            rustls::AlertDescription::UnsupportedCertificate,
            rustls::AlertDescription::CertificateRequired,
            rustls::AlertDescription::NoCertificate,
            rustls::AlertDescription::CertificateUnobtainable,
        ] {
            let io_err = io::Error::new(
                io::ErrorKind::InvalidData,
                rustls::Error::AlertReceived(alert),
            );
            let outer = DeepWrapper {
                label: "hyper connect error".to_string(),
                source: Some(Box::new(io_err)),
            };
            let signals = collect_structured_transport_signals(&outer);
            assert!(
                signals.is_certificate,
                "structured signal missed rustls alert {alert:?} inside io::Error"
            );
            let chain = collect_error_chain(&outer);
            let diag = diagnose_cloud_transport_error_with_signals(
                "https://accounts.promptdriven.ai/v1/accounts",
                &chain,
                signals,
                &[],
            );
            assert_eq!(diag.kind, CloudTransportErrorKind::Certificate);
            assert_eq!(diag.code, "tls_error");
            assert!(!diag.retryable);
        }
    }

    #[test]
    fn walks_deep_heap_and_nested_zero_offset_chains_and_stops_on_cycles() {
        // 1. 80 heap-allocated wrappers around a rustls certificate error.
        let leaf = rustls::Error::InvalidCertificate(rustls::CertificateError::UnknownIssuer);
        let mut node: Box<dyn StdError + Send + Sync> = Box::new(leaf);
        for i in 0..80 {
            node = Box::new(DeepWrapper {
                label: format!("neutral wrapper {i}"),
                source: Some(node),
            });
        }
        let chain = collect_error_chain(node.as_ref());
        assert_eq!(chain.len(), 81);
        let signals = collect_structured_transport_signals(node.as_ref());
        assert!(signals.is_certificate);

        // 2. Deep nested zero-offset wrappers sharing one data pointer (>64 levels!).
        macro_rules! nest_zero_offset {
            ($base:expr, $($t:tt)*) => {{
                let v = $base;
                nest_zero_offset!(@step v; $($t)*)
            }};
            (@step $v:expr; ) => { $v };
            (@step $v:expr; x $($rest:tt)*) => {
                nest_zero_offset!(@step ZeroOffsetWrap($v); $($rest)*)
            };
        }
        let deep_zero = nest_zero_offset!(
            io::Error::new(
                io::ErrorKind::InvalidData,
                rustls::Error::AlertReceived(rustls::AlertDescription::UnrecognisedName)
            ),
            x x x x x x x x x x x x x x x x
            x x x x x x x x x x x x x x x x
            x x x x x x x x x x x x x x x x
            x x x x x x x x x x x x x x x x
            x x x x
        );
        let dz_signals = collect_structured_transport_signals(&deep_zero);
        assert!(
            dz_signals.is_certificate,
            "68 nested zero-offset wrappers must reach inner rustls alert without depth cutoff"
        );

        // 3. Direct self-cycle terminates immediately without hanging.
        let cyc_chain = collect_error_chain(&SelfCyclicError);
        assert!(!cyc_chain.is_empty() && cyc_chain.len() <= 2);
    }

    #[test]
    fn redacts_percent_encoded_and_decoded_userinfo_and_encoded_query_keys() {
        let url = "https://user%2Fname:pw%2Fsecret%204388@accounts.promptdriven.ai/v1/accounts?%74oken=q%2Fval%2099";
        let diag = diagnose_cloud_transport_error(
            url,
            &[
                format!("error sending request for url ({url})"),
                "peer rejected user/name and pw/secret 4388 with q/val 99 and q%2Fval%2099".into(),
            ],
            false,
            &[],
        );
        assert!(!diag.message.contains("user/name"), "{}", diag.message);
        assert!(!diag.message.contains("user%2Fname"), "{}", diag.message);
        assert!(!diag.message.contains("pw/secret 4388"), "{}", diag.message);
        assert!(!diag.message.contains("pw%2Fsecret"), "{}", diag.message);
        assert!(!diag.message.contains("q/val 99"), "{}", diag.message);
        assert!(!diag.message.contains("q%2Fval"), "{}", diag.message);
    }

    #[test]
    fn probe_rejects_url_userinfo_and_non_https_before_sending() {
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        listener.set_nonblocking(true).unwrap();

        let cred_outcome = probe_cloud_accounts_url(&format!("http://alice:pw@{addr}"), 500);
        assert!(matches!(cred_outcome, CloudProbeOutcome::Failed { .. }));
        assert!(
            listener.accept().is_err(),
            "probe must refuse URL with userinfo before connecting"
        );

        let query_outcome = probe_cloud_accounts_url(&format!("http://{addr}/?token=secret"), 500);
        assert!(matches!(query_outcome, CloudProbeOutcome::Failed { .. }));
        assert!(listener.accept().is_err());
    }

    #[test]
    fn shared_probe_client_returns_within_timeout_even_when_dns_hangs() {
        // Keep the custom-DNS client alive via OnceLock (same lifetime invariant as
        // `shared_probe_client`) so a 5-second blocking DNS lookup cannot stall caller return.
        static SLOW_DNS_CLIENT: OnceLock<reqwest::blocking::Client> = OnceLock::new();
        let client = SLOW_DNS_CLIENT.get_or_init(|| {
            no_redirect_client_builder()
                .no_proxy()
                .pool_max_idle_per_host(0)
                .dns_resolver(Arc::new(HangingDnsResolver))
                .build()
                .expect("slow dns client")
        });

        let start = Instant::now();
        let outcome = execute_probe_with_client(client, "https://hang-dns.example.invalid", 250);
        let elapsed = start.elapsed();
        assert!(
            elapsed < Duration::from_secs(2),
            "hanging DNS stalled probe return past deadline: {elapsed:?}"
        );
        match outcome {
            CloudProbeOutcome::Failed { is_timeout, .. } => {
                assert!(is_timeout, "expected timeout when DNS hangs");
            }
            other => panic!("expected timeout failure, got {other:?}"),
        }
    }

    #[test]
    fn canonicalize_hostname_is_idempotent_and_preserves_double_dot() {
        let once = canonicalize_hostname("ACCOUNTS.PROMPTDRIVEN.AI.");
        assert_eq!(once, "accounts.promptdriven.ai");
        assert_eq!(canonicalize_hostname(&once), "accounts.promptdriven.ai");

        let dbl = canonicalize_hostname("accounts.promptdriven.ai..");
        assert_eq!(dbl, "accounts.promptdriven.ai..");
        assert_eq!(canonicalize_hostname(&dbl), "accounts.promptdriven.ai..");
    }

    #[test]
    fn certificate_priority_beats_timeout_and_dns_and_conn_refused() {
        let diag = diagnose_cloud_transport_error(
            "https://accounts.promptdriven.ai/v1/accounts",
            &[
                "timed out: invalid peer certificate: UnknownIssuer".into(),
                "dns error: connection refused".into(),
            ],
            true,
            &[],
        );
        assert_eq!(diag.kind, CloudTransportErrorKind::Certificate);
        assert_eq!(diag.code, "tls_error");
        assert!(!diag.retryable);
    }

    #[test]
    fn timeout_priority_beats_dns_and_conn_refused() {
        let diag = diagnose_cloud_transport_error(
            "https://accounts.promptdriven.ai/v1/accounts/lease",
            &[
                "error sending request for url (https://accounts.promptdriven.ai/v1/accounts/lease)".into(),
                "operation timed out after dns error".into(),
            ],
            true,
            &[],
        );
        assert_eq!(diag.kind, CloudTransportErrorKind::Timeout);
        assert_eq!(diag.code, "timeout");
        assert!(diag.retryable);
        assert_eq!(
            diag.message,
            "Cloud Accounts request timed out for accounts.promptdriven.ai. The server did not answer in time. Try again."
        );
    }

    #[test]
    fn diagnoses_dns_failure_with_plain_english_next_step() {
        let diag = diagnose_cloud_transport_error(
            "https://accounts.promptdriven.ai/v1/accounts",
            &[
                "error sending request for url (https://accounts.promptdriven.ai/v1/accounts)".into(),
                "dns error: failed to lookup address information: nodename nor servname provided, or not known".into(),
            ],
            false,
            &[],
        );
        assert_eq!(diag.code, "network_error");
        assert_eq!(diag.kind, CloudTransportErrorKind::Dns);
        assert!(diag.retryable);
        assert_eq!(
            diag.next_step,
            "This computer cannot find the server. Check your internet connection."
        );
        assert!(diag
            .message
            .contains("DNS lookup failed for accounts.promptdriven.ai"));
        assert!(diag.message.contains("nodename nor servname provided"));
        assert!(diag.message.contains(diag.next_step));
    }

    #[test]
    fn diagnoses_connection_refused_and_strips_url_credentials_and_secrets() {
        let diag = diagnose_cloud_transport_error(
            "https://alice:fixture-url-pass-4388@accounts.promptdriven.ai/v1/accounts?token=fixture-tok-4388",
            &[
                "error sending request for url (https://alice:fixture-url-pass-4388@accounts.promptdriven.ai/v1/accounts?token=fixture-tok-4388)".into(),
                "tcp connect error: Connection refused (os error 61) for fixture-tok-4388 with Bearer secret-bearer-9999".into(),
            ],
            false,
            &["fixture-url-pass-4388".into(), "fixture-tok-4388".into()],
        );
        assert_eq!(diag.code, "network_error");
        assert_eq!(diag.kind, CloudTransportErrorKind::ConnectionRefused);
        assert!(diag.retryable);
        assert_eq!(
            diag.next_step,
            "The server refused the connection. Check /etc/hosts, your VPN, or proxy settings and try again."
        );
        assert!(diag
            .message
            .contains("connection refused for accounts.promptdriven.ai"));
        assert!(diag.message.contains("Connection refused"));
        assert!(!diag.message.contains("fixture-url-pass-4388"));
        assert!(!diag.message.contains("fixture-tok-4388"));
        assert!(!diag.message.contains("secret-bearer-9999"));
        assert!(!diag.message.contains("alice:"));
    }

    #[test]
    fn diagnoses_generic_network_error_and_sanitizes_control_bytes_and_newlines() {
        let diag = diagnose_cloud_transport_error(
            "https://ACCOUNTS.PROMPTDRIVEN.AI/v1/accounts",
            &[
                "error sending request for url (https://ACCOUNTS.PROMPTDRIVEN.AI/v1/accounts)"
                    .into(),
                "\x1b[31mconnection reset\r\nby\x00peer\tnow\x1b[0m".into(),
            ],
            false,
            &[],
        );
        assert_eq!(diag.code, "network_error");
        assert_eq!(diag.kind, CloudTransportErrorKind::Network);
        assert!(diag.retryable);
        assert_eq!(
            diag.message,
            "Cloud Accounts unreachable (network error for accounts.promptdriven.ai): connection reset by peer now. Check your internet connection, VPN, or firewall and try again."
        );
        assert!(!diag.message.contains('\n'));
        assert!(!diag.message.contains('\r'));
        assert!(!diag.message.contains('\x1b'));
        assert!(!diag.message.contains('\0'));
    }

    #[test]
    fn wrapper_hostname_does_not_cause_false_classification() {
        let diag = diagnose_cloud_transport_error(
            "https://timeout-cert-dns.example.invalid/v1/accounts",
            &[
                "error sending request for url (https://timeout-cert-dns.example.invalid/v1/accounts)".into(),
                "tcp connect error: Connection refused (os error 111)".into(),
            ],
            false,
            &[],
        );
        assert_eq!(diag.kind, CloudTransportErrorKind::ConnectionRefused);
        assert_eq!(diag.code, "network_error");
    }

    #[test]
    fn empty_error_chain_omits_colon_detail_and_uses_default_host_when_blank() {
        let diag = diagnose_cloud_transport_error("", &[], false, &[]);
        assert_eq!(diag.kind, CloudTransportErrorKind::Network);
        assert_eq!(
            diag.message,
            "Cloud Accounts unreachable (network error for accounts.promptdriven.ai). Check your internet connection, VPN, or firewall and try again."
        );
        assert!(!diag.message.contains(": ."));
    }

    #[test]
    fn wrapper_only_chain_strips_parenthesized_url_and_redacts_percent_encoded_secrets() {
        let diag = diagnose_cloud_transport_error(
            "https://alice:pw-super-secret@accounts.promptdriven.ai/v1/accounts?token=tok%20encoded%2Fsecret",
            &[
                "error sending request for url (https://alice:pw-super-secret@accounts.promptdriven.ai/v1/accounts?token=tok%20encoded%2Fsecret)".into(),
            ],
            false,
            &[],
        );
        assert_eq!(diag.kind, CloudTransportErrorKind::Network);
        assert!(!diag.message.contains("pw-super-secret"));
        assert!(!diag.message.contains("tok%20encoded"));
        assert!(!diag.message.contains("tok encoded"));
        assert!(!diag.message.contains("alice:"));
        assert!(!diag.message.contains("/v1/accounts"));
    }

    #[test]
    fn caps_oversized_certificate_detail_length() {
        let giant_san_list = format!(
            "invalid peer certificate: not valid for name; valid names: {}",
            "a.example.invalid, ".repeat(100)
        );
        let diag = diagnose_cloud_transport_error(
            "https://accounts.promptdriven.ai/v1/accounts",
            &[giant_san_list],
            false,
            &[],
        );
        assert_eq!(diag.kind, CloudTransportErrorKind::Certificate);
        assert!(
            diag.message.chars().count() <= MAX_TRANSPORT_DETAIL_CHARS + 200,
            "message unexpectedly long: {}",
            diag.message.len()
        );
        assert!(diag.message.contains("..."));
    }

    #[test]
    fn structured_signals_cover_all_12_certificate_alerts_including_unknown_ca() {
        let cert_alerts = [
            rustls::AlertDescription::NoCertificate,
            rustls::AlertDescription::BadCertificate,
            rustls::AlertDescription::UnsupportedCertificate,
            rustls::AlertDescription::CertificateRevoked,
            rustls::AlertDescription::CertificateExpired,
            rustls::AlertDescription::CertificateUnknown,
            rustls::AlertDescription::UnknownCA,
            rustls::AlertDescription::CertificateUnobtainable,
            rustls::AlertDescription::UnrecognisedName,
            rustls::AlertDescription::BadCertificateStatusResponse,
            rustls::AlertDescription::BadCertificateHashValue,
            rustls::AlertDescription::CertificateRequired,
        ];
        for alert in cert_alerts {
            let io_wrapped = io::Error::other(rustls::Error::AlertReceived(alert));
            let signals = collect_structured_transport_signals(&io_wrapped);
            assert!(
                signals.is_certificate,
                "expected is_certificate=true for AlertDescription::{alert:?}"
            );
        }

        let non_cert_alerts = [
            rustls::AlertDescription::CloseNotify,
            rustls::AlertDescription::HandshakeFailure,
            rustls::AlertDescription::ProtocolVersion,
            rustls::AlertDescription::InternalError,
        ];
        for alert in non_cert_alerts {
            let io_wrapped = io::Error::other(rustls::Error::AlertReceived(alert));
            let signals = collect_structured_transport_signals(&io_wrapped);
            assert!(
                !signals.is_certificate,
                "expected is_certificate=false for AlertDescription::{alert:?}"
            );
        }
    }

    #[test]
    fn unknown_ca_requires_word_boundary_so_unknown_cause_stays_retryable_network() {
        let cause = diagnose_cloud_transport_error(
            "https://accounts.promptdriven.ai/v1/accounts",
            &["TLS handshake EOF (unknown cause)".into()],
            false,
            &[],
        );
        assert_eq!(cause.kind, CloudTransportErrorKind::Network);
        assert_eq!(cause.code, "network_error");
        assert!(cause.retryable);

        let capability = diagnose_cloud_transport_error(
            "https://accounts.promptdriven.ai/v1/accounts",
            &["peer rejected unknown capability extension".into()],
            false,
            &[],
        );
        assert_eq!(capability.kind, CloudTransportErrorKind::Network);
        assert!(capability.retryable);

        let alert = diagnose_cloud_transport_error(
            "https://accounts.promptdriven.ai/v1/accounts",
            &["received fatal alert: unknown ca".into()],
            false,
            &[],
        );
        assert_eq!(alert.kind, CloudTransportErrorKind::Certificate);
        assert_eq!(alert.code, "tls_error");
        assert!(!alert.retryable);

        let compact = diagnose_cloud_transport_error(
            "https://accounts.promptdriven.ai/v1/accounts",
            &["received fatal alert: UnknownCA".into()],
            false,
            &[],
        );
        assert_eq!(compact.kind, CloudTransportErrorKind::Certificate);
        assert!(!compact.retryable);
    }

    #[test]
    fn strip_wrapper_urls_handles_normalized_url_with_unmatched_closing_paren() {
        let diag = diagnose_cloud_transport_error(
            "https://ACCOUNTS.PROMPTDRIVEN.AI:443/seat)timeout",
            &[
                "error sending request for url (https://accounts.promptdriven.ai/seat)timeout)"
                    .into(),
                "connection refused".into(),
            ],
            false,
            &[],
        );
        assert_eq!(
            diag.kind,
            CloudTransportErrorKind::ConnectionRefused,
            "normalized URL with unmatched ')' before timeout must not misclassify as timeout: {}",
            diag.message
        );
        assert_eq!(diag.code, "network_error");
    }

    #[test]
    fn short_url_password_and_whitespace_secret_preserve_template_and_300_char_detail_cap() {
        let long_detail = format!(
            "connect failed with secret sec  ret and pw ed: {}",
            "x".repeat(420)
        );
        let diag = diagnose_cloud_transport_error(
            "https://alice:ed@accounts.promptdriven.ai/v1/accounts",
            &[long_detail],
            false,
            &["sec  ret".to_string()],
        );
        assert_eq!(diag.kind, CloudTransportErrorKind::Network);
        assert!(
            diag.message.starts_with(
                "Cloud Accounts unreachable (network error for accounts.promptdriven.ai): "
            ),
            "static template must not be corrupted by short credential: {}",
            diag.message
        );
        assert!(
            diag.message.ends_with(diag.next_step),
            "next_step must stay intact: {}",
            diag.message
        );
        assert!(!diag.message.contains("sec  ret"));
        assert!(!diag.message.contains("[r[redacted]"));
        let prefix = "Cloud Accounts unreachable (network error for accounts.promptdriven.ai): ";
        let suffix = format!(". {}", diag.next_step);
        let detail_slice = diag
            .message
            .strip_prefix(prefix)
            .and_then(|s| s.strip_suffix(&suffix))
            .expect("expected structured message format");
        assert!(
            detail_slice.chars().count() <= MAX_TRANSPORT_DETAIL_CHARS,
            "detail exceeded 300-char cap ({} chars): {detail_slice}",
            detail_slice.chars().count()
        );
    }

    #[test]
    fn shared_endpoint_validator_enforces_consistent_rules() {
        let ok_default = validate_cloud_accounts_endpoint("https://accounts.promptdriven.ai/")
            .expect("valid default");
        assert_eq!(ok_default.request_url, "https://accounts.promptdriven.ai");
        assert_eq!(ok_default.host, "accounts.promptdriven.ai");
        assert!(!ok_default.is_loopback_or_ip);

        let ok_dot = validate_cloud_accounts_endpoint("https://ACCOUNTS.PROMPTDRIVEN.AI.")
            .expect("single trailing dot valid");
        assert_eq!(ok_dot.host, "accounts.promptdriven.ai");

        let ok_loop = validate_cloud_accounts_endpoint("http://127.0.0.1:8080")
            .expect("exact loopback http valid");
        assert!(ok_loop.is_loopback && ok_loop.is_loopback_or_ip);

        // `https://localhost.` keeps strict `is_loopback == false` (so `http://localhost.` stays
        // rejected) while marking `is_loopback_or_ip == true` so `pdd doctor` never flags the
        // standard OS `127.0.0.1 localhost` hosts entry.
        let ok_https_localhost_dot =
            validate_cloud_accounts_endpoint("https://localhost.").expect("https localhost. valid");
        assert_eq!(ok_https_localhost_dot.host, "localhost");
        assert!(!ok_https_localhost_dot.is_loopback);
        assert!(ok_https_localhost_dot.is_loopback_or_ip);

        for invalid in [
            "https://accounts.example.invalid..",
            "http://localhost.:8080",
            "http://accounts.example.invalid",
            "https://alice:pw@accounts.promptdriven.ai",
            "https://accounts.promptdriven.ai?token=abc",
            "https://accounts.promptdriven.ai#frag",
            "https://accounts.example.invalid/\u{FFFD}",
            "   ",
        ] {
            assert!(
                validate_cloud_accounts_endpoint(invalid).is_err(),
                "expected invalid endpoint to be rejected: {invalid:?}"
            );
        }
    }

    #[test]
    fn redact_secrets_handles_uppercase_schemes_encoded_malformed_queries_and_is_idempotent() {
        let upper = "HTTPS://alice:super-secret-4388@accounts.example.invalid/v1";
        let r1 = redact_secrets(upper, &[]);
        assert!(!r1.contains("super-secret-4388"), "{r1}");
        assert!(!r1.contains("alice:"), "{r1}");

        let malformed = "HTTPS://alice:pw-malformed-4388@bad:port/?%74oken=enc-tok-4388";
        let r2 = redact_secrets(malformed, &[]);
        assert!(!r2.contains("pw-malformed-4388"), "{r2}");
        assert!(!r2.contains("enc-tok-4388"), "{r2}");

        let secrets = vec!["super_long_secret_4388".to_string(), "ed".to_string()];
        let once = redact_secrets("seen super_long_secret_4388 and ed", &secrets);
        assert_eq!(once, "seen [redacted] and [redacted]");
        let twice = redact_secrets(&once, &secrets);
        assert_eq!(
            twice, once,
            "redaction must be idempotent for short secrets"
        );
    }

    #[test]
    fn short_known_credential_does_not_break_bearer_auth_or_url_redaction() {
        let input = "Authorization: Bearer opaque_cred_9999 and Bearer tok_4388 at HTTPS://alice:pw-4388@accounts.example.invalid/?%74oken=q-4388 with er";
        let secrets = vec!["er".to_string(), "ht".to_string(), "to".to_string()];
        let once = redact_secrets(input, &secrets);
        for leak in [
            "opaque_cred_9999",
            "tok_4388",
            "pw-4388",
            "q-4388",
            "alice:",
        ] {
            assert!(!once.contains(leak), "leaked {leak} in: {once}");
        }
        let twice = redact_secrets(&once, &secrets);
        assert_eq!(twice, once, "combined redaction must be idempotent");

        let prose_pass1 = redact_secrets("Bearer token", &["to".to_string()]);
        assert_eq!(prose_pass1, "Bearer [redacted]ken");
        let prose_pass2 = redact_secrets(&prose_pass1, &["to".to_string()]);
        assert_eq!(
            prose_pass2, prose_pass1,
            "Bearer prose with short secret must remain idempotent across passes"
        );

        let bare_bearer = redact_secrets("Bearer opaque_cred_9999 and er", &["er".to_string()]);
        assert_eq!(bare_bearer, "[redacted] and [redacted]");
        assert_eq!(
            redact_secrets(&bare_bearer, &["er".to_string()]),
            bare_bearer
        );

        let url_span = redact_secrets(
            "see https://user:pw@host.invalid/tail-secret-4388 ok",
            &["user:pw@host.invalid/tail-secret-4388".to_string()],
        );
        assert!(!url_span.contains("tail-secret-4388"), "{url_span}");
        assert!(!url_span.contains("user:pw"), "{url_span}");
    }

    #[test]
    fn diagnose_redacts_malformed_url_credentials_repeated_independently_in_detail() {
        let diag = diagnose_cloud_transport_error(
            "HTTPS://alice:malformed%20pw-4388@badhost:badport/v1?%74oken=enc%2Ftok-4388",
            &[
                "connect failed for user alice with pw malformed pw-4388 and token enc/tok-4388 (raw enc%2Ftok-4388)"
                    .into(),
            ],
            false,
            &[],
        );
        for leak in [
            "alice",
            "malformed pw-4388",
            "malformed%20pw-4388",
            "enc/tok-4388",
            "enc%2Ftok-4388",
        ] {
            assert!(
                !diag.message.contains(leak),
                "malformed URL credential {leak} leaked in diagnosis: {}",
                diag.message
            );
        }
    }

    #[test]
    fn shared_endpoint_validator_rejects_abbreviated_and_trailing_dot_ipv4_loopback() {
        for invalid in [
            "http://127.1:8080",
            "http://127.0.0.1.:8080",
            "http://0x7f.0.0.1:8080",
            "http://localhost.:8080",
        ] {
            assert!(
                validate_cloud_accounts_endpoint(invalid).is_err(),
                "non-exact loopback must be rejected: {invalid}"
            );
        }
        assert!(validate_cloud_accounts_endpoint("http://127.0.0.1:8080").is_ok());
        assert!(validate_cloud_accounts_endpoint("http://localhost:8080").is_ok());
        assert!(validate_cloud_accounts_endpoint("http://[::1]:8080").is_ok());
    }

    #[test]
    fn platform_env_lookup_is_case_insensitive_on_windows_and_case_sensitive_on_unix() {
        let mut env = std::collections::BTreeMap::new();
        env.insert(
            "Pdd_Accounts_Url".to_string(),
            "https://win.example.invalid".to_string(),
        );
        assert_eq!(
            crate::subprocess::lookup_env_var_for_platform(&env, "PDD_ACCOUNTS_URL", true),
            Some("https://win.example.invalid")
        );
        assert_eq!(
            crate::subprocess::lookup_env_var_for_platform(&env, "PDD_ACCOUNTS_URL", false),
            None
        );
    }

    #[test]
    fn overlapping_known_secrets_and_placeholder_boundary_redact_completely_and_idempotently() {
        let secrets = vec!["abc".to_string(), "bcdef".to_string()];
        let out = redact_secrets("prefix abcdef suffix", &secrets);
        assert_eq!(out, "prefix [redacted] suffix");
        assert_eq!(redact_secrets(&out, &secrets), out);

        // Short secret starting before `[redacted]` must never split `[redacted]`.
        let split_safe = redact_secrets("x[redacted]", &["x[re".to_string()]);
        assert_eq!(split_safe, "[redacted]");
        assert_eq!(
            redact_secrets(&split_safe, &["x[re".to_string()]),
            "[redacted]"
        );

        // Quoted key-value followed by punctuation must stay idempotent across repeated passes.
        let kv_pass1 = redact_secrets(r#"token="demo"."#, &[]);
        assert_eq!(kv_pass1, "token=[redacted].");
        let kv_pass2 = redact_secrets(&kv_pass1, &[]);
        assert_eq!(kv_pass2, kv_pass1);

        // Key-value values starting with `[redacted]` followed by secret chars must still redact.
        assert_eq!(
            redact_secrets("token=[redacted]suffix123", &[]),
            "token=[redacted]"
        );
        // Double-`@` userinfo and `+`-encoded query values stay redacted without wiping benign params.
        assert_eq!(
            redact_secrets("https://a@b:pw@example.invalid/v1?ok=1&token=a+b", &[]),
            "https://example.invalid/v1?ok=1&token=[redacted]"
        );
    }

    #[test]
    fn parser_normalized_triple_slash_and_backslash_url_userinfo_is_redacted() {
        for input in [
            "https:///alice:triple-slash-pw-4388@example.invalid/v1?token=q1-4388",
            r"https://\bob:backslash-pw-4388@example.invalid/v1?token=q2-4388",
            r"https://carol:pw-bs-4388@example.invalid\v1?%74oken=q3-4388",
            "HTTPS://///dave:five-slash-pw-4388@example.invalid/v1",
        ] {
            let redacted = redact_secrets(input, &[]);
            for leak in [
                "triple-slash-pw-4388",
                "backslash-pw-4388",
                "pw-bs-4388",
                "five-slash-pw-4388",
                "q1-4388",
                "q2-4388",
                "q3-4388",
                "alice:",
                "bob:",
                "carol:",
                "dave:",
            ] {
                assert!(
                    !redacted.contains(leak),
                    "parser-normalized URL credential {leak} leaked in {input} -> {redacted}"
                );
            }
            assert_eq!(
                redact_secrets(&redacted, &[]),
                redacted,
                "normalized URL redaction must be idempotent: {redacted}"
            );
        }

        // RFC 3986 apostrophe in userinfo (both unquoted and single-quoted) must be redacted
        // without swallowing adjacent single-quoted URLs or closing punctuation.
        assert_eq!(
            redact_secrets("https://o'connor:fixture-pass@proxy.example/v1", &[]),
            "https://proxy.example/v1"
        );
        assert_eq!(
            redact_secrets("'https://o'connor:fixture-pass@proxy.example/v1'", &[]),
            "'https://proxy.example/v1'"
        );
        assert_eq!(
            redact_secrets(
                "err('https://a:p1@ex.invalid/v1?ok=1','https://b:p2@ex.invalid/v2')",
                &[]
            ),
            "err('https://ex.invalid/v1?ok=1','https://ex.invalid/v2')"
        );
        let adj_q = redact_secrets(
            "err('https://a:p1@ex.invalid/v1?token=s1','https://b:p2@ex.invalid/v2')",
            &[],
        );
        assert_eq!(
            adj_q,
            "err('https://ex.invalid/v1?token=[redacted]','https://ex.invalid/v2')"
        );
        assert_eq!(redact_secrets(&adj_q, &[]), adj_q);

        // Quoted query param followed by `&ok=1`, closing `')`, and multi-param fragments must
        // preserve unrelated parameters & closing punctuation and stay strictly idempotent.
        for (input, expected) in [
            (
                "https://ex.invalid/v1?token='demo'&ok=1",
                "https://ex.invalid/v1?token=[redacted]&ok=1",
            ),
            (
                "err('https://ex.invalid/v1?token=s1')",
                "err('https://ex.invalid/v1?token=[redacted]')",
            ),
            (
                "https://ex.invalid/v1#token=s1&secret=s2&ok=1",
                "https://ex.invalid/v1#token=[redacted]&secret=[redacted]&ok=1",
            ),
        ] {
            let pass1 = redact_secrets(input, &[]);
            assert_eq!(pass1, expected, "pass1 mismatch for {input}");
            let pass2 = redact_secrets(&pass1, &[]);
            assert_eq!(pass2, expected, "pass2 must be idempotent for {input}");
        }

        // Double-quoted query values, multi-param OAuth fragments, nested URL credentials,
        // authorization query params, and short known secrets mangling `https://` must all
        // redact completely and stay strictly idempotent across repeated passes.
        for (input, expected) in [
            (
                r#"https://ex.invalid/v1?token="opaque-demo"&ok=1"#,
                "https://ex.invalid/v1?token=[redacted]&ok=1",
            ),
            (
                "https://ex.invalid/v1#token=s1&access_token=opaque-demo&ok=1",
                "https://ex.invalid/v1#token=[redacted]&access_token=[redacted]&ok=1",
            ),
            (
                "https://proxy.invalid/https://alice:opaque-demo@origin.invalid/v1",
                "https://proxy.invalid/https://origin.invalid/v1",
            ),
            (
                "err('https://ex.invalid/v1?authorization=s1&ok=1') failed",
                "err('https://ex.invalid/v1?authorization=[redacted]&ok=1') failed",
            ),
        ] {
            let pass1 = redact_secrets(input, &[]);
            assert_eq!(pass1, expected, "pass1 mismatch for {input}");
            let pass2 = redact_secrets(&pass1, &[]);
            assert_eq!(pass2, expected, "pass2 must be idempotent for {input}");
        }

        let short_ht = vec!["ht".to_string()];
        let ht_pass1 = redact_secrets("https://ex.invalid/v1?token=demo&ok=1", &short_ht);
        assert_eq!(
            ht_pass1,
            "[redacted]tps://ex.invalid/v1?token=[redacted]&ok=1"
        );
        assert_eq!(redact_secrets(&ht_pass1, &short_ht), ht_pass1);

        let ht_auth1 = redact_secrets("https://ex.invalid/v1?authorization=demo&ok=1", &short_ht);
        assert_eq!(
            ht_auth1,
            "[redacted]tps://ex.invalid/v1?authorization=[redacted]&ok=1"
        );
        assert_eq!(redact_secrets(&ht_auth1, &short_ht), ht_auth1);

        // Whitespace trailing diagnostic after `?authorization=...` with short secret `ht`,
        // and quoted param followed by `&authorization=...&ok=1 failed`, must stay bounded and
        // strictly idempotent across repeated passes.
        let ht_auth_ws1 =
            redact_secrets("https://ex.invalid/v1?authorization=demo failed", &short_ht);
        assert_eq!(
            ht_auth_ws1,
            "[redacted]tps://ex.invalid/v1?authorization=[redacted] failed"
        );
        assert_eq!(redact_secrets(&ht_auth_ws1, &short_ht), ht_auth_ws1);

        let quoted_then_auth = redact_secrets(
            r#"https://ex.invalid/v1?token="demo"&authorization=s1&ok=1 failed"#,
            &[],
        );
        assert_eq!(
            quoted_then_auth,
            "https://ex.invalid/v1?token=[redacted]&authorization=[redacted]&ok=1 failed"
        );
        assert_eq!(redact_secrets(&quoted_then_auth, &[]), quoted_then_auth);

        // Quoted query value followed by percent-encoded secret param (`%74oken=s1`) or `sig=s2`,
        // URL `?authorization=...` followed by a real `Authorization: Token s1` header on the same
        // line, and empty URL params (`?token= connection refused`) must all redact cleanly and
        // remain strictly idempotent across repeated passes.
        for (input, expected) in [
            (
                r#"https://ex.invalid/v1?token="demo"&%74oken=s1&sig=s2&ok=1 failed"#,
                "https://ex.invalid/v1?token=[redacted]&%74oken=[redacted]&sig=[redacted]&ok=1 failed",
            ),
            (
                "https://ex.invalid/v1?authorization=demo Authorization: Token s1",
                "https://ex.invalid/v1?authorization=[redacted] Authorization=[redacted]",
            ),
            (
                "https://ex.invalid/v1?token= connection refused",
                "https://ex.invalid/v1?token= connection refused",
            ),
        ] {
            let pass1 = redact_secrets(input, &[]);
            assert_eq!(pass1, expected, "pass1 mismatch for {input}");
            let pass2 = redact_secrets(&pass1, &[]);
            assert_eq!(pass2, expected, "pass2 must be idempotent for {input}");
        }

        // Combined empty URL param + short known secret obscuring `https://` must stay idempotent.
        let empty_ht1 =
            redact_secrets("https://ex.invalid/v1?token= connection refused", &short_ht);
        assert_eq!(
            empty_ht1,
            "[redacted]tps://ex.invalid/v1?token= connection refused"
        );
        assert_eq!(redact_secrets(&empty_ht1, &short_ht), empty_ht1);

        // Commented `.env`/shell lines (`#password = ...`, `#DB_PASSWORD = ...`, `&secret = ...`)
        // must still be redacted (never mistaken for URL params).
        for (input, leaked) in [
            ("#password = hunter2", "hunter2"),
            ("#DB_PASSWORD = s3cr3t-db", "s3cr3t-db"),
            ("#API_KEY= opaque-value", "opaque-value"),
            (r#"#password = "hunter2""#, "hunter2"),
            ("#authorization = rawtoken", "rawtoken"),
            ("&secret = hunter2", "hunter2"),
        ] {
            let p1 = redact_secrets(input, &[]);
            assert!(!p1.contains(leaked), "{input} leaked {leaked} -> {p1}");
            assert_eq!(redact_secrets(&p1, &[]), p1, "must be idempotent: {p1}");
        }

        // Quoted URL with obscured scheme followed by `:ECONNREFUSED` must stay idempotent
        // without erasing the diagnostic error code.
        let quoted_err1 = redact_secrets(
            r#"GET "https://ex.invalid/v1?token=demo":ECONNREFUSED"#,
            &short_ht,
        );
        assert_eq!(
            quoted_err1,
            r#"GET "[redacted]tps://ex.invalid/v1?token=[redacted]":ECONNREFUSED"#
        );
        assert_eq!(redact_secrets(&quoted_err1, &short_ht), quoted_err1);

        // URL userinfo whose username is a keyword (`token:demo@host`) must strip credentials
        // while keeping the destination host and path intact.
        let kw_user = redact_secrets("https://token:demo@proxy.example.invalid/v1", &[]);
        assert_eq!(kw_user, "https://proxy.example.invalid/v1");
        assert_eq!(redact_secrets(&kw_user, &[]), kw_user);

        // Multibyte whitespace (NBSP U+00A0) before a URL must never panic on UTF-8 boundary slicing.
        let nbsp = redact_secrets("GET\u{00A0}https://ex.invalid/v1?token=demo", &[]);
        assert_eq!(nbsp, "GET\u{00A0}https://ex.invalid/v1?token=[redacted]");
        assert_eq!(redact_secrets(&nbsp, &[]), nbsp);

        // Whitespace inside a quoted query value must not cut off subsequent percent-encoded or `sig` params.
        let quoted_ws = redact_secrets(
            r#"https://ex.invalid/v1?token="demo value"&%74oken=s1&sig=s2&ok=1 failed"#,
            &[],
        );
        assert_eq!(
            quoted_ws,
            "https://ex.invalid/v1?token=[redacted]&%74oken=[redacted]&sig=[redacted]&ok=1 failed"
        );
        assert_eq!(redact_secrets(&quoted_ws, &[]), quoted_ws);

        // Angle-bracketed URL with obscured scheme followed by `:ECONNREFUSED` must stay idempotent.
        let angle_err1 = redact_secrets(
            "GET <https://ex.invalid/v1?token=demo>:ECONNREFUSED",
            &short_ht,
        );
        assert_eq!(
            angle_err1,
            "GET <[redacted]tps://ex.invalid/v1?token=[redacted]>:ECONNREFUSED"
        );
        assert_eq!(redact_secrets(&angle_err1, &short_ht), angle_err1);

        // `authorization:demo@host` userinfo must strip credentials while keeping host, path, and diagnostic.
        let auth_user = redact_secrets(
            "https://authorization:demo@proxy.example.invalid/v1 connection refused",
            &[],
        );
        assert_eq!(
            auth_user,
            "https://proxy.example.invalid/v1 connection refused"
        );
        assert_eq!(redact_secrets(&auth_user, &[]), auth_user);

        // Single-quoted query values with spaces and OData apostrophe literals must keep
        // subsequent `%74oken` and `sig` params inside the URL span and stay idempotent.
        for (input, expected) in [
            (
                "https://ex.invalid/v1?token='demo value'&%74oken=s1&sig=s2&ok=1 failed",
                "https://ex.invalid/v1?token=[redacted]&%74oken=[redacted]&sig=[redacted]&ok=1 failed",
            ),
            (
                "https://ex.invalid/v1?$filter=startswith(name,'Alice')&sig=s2",
                "https://ex.invalid/v1?$filter=startswith(name,'Alice')&sig=[redacted]",
            ),
            (
                r#"GET "https://ex.invalid/?token=" password="fixture-pw" failed"#,
                r#"GET "https://ex.invalid/?token=" password=[redacted] failed"#,
            ),
            (
                r#"{"message":"Bearer opaque_demo","other":"[redacted]"}"#,
                r#"{"message":"[redacted]","other":"[redacted]"}"#,
            ),
        ] {
            let p1 = redact_secrets(input, &[]);
            assert_eq!(p1, expected, "pass1 mismatch for {input}");
            let p2 = redact_secrets(&p1, &[]);
            assert_eq!(p2, expected, "pass2 must be idempotent for {input}");
        }

        // Known secret matching an entire URL prefix (`https://ex.invalid/v1`) must still keep
        // `?authorization=... connection refused` strictly idempotent across passes.
        let url_prefix_secret = vec!["https://ex.invalid/v1".to_string()];
        let prefix_p1 = redact_secrets(
            "https://ex.invalid/v1?authorization=demo connection refused",
            &url_prefix_secret,
        );
        assert_eq!(
            prefix_p1,
            "[redacted]?authorization=[redacted] connection refused"
        );
        assert_eq!(redact_secrets(&prefix_p1, &url_prefix_secret), prefix_p1);

        // Shell-glued quotes, relative quoted URLs with empty params, JSON-escaped quoted query
        // values, OData doubled apostrophes, and quoted standalone Bearer/Basic tokens must all
        // redact completely on Pass 1 and stay strictly idempotent on Pass 2.
        for (input, expected) in [
            (
                r#"curl "https://api.example.invalid/v1?token="abc123def other"#,
                r#"curl "https://api.example.invalid/v1?token=[redacted] other"#,
            ),
            (
                "curl 'https://api.example.invalid/v1?token='abc123def other",
                "curl 'https://api.example.invalid/v1?token=[redacted] other",
            ),
            (
                r#"GET "/v1/accounts?token=" password="fixture-pw" failed"#,
                r#"GET "/v1/accounts?token=" password=[redacted] failed"#,
            ),
            (
                r#"{"url":"https://ex.invalid/?token=\"abc\""}"#,
                r#"{"url":"https://ex.invalid/?token=[redacted]"}"#,
            ),
            (
                "https://ex.invalid/v1?$filter=startswith(name,'O''Brien')&%74oken=s1&sig=s2",
                "https://ex.invalid/v1?$filter=startswith(name,'O''Brien')&%74oken=[redacted]&sig=[redacted]",
            ),
            (r#"Bearer "opaque_demo""#, "[redacted]"),
            ("Basic 'dGVzdDpwYXNz'", "[redacted]"),
        ] {
            let p1 = redact_secrets(input, &[]);
            assert_eq!(p1, expected, "pass1 mismatch for {input}");
            let p2 = redact_secrets(&p1, &[]);
            assert_eq!(p2, expected, "pass2 must be idempotent for {input}");
        }

        // Stripping URL userinfo must never reconstruct and emit an unredacted known secret.
        let hook_secret = vec!["https://hooks.example.invalid/incoming/opaque_demo".to_string()];
        let stripped_hook = redact_secrets(
            "https://alice:pw@hooks.example.invalid/incoming/opaque_demo",
            &hook_secret,
        );
        assert_eq!(stripped_hook, "[redacted]");
        assert_eq!(redact_secrets(&stripped_hook, &hook_secret), "[redacted]");

        // Prefixed `url=...` with a known URL prefix secret must keep `?authorization=...` idempotent.
        let prefixed_url1 = redact_secrets(
            "url=https://ex.invalid/v1?authorization=demo connection refused",
            &url_prefix_secret,
        );
        assert_eq!(
            prefixed_url1,
            "url=[redacted]?authorization=[redacted] connection refused"
        );
        assert_eq!(
            redact_secrets(&prefixed_url1, &url_prefix_secret),
            prefixed_url1
        );

        // Stray apostrophes earlier on the line, JSON-escaped Bearer/Basic tokens, spaced escaped
        // JSON query values, shell-glued `sig=` / `%74oken=` params, control-char splitting, and
        // origin-only known secrets followed by paths must all redact cleanly and stay idempotent.
        for (input, expected) in [
            (
                "Can't authenticate: password='my secret phrase'",
                "Can't authenticate: password=[redacted]",
            ),
            (
                r#"reason="can't connect" password='.demo-4388'"#,
                r#"reason="can't connect" password=[redacted]"#,
            ),
            (
                r#"{'msg': "can't connect", 'password': 'pass phrase'}"#,
                r#"{'msg': "can't connect", 'password=[redacted]}"#,
            ),
            (
                r#"echo "can't connect" && mysql --password='correct horse battery staple'"#,
                r#"echo "can't connect" && mysql --password=[redacted]"#,
            ),
            (
                r#"{"message":"Bearer \"opaque_demo\""}"#,
                r#"{"message":"[redacted]"}"#,
            ),
            (
                r#"{"message":"Basic \"dGVzdDpwYXNz\""}"#,
                r#"{"message":"[redacted]"}"#,
            ),
            (
                r#"{"url":"https://ex.invalid/?note=\"two words\"&%74oken=demo1&sig=demo2"}"#,
                r#"{"url":"https://ex.invalid/?note=\"two words\"&%74oken=[redacted]&sig=[redacted]"}"#,
            ),
            (
                r#"curl "https://ex.invalid/?sig="abc123def other"#,
                r#"curl "https://ex.invalid/?sig=[redacted] other"#,
            ),
            (
                "curl 'https://ex.invalid/?%74oken='abc123def other",
                "curl 'https://ex.invalid/?%74oken=[redacted] other",
            ),
        ] {
            let p1 = redact_secrets(input, &[]);
            assert_eq!(p1, expected, "pass1 mismatch for {input}");
            let p2 = redact_secrets(&p1, &[]);
            assert_eq!(p2, expected, "pass2 must be idempotent for {input}");
        }

        // Control-character removal must never assemble an unredacted known secret.
        let ctrl_secret = vec!["opaque_demo".to_string()];
        let ctrl_out = redact_secrets("opaque\u{0008}_demo", &ctrl_secret);
        assert_eq!(ctrl_out, "[redacted]");
        assert_eq!(redact_secrets(&ctrl_out, &ctrl_secret), "[redacted]");

        // Known secret matching only the URL origin (`https://ex.invalid`) followed by a path
        // must keep `?authorization=... connection refused` strictly idempotent across passes.
        let origin_secret = vec!["https://ex.invalid".to_string()];
        let origin_p1 = redact_secrets(
            "https://ex.invalid/v1?authorization=demo connection refused",
            &origin_secret,
        );
        assert_eq!(
            origin_p1,
            "[redacted]/v1?authorization=[redacted] connection refused"
        );
        assert_eq!(redact_secrets(&origin_p1, &origin_secret), origin_p1);

        // Escaped Base64 slashes in Basic/Bearer, unterminated quoted Bearer/Basic, escaped JSON
        // password assignments & nested JSON objects, URLs embedded inside larger JSON messages,
        // combined control-char + userinfo deletion, whitespace-normalized multi-word secrets,
        // and `[redacted]?ok=1#authorization=...` must all redact cleanly and stay idempotent.
        for (input, expected) in [
            (
                r#"{"message":"Basic \"dTphPz8\/\""}"#,
                r#"{"message":"[redacted]"}"#,
            ),
            (r#"Bearer "opaque_demo"#, "[redacted]"),
            (r#"Bearer \"abc123"#, "[redacted]"),
            (
                r#"{"message":"password=\"correct horse battery staple\""}"#,
                r#"{"message":"password=[redacted]"}"#,
            ),
            (
                r#"{"message":"{\"password\":\"opaque_demo\"}"}"#,
                r#"{"message":"{\"password=[redacted]}"}"#,
            ),
            (
                r#"{"message":"GET https://ex.invalid/?note=\"two words\"&%74oken=demo1&sig=demo2"}"#,
                r#"{"message":"GET https://ex.invalid/?note=\"two words\"&%74oken=[redacted]&sig=[redacted]"}"#,
            ),
        ] {
            let p1 = redact_secrets(input, &[]);
            assert_eq!(p1, expected, "pass1 mismatch for {input}");
            let p2 = redact_secrets(&p1, &[]);
            assert_eq!(p2, expected, "pass2 must be idempotent for {input}");
        }

        // Combined control-character removal + userinfo stripping must not expose a known secret.
        let combined_del = redact_secrets(
            "ht\u{0008}tps://alice:pw@hooks.example.invalid/incoming/opaque_demo",
            &hook_secret,
        );
        assert_eq!(combined_del, "[redacted]");
        assert_eq!(redact_secrets(&combined_del, &hook_secret), "[redacted]");

        // Whitespace normalization in transport diagnosis must not assemble a multi-word secret.
        let multi_word = vec!["correct horse battery staple".to_string()];
        let ws_diag = diagnose_cloud_transport_error(
            "https://accounts.promptdriven.ai",
            &["proxy rejected correct horse\nbattery staple".to_string()],
            false,
            &multi_word,
        );
        assert!(
            !ws_diag.message.contains("correct horse battery staple"),
            "newline-split multi-word secret leaked after whitespace normalization: {}",
            ws_diag.message
        );
        assert!(ws_diag.message.contains("proxy rejected [redacted]"));

        // Redacted origin followed by `?ok=1#authorization=...` must stay idempotent.
        let q_frag1 = redact_secrets(
            "https://ex.invalid?ok=1#authorization=demo connection refused",
            &origin_secret,
        );
        assert_eq!(
            q_frag1,
            "[redacted]?ok=1#authorization=[redacted] connection refused"
        );
        assert_eq!(redact_secrets(&q_frag1, &origin_secret), q_frag1);

        // Blank credential fields (multiline YAML/config/headers and same-line adjacent fields)
        // must not consume the following credential key and leave its secret exposed across passes.
        for (input, expected) in [
            (
                "access_token:\npassword: opaque_demo_4388",
                "access_token:\npassword=[redacted]",
            ),
            (
                "access_token:\r\npassword: opaque_demo_4388",
                "access_token:\r\npassword=[redacted]",
            ),
            (
                "access_token:   \t\n  password: opaque_demo_4388",
                "access_token:   \t\n  password=[redacted]",
            ),
            (
                "credential:\n  token: opaque_demo_4388",
                "credential:\n  token=[redacted]",
            ),
            (
                "authorization:\npassword: opaque_demo_4388",
                "authorization=[redacted]",
            ),
            ("Bearer\npassword: opaque_demo_4388", "[redacted]"),
            (
                "credential: Bearer\n  opaque_demo_4388",
                "credential=[redacted]",
            ),
            ("token:\n  opaque_demo_4388", "token=[redacted]"),
            (
                r#"{"access_token": {"token": "opaque_demo_4388"}}"#,
                r#"{"access_token": {"token=[redacted]}}"#,
            ),
            (
                r#"{"access_token":{"token": "opaque_demo_4388"}}"#,
                r#"{"access_token":{"token=[redacted]}}"#,
            ),
            (
                r#"{"credential": [{"password": "opaque_demo_4388"}]}"#,
                r#"{"credential": [{"password=[redacted]}]}"#,
            ),
            (
                r#"{"access_token": {"token": {"secret": "opaque_demo_4388"}}}"#,
                r#"{"access_token": {"token": {"secret=[redacted]}}}"#,
            ),
            (
                r#"{"access_token": {"nested":{"token": "opaque_demo_4388"}}}"#,
                r#"{"access_token=[redacted]}}}"#,
            ),
            (
                r#"secret: RAWSECRET{"token": "opaque_demo_4388"}"#,
                "secret=[redacted]}",
            ),
            (
                "access_token: password: opaque_demo_4388",
                "access_token: password=[redacted]",
            ),
            (
                "access_token: password = opaque_demo_4388",
                "access_token: password=[redacted]",
            ),
            (
                r#"access_token: password="two words""#,
                "access_token: password=[redacted]",
            ),
            (
                r#"access_token: "password": "opaque_demo_4388""#,
                r#"access_token: "password=[redacted]"#,
            ),
            (
                r#"access_token: \"password\":\"opaque_demo_4388\""#,
                r#"access_token: \"password=[redacted]"#,
            ),
            (
                r#"cookie="session_token=abc123; extra=raw_demo_4388""#,
                "cookie=[redacted]",
            ),
            ("cookie=session_token=abc123; path=/", "cookie=[redacted]"),
            (
                "Cookie: theme=light; sessionid=opaque_demo_4388",
                "Cookie=[redacted]",
            ),
            (
                "Set-Cookie: sid=opaque_demo_4388; HttpOnly; Secure",
                "Set-Cookie=[redacted]",
            ),
            (
                "Proxy-Authorization: Basic dXNlcjpwYXNz",
                "Proxy-Authorization=[redacted]",
            ),
            (
                "https://accounts.example.invalid/v1?cookie=opaque_demo_4388&ok=1",
                "https://accounts.example.invalid/v1?cookie=[redacted]&ok=1",
            ),
        ] {
            let p1 = redact_secrets(input, &[]);
            assert_eq!(p1, expected, "blank-field pass1 mismatch for {input:?}");
            assert!(
                !p1.contains("opaque_demo_4388")
                    && !p1.contains("two words")
                    && !p1.contains("raw_demo_4388"),
                "secret leaked on pass1 for {input:?}: {p1}"
            );
            let p2 = redact_secrets(&p1, &[]);
            assert_eq!(p2, expected, "blank-field pass2 mismatch for {input:?}");
        }

        // Transport diagnosis (which collapses newlines and re-redacts) must also keep blank
        // multiline credential fields from exposing the following password.
        let blank_diag = diagnose_cloud_transport_error(
            "https://accounts.promptdriven.ai",
            &["access_token:\npassword: opaque_demo_4388".to_string()],
            false,
            &[],
        );
        assert!(
            !blank_diag.message.contains("opaque_demo_4388"),
            "multiline blank field leaked in transport diagnosis: {}",
            blank_diag.message
        );
        assert!(blank_diag.message.contains("password=[redacted]"));

        let multiline_bearer_diag = diagnose_cloud_transport_error(
            "https://accounts.promptdriven.ai",
            &["credential: Bearer\n  opaque_demo_4388".to_string()],
            false,
            &[],
        );
        assert!(
            !multiline_bearer_diag.message.contains("opaque_demo_4388"),
            "multiline Bearer credential leaked in transport diagnosis: {}",
            multiline_bearer_diag.message
        );
        assert!(multiline_bearer_diag
            .message
            .contains("credential=[redacted]"));

        let multi_cookie_diag = diagnose_cloud_transport_error(
            "https://accounts.promptdriven.ai",
            &["Cookie: theme=light; sessionid=opaque_demo_4388".to_string()],
            false,
            &[],
        );
        assert!(
            !multi_cookie_diag.message.contains("opaque_demo_4388"),
            "multi-cookie header leaked session credential in transport diagnosis: {}",
            multi_cookie_diag.message
        );
        assert!(multi_cookie_diag.message.contains("Cookie=[redacted]"));
    }
}

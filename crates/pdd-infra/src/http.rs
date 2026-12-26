// Prompt: prompts/cli/login-pool.prompt.md

use crate::redact::{redact_secrets, strip_ansi};
use regex::Regex;
use std::collections::HashSet;
use std::error::Error as StdError;
use std::io;
use std::net::SocketAddr;
use std::sync::OnceLock;
use std::time::Duration;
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

/// Canonicalizes a hostname by trimming whitespace, stripping at most one trailing dot, and
/// lowercasing ASCII characters.
pub fn canonicalize_hostname(host: &str) -> String {
    let trimmed = host.trim();
    trimmed
        .strip_suffix('.')
        .unwrap_or(trimmed)
        .to_ascii_lowercase()
}

/// Structured transport failure signals extracted directly from typed Rust errors in a
/// `std::error::Error::source()` chain.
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
    "cert expired",
    "certificate is not yet valid",
    "notvalidyet",
    "invalid certificate",
    "bad certificate",
    "badcertificate",
    "certificate unknown",
    "certificateunknown",
    "certificate revoked",
    "certificaterevoked",
    "unsupported certificate",
    "unknown ca",
    "unknownca",
    "unrecognized name",
    "unrecognizedname",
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
                rustls::AlertDescription::BadCertificate
                    | rustls::AlertDescription::UnsupportedCertificate
                    | rustls::AlertDescription::CertificateRevoked
                    | rustls::AlertDescription::CertificateExpired
                    | rustls::AlertDescription::CertificateUnknown
                    | rustls::AlertDescription::UnknownCA
                    | rustls::AlertDescription::BadCertificateStatusResponse
                    | rustls::AlertDescription::UnrecognisedName
                    | rustls::AlertDescription::CertificateRequired
            )
    )
}

/// Walks the entire finite `std::error::Error::source()` chain without arbitrary depth truncation,
/// guarding against both multi-node cycles (`A -> B -> A`) and direct self-cycles (`A -> A`) while
/// still traversing zero-offset single-field wrapper structs (`Outer(Inner)` sharing a data pointer).
pub fn walk_error_chain<'a>(
    err: &'a (dyn StdError + 'static),
    mut visit: impl FnMut(&'a (dyn StdError + 'static)),
) {
    const MAX_CONSECUTIVE_SAME_ADDR: usize = 64;
    let mut visited_earlier: HashSet<*const ()> = HashSet::new();
    let mut prev_ptr: Option<*const ()> = None;
    let mut same_ptr_run: usize = 0;
    let mut current: Option<&'a (dyn StdError + 'static)> = Some(err);
    while let Some(node) = current {
        let ptr = (node as *const (dyn StdError + 'static)) as *const ();
        if prev_ptr == Some(ptr) {
            same_ptr_run += 1;
            if same_ptr_run > MAX_CONSECUTIVE_SAME_ADDR {
                break;
            }
        } else {
            if let Some(prev) = prev_ptr {
                visited_earlier.insert(prev);
            }
            if visited_earlier.contains(&ptr) {
                break;
            }
            prev_ptr = Some(ptr);
            same_ptr_run = 1;
        }
        visit(node);
        current = node.source();
    }
}

/// Walks the full `std::error::Error::source()` chain from outermost to innermost error.
pub fn collect_error_chain(err: &(dyn StdError + 'static)) -> Vec<String> {
    let mut chain = Vec::new();
    walk_error_chain(err, |node| {
        chain.push(node.to_string());
    });
    chain
}

/// Extracts structured certificate, timeout, and connection-refused signals from the full
/// `std::error::Error::source()` chain.
pub fn collect_structured_transport_signals(
    err: &(dyn StdError + 'static),
) -> TransportErrorSignals {
    let mut signals = TransportErrorSignals::default();
    walk_error_chain(err, |node| {
        if let Some(tls_err) = node.downcast_ref::<rustls::Error>() {
            if is_rustls_certificate_error(tls_err) {
                signals.is_certificate = true;
            }
        }
        if let Some(req_err) = node.downcast_ref::<reqwest::Error>() {
            if req_err.is_timeout() {
                signals.is_timeout = true;
            }
        }
        if let Some(io_err) = node.downcast_ref::<io::Error>() {
            match io_err.kind() {
                io::ErrorKind::TimedOut => signals.is_timeout = true,
                io::ErrorKind::ConnectionRefused => signals.is_connection_refused = true,
                _ => {}
            }
        }
    });
    signals
}

/// Returns `true` when any error in the full `source()` chain reports a timeout.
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

fn strip_parenthesized_urls(entry: &str) -> String {
    static PAREN_URL_RE: OnceLock<Regex> = OnceLock::new();
    let re = PAREN_URL_RE
        .get_or_init(|| Regex::new(r"(?i)\(\s*https?://[^)\s]+\s*\)").expect("valid regex"));
    re.replace_all(entry, "").into_owned()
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

fn collect_url_embedded_secrets(raw_url: &str) -> Vec<String> {
    static QUERY_SECRET_KEY_RE: OnceLock<Regex> = OnceLock::new();
    let key_re = QUERY_SECRET_KEY_RE.get_or_init(|| {
        Regex::new(
            r"(?i)token|password|secret|api[_-]?key|authorization|cookie|credential|^(?:key|auth|signature|sig)$",
        )
        .expect("valid regex")
    });
    let mut out = Vec::new();
    if let Ok(parsed) = Url::parse(raw_url.trim()) {
        if let Some(pass) = parsed.password() {
            if !pass.is_empty() {
                out.push(pass.to_string());
            }
        }
        for (k, v) in parsed.query_pairs() {
            if !v.is_empty() && key_re.is_match(&k) {
                out.push(v.into_owned());
            }
        }
        // Also collect raw (percent-encoded) query secret values so encoded forms in error
        // chains are redacted alongside decoded values.
        if let Some(raw_query) = parsed.query() {
            for pair in raw_query.split('&') {
                if let Some((raw_k, raw_v)) = pair.split_once('=') {
                    if !raw_v.is_empty() && key_re.is_match(raw_k) {
                        out.push(raw_v.to_string());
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
    let host = extract_target_host(url);
    let mut effective_secrets: Vec<String> =
        secrets.iter().filter(|s| !s.is_empty()).cloned().collect();
    effective_secrets.extend(collect_url_embedded_secrets(url));

    let non_blank: Vec<String> = error_chain
        .iter()
        .map(|s| sanitize_single_line(s))
        .filter(|s| !s.is_empty())
        .collect();
    let non_wrapper: Vec<String> = non_blank
        .iter()
        .filter(|s| !is_reqwest_url_wrapper(s))
        .cloned()
        .collect();

    // Strip parenthesized URLs from every entry before classification so hostnames inside
    // `(https://...)` never trigger false markers, while diagnostic text appended to a wrapper
    // still participates in full-chain classification priority.
    let scan_entries: Vec<String> = non_blank
        .iter()
        .map(|s| strip_parenthesized_urls(s))
        .collect();

    let kind = if signals.is_certificate || any_matches(&scan_entries, CERTIFICATE_MARKERS) {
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

    let raw_detail: String = if let Some(inner) = non_wrapper.last() {
        inner.clone()
    } else if let Some(only_wrapper) = non_blank.last() {
        strip_parenthesized_urls(only_wrapper)
    } else {
        String::new()
    };
    let redacted_detail = sanitize_single_line(&redact_secrets(&raw_detail, &effective_secrets));
    let trimmed_detail = redacted_detail.trim_end_matches('.').trim();
    let detail = truncate_chars(trimmed_detail, MAX_TRANSPORT_DETAIL_CHARS);

    let next_step = kind.next_step();
    let raw_message = match kind {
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

    let message = sanitize_single_line(&redact_secrets(&raw_message, &effective_secrets));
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

/// Diagnoses a `reqwest::Error` by walking its full `std::error::Error::source()` chain.
pub fn diagnose_reqwest_error(
    url: &str,
    err: &reqwest::Error,
    secrets: &[String],
) -> CloudTransportDiagnosis {
    let chain = collect_error_chain(err);
    let mut signals = collect_structured_transport_signals(err);
    if err.is_timeout() {
        signals.is_timeout = true;
    }
    diagnose_cloud_transport_error_with_signals(url, &chain, signals, secrets)
}

/// Diagnoses an `io::Error` from response-body reading by walking its full `source()` chain.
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

/// Starts a blocking client that leaves redirect responses with the original caller
/// and enables automatic gzip request advertising and transparent decompression.
pub fn no_redirect_client_builder() -> reqwest::blocking::ClientBuilder {
    reqwest::blocking::Client::builder()
        .redirect(reqwest::redirect::Policy::none())
        .gzip(true)
}

/// Process-wide pooled blocking HTTP client for Cloud Accounts calls (HTTP/2 + TLS keep-alive,
/// gzip enabled, redirects disabled, proxy disabled). Callers apply per-request timeouts on
/// each `RequestBuilder`.
pub fn shared_cloud_client() -> Result<&'static reqwest::blocking::Client, reqwest::Error> {
    static CLIENT: OnceLock<Result<reqwest::blocking::Client, String>> = OnceLock::new();
    match CLIENT.get_or_init(|| {
        no_redirect_client_builder()
            .no_proxy()
            .build()
            .map_err(|e| e.to_string())
    }) {
        Ok(client) => Ok(client),
        Err(_) => no_redirect_client_builder()
            .no_proxy()
            .build()
            .map(|_| unreachable!()),
    }
}

/// Performs one bounded, read-only, strict-TLS reachability probe against `url` with
/// redirects disabled, no connection pooling reuse, zero auth headers, and zero retries.
/// `timeout_ms` is strictly capped at `MAX_CLOUD_PROBE_TIMEOUT_MS` (1,500 ms).
/// Any HTTP reply proves DNS, TCP, and TLS certificate validation succeeded.
pub fn probe_cloud_accounts_url(url: &str, timeout_ms: u64) -> CloudProbeOutcome {
    let bounded = Duration::from_millis(timeout_ms.clamp(1, MAX_CLOUD_PROBE_TIMEOUT_MS));
    let client = match no_redirect_client_builder()
        .no_proxy()
        .pool_max_idle_per_host(0)
        .connect_timeout(bounded)
        .timeout(bounded)
        .build()
    {
        Ok(c) => c,
        Err(err) => {
            let mut signals = collect_structured_transport_signals(&err);
            if err.is_timeout() {
                signals.is_timeout = true;
            }
            return CloudProbeOutcome::Failed {
                error_chain: collect_error_chain(&err),
                is_timeout: signals.is_timeout,
                signals,
            };
        }
    };

    match client.head(url).send() {
        Ok(resp) => CloudProbeOutcome::Reachable {
            status: resp.status().as_u16(),
        },
        Err(err) => {
            let mut signals = collect_structured_transport_signals(&err);
            if err.is_timeout() {
                signals.is_timeout = true;
            }
            CloudProbeOutcome::Failed {
                error_chain: collect_error_chain(&err),
                is_timeout: signals.is_timeout,
                signals,
            }
        }
    }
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
    struct ZeroOffsetWrap(io::Error);

    impl fmt::Display for ZeroOffsetWrap {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str("outer zero-offset wrapper")
        }
    }

    impl StdError for ZeroOffsetWrap {
        fn source(&self) -> Option<&(dyn StdError + 'static)> {
            Some(&self.0)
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
    fn walks_deep_error_chains_beyond_64_entries_and_zero_offset_wrappers() {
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
        let diag = diagnose_cloud_transport_error_with_signals(
            "https://accounts.promptdriven.ai/v1/accounts",
            &chain,
            signals,
            &[],
        );
        assert_eq!(diag.kind, CloudTransportErrorKind::Certificate);
        assert_eq!(diag.code, "tls_error");
        assert!(!diag.retryable);

        // Zero-offset single-field wrapper must not stop traversal prematurely.
        let wrapped = ZeroOffsetWrap(io::Error::new(
            io::ErrorKind::ConnectionRefused,
            "localized refusal message",
        ));
        let wrapped_chain = collect_error_chain(&wrapped);
        assert_eq!(wrapped_chain.len(), 2);
        let wrapped_signals = collect_structured_transport_signals(&wrapped);
        assert!(wrapped_signals.is_connection_refused);
        let localized_diag = diagnose_cloud_transport_error_with_signals(
            "https://accounts.promptdriven.ai/v1/accounts",
            &wrapped_chain,
            wrapped_signals,
            &[],
        );
        assert_eq!(
            localized_diag.kind,
            CloudTransportErrorKind::ConnectionRefused
        );
        assert_eq!(localized_diag.code, "network_error");
    }

    #[test]
    fn diagnoses_structured_rustls_io_error_without_retry() {
        let io_err = io::Error::other(rustls::Error::InvalidCertificate(
            rustls::CertificateError::Expired,
        ));
        let diag = diagnose_io_error("https://accounts.promptdriven.ai/v1/accounts", &io_err, &[]);
        assert_eq!(diag.kind, CloudTransportErrorKind::Certificate);
        assert_eq!(diag.code, "tls_error");
        assert!(!diag.retryable);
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
}

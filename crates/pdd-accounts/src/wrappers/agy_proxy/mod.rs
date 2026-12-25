// Prompt: prompts/cli/pdd-agy.prompt.md

mod dedupe;
mod stream;

use self::dedupe::{
    classify_dedupe_request, classify_pre_body, has_unsafe_request_headers,
    has_unsafe_response_headers, replay_headers_with_content_length, sanitize_response_headers,
    serialized_header_bytes, sha256_hex, CachedResponse, ClassifyInput, LiveLookup,
    PreBodyClassification, EMPTY_BODY_SHA256, MAX_CACHE_BYTES, MAX_POST_REQUEST_BODY_BYTES,
    SINGLEFLIGHT_WAIT_TIMEOUT,
};
pub(super) use self::dedupe::{DedupeCache, PurgeReason};
use self::stream::{
    apply_gateway_gzip_request_headers, classify_gateway_response, join_header_values,
    response_has_flag_header, LowCreditStreamScanner, LEASE_INVALID_HEADER,
};
use base64::{engine::general_purpose::STANDARD, Engine};
use bytes::Bytes;
use futures_util::StreamExt;
use http_body_util::{combinators::UnsyncBoxBody, BodyDataStream, BodyExt, Full, StreamBody};
use hyper::body::{Body, Frame, Incoming};
use hyper::header::{
    ACCEPT, ACCEPT_ENCODING, AUTHORIZATION, CONNECTION, CONTENT_LENGTH, CONTENT_TYPE, HOST,
    PROXY_AUTHORIZATION,
};
use hyper::http::request::Parts as RequestParts;
use hyper::http::uri::Authority;
use hyper::server::conn::http1;
use hyper::service::service_fn;
use hyper::{HeaderMap, Method, Request, Response, StatusCode, Version};
use hyper_util::rt::{TokioExecutor, TokioIo, TokioTimer};
use hyper_util::server::conn::auto as hyper_auto;
use pdd_infra::redact::redact_secrets;
use rcgen::{
    BasicConstraints, CertificateParams, DnType, ExtendedKeyUsagePurpose, IsCa, Issuer, KeyPair,
    KeyUsagePurpose,
};
use rustls::pki_types::{PrivateKeyDer, PrivatePkcs8KeyDer};
use std::collections::BTreeMap;
use std::convert::Infallible;
use std::error::Error as StdError;
use std::io::{self, Write};
use std::net::Ipv4Addr;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, RwLock};
use std::thread;
use std::time::{Duration, Instant};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};
use tokio::sync::{oneshot, Mutex as TokioMutex};
use tokio_rustls::TlsAcceptor;
use url::Url;

const GATEWAY_HOSTS: [&str; 3] = [
    "daily-cloudcode-pa.googleapis.com",
    "cloudcode-pa.googleapis.com",
    "aicode.googleapis.com",
];
const TELEMETRY_HOST: &str = "play.googleapis.com";
const UPDATER: &str = "antigravity-cli-auto-updater-974169037036.us-central1.run.app";
const TLS_HOSTS: [&str; 4] = [
    "daily-cloudcode-pa.googleapis.com",
    "cloudcode-pa.googleapis.com",
    "aicode.googleapis.com",
    TELEMETRY_HOST,
];
const USERINFO_OVERRIDE_PATH: &str = "/__pdd_agy_userinfo";
const USERINFO_OVERRIDE_PREFIX: &str = "/__pdd_agy_userinfo/";
const USERINFO_UPSTREAM_HOST: &str = "www.googleapis.com";
const USERINFO_UPSTREAM_PATH: &str = "/oauth2/v2/userinfo";
const BLOCKED_HOSTS: [&str; 1] = [UPDATER];
const LOOPBACK_NO_PROXY_ENTRIES: [&str; 3] = ["localhost", "127.0.0.1", "::1"];
pub(super) const PLACEHOLDER: &str = "pdd-agy-placeholder";
const HANDSHAKE_TIMEOUT: Duration = Duration::from_secs(15);
const ACCEPT_WARNING_INTERVAL: Duration = Duration::from_secs(5);
const UPSTREAM_POOL_IDLE_TIMEOUT: Duration = Duration::from_secs(30);
const UPSTREAM_TCP_KEEPALIVE: Duration = Duration::from_secs(30);
const UPSTREAM_HTTP2_KEEP_ALIVE_INTERVAL: Duration = Duration::from_secs(30);
const UPSTREAM_HTTP2_KEEP_ALIVE_TIMEOUT: Duration = Duration::from_secs(10);

type ProxyBody = UnsyncBoxBody<Bytes, reqwest::Error>;
pub(super) type LeaseInvalidator = Arc<dyn Fn(&str) + Send + Sync>;

#[derive(Clone, Debug)]
pub(super) struct LeaseRoute {
    pub lease_id: String,
    pub route: Url,
    pub grant: String,
}

#[cfg(test)]
fn lease_id_from_route(route: &Url) -> String {
    route
        .path()
        .trim_end_matches('/')
        .rsplit('/')
        .next()
        .unwrap_or("")
        .to_string()
}

pub(super) type LeaseReacquirer = Arc<dyn Fn(&str) -> Option<LeaseRoute> + Send + Sync>;

#[derive(Clone, Debug, Default)]
pub(super) struct UpstreamProxyConfig {
    https_proxy: Option<Url>,
    no_proxy: String,
}

impl UpstreamProxyConfig {
    pub(super) fn from_env(env: &BTreeMap<String, String>) -> Self {
        let raw_proxy = ["HTTPS_PROXY", "https_proxy", "HTTP_PROXY", "http_proxy"]
            .iter()
            .find_map(|key| env.get(*key).map(|v| v.trim()).filter(|v| !v.is_empty()));
        let https_proxy = raw_proxy
            .and_then(|raw| Url::parse(raw).ok())
            .filter(|url| matches!(url.scheme(), "http" | "https") && url.host_str().is_some());
        let mut no_proxy_parts = Vec::new();
        for (key, value) in env {
            if key.eq_ignore_ascii_case("no_proxy") {
                for entry in value.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                    no_proxy_parts.push(entry.to_string());
                }
            }
        }
        Self {
            https_proxy,
            no_proxy: no_proxy_parts.join(","),
        }
    }

    fn proxy_for_host(&self, host: &str) -> Option<&Url> {
        let proxy = self.https_proxy.as_ref()?;
        if is_loopback_host(host) || host_matches_no_proxy(host, &self.no_proxy) {
            return None;
        }
        Some(proxy)
    }

    fn proxy_for_url(&self, url: &Url) -> Option<Url> {
        let host = url.host_str()?;
        self.proxy_for_host(host).cloned()
    }

    fn apply_to_client(&self, builder: reqwest::ClientBuilder) -> reqwest::ClientBuilder {
        if self.https_proxy.is_none() {
            return builder;
        }
        let proxy_cfg = self.clone();
        builder.proxy(reqwest::Proxy::custom(move |url| {
            proxy_cfg.proxy_for_url(url)
        }))
    }
}

fn respond(status: StatusCode) -> Response<ProxyBody> {
    let mut response = Response::new(
        Full::new(Bytes::new())
            .map_err(|never| match never {})
            .boxed_unsync(),
    );
    *response.status_mut() = status;
    response
}

fn respond_with_body(
    status: StatusCode,
    method: &Method,
    content_type: &'static str,
    body: Bytes,
) -> Response<ProxyBody> {
    let len = body.len();
    let wire_body = if *method == Method::HEAD {
        Bytes::new()
    } else {
        body
    };
    let mut response = Response::new(
        Full::new(wire_body)
            .map_err(|never| match never {})
            .boxed_unsync(),
    );
    *response.status_mut() = status;
    response.headers_mut().insert(
        CONTENT_TYPE,
        hyper::header::HeaderValue::from_static(content_type),
    );
    if let Ok(cl) = hyper::header::HeaderValue::from_str(&len.to_string()) {
        response.headers_mut().insert(CONTENT_LENGTH, cl);
    }
    response
}

fn split_unquoted(input: &str, delim: char) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut start = 0usize;
    let mut in_quotes = false;
    let mut escaped = false;
    for (idx, ch) in input.char_indices() {
        if escaped {
            escaped = false;
            continue;
        }
        if ch == '\\' && in_quotes {
            escaped = true;
            continue;
        }
        if ch == '"' {
            in_quotes = !in_quotes;
            continue;
        }
        if ch == delim && !in_quotes {
            parts.push(&input[start..idx]);
            start = idx + ch.len_utf8();
        }
    }
    parts.push(&input[start..]);
    parts
}

fn is_valid_mime_token(token: &str) -> bool {
    !token.is_empty()
        && token.bytes().all(|b| {
            b.is_ascii_alphanumeric()
                || matches!(
                    b,
                    b'!' | b'#'
                        | b'$'
                        | b'%'
                        | b'&'
                        | b'\''
                        | b'*'
                        | b'+'
                        | b'-'
                        | b'.'
                        | b'^'
                        | b'_'
                        | b'`'
                        | b'|'
                        | b'~'
                )
        })
}

fn is_json_media_type(raw_media_type: &str) -> bool {
    let trimmed = raw_media_type.trim();
    let Some((ty, subtype)) = trimmed.split_once('/') else {
        return false;
    };
    if !is_valid_mime_token(ty) || !is_valid_mime_token(subtype) {
        return false;
    }
    ((ty.eq_ignore_ascii_case("application") || ty.eq_ignore_ascii_case("text"))
        && subtype.eq_ignore_ascii_case("json"))
        || subtype.rsplit_once('+').is_some_and(|(prefix, suffix)| {
            is_valid_mime_token(prefix) && suffix.eq_ignore_ascii_case("json")
        })
}

fn accept_header_allows_json(raw: &str) -> bool {
    for part in split_unquoted(raw, ',') {
        let segments = split_unquoted(part, ';');
        let Some(media_type) = segments.first().map(|s| s.trim()) else {
            continue;
        };
        if !is_json_media_type(media_type) {
            continue;
        }
        let mut q_zero = false;
        for param in segments.iter().skip(1) {
            let Some((k, v)) = param.split_once('=') else {
                continue;
            };
            if k.trim().eq_ignore_ascii_case("q") {
                let unquoted = v.trim().trim_matches('"');
                if let Ok(q) = unquoted.parse::<f32>() {
                    if q <= 0.0 {
                        q_zero = true;
                    }
                }
            }
        }
        if !q_zero {
            return true;
        }
    }
    false
}

fn clearcut_requests_json(query: Option<&str>, headers: &HeaderMap) -> bool {
    if let Some(q) = query {
        for pair in q.split('&') {
            if let Some((k, v)) = pair.split_once('=') {
                if k.eq_ignore_ascii_case("format") && v.to_ascii_lowercase().starts_with("json") {
                    return true;
                }
            }
        }
    }
    for val in headers.get_all(CONTENT_TYPE) {
        if val.to_str().is_ok_and(|s| {
            split_unquoted(s, ';')
                .first()
                .is_some_and(|media_type| is_json_media_type(media_type))
        }) {
            return true;
        }
    }
    for val in headers.get_all(ACCEPT) {
        if val.to_str().is_ok_and(accept_header_allows_json) {
            return true;
        }
    }
    false
}

fn telemetry_stub_response(
    method: &Method,
    query: Option<&str>,
    headers: &HeaderMap,
) -> Response<ProxyBody> {
    if clearcut_requests_json(query, headers) {
        respond_with_body(
            StatusCode::OK,
            method,
            "application/json",
            Bytes::from_static(b"{}"),
        )
    } else {
        respond_with_body(
            StatusCode::OK,
            method,
            "application/x-protobuf",
            Bytes::new(),
        )
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum UpstreamErrorKind {
    Connect,
    Timeout,
    StaleConnection,
    Body,
    Request,
}

impl UpstreamErrorKind {
    pub(crate) fn as_str(self) -> &'static str {
        match self {
            Self::Connect => "connect",
            Self::Timeout => "timeout",
            Self::StaleConnection => "stale_connection",
            Self::Body => "body",
            Self::Request => "request",
        }
    }
}

pub(crate) fn classify_upstream_error(err: &reqwest::Error) -> (UpstreamErrorKind, bool, bool) {
    if err.is_timeout() {
        return (UpstreamErrorKind::Timeout, false, false);
    }
    if err.is_body() || err.is_decode() {
        return (UpstreamErrorKind::Body, false, false);
    }

    let mut cur: Option<&(dyn StdError + 'static)> = err.source();
    let mut saw_h2_disallowed_reason = false;
    let mut saw_hyper_canceled = false;
    let mut saw_stale_candidate = false;
    let mut saw_connect_refused = false;
    while let Some(source) = cur {
        if let Some(h2_err) = source.downcast_ref::<h2::Error>() {
            // RFC 9113 §6.8 & §8.7: remote GOAWAY(NO_ERROR) for streams above last_stream_id
            // and remote RST_STREAM(REFUSED_STREAM) prove the server did not process the stream.
            if (h2_err.is_go_away()
                && h2_err.is_remote()
                && h2_err.reason() == Some(h2::Reason::NO_ERROR))
                || (h2_err.is_reset()
                    && h2_err.is_remote()
                    && h2_err.reason() == Some(h2::Reason::REFUSED_STREAM))
            {
                return (UpstreamErrorKind::StaleConnection, true, true);
            }
            // Reject any other explicit HTTP/2 error reason (PROTOCOL_ERROR, ENHANCE_YOUR_CALM,
            // RST_STREAM(NO_ERROR), RST_STREAM(CANCEL), etc.) so protocol errors are never
            // reclassified as stale pooled connections.
            if h2_err.reason().is_some() {
                saw_h2_disallowed_reason = true;
            } else if let Some(io_err) = h2_err.get_io() {
                match io_err.kind() {
                    io::ErrorKind::ConnectionReset
                    | io::ErrorKind::BrokenPipe
                    | io::ErrorKind::UnexpectedEof
                    | io::ErrorKind::ConnectionAborted => {
                        saw_stale_candidate = true;
                    }
                    io::ErrorKind::ConnectionRefused | io::ErrorKind::NotConnected => {
                        saw_connect_refused = true;
                    }
                    _ => {}
                }
            }
        }
        if let Some(hyper_err) = source.downcast_ref::<hyper::Error>() {
            // Reject ambiguous Hyper cancellations explicitly so neither GET nor buffered
            // metadata RPCs replay on generic cancellation.
            if hyper_err.is_canceled() {
                saw_hyper_canceled = true;
            } else if hyper_err.is_closed() || hyper_err.is_incomplete_message() {
                saw_stale_candidate = true;
            }
        }
        if let Some(io_err) = source.downcast_ref::<io::Error>() {
            match io_err.kind() {
                io::ErrorKind::ConnectionReset
                | io::ErrorKind::BrokenPipe
                | io::ErrorKind::UnexpectedEof
                | io::ErrorKind::ConnectionAborted => {
                    saw_stale_candidate = true;
                }
                io::ErrorKind::ConnectionRefused | io::ErrorKind::NotConnected => {
                    saw_connect_refused = true;
                }
                _ => {}
            }
        }
        let lower = source.to_string().to_ascii_lowercase();
        if lower.contains("connection closed before message completed")
            || lower.contains("broken pipe")
            || lower.contains("connection reset")
            || lower.contains("unexpected eof")
        {
            saw_stale_candidate = true;
        }
        cur = source.source();
    }

    if saw_h2_disallowed_reason || saw_hyper_canceled {
        return (UpstreamErrorKind::Request, false, false);
    }
    if saw_connect_refused || err.is_connect() {
        return (UpstreamErrorKind::Connect, false, false);
    }
    if saw_stale_candidate {
        return (UpstreamErrorKind::StaleConnection, false, true);
    }
    (UpstreamErrorKind::Request, false, false)
}

pub(crate) fn should_retry_upstream_send(
    err: &reqwest::Error,
    body_is_replayable: bool,
    request_is_idempotent: bool,
) -> bool {
    if !body_is_replayable || err.is_timeout() || err.is_body() || err.is_decode() {
        return false;
    }
    let (kind, guaranteed_unprocessed, stale_pool_candidate) = classify_upstream_error(err);
    matches!(kind, UpstreamErrorKind::StaleConnection)
        && (guaranteed_unprocessed || (request_is_idempotent && stale_pool_candidate))
}

pub(crate) fn is_idempotent_method(method: &Method) -> bool {
    matches!(*method, Method::GET | Method::HEAD | Method::OPTIONS)
}

/// Wraps a local client socket in bidirectional tunnels so local disconnects
/// (e.g., `BrokenPipe` / `ConnectionReset` when a child exits mid-transfer) are
/// never misreported as upstream errors or allowed to consume the stderr log slot.
pub(crate) struct LocalIoState {
    failed: std::sync::atomic::AtomicBool,
    eof: std::sync::atomic::AtomicBool,
}

impl LocalIoState {
    pub(crate) fn should_suppress_tunnel_error(&self, err: &io::Error) -> bool {
        self.failed.load(Ordering::Relaxed)
            || (self.eof.load(Ordering::Relaxed) && err.kind() == io::ErrorKind::UnexpectedEof)
    }
}

pub(crate) struct TrackLocalIo<T> {
    inner: T,
    state: Arc<LocalIoState>,
}

impl<T> TrackLocalIo<T> {
    pub(crate) fn new(inner: T) -> (Self, Arc<LocalIoState>) {
        let state = Arc::new(LocalIoState {
            failed: std::sync::atomic::AtomicBool::new(false),
            eof: std::sync::atomic::AtomicBool::new(false),
        });
        (
            Self {
                inner,
                state: Arc::clone(&state),
            },
            state,
        )
    }
}

impl<T: tokio::io::AsyncRead + Unpin> tokio::io::AsyncRead for TrackLocalIo<T> {
    fn poll_read(
        mut self: std::pin::Pin<&mut Self>,
        cx: &mut std::task::Context<'_>,
        buf: &mut tokio::io::ReadBuf<'_>,
    ) -> std::task::Poll<io::Result<()>> {
        let had_capacity = buf.remaining() > 0;
        let before = buf.filled().len();
        let res = std::pin::Pin::new(&mut self.inner).poll_read(cx, buf);
        match &res {
            std::task::Poll::Ready(Err(_)) => {
                self.state.failed.store(true, Ordering::Relaxed);
            }
            std::task::Poll::Ready(Ok(())) if had_capacity && buf.filled().len() == before => {
                self.state.eof.store(true, Ordering::Relaxed);
            }
            _ => {}
        }
        res
    }
}

impl<T: tokio::io::AsyncWrite + Unpin> tokio::io::AsyncWrite for TrackLocalIo<T> {
    fn poll_write(
        mut self: std::pin::Pin<&mut Self>,
        cx: &mut std::task::Context<'_>,
        buf: &[u8],
    ) -> std::task::Poll<io::Result<usize>> {
        let res = std::pin::Pin::new(&mut self.inner).poll_write(cx, buf);
        if matches!(res, std::task::Poll::Ready(Err(_))) {
            self.state.failed.store(true, Ordering::Relaxed);
        }
        res
    }

    fn poll_flush(
        mut self: std::pin::Pin<&mut Self>,
        cx: &mut std::task::Context<'_>,
    ) -> std::task::Poll<io::Result<()>> {
        let res = std::pin::Pin::new(&mut self.inner).poll_flush(cx);
        if matches!(res, std::task::Poll::Ready(Err(_))) {
            self.state.failed.store(true, Ordering::Relaxed);
        }
        res
    }

    fn poll_shutdown(
        mut self: std::pin::Pin<&mut Self>,
        cx: &mut std::task::Context<'_>,
    ) -> std::task::Poll<io::Result<()>> {
        let res = std::pin::Pin::new(&mut self.inner).poll_shutdown(cx);
        if matches!(res, std::task::Poll::Ready(Err(_))) {
            self.state.failed.store(true, Ordering::Relaxed);
        }
        res
    }
}

pub(crate) const MAX_BUFFERED_UNKNOWN_LEN_GET_BYTES: usize = 4 * 1024 * 1024;

/// Hyper's HTTP/1.1 client encodes unknown-length GET/HEAD bodies as Content-Length: 0
/// once hop-by-hop `Transfer-Encoding` is stripped. Buffer them up to a bounded cap so
/// `reqwest::Body::from(bytes)` carries a known Content-Length across both HTTP/1.1 and HTTP/2.
pub(crate) async fn buffer_unknown_len_body(
    body: Incoming,
    max_bytes: usize,
) -> Result<Bytes, StatusCode> {
    buffer_unknown_len_body_with_prefix(Vec::new(), body, max_bytes).await
}

async fn buffer_unknown_len_body_with_prefix(
    mut out: Vec<u8>,
    mut body: Incoming,
    max_bytes: usize,
) -> Result<Bytes, StatusCode> {
    if out.len() > max_bytes {
        return Err(StatusCode::PAYLOAD_TOO_LARGE);
    }
    while let Some(frame_res) = body.frame().await {
        let frame = frame_res.map_err(|_| StatusCode::BAD_REQUEST)?;
        if let Ok(data) = frame.into_data() {
            if out.len().saturating_add(data.len()) > max_bytes {
                return Err(StatusCode::PAYLOAD_TOO_LARGE);
            }
            out.extend_from_slice(&data);
        }
    }
    Ok(Bytes::from(out))
}

pub(crate) fn strip_urls_from_text(input: &str) -> String {
    let lower = input.to_ascii_lowercase();
    debug_assert_eq!(lower.len(), input.len());
    let mut out = String::with_capacity(input.len());
    let mut pos = 0usize;
    while let Some(rel) = [
        lower[pos..].find("http://"),
        lower[pos..].find("https://"),
        lower[pos..].find("ws://"),
        lower[pos..].find("wss://"),
    ]
    .into_iter()
    .flatten()
    .min()
    {
        let idx = pos + rel;
        out.push_str(&input[pos..idx]);
        let after = &input[idx..];
        let mut end = after
            .find(|c: char| {
                c.is_whitespace()
                    || c.is_control()
                    || matches!(c, '"' | '<' | '>' | '`' | '{' | '}' | '|' | '\\')
            })
            .unwrap_or(after.len());
        let raw_span = &after[..end];
        if !raw_span.contains('?') && !raw_span.contains('#') {
            while end > 0 {
                let last = after.as_bytes()[end - 1];
                if matches!(last, b')' | b',' | b';' | b'.' | b'\'') {
                    end -= 1;
                } else if last == b']' {
                    let slice = &after[..end];
                    let opens = slice.bytes().filter(|&b| b == b'[').count();
                    let closes = slice.bytes().filter(|&b| b == b']').count();
                    if closes > opens {
                        end -= 1;
                    } else {
                        break;
                    }
                } else {
                    break;
                }
            }
        }
        let candidate = &after[..end];
        if let Ok(parsed) = Url::parse(candidate) {
            let host = parsed.host_str().unwrap_or("upstream");
            out.push_str(&format!("{}://{host}", parsed.scheme()));
        } else {
            out.push_str("[redacted-url]");
        }
        pos = idx + end;
    }
    out.push_str(&input[pos..]);
    out
}

pub(crate) fn sanitize_single_line_detail(
    raw: &str,
    extra_secrets: &[&str],
    max_chars: usize,
) -> String {
    let stripped = strip_urls_from_text(raw);
    let extra_owned: Vec<String> = extra_secrets.iter().map(|s| (*s).to_string()).collect();
    let redacted = redact_secrets(&stripped, &extra_owned);
    let collapsed: String = redacted
        .chars()
        .map(|c| if c.is_control() { ' ' } else { c })
        .collect::<String>()
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ");
    if collapsed.chars().count() <= max_chars {
        collapsed
    } else {
        let truncated: String = collapsed.chars().take(max_chars).collect();
        format!("{truncated}...")
    }
}

fn format_h2_error_summary(h2_err: &h2::Error) -> String {
    let kind = if h2_err.is_go_away() {
        if h2_err.is_remote() {
            "h2 remote goaway"
        } else {
            "h2 goaway"
        }
    } else if h2_err.is_reset() {
        if h2_err.is_remote() {
            "h2 remote reset"
        } else {
            "h2 reset"
        }
    } else if h2_err.is_io() {
        "h2 io error"
    } else {
        "h2 protocol error"
    };
    match h2_err.reason() {
        Some(reason) => format!("{kind} ({reason:?})"),
        None => kind.to_string(),
    }
}

pub(crate) fn format_redacted_reqwest_error(
    err: &reqwest::Error,
    extra_secrets: &[&str],
) -> String {
    let mut parts: Vec<String> = Vec::new();
    let mut cur: Option<&(dyn StdError + 'static)> = err.source();
    while let Some(source) = cur {
        // Summarize typed h2 errors by reason instead of echoing verbatim peer GOAWAY
        // debug data that could carry untrusted or secret-bearing URLs/tokens.
        let msg = if let Some(h2_err) = source.downcast_ref::<h2::Error>() {
            format_h2_error_summary(h2_err)
        } else {
            source.to_string()
        };
        let trimmed = msg.trim();
        if !trimmed.is_empty() && !parts.iter().any(|p| p == trimmed) {
            parts.push(trimmed.to_string());
            if parts.len() >= 3 {
                break;
            }
        }
        cur = source.source();
    }
    let raw = if parts.is_empty() {
        err.to_string()
    } else {
        parts.join(": ")
    };
    let detail = sanitize_single_line_detail(&raw, extra_secrets, 240);
    if detail.is_empty() {
        "upstream transport failure".to_string()
    } else {
        detail
    }
}

pub(crate) const UPSTREAM_ERROR_LOG_INTERVAL: Duration = Duration::from_secs(5);

#[derive(Default)]
pub(crate) struct StderrRateLimiter {
    last_emit: std::sync::Mutex<Option<Instant>>,
}

impl StderrRateLimiter {
    pub(crate) fn new() -> Self {
        Self {
            last_emit: std::sync::Mutex::new(None),
        }
    }

    pub(crate) fn allow_now(&self) -> bool {
        let now = Instant::now();
        let mut guard = self.last_emit.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(prev) = *guard {
            if now.saturating_duration_since(prev) < UPSTREAM_ERROR_LOG_INTERVAL {
                return false;
            }
        }
        *guard = Some(now);
        true
    }
}

#[cfg(test)]
static TEST_CAPTURED_STDERR: std::sync::Mutex<Option<Vec<String>>> = std::sync::Mutex::new(None);
#[cfg(test)]
static TEST_STDERR_CAPTURE_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

fn emit_proxy_stderr(limiter: &StderrRateLimiter, line: &str) {
    if !limiter.allow_now() {
        return;
    }
    #[cfg(test)]
    {
        if let Ok(mut guard) = TEST_CAPTURED_STDERR.lock() {
            if let Some(buf) = guard.as_mut() {
                buf.push(line.to_string());
            }
        }
    }
    let _ = writeln!(io::stderr().lock(), "{line}");
}

fn safe_path_for_diagnostic(suffix: &str, extra_secrets: &[&str]) -> String {
    let path_only = suffix.split(['?', '#']).next().unwrap_or("/");
    let clean = sanitize_single_line_detail(path_only, extra_secrets, 120);
    if clean.is_empty() {
        "/".to_string()
    } else {
        clean
    }
}

fn safe_host_for_diagnostic(host: &str, extra_secrets: &[&str]) -> String {
    let clean = sanitize_single_line_detail(host, extra_secrets, 120);
    if clean.is_empty() {
        "upstream".to_string()
    } else {
        clean
    }
}

fn format_upstream_error_log_line(
    route_kind: &str,
    method: &Method,
    host: &str,
    suffix: &str,
    kind: UpstreamErrorKind,
    detail: &str,
    extra_secrets: &[&str],
) -> String {
    let safe_host = safe_host_for_diagnostic(host, extra_secrets);
    let safe_path = safe_path_for_diagnostic(suffix, extra_secrets);
    let safe_detail = sanitize_single_line_detail(detail, extra_secrets, 240);
    format!(
        "pdd-agy: proxy upstream {route_kind} error ({}) for {method} {safe_host}{safe_path}: {safe_detail}",
        kind.as_str()
    )
}

fn format_upstream_stream_error_log_line(
    route_kind: &str,
    method: &Method,
    safe_host: &str,
    safe_path: &str,
    kind: UpstreamErrorKind,
    detail: &str,
    extra_secrets: &[&str],
) -> String {
    let safe_detail = sanitize_single_line_detail(detail, extra_secrets, 240);
    format!(
        "pdd-agy: proxy upstream {route_kind} stream error ({}) for {method} {safe_host}{safe_path}: {safe_detail}",
        kind.as_str()
    )
}

#[allow(clippy::too_many_arguments)]
fn bad_gateway_diagnostic_response(
    limiter: &StderrRateLimiter,
    route_kind: &str,
    method: &Method,
    host: &str,
    suffix: &str,
    kind: UpstreamErrorKind,
    detail: &str,
    extra_secrets: &[&str],
) -> Response<ProxyBody> {
    let safe_detail = sanitize_single_line_detail(detail, extra_secrets, 240);
    let log_line = format_upstream_error_log_line(
        route_kind,
        method,
        host,
        suffix,
        kind,
        &safe_detail,
        extra_secrets,
    );
    emit_proxy_stderr(limiter, &log_line);
    let payload = serde_json::json!({
        "error": {
            "code": 502,
            "status": "BAD_GATEWAY",
            "message": format!("pdd agy proxy upstream {route_kind} failed ({}): {safe_detail}", kind.as_str()),
            "pdd_proxy_error": kind.as_str(),
        }
    });
    let body = Bytes::from(payload.to_string());
    respond_with_body(StatusCode::BAD_GATEWAY, method, "application/json", body)
}

fn session_tls(dir: &Path) -> io::Result<(TlsAcceptor, PathBuf)> {
    let mut ca_params = CertificateParams::default();
    ca_params.is_ca = IsCa::Ca(BasicConstraints::Constrained(0));
    ca_params
        .distinguished_name
        .push(DnType::CommonName, "pdd-agy session CA");
    ca_params.key_usages = vec![KeyUsagePurpose::KeyCertSign, KeyUsagePurpose::CrlSign];
    let ca_key = KeyPair::generate().map_err(io::Error::other)?;
    let ca = ca_params.self_signed(&ca_key).map_err(io::Error::other)?;
    let cert_path = dir.join("ca.pem");
    pdd_infra::fs_safe::write_atomic_private(&cert_path, ca.pem().as_bytes(), 0o700, 0o600)
        .map_err(io::Error::other)?;

    let issuer = Issuer::from_params(&ca_params, ca_key);
    let leaf_key = KeyPair::generate().map_err(io::Error::other)?;
    let mut leaf_params =
        CertificateParams::new(TLS_HOSTS.map(String::from).to_vec()).map_err(io::Error::other)?;
    leaf_params
        .distinguished_name
        .push(DnType::CommonName, "pdd-agy session proxy");
    leaf_params.key_usages = vec![KeyUsagePurpose::DigitalSignature];
    leaf_params.extended_key_usages = vec![ExtendedKeyUsagePurpose::ServerAuth];
    let leaf = leaf_params
        .signed_by(&leaf_key, &issuer)
        .map_err(io::Error::other)?;
    let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(leaf_key.serialize_der()));
    let mut config = rustls::ServerConfig::builder_with_provider(Arc::new(
        rustls::crypto::ring::default_provider(),
    ))
    .with_safe_default_protocol_versions()
    .and_then(|builder| {
        builder
            .with_no_client_auth()
            .with_single_cert(vec![leaf.der().clone()], key)
    })
    .map_err(io::Error::other)?;
    config.alpn_protocols = vec![b"h2".to_vec(), b"http/1.1".to_vec()];
    Ok((TlsAcceptor::from(Arc::new(config)), cert_path))
}

const FAILED_ROTATION_COOLDOWN: Duration = Duration::from_secs(5);

#[derive(Default)]
struct RotationState {
    in_flight: Option<String>,
    last_failed: Option<(String, Instant)>,
}

struct RotationGuard {
    state: Arc<std::sync::Mutex<RotationState>>,
    done: Arc<tokio::sync::Notify>,
    failed_lease_id: String,
    rotated: bool,
}

impl Drop for RotationGuard {
    fn drop(&mut self) {
        {
            let mut guard = self.state.lock().unwrap_or_else(|err| err.into_inner());
            guard.in_flight = None;
            if self.rotated {
                guard.last_failed = None;
            } else {
                guard.last_failed = Some((self.failed_lease_id.clone(), Instant::now()));
            }
        }
        self.done.notify_waiters();
    }
}

struct Router {
    upstream: reqwest::Client,
    lease_route: Arc<RwLock<LeaseRoute>>,
    proxy_auth: String,
    proxy_pass: String,
    userinfo_path: String,
    userinfo_token: String,
    tls: TlsAcceptor,
    invalidate_lease: Option<LeaseInvalidator>,
    reacquire_lease: Option<LeaseReacquirer>,
    reacquire_lock: Arc<TokioMutex<()>>,
    rotation_state: Arc<std::sync::Mutex<RotationState>>,
    rotation_done: Arc<tokio::sync::Notify>,
    direct_upstream: Option<Url>,
    upstream_proxy: UpstreamProxyConfig,
    dedupe: Arc<DedupeCache>,
    error_log_limiter: Arc<StderrRateLimiter>,
}

pub(super) struct SessionProxy {
    url: String,
    userinfo_url: String,
    ca_cert: PathBuf,
    dedupe: Arc<DedupeCache>,
    shutdown: Option<oneshot::Sender<()>>,
    thread: Option<thread::JoinHandle<()>>,
}

impl SessionProxy {
    pub(super) fn configure_child(&self, env: &mut BTreeMap<String, String>) {
        for name in ["HTTPS_PROXY", "https_proxy"] {
            env.insert(name.into(), self.url.clone());
        }
        let upper_existing = env.get("NO_PROXY").cloned();
        let lower_existing = env.get("no_proxy").cloned();
        let other_no_proxy_keys: Vec<String> = env
            .keys()
            .filter(|key| {
                key.eq_ignore_ascii_case("no_proxy")
                    && key.as_str() != "NO_PROXY"
                    && key.as_str() != "no_proxy"
            })
            .cloned()
            .collect();
        for key in other_no_proxy_keys {
            env.remove(&key);
        }
        let upper = sanitize_and_ensure_loopback_no_proxy(upper_existing.as_deref());
        let lower = sanitize_and_ensure_loopback_no_proxy(lower_existing.as_deref());
        env.insert("NO_PROXY".into(), upper);
        env.insert("no_proxy".into(), lower);
        env.insert(
            "AGY_CA_CERT".into(),
            self.ca_cert.to_string_lossy().into_owned(),
        );
        env.insert("USER_INFO_OVERRIDE_URL".into(), self.userinfo_url.clone());
    }

    #[cfg(test)]
    pub(super) fn start(
        dir: &Path,
        route: Url,
        grant: String,
        invalidate_lease: Option<LeaseInvalidator>,
        reacquire_lease: Option<LeaseReacquirer>,
        direct_upstream: Option<Url>,
        upstream_proxy: UpstreamProxyConfig,
    ) -> io::Result<Self> {
        let lease_id = lease_id_from_route(&route);
        Self::start_with_dedupe(
            dir,
            LeaseRoute {
                lease_id,
                route,
                grant,
            },
            invalidate_lease,
            reacquire_lease,
            direct_upstream,
            upstream_proxy,
            Arc::new(DedupeCache::new()),
        )
    }

    pub(super) fn start_with_dedupe(
        dir: &Path,
        initial_lease: LeaseRoute,
        invalidate_lease: Option<LeaseInvalidator>,
        reacquire_lease: Option<LeaseReacquirer>,
        direct_upstream: Option<Url>,
        upstream_proxy: UpstreamProxyConfig,
        dedupe: Arc<DedupeCache>,
    ) -> io::Result<Self> {
        if let Some(ref direct) = direct_upstream {
            if !is_loopback_url(&initial_lease.route) || !is_loopback_url(direct) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "direct upstream override requires loopback gateway and upstream URLs",
                ));
            }
        }
        let (tls, ca_cert) = session_tls(dir)?;
        let upstream_builder = upstream_proxy.apply_to_client(
            reqwest::Client::builder()
                .no_proxy()
                .no_gzip()
                .redirect(reqwest::redirect::Policy::none())
                .connect_timeout(HANDSHAKE_TIMEOUT)
                .pool_idle_timeout(Some(UPSTREAM_POOL_IDLE_TIMEOUT))
                .tcp_keepalive(Some(UPSTREAM_TCP_KEEPALIVE))
                .http2_keep_alive_interval(Some(UPSTREAM_HTTP2_KEEP_ALIVE_INTERVAL))
                .http2_keep_alive_timeout(UPSTREAM_HTTP2_KEEP_ALIVE_TIMEOUT)
                .http2_keep_alive_while_idle(false)
                .retry(reqwest::retry::never()),
        );
        let upstream = upstream_builder.build().map_err(io::Error::other)?;
        let listener = std::net::TcpListener::bind((Ipv4Addr::LOCALHOST, 0))?;
        listener.set_nonblocking(true)?;
        let addr = listener.local_addr()?;
        let runtime = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()?;
        let listener = {
            let _entered = runtime.enter();
            TcpListener::from_std(listener)?
        };
        let password = uuid::Uuid::new_v4().simple().to_string();
        let proxy_auth = format!("Basic {}", STANDARD.encode(format!("pdd-agy:{password}")));
        let url = format!("http://pdd-agy:{password}@{addr}");
        let userinfo_token = uuid::Uuid::new_v4().simple().to_string();
        let userinfo_path = format!("{USERINFO_OVERRIDE_PREFIX}{userinfo_token}");
        let userinfo_url = format!("http://127.0.0.1:{}{userinfo_path}", addr.port());
        let (shutdown, mut stop) = oneshot::channel();
        let router = Arc::new(Router {
            upstream,
            lease_route: Arc::new(RwLock::new(initial_lease)),
            proxy_auth,
            proxy_pass: password,
            userinfo_path,
            userinfo_token,
            tls,
            invalidate_lease,
            reacquire_lease,
            reacquire_lock: Arc::new(TokioMutex::new(())),
            rotation_state: Arc::new(std::sync::Mutex::new(RotationState::default())),
            rotation_done: Arc::new(tokio::sync::Notify::new()),
            direct_upstream,
            upstream_proxy,
            dedupe: Arc::clone(&dedupe),
            error_log_limiter: Arc::new(StderrRateLimiter::new()),
        });
        let thread = thread::Builder::new()
            .name("pdd-agy-proxy".into())
            .spawn(move || {
                runtime.block_on(async {
                    let mut next_accept_warning = Instant::now();
                    loop {
                        let result = tokio::select! {
                            _ = &mut stop => break,
                            result = listener.accept() => result,
                        };
                        let socket = match result {
                            Ok((socket, _)) => socket,
                            Err(error) => {
                                if Instant::now() >= next_accept_warning {
                                    let _ = writeln!(
                                        io::stderr().lock(),
                                        "pdd-agy: proxy accept failed: {error}"
                                    );
                                    next_accept_warning = Instant::now() + ACCEPT_WARNING_INTERVAL;
                                }
                                tokio::time::sleep(Duration::from_millis(100)).await;
                                continue;
                            }
                        };
                        let router = router.clone();
                        tokio::spawn(async move {
                            let _ = http1::Builder::new()
                                .timer(TokioTimer::new())
                                .serve_connection(
                                    TokioIo::new(socket),
                                    service_fn(move |req| router.clone().connect(req)),
                                )
                                .with_upgrades()
                                .await;
                        });
                    }
                });
            })?;
        Ok(Self {
            url,
            userinfo_url,
            ca_cert,
            dedupe,
            shutdown: Some(shutdown),
            thread: Some(thread),
        })
    }
}

impl Drop for SessionProxy {
    fn drop(&mut self) {
        self.dedupe.purge(PurgeReason::ProxyShutdown);
        if let Some(stop) = self.shutdown.take() {
            let _ = stop.send(());
        }
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
    }
}

async fn connect_via_http_proxy(
    proxy_url: &Url,
    target_host: &str,
    target_port: u16,
) -> io::Result<TcpStream> {
    if proxy_url.scheme() != "http" {
        return Err(io::Error::new(
            io::ErrorKind::Unsupported,
            format!(
                "unsupported upstream proxy scheme `{}` for plaintext HTTP CONNECT",
                proxy_url.scheme()
            ),
        ));
    }
    let proxy_host = proxy_url
        .host_str()
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "missing proxy host"))?;
    let proxy_port = proxy_url
        .port_or_known_default()
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "missing proxy port"))?;
    let mut stream = TcpStream::connect((proxy_host.trim_matches(['[', ']']), proxy_port)).await?;
    let authority = if target_host.contains(':') && !target_host.starts_with('[') {
        format!("[{target_host}]:{target_port}")
    } else {
        format!("{target_host}:{target_port}")
    };
    let mut req = format!("CONNECT {authority} HTTP/1.1\r\nHost: {authority}\r\n");
    if !proxy_url.username().is_empty() || proxy_url.password().is_some() {
        let user = percent_encoding::percent_decode_str(proxy_url.username()).decode_utf8_lossy();
        let pass = proxy_url
            .password()
            .map(|p| percent_encoding::percent_decode_str(p).decode_utf8_lossy())
            .unwrap_or_default();
        let creds = STANDARD.encode(format!("{user}:{pass}"));
        req.push_str(&format!("Proxy-Authorization: Basic {creds}\r\n"));
    }
    req.push_str("\r\n");
    stream.write_all(req.as_bytes()).await?;
    stream.flush().await?;

    // Read response headers without over-reading any post-header tunnel bytes.
    let mut header_bytes: Vec<u8> = Vec::with_capacity(256);
    let mut byte = [0u8; 1];
    loop {
        if header_bytes.len() >= 8192 {
            return Err(io::Error::other("upstream proxy CONNECT header too large"));
        }
        if stream.read(&mut byte).await? == 0 {
            return Err(io::Error::new(
                io::ErrorKind::UnexpectedEof,
                "upstream proxy closed connection",
            ));
        }
        header_bytes.push(byte[0]);
        if header_bytes.ends_with(b"\r\n\r\n") {
            break;
        }
    }
    let header_text = String::from_utf8_lossy(&header_bytes);
    let status_line = header_text.lines().next().unwrap_or("");
    let status_code = status_line
        .split_whitespace()
        .nth(1)
        .and_then(|s| s.parse::<u16>().ok())
        .unwrap_or(0);
    if status_code != 200 {
        return Err(io::Error::other(format!(
            "upstream proxy CONNECT failed with HTTP {status_code}"
        )));
    }
    Ok(stream)
}

impl Router {
    async fn connect(
        self: Arc<Self>,
        mut req: Request<Incoming>,
    ) -> Result<Response<ProxyBody>, Infallible> {
        if req.method() != Method::CONNECT {
            let response = self.handle_plain_http(req).await;
            return Ok(response);
        }
        let response = self.handle_connect(&mut req).await;
        Ok(response)
    }

    async fn handle_plain_http(self: Arc<Self>, req: Request<Incoming>) -> Response<ProxyBody> {
        let req_path = req.uri().path();
        if !constant_time_eq(req_path.as_bytes(), self.userinfo_path.as_bytes()) {
            if req_path == USERINFO_OVERRIDE_PATH || req_path.starts_with(USERINFO_OVERRIDE_PREFIX)
            {
                return respond(StatusCode::FORBIDDEN);
            }
            return respond(StatusCode::METHOD_NOT_ALLOWED);
        }
        if req.method() != Method::GET {
            return respond(StatusCode::METHOD_NOT_ALLOWED);
        }
        let uri_host_ok = req
            .uri()
            .authority()
            .is_none_or(|auth| is_loopback_host(auth.host()));
        let hdr_host_ok = req.headers().get(HOST).is_none_or(|value| {
            value
                .to_str()
                .ok()
                .and_then(|v| v.parse::<Authority>().ok())
                .is_some_and(|auth| is_loopback_host(auth.host()))
        });
        if !uri_host_ok || !hdr_host_ok {
            return respond(StatusCode::BAD_REQUEST);
        }
        if !has_placeholder_bearer_auth(req.headers()) {
            return respond(StatusCode::FORBIDDEN);
        }
        let suffix = match req.uri().query() {
            Some(q) if !q.is_empty() => format!("{USERINFO_UPSTREAM_PATH}?{q}"),
            _ => USERINFO_UPSTREAM_PATH.to_string(),
        };
        let (parts, body) = req.into_parts();
        self.forward_to_gateway(USERINFO_UPSTREAM_HOST, &suffix, parts, body)
            .await
    }

    async fn handle_connect(self: Arc<Self>, req: &mut Request<Incoming>) -> Response<ProxyBody> {
        if req.method() != Method::CONNECT {
            return respond(StatusCode::METHOD_NOT_ALLOWED);
        }
        if !req
            .headers()
            .get(PROXY_AUTHORIZATION)
            .is_some_and(|auth| auth.as_bytes() == self.proxy_auth.as_bytes())
        {
            let mut response = respond(StatusCode::PROXY_AUTHENTICATION_REQUIRED);
            response.headers_mut().insert(
                "proxy-authenticate",
                hyper::header::HeaderValue::from_static("Basic realm=\"pdd-agy\""),
            );
            return response;
        }
        let Some(target) = req.uri().authority().cloned() else {
            return respond(StatusCode::BAD_REQUEST);
        };
        let host = target.host().trim_end_matches('.').to_ascii_lowercase();
        let Some(port) = target.port_u16().filter(|p| *p != 0) else {
            return respond(StatusCode::BAD_REQUEST);
        };
        if target.as_str().contains('@') {
            return respond(StatusCode::BAD_REQUEST);
        }
        if BLOCKED_HOSTS.contains(&host.as_str()) {
            return respond(StatusCode::FORBIDDEN);
        }
        let upgrade = hyper::upgrade::on(req);
        if TLS_HOSTS.contains(&host.as_str()) {
            if port != 443 {
                return respond(StatusCode::FORBIDDEN);
            }
            tokio::spawn(async move {
                let Ok(transport) = upgrade.await else { return };
                let Ok(Ok(tls)) = tokio::time::timeout(
                    HANDSHAKE_TIMEOUT,
                    self.tls.accept(TokioIo::new(transport)),
                )
                .await
                else {
                    return;
                };
                let mut builder = hyper_auto::Builder::new(TokioExecutor::new());
                builder.http1().timer(TokioTimer::new());
                builder.http2().timer(TokioTimer::new());
                let _ = builder
                    .serve_connection(
                        TokioIo::new(tls),
                        service_fn(move |req| {
                            let host = host.clone();
                            let router = self.clone();
                            async move { Ok::<_, Infallible>(router.forward(&host, req).await) }
                        }),
                    )
                    .await;
            });
        } else {
            let connect_host = target.host().trim_matches(['[', ']']);
            let upstream_res = if let Some(corp_proxy) = self.upstream_proxy.proxy_for_host(&host) {
                tokio::time::timeout(
                    HANDSHAKE_TIMEOUT,
                    connect_via_http_proxy(corp_proxy, connect_host, port),
                )
                .await
            } else {
                tokio::time::timeout(HANDSHAKE_TIMEOUT, TcpStream::connect((connect_host, port)))
                    .await
            };
            let mut upstream = match upstream_res {
                Ok(Ok(stream)) => stream,
                Ok(Err(err)) => {
                    let secrets = [self.proxy_pass.as_str(), self.userinfo_token.as_str()];
                    let detail = sanitize_single_line_detail(&err.to_string(), &secrets, 240);
                    return bad_gateway_diagnostic_response(
                        &self.error_log_limiter,
                        "tunnel",
                        &Method::CONNECT,
                        &host,
                        "/",
                        UpstreamErrorKind::Connect,
                        &detail,
                        &secrets,
                    );
                }
                Err(_) => {
                    let secrets = [self.proxy_pass.as_str(), self.userinfo_token.as_str()];
                    return bad_gateway_diagnostic_response(
                        &self.error_log_limiter,
                        "tunnel",
                        &Method::CONNECT,
                        &host,
                        "/",
                        UpstreamErrorKind::Timeout,
                        "upstream CONNECT handshake timed out",
                        &secrets,
                    );
                }
            };
            let tunnel_host = host.clone();
            let proxy_pass = self.proxy_pass.clone();
            let userinfo_token = self.userinfo_token.clone();
            let limiter = Arc::clone(&self.error_log_limiter);
            tokio::spawn(async move {
                if let Ok(transport) = upgrade.await {
                    let (mut local_io, local_state) = TrackLocalIo::new(TokioIo::new(transport));
                    if let Err(err) =
                        tokio::io::copy_bidirectional(&mut local_io, &mut upstream).await
                    {
                        if local_state.should_suppress_tunnel_error(&err) {
                            return;
                        }
                        let secrets = [proxy_pass.as_str(), userinfo_token.as_str()];
                        let safe_host = safe_host_for_diagnostic(&tunnel_host, &secrets);
                        let detail = sanitize_single_line_detail(&err.to_string(), &secrets, 240);
                        emit_proxy_stderr(
                            &limiter,
                            &format!(
                                "pdd-agy: proxy upstream tunnel stream error for CONNECT {safe_host}: {detail}"
                            ),
                        );
                    }
                }
            });
        }
        respond(StatusCode::OK)
    }

    async fn forward(&self, host: &str, req: Request<Incoming>) -> Response<ProxyBody> {
        let host_matches = if req.version() == Version::HTTP_2 {
            let auth_ok = req
                .uri()
                .authority()
                .is_some_and(|target| authority_matches_host(target, host));
            let hdr_ok = req.headers().get(HOST).is_none_or(|value| {
                value
                    .to_str()
                    .ok()
                    .and_then(|v| v.parse::<Authority>().ok())
                    .is_some_and(|target| authority_matches_host(&target, host))
            });
            auth_ok && hdr_ok
        } else {
            req.uri().authority().is_none()
                && req
                    .headers()
                    .get(HOST)
                    .and_then(|value| value.to_str().ok())
                    .and_then(|value| value.parse::<Authority>().ok())
                    .is_some_and(|target| authority_matches_host(&target, host))
        };
        if !host_matches || !req.uri().path().starts_with('/') {
            return respond(StatusCode::BAD_REQUEST);
        }
        let guard_suffix = req.uri().path_and_query().map_or("/", |p| p.as_str());
        let guard_prefix = format!("https://{host}/__guard");
        let Ok(guard_url) = Url::parse(&format!("{guard_prefix}{guard_suffix}")) else {
            return respond(StatusCode::BAD_REQUEST);
        };
        if !guard_url.as_str().starts_with(&format!("{guard_prefix}/"))
            || guard_url.fragment().is_some()
        {
            return respond(StatusCode::BAD_REQUEST);
        }
        if host == TELEMETRY_HOST {
            return telemetry_stub_response(req.method(), req.uri().query(), req.headers());
        }
        if !has_placeholder_bearer_auth(req.headers()) {
            let (parts, body) = req.into_parts();
            return self.forward_direct_upstream(host, parts, body).await;
        }

        let (parts, body) = req.into_parts();
        let suffix = parts
            .uri
            .path_and_query()
            .map_or("/".to_string(), |p| p.as_str().to_string());
        self.forward_to_gateway(host, &suffix, parts, body).await
    }

    async fn wait_for_pending_rotation(&self) {
        loop {
            if self
                .rotation_state
                .lock()
                .unwrap_or_else(|err| err.into_inner())
                .in_flight
                .is_none()
            {
                return;
            }
            let notified = self.rotation_done.notified();
            tokio::pin!(notified);
            notified.as_mut().enable();
            if self
                .rotation_state
                .lock()
                .unwrap_or_else(|err| err.into_inner())
                .in_flight
                .is_none()
            {
                return;
            }
            notified.await;
        }
    }

    async fn forward_to_gateway(
        &self,
        host: &str,
        suffix: &str,
        parts: RequestParts,
        body: Incoming,
    ) -> Response<ProxyBody> {
        self.wait_for_pending_rotation().await;
        let current = self
            .lease_route
            .read()
            .unwrap_or_else(|err| err.into_inner())
            .clone();
        let start_generation = self.dedupe.generation();
        let Some(url) = build_gateway_url(&current.route, host, suffix) else {
            return respond(StatusCode::BAD_REQUEST);
        };
        let unsafe_req_headers = has_unsafe_request_headers(&parts.headers);
        let mut headers = filtered_headers(&parts.headers);
        headers.remove(HOST);
        headers.remove(AUTHORIZATION);
        headers.remove("cookie");
        apply_gateway_gzip_request_headers(&mut headers);
        let effective_ae = join_header_values(&headers, &ACCEPT_ENCODING);

        let (path, query) = match suffix.split_once('?') {
            Some((p, q)) => (p, Some(q)),
            None => (suffix, None),
        };
        let pre = classify_pre_body(
            true,
            Some(&current.lease_id),
            parts.method.as_str(),
            host,
            path,
            query,
            unsafe_req_headers,
        );

        let max_req_body = match pre {
            PreBodyClassification::Bypass { purge_cache, .. } => {
                if purge_cache {
                    self.dedupe.purge(PurgeReason::MutationRpc);
                }
                let resp = self
                    .forward_gateway_streaming(
                        &current,
                        start_generation,
                        host,
                        suffix,
                        url,
                        parts.method,
                        headers,
                        GatewayRequestBody::Incoming(body),
                        false,
                    )
                    .await;
                if purge_cache {
                    self.dedupe.purge(PurgeReason::MutationRpc);
                }
                return resp;
            }
            PreBodyClassification::CandidateGet { .. } => 0usize,
            PreBodyClassification::CandidatePost { .. } => MAX_POST_REQUEST_BODY_BYTES,
        };

        // Fast bypass via Content-Length hint before reading a single byte.
        if let Some(cl) = parse_content_length(&parts.headers) {
            if cl > max_req_body {
                return self
                    .forward_gateway_streaming(
                        &current,
                        start_generation,
                        host,
                        suffix,
                        url,
                        parts.method,
                        headers,
                        GatewayRequestBody::Incoming(body),
                        false,
                    )
                    .await;
            }
        }

        let req_body = match read_bounded_request_body(body, max_req_body).await {
            BoundedBody::Complete(bytes) => bytes,
            BoundedBody::Exceeded {
                prefix,
                overflow_chunk,
                rest,
            } => {
                // Re-sync route and dedupe generation after async buffering overflow so a
                // rotation during buffering does not dispatch with a superseded lease grant.
                self.wait_for_pending_rotation().await;
                let latest = self
                    .lease_route
                    .read()
                    .unwrap_or_else(|err| err.into_inner())
                    .clone();
                let latest_gen = self.dedupe.generation();
                let Some(latest_url) = build_gateway_url(&latest.route, host, suffix) else {
                    return respond(StatusCode::BAD_REQUEST);
                };
                return self
                    .forward_gateway_streaming(
                        &latest,
                        latest_gen,
                        host,
                        suffix,
                        latest_url,
                        parts.method,
                        headers,
                        GatewayRequestBody::Spilled {
                            prefix,
                            overflow_chunk,
                            rest,
                        },
                        false,
                    )
                    .await;
            }
            BoundedBody::Error => return respond(StatusCode::BAD_REQUEST),
        };

        // Re-sync route and dedupe generation after async body buffering so a rotation that
        // landed while buffering cannot pair an old lease with the new lease's dedupe generation.
        self.wait_for_pending_rotation().await;
        let current = self
            .lease_route
            .read()
            .unwrap_or_else(|err| err.into_inner())
            .clone();
        let start_generation = self.dedupe.generation();
        let Some(url) = build_gateway_url(&current.route, host, suffix) else {
            return respond(StatusCode::BAD_REQUEST);
        };

        let body_sha = if req_body.is_empty() {
            EMPTY_BODY_SHA256.to_string()
        } else {
            sha256_hex(&req_body)
        };
        let decision = classify_dedupe_request(&ClassifyInput {
            is_gateway_route: true,
            lease_id: Some(&current.lease_id),
            method: parts.method.as_str(),
            host,
            path,
            query,
            req_body_sha256: Some(&body_sha),
            req_body_bytes: Some(req_body.len() as i64),
            accept_encoding: effective_ae.as_deref(),
            has_unsafe_request_headers: unsafe_req_headers,
        });
        let (Some(cache_key), Some(ttl_seconds)) = (decision.cache_key, decision.ttl_seconds)
        else {
            return self
                .forward_gateway_streaming(
                    &current,
                    start_generation,
                    host,
                    suffix,
                    url,
                    parts.method,
                    headers,
                    GatewayRequestBody::Buffered(req_body),
                    false,
                )
                .await;
        };

        match self.dedupe.lookup_or_begin(cache_key, ttl_seconds) {
            LiveLookup::CacheHit(cached) => cached_response_to_http(cached),
            LiveLookup::JoinSingleflight(waiter) => {
                if let Some(cached) = waiter.wait(SINGLEFLIGHT_WAIT_TIMEOUT).await {
                    return cached_response_to_http(cached);
                }
                // Waiter released (non-stored completion, purge, leader disconnect, or timeout):
                // if the leader triggered a detached lease rotation, wait for it so this fallback
                // request dials the fresh rotated lease instead of reusing the failed grant.
                self.wait_for_pending_rotation().await;
                let latest = self
                    .lease_route
                    .read()
                    .unwrap_or_else(|err| err.into_inner())
                    .clone();
                let latest_gen = self.dedupe.generation();
                let Some(latest_url) = build_gateway_url(&latest.route, host, suffix) else {
                    return respond(StatusCode::BAD_REQUEST);
                };
                self.forward_gateway_streaming(
                    &latest,
                    latest_gen,
                    host,
                    suffix,
                    latest_url,
                    parts.method,
                    headers,
                    GatewayRequestBody::Buffered(req_body),
                    true,
                )
                .await
            }
            LiveLookup::BypassInFlightFull => {
                self.forward_gateway_streaming(
                    &current,
                    start_generation,
                    host,
                    suffix,
                    url,
                    parts.method,
                    headers,
                    GatewayRequestBody::Buffered(req_body),
                    true,
                )
                .await
            }
            LiveLookup::FetchLeader(leader_guard) => {
                self.forward_gateway_as_leader(
                    &current,
                    host,
                    suffix,
                    url,
                    parts.method,
                    headers,
                    req_body,
                    leader_guard,
                )
                .await
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    async fn forward_gateway_as_leader(
        &self,
        current: &LeaseRoute,
        host: &str,
        suffix: &str,
        url: Url,
        method: Method,
        headers: HeaderMap,
        req_body: Bytes,
        leader_guard: self::dedupe::LeaderGuard<'_>,
    ) -> Response<ProxyBody> {
        let start_gen = leader_guard.generation();
        let secrets = [
            current.grant.as_str(),
            self.proxy_pass.as_str(),
            self.userinfo_token.as_str(),
        ];
        // Allowlisted dedupe leader RPCs are strictly read-only metadata calls with already-buffered
        // bodies, so retrying once on a pre-send stale pooled connection is safe.
        let mut attempt = 0u8;
        let upstream = loop {
            let mut request = self
                .upstream
                .request(method.clone(), url.clone())
                .headers(headers.clone())
                .bearer_auth(&current.grant);
            if !(method == Method::GET && req_body.is_empty()) {
                request = request.body(req_body.clone());
            }
            match request.send().await {
                Ok(resp) => break resp,
                Err(err) => {
                    if attempt == 0 && should_retry_upstream_send(&err, true, true) {
                        attempt += 1;
                        continue;
                    }
                    drop(leader_guard);
                    let (kind, _, _) = classify_upstream_error(&err);
                    let detail = format_redacted_reqwest_error(&err, &secrets);
                    return bad_gateway_diagnostic_response(
                        &self.error_log_limiter,
                        "gateway",
                        &method,
                        host,
                        suffix,
                        kind,
                        &detail,
                        &secrets,
                    );
                }
            }
        };
        let status = upstream.status();
        let response_decision = classify_gateway_response(status, upstream.headers());
        let lease_invalid_header =
            response_has_flag_header(upstream.headers(), LEASE_INVALID_HEADER);

        if response_decision.invalidate_lease {
            // Schedule detached invalidation/rotation BEFORE releasing singleflight waiters so
            // `in_flight_rotation` is already registered when waiters wake and check it.
            self.commit_lease_invalidation(current, response_decision);
            leader_guard.finish_without_storing(
                status.as_u16(),
                lease_invalid_header,
                false,
                false,
            );
            return self.stream_gateway_response(
                upstream,
                status,
                response_decision.stream_scan_mode,
                true,
                start_gen,
                current.lease_id.clone(),
                current.grant.clone(),
                &method,
                host,
                suffix,
            );
        }

        if status != StatusCode::OK {
            leader_guard.finish_without_storing(status.as_u16(), false, false, false);
            return self.stream_gateway_response(
                upstream,
                status,
                response_decision.stream_scan_mode,
                false,
                start_gen,
                current.lease_id.clone(),
                current.grant.clone(),
                &method,
                host,
                suffix,
            );
        }

        let upstream_headers = upstream.headers().clone();
        if has_unsafe_response_headers(&upstream_headers) {
            leader_guard.finish(200, false, false, false, upstream_headers, Bytes::new(), 0);
            return self.stream_gateway_response(
                upstream,
                status,
                response_decision.stream_scan_mode,
                false,
                start_gen,
                current.lease_id.clone(),
                current.grant.clone(),
                &method,
                host,
                suffix,
            );
        }

        let sanitized = sanitize_response_headers(&upstream_headers);
        let hdr_bytes = serialized_header_bytes(&sanitized);
        if hdr_bytes > MAX_CACHE_BYTES
            || parse_content_length(&upstream_headers)
                .is_some_and(|cl| cl.saturating_add(hdr_bytes) > MAX_CACHE_BYTES)
        {
            leader_guard.finish_oversized();
            return self.stream_gateway_response(
                upstream,
                status,
                response_decision.stream_scan_mode,
                false,
                start_gen,
                current.lease_id.clone(),
                current.grant.clone(),
                &method,
                host,
                suffix,
            );
        }

        let max_body_bytes = MAX_CACHE_BYTES - hdr_bytes;
        let mut scanner = LowCreditStreamScanner::for_mode(response_decision.stream_scan_mode);
        let mut upstream_stream = upstream.bytes_stream();
        let mut buf: Vec<u8> = Vec::new();

        while let Some(next_chunk) = upstream_stream.next().await {
            let chunk = match next_chunk {
                Ok(bytes) => bytes,
                Err(err) => {
                    drop(leader_guard);
                    let (kind, _, _) = classify_upstream_error(&err);
                    let detail = format_redacted_reqwest_error(&err, &secrets);
                    return bad_gateway_diagnostic_response(
                        &self.error_log_limiter,
                        "gateway",
                        &method,
                        host,
                        suffix,
                        kind,
                        &detail,
                        &secrets,
                    );
                }
            };
            if scanner.push_chunk(&chunk) {
                leader_guard.finish_without_storing(200, false, true, false);
                if let Some(invalidate) = self.invalidate_lease.clone() {
                    let failed_lease_id = current.lease_id.clone();
                    drop(tokio::task::spawn_blocking(move || {
                        invalidate(&failed_lease_id)
                    }));
                }
                return self.spill_buffered_and_stream(
                    status,
                    sanitized,
                    Bytes::from(buf),
                    chunk,
                    upstream_stream,
                    scanner,
                    true,
                    start_gen,
                    current.lease_id.clone(),
                    current.grant.clone(),
                    &method,
                    host,
                    suffix,
                );
            }
            if scanner.is_scan_unsafe() {
                leader_guard.finish_without_storing(200, false, false, true);
                return self.spill_buffered_and_stream(
                    status,
                    sanitized,
                    Bytes::from(buf),
                    chunk,
                    upstream_stream,
                    scanner,
                    false,
                    start_gen,
                    current.lease_id.clone(),
                    current.grant.clone(),
                    &method,
                    host,
                    suffix,
                );
            }
            if buf.len().saturating_add(chunk.len()) > max_body_bytes {
                leader_guard.finish_oversized();
                return self.spill_buffered_and_stream(
                    status,
                    sanitized,
                    Bytes::from(buf),
                    chunk,
                    upstream_stream,
                    scanner,
                    false,
                    start_gen,
                    current.lease_id.clone(),
                    current.grant.clone(),
                    &method,
                    host,
                    suffix,
                );
            }
            buf.extend_from_slice(&chunk);
        }

        // Complete buffered response within <= 2 MiB budget.
        let eof_low_credit = scanner.finish();
        let body_bytes = Bytes::from(buf);
        let mut replay_headers = sanitized;
        replay_headers.remove(CONTENT_LENGTH);
        if let Ok(cl) = hyper::header::HeaderValue::from_str(&body_bytes.len().to_string()) {
            replay_headers.insert(CONTENT_LENGTH, cl);
        }

        if eof_low_credit {
            leader_guard.finish_without_storing(200, false, true, false);
            if let Some(invalidate) = self.invalidate_lease.clone() {
                let failed_lease_id = current.lease_id.clone();
                drop(tokio::task::spawn_blocking(move || {
                    invalidate(&failed_lease_id)
                }));
            }
        } else if scanner.is_scan_unsafe() {
            leader_guard.finish_without_storing(200, false, false, true);
        } else {
            let total_response_bytes = body_bytes.len().saturating_add(hdr_bytes);
            leader_guard.finish(
                200,
                false,
                false,
                false,
                upstream_headers,
                body_bytes.clone(),
                total_response_bytes,
            );
        }

        let mut response = Response::new(
            Full::new(body_bytes)
                .map_err(|never| match never {})
                .boxed_unsync(),
        );
        *response.status_mut() = status;
        *response.headers_mut() = replay_headers;
        response
    }

    #[allow(clippy::too_many_arguments)]
    async fn forward_gateway_streaming(
        &self,
        current: &LeaseRoute,
        start_generation: u64,
        host: &str,
        suffix: &str,
        url: Url,
        method: Method,
        headers: HeaderMap,
        body: GatewayRequestBody,
        allow_read_only_retry: bool,
    ) -> Response<ProxyBody> {
        let secrets = [
            current.grant.as_str(),
            self.proxy_pass.as_str(),
            self.userinfo_token.as_str(),
        ];
        let replayable_body: Option<Option<Bytes>> = match body {
            GatewayRequestBody::Incoming(incoming) if incoming.is_end_stream() => Some(None),
            GatewayRequestBody::Buffered(bytes) => Some(Some(bytes)),
            streaming_body => {
                // Streaming request body: single attempt only (never double-send after body starts streaming).
                let needs_known_len = matches!(method, Method::GET | Method::HEAD)
                    && !headers.contains_key(CONTENT_LENGTH);
                let (req_body, buffered_unknown_len) = match streaming_body {
                    GatewayRequestBody::Incoming(incoming) if needs_known_len => {
                        match buffer_unknown_len_body(incoming, MAX_BUFFERED_UNKNOWN_LEN_GET_BYTES)
                            .await
                        {
                            Ok(bytes) => (reqwest::Body::from(bytes), true),
                            Err(status) => return respond(status),
                        }
                    }
                    GatewayRequestBody::Incoming(incoming) => (
                        reqwest::Body::wrap_stream(BodyDataStream::new(incoming)),
                        false,
                    ),
                    GatewayRequestBody::Spilled {
                        prefix,
                        overflow_chunk,
                        rest,
                    } if needs_known_len => {
                        if prefix.len().saturating_add(overflow_chunk.len())
                            > MAX_BUFFERED_UNKNOWN_LEN_GET_BYTES
                        {
                            return respond(StatusCode::PAYLOAD_TOO_LARGE);
                        }
                        let mut initial =
                            Vec::with_capacity(prefix.len().saturating_add(overflow_chunk.len()));
                        initial.extend_from_slice(&prefix);
                        initial.extend_from_slice(&overflow_chunk);
                        match buffer_unknown_len_body_with_prefix(
                            initial,
                            rest,
                            MAX_BUFFERED_UNKNOWN_LEN_GET_BYTES,
                        )
                        .await
                        {
                            Ok(bytes) => (reqwest::Body::from(bytes), true),
                            Err(status) => return respond(status),
                        }
                    }
                    GatewayRequestBody::Spilled {
                        prefix,
                        overflow_chunk,
                        rest,
                    } => {
                        let head = futures_util::stream::iter([
                            Ok::<Bytes, hyper::Error>(prefix),
                            Ok::<Bytes, hyper::Error>(overflow_chunk),
                        ]);
                        let combined = head.chain(BodyDataStream::new(rest));
                        (reqwest::Body::wrap_stream(combined), false)
                    }
                    GatewayRequestBody::Buffered(_) => unreachable!(),
                };
                let (active_route, active_gen, active_url) = if buffered_unknown_len {
                    // Re-sync route and generation after async unknown-length GET/HEAD buffering
                    // so a rotation during buffering does not dispatch with a superseded grant.
                    self.wait_for_pending_rotation().await;
                    let latest = self
                        .lease_route
                        .read()
                        .unwrap_or_else(|err| err.into_inner())
                        .clone();
                    let latest_gen = self.dedupe.generation();
                    let Some(latest_url) = build_gateway_url(&latest.route, host, suffix) else {
                        return respond(StatusCode::BAD_REQUEST);
                    };
                    (latest, latest_gen, latest_url)
                } else {
                    (current.clone(), start_generation, url)
                };
                let active_secrets = [
                    active_route.grant.as_str(),
                    self.proxy_pass.as_str(),
                    self.userinfo_token.as_str(),
                ];
                let request = self
                    .upstream
                    .request(method.clone(), active_url)
                    .headers(headers)
                    .bearer_auth(&active_route.grant)
                    .body(req_body);
                let upstream = match request.send().await {
                    Ok(resp) => resp,
                    Err(err) => {
                        let (kind, _, _) = classify_upstream_error(&err);
                        let detail = format_redacted_reqwest_error(&err, &active_secrets);
                        return bad_gateway_diagnostic_response(
                            &self.error_log_limiter,
                            "gateway",
                            &method,
                            host,
                            suffix,
                            kind,
                            &detail,
                            &active_secrets,
                        );
                    }
                };
                return self.finish_gateway_streaming_response(
                    &active_route,
                    active_gen,
                    &method,
                    host,
                    suffix,
                    upstream,
                );
            }
        };

        let buffered_bytes = replayable_body.flatten();
        let idempotent = allow_read_only_retry || is_idempotent_method(&method);
        let mut attempt = 0u8;
        let upstream = loop {
            let mut request = self
                .upstream
                .request(method.clone(), url.clone())
                .headers(headers.clone())
                .bearer_auth(&current.grant);
            if let Some(ref bytes) = buffered_bytes {
                if !(method == Method::GET && bytes.is_empty()) {
                    request = request.body(bytes.clone());
                }
            }
            match request.send().await {
                Ok(resp) => break resp,
                Err(err) => {
                    if attempt == 0 && should_retry_upstream_send(&err, true, idempotent) {
                        attempt += 1;
                        continue;
                    }
                    let (kind, _, _) = classify_upstream_error(&err);
                    let detail = format_redacted_reqwest_error(&err, &secrets);
                    return bad_gateway_diagnostic_response(
                        &self.error_log_limiter,
                        "gateway",
                        &method,
                        host,
                        suffix,
                        kind,
                        &detail,
                        &secrets,
                    );
                }
            }
        };
        self.finish_gateway_streaming_response(
            current,
            start_generation,
            &method,
            host,
            suffix,
            upstream,
        )
    }

    fn finish_gateway_streaming_response(
        &self,
        current: &LeaseRoute,
        start_generation: u64,
        method: &Method,
        host: &str,
        suffix: &str,
        upstream: reqwest::Response,
    ) -> Response<ProxyBody> {
        let status = upstream.status();
        let response_decision = classify_gateway_response(status, upstream.headers());
        let lease_invalid_header =
            response_has_flag_header(upstream.headers(), LEASE_INVALID_HEADER);
        let already_invalidated = if response_decision.invalidate_lease {
            self.dedupe.purge_if_generation(
                start_generation,
                if lease_invalid_header {
                    PurgeReason::LeaseInvalidHeader
                } else {
                    PurgeReason::LeaseInvalidated
                },
            );
            self.commit_lease_invalidation(current, response_decision);
            true
        } else {
            false
        };
        self.stream_gateway_response(
            upstream,
            status,
            response_decision.stream_scan_mode,
            already_invalidated,
            start_generation,
            current.lease_id.clone(),
            current.grant.clone(),
            method,
            host,
            suffix,
        )
    }

    fn commit_lease_invalidation(
        &self,
        current: &LeaseRoute,
        response_decision: self::stream::GatewayResponseDecision,
    ) {
        // Truly detach invalidation + reacquisition off the response path so the
        // already-received 401/429/403 response is delivered immediately, while
        // `in_flight_rotation` coalesces concurrent rotations and coordinates
        // subsequent gateway requests and released singleflight waiters cleanly.
        let invalidate = self.invalidate_lease.clone();
        let reacquire = response_decision
            .reacquire_lease
            .then(|| self.reacquire_lease.clone())
            .flatten();
        if invalidate.is_none() && reacquire.is_none() {
            return;
        }
        {
            let cur = self
                .lease_route
                .read()
                .unwrap_or_else(|err| err.into_inner());
            if cur.lease_id != current.lease_id
                || cur.grant != current.grant
                || cur.route != current.route
            {
                return;
            }
        }
        let mut reacquire = reacquire;
        let rotation_guard = if reacquire.is_some() {
            let mut guard = self
                .rotation_state
                .lock()
                .unwrap_or_else(|err| err.into_inner());
            if guard.in_flight.is_some() {
                // Coalesce concurrent rotation triggers into the already-running rotation
                // so failed reacquisitions never queue N sequential Cloud timeouts.
                return;
            }
            let recently_failed = guard.last_failed.as_ref().is_some_and(|(id, at)| {
                id == &current.lease_id
                    && Instant::now().saturating_duration_since(*at) < FAILED_ROTATION_COOLDOWN
            });
            if recently_failed {
                // Suppress immediate redundant reacquisition storms for the same unchanged
                // failed lease (e.g., released singleflight waiters from the same burst).
                reacquire = None;
                if invalidate.is_none() {
                    return;
                }
                None
            } else {
                guard.in_flight = Some(current.lease_id.clone());
                Some(RotationGuard {
                    state: Arc::clone(&self.rotation_state),
                    done: Arc::clone(&self.rotation_done),
                    failed_lease_id: current.lease_id.clone(),
                    rotated: false,
                })
            }
        } else {
            None
        };
        let lock = Arc::clone(&self.reacquire_lock);
        let lease_route = Arc::clone(&self.lease_route);
        let dedupe = Arc::clone(&self.dedupe);
        let require_loopback_route = self.direct_upstream.is_some();
        let failed = current.clone();
        drop(tokio::spawn(async move {
            let mut rotation_guard = rotation_guard;
            if let Some(invalidate) = invalidate {
                let failed_lease_id = failed.lease_id.clone();
                let _ = tokio::task::spawn_blocking(move || invalidate(&failed_lease_id)).await;
            }
            if let Some(reacquire) = reacquire {
                let _guard = lock.lock().await;
                {
                    let cur = lease_route.read().unwrap_or_else(|err| err.into_inner());
                    if cur.lease_id != failed.lease_id
                        || cur.grant != failed.grant
                        || cur.route != failed.route
                    {
                        if let Some(g) = rotation_guard.as_mut() {
                            g.rotated = true;
                        }
                        return;
                    }
                }
                let failed_id = failed.lease_id.clone();
                if let Ok(Some(fresh)) =
                    tokio::task::spawn_blocking(move || reacquire(&failed_id)).await
                {
                    if require_loopback_route && !is_loopback_url(&fresh.route) {
                        return;
                    }
                    let mut write = lease_route.write().unwrap_or_else(|err| err.into_inner());
                    *write = fresh;
                    drop(write);
                    dedupe.purge(PurgeReason::LeaseRotated);
                    if let Some(g) = rotation_guard.as_mut() {
                        g.rotated = true;
                    }
                }
            }
        }));
    }

    #[allow(clippy::too_many_arguments)]
    fn stream_gateway_response(
        &self,
        upstream: reqwest::Response,
        status: StatusCode,
        scan_mode: self::stream::StreamScanMode,
        initial_invalidated: bool,
        start_generation: u64,
        lease_id: String,
        grant: String,
        method: &Method,
        host: &str,
        suffix: &str,
    ) -> Response<ProxyBody> {
        let mut headers = filtered_headers(upstream.headers());
        for name in ["authorization", "set-cookie", "alt-svc", "www-authenticate"] {
            headers.remove(name);
        }
        let already_invalidated = Arc::new(AtomicBool::new(initial_invalidated));
        let stream_invalidator = self.invalidate_lease.clone();
        let dedupe = Arc::clone(&self.dedupe);
        let mut scanner = LowCreditStreamScanner::for_mode(scan_mode);
        let proxy_pass = self.proxy_pass.clone();
        let userinfo_token = self.userinfo_token.clone();
        let initial_secrets = [grant.as_str(), proxy_pass.as_str(), userinfo_token.as_str()];
        let safe_host = safe_host_for_diagnostic(host, &initial_secrets);
        let safe_path = safe_path_for_diagnostic(suffix, &initial_secrets);
        let method = method.clone();
        let limiter = Arc::clone(&self.error_log_limiter);
        let body_stream = upstream.bytes_stream().map(move |chunk| {
            match &chunk {
                Ok(bytes) => {
                    if !already_invalidated.load(Ordering::Relaxed)
                        && scanner.push_chunk(bytes)
                        && !already_invalidated.swap(true, Ordering::SeqCst)
                    {
                        dedupe.purge_if_generation(start_generation, PurgeReason::LeaseInvalidated);
                        if let Some(invalidate) = stream_invalidator.as_ref() {
                            let invalidate = Arc::clone(invalidate);
                            let failed_lease_id = lease_id.clone();
                            drop(tokio::task::spawn_blocking(move || {
                                invalidate(&failed_lease_id)
                            }));
                        }
                    }
                }
                Err(err) => {
                    let (kind, _, _) = classify_upstream_error(err);
                    let secrets = [grant.as_str(), proxy_pass.as_str(), userinfo_token.as_str()];
                    let detail = format_redacted_reqwest_error(err, &secrets);
                    emit_proxy_stderr(
                        &limiter,
                        &format_upstream_stream_error_log_line(
                            "gateway", &method, &safe_host, &safe_path, kind, &detail, &secrets,
                        ),
                    );
                }
            }
            chunk.map(Frame::data)
        });
        let mut response = Response::new(StreamBody::new(body_stream).boxed_unsync());
        *response.status_mut() = status;
        *response.headers_mut() = headers;
        response
    }

    #[allow(clippy::too_many_arguments)]
    fn spill_buffered_and_stream<S>(
        &self,
        status: StatusCode,
        headers: HeaderMap,
        prefix: Bytes,
        current_chunk: Bytes,
        rest: S,
        mut scanner: LowCreditStreamScanner,
        initial_invalidated: bool,
        start_generation: u64,
        lease_id: String,
        grant: String,
        method: &Method,
        host: &str,
        suffix: &str,
    ) -> Response<ProxyBody>
    where
        S: futures_util::Stream<Item = Result<Bytes, reqwest::Error>> + Send + 'static,
    {
        let already_invalidated = Arc::new(AtomicBool::new(initial_invalidated));
        let stream_invalidator = self.invalidate_lease.clone();
        let dedupe = Arc::clone(&self.dedupe);
        let proxy_pass = self.proxy_pass.clone();
        let userinfo_token = self.userinfo_token.clone();
        let initial_secrets = [grant.as_str(), proxy_pass.as_str(), userinfo_token.as_str()];
        let safe_host = safe_host_for_diagnostic(host, &initial_secrets);
        let safe_path = safe_path_for_diagnostic(suffix, &initial_secrets);
        let method = method.clone();
        let limiter = Arc::clone(&self.error_log_limiter);
        let tail = rest.map(move |chunk| {
            match &chunk {
                Ok(bytes) => {
                    if !already_invalidated.load(Ordering::Relaxed)
                        && scanner.push_chunk(bytes)
                        && !already_invalidated.swap(true, Ordering::SeqCst)
                    {
                        dedupe.purge_if_generation(start_generation, PurgeReason::LeaseInvalidated);
                        if let Some(invalidate) = stream_invalidator.as_ref() {
                            let invalidate = Arc::clone(invalidate);
                            let failed_lease_id = lease_id.clone();
                            drop(tokio::task::spawn_blocking(move || {
                                invalidate(&failed_lease_id)
                            }));
                        }
                    }
                }
                Err(err) => {
                    let (kind, _, _) = classify_upstream_error(err);
                    let secrets = [grant.as_str(), proxy_pass.as_str(), userinfo_token.as_str()];
                    let detail = format_redacted_reqwest_error(err, &secrets);
                    emit_proxy_stderr(
                        &limiter,
                        &format_upstream_stream_error_log_line(
                            "gateway", &method, &safe_host, &safe_path, kind, &detail, &secrets,
                        ),
                    );
                }
            }
            chunk.map(Frame::data)
        });
        let mut initial_frames: Vec<Result<Frame<Bytes>, reqwest::Error>> = Vec::with_capacity(2);
        if !prefix.is_empty() {
            initial_frames.push(Ok(Frame::data(prefix)));
        }
        if !current_chunk.is_empty() {
            initial_frames.push(Ok(Frame::data(current_chunk)));
        }
        let combined = futures_util::stream::iter(initial_frames).chain(tail);
        let mut response = Response::new(StreamBody::new(combined).boxed_unsync());
        *response.status_mut() = status;
        *response.headers_mut() = headers;
        response
    }

    async fn forward_direct_upstream(
        &self,
        host: &str,
        parts: RequestParts,
        body: Incoming,
    ) -> Response<ProxyBody> {
        if !GATEWAY_HOSTS.contains(&host) {
            return respond(StatusCode::BAD_REQUEST);
        }
        let suffix = parts.uri.path_and_query().map_or("/", |p| p.as_str());
        if !suffix.starts_with('/') || suffix.starts_with("//") {
            return respond(StatusCode::BAD_REQUEST);
        }
        let url = if let Some(base) = &self.direct_upstream {
            let prefix = format!("{}/{host}", base.as_str().trim_end_matches('/'));
            let Ok(url) = Url::parse(&format!("{prefix}{suffix}")) else {
                return respond(StatusCode::BAD_REQUEST);
            };
            if !url.as_str().starts_with(&format!("{prefix}/")) || url.fragment().is_some() {
                return respond(StatusCode::BAD_REQUEST);
            }
            url
        } else {
            let Ok(url) = Url::parse(&format!("https://{host}{suffix}")) else {
                return respond(StatusCode::BAD_REQUEST);
            };
            if url.scheme() != "https"
                || url.host_str() != Some(host)
                || url.port().is_some()
                || !url.username().is_empty()
                || url.password().is_some()
                || url.fragment().is_some()
            {
                return respond(StatusCode::BAD_REQUEST);
            }
            url
        };
        let mut headers = filtered_headers(&parts.headers);
        headers.remove(HOST);
        let secrets = [self.proxy_pass.as_str(), self.userinfo_token.as_str()];
        let method = parts.method;
        let upstream = if body.is_end_stream() {
            let idempotent = is_idempotent_method(&method);
            let mut attempt = 0u8;
            loop {
                let request = self
                    .upstream
                    .request(method.clone(), url.clone())
                    .headers(headers.clone());
                match request.send().await {
                    Ok(resp) => break resp,
                    Err(err) => {
                        if attempt == 0 && should_retry_upstream_send(&err, true, idempotent) {
                            attempt += 1;
                            continue;
                        }
                        let (kind, _, _) = classify_upstream_error(&err);
                        let detail = format_redacted_reqwest_error(&err, &secrets);
                        return bad_gateway_diagnostic_response(
                            &self.error_log_limiter,
                            "direct",
                            &method,
                            host,
                            suffix,
                            kind,
                            &detail,
                            &secrets,
                        );
                    }
                }
            }
        } else {
            let req_body = if matches!(method, Method::GET | Method::HEAD)
                && !headers.contains_key(CONTENT_LENGTH)
            {
                match buffer_unknown_len_body(body, MAX_BUFFERED_UNKNOWN_LEN_GET_BYTES).await {
                    Ok(bytes) => reqwest::Body::from(bytes),
                    Err(status) => return respond(status),
                }
            } else {
                reqwest::Body::wrap_stream(BodyDataStream::new(body))
            };
            let request = self
                .upstream
                .request(method.clone(), url)
                .headers(headers)
                .body(req_body);
            match request.send().await {
                Ok(resp) => resp,
                Err(err) => {
                    let (kind, _, _) = classify_upstream_error(&err);
                    let detail = format_redacted_reqwest_error(&err, &secrets);
                    return bad_gateway_diagnostic_response(
                        &self.error_log_limiter,
                        "direct",
                        &method,
                        host,
                        suffix,
                        kind,
                        &detail,
                        &secrets,
                    );
                }
            }
        };
        let status = upstream.status();
        let mut headers = filtered_headers(upstream.headers());
        headers.remove("alt-svc");
        let proxy_pass = self.proxy_pass.clone();
        let userinfo_token = self.userinfo_token.clone();
        let safe_host = safe_host_for_diagnostic(host, &secrets);
        let safe_path = safe_path_for_diagnostic(suffix, &secrets);
        let limiter = Arc::clone(&self.error_log_limiter);
        let body_stream = upstream.bytes_stream().map(move |chunk| {
            if let Err(err) = &chunk {
                let (kind, _, _) = classify_upstream_error(err);
                let secrets = [proxy_pass.as_str(), userinfo_token.as_str()];
                let detail = format_redacted_reqwest_error(err, &secrets);
                emit_proxy_stderr(
                    &limiter,
                    &format_upstream_stream_error_log_line(
                        "direct", &method, &safe_host, &safe_path, kind, &detail, &secrets,
                    ),
                );
            }
            chunk.map(Frame::data)
        });
        let mut response = Response::new(StreamBody::new(body_stream).boxed_unsync());
        *response.status_mut() = status;
        *response.headers_mut() = headers;
        response
    }
}

enum GatewayRequestBody {
    Incoming(Incoming),
    Buffered(Bytes),
    Spilled {
        prefix: Bytes,
        overflow_chunk: Bytes,
        rest: Incoming,
    },
}

enum BoundedBody {
    Complete(Bytes),
    Exceeded {
        prefix: Bytes,
        overflow_chunk: Bytes,
        rest: Incoming,
    },
    Error,
}

fn build_gateway_url(route: &Url, host: &str, suffix: &str) -> Option<Url> {
    let prefix = format!("{}/{host}", route.as_str().trim_end_matches('/'));
    let url = Url::parse(&format!("{prefix}{suffix}")).ok()?;
    if !url.as_str().starts_with(&format!("{prefix}/")) || url.fragment().is_some() {
        return None;
    }
    Some(url)
}

fn parse_content_length(headers: &HeaderMap) -> Option<usize> {
    headers
        .get(CONTENT_LENGTH)
        .and_then(|v| v.to_str().ok())
        .and_then(|s| s.trim().parse::<usize>().ok())
}

async fn read_bounded_request_body(mut body: Incoming, max_bytes: usize) -> BoundedBody {
    if body.is_end_stream() {
        return BoundedBody::Complete(Bytes::new());
    }
    let mut buf: Vec<u8> = Vec::new();
    while let Some(frame_res) = body.frame().await {
        let Ok(frame) = frame_res else {
            return BoundedBody::Error;
        };
        let Ok(data) = frame.into_data() else {
            continue;
        };
        if data.is_empty() {
            continue;
        }
        if buf.len().saturating_add(data.len()) > max_bytes {
            return BoundedBody::Exceeded {
                prefix: Bytes::from(buf),
                overflow_chunk: data,
                rest: body,
            };
        }
        buf.extend_from_slice(&data);
    }
    BoundedBody::Complete(Bytes::from(buf))
}

fn cached_response_to_http(cached: CachedResponse) -> Response<ProxyBody> {
    let headers = replay_headers_with_content_length(&cached);
    let mut response = Response::new(
        Full::new(cached.body)
            .map_err(|never| match never {})
            .boxed_unsync(),
    );
    *response.status_mut() =
        StatusCode::from_u16(cached.status).unwrap_or(StatusCode::INTERNAL_SERVER_ERROR);
    *response.headers_mut() = headers;
    response
}

fn authority_matches_host(target: &Authority, host: &str) -> bool {
    target
        .host()
        .trim_end_matches('.')
        .eq_ignore_ascii_case(host)
        && target.port_u16().unwrap_or(443) == 443
}

fn constant_time_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

fn is_loopback_host(host: &str) -> bool {
    let trimmed = host.trim_matches(['[', ']']);
    if trimmed.eq_ignore_ascii_case("localhost") {
        return true;
    }
    trimmed
        .parse::<std::net::IpAddr>()
        .is_ok_and(|ip| ip.is_loopback())
}

pub(super) fn is_loopback_url(url: &Url) -> bool {
    match url.host() {
        Some(url::Host::Domain(domain)) => domain.eq_ignore_ascii_case("localhost"),
        Some(url::Host::Ipv4(ip)) => ip.is_loopback(),
        Some(url::Host::Ipv6(ip)) => ip.is_loopback(),
        None => false,
    }
}

fn has_placeholder_bearer_auth(headers: &HeaderMap) -> bool {
    let mut saw_any = false;
    let mut all_placeholder = true;
    for value in headers.get_all(AUTHORIZATION) {
        saw_any = true;
        let matches = value.to_str().ok().is_some_and(|raw| {
            let mut parts = raw.split_whitespace();
            matches!(
                (parts.next(), parts.next(), parts.next()),
                (Some(scheme), Some(token), None)
                    if scheme.eq_ignore_ascii_case("bearer") && token == PLACEHOLDER
            )
        });
        if !matches {
            all_placeholder = false;
        }
    }
    saw_any && all_placeholder
}

fn normalize_no_proxy_host(entry: &str) -> Option<String> {
    let trimmed = entry.trim();
    if trimmed.is_empty() {
        return None;
    }
    let host_part = if let Some((host, port)) = trimmed.rsplit_once(':') {
        if !host.contains(':')
            && !host.starts_with('[')
            && !port.is_empty()
            && port.chars().all(|ch| ch.is_ascii_digit())
        {
            host
        } else {
            trimmed
        }
    } else {
        trimmed
    };
    let lower = host_part.to_ascii_lowercase();
    let stripped = lower
        .trim_start_matches('*')
        .trim_start_matches('.')
        .trim_end_matches('.');
    Some(stripped.to_string())
}

fn host_matches_no_proxy_entry(host: &str, entry: &str) -> bool {
    let trimmed = entry.trim();
    if trimmed == "*" {
        return true;
    }
    let Some(stripped) = normalize_no_proxy_host(trimmed) else {
        return false;
    };
    if stripped.is_empty() {
        return false;
    }
    let target = host.trim_matches(['[', ']']).to_ascii_lowercase();
    let target = target.trim_end_matches('.');
    target == stripped
        || (target.len() > stripped.len()
            && target.ends_with(&stripped)
            && target.as_bytes()[target.len() - stripped.len() - 1] == b'.')
}

fn host_matches_no_proxy(host: &str, no_proxy: &str) -> bool {
    no_proxy
        .split(',')
        .map(str::trim)
        .filter(|e| !e.is_empty())
        .any(|entry| host_matches_no_proxy_entry(host, entry))
}

fn sanitize_and_ensure_loopback_no_proxy(raw: Option<&str>) -> String {
    let mut entries: Vec<String> = Vec::new();
    let mut has_localhost = false;
    let mut has_ipv4_loopback = false;
    let mut has_ipv6_loopback = false;

    if let Some(raw) = raw {
        for entry in raw.split(',').map(str::trim) {
            if entry.is_empty() || no_proxy_entry_matches_managed_host(entry) {
                continue;
            }
            let lower = entry.to_ascii_lowercase();
            if lower == "localhost" {
                has_localhost = true;
            } else if lower == "127.0.0.1" {
                has_ipv4_loopback = true;
            } else if lower == "::1" || lower == "[::1]" {
                has_ipv6_loopback = true;
            }
            if !entries
                .iter()
                .any(|existing| existing.eq_ignore_ascii_case(entry))
            {
                entries.push(entry.to_string());
            }
        }
    }

    let mut prefix: Vec<String> = Vec::new();
    for (present, required) in [
        (has_localhost, LOOPBACK_NO_PROXY_ENTRIES[0]),
        (has_ipv4_loopback, LOOPBACK_NO_PROXY_ENTRIES[1]),
        (has_ipv6_loopback, LOOPBACK_NO_PROXY_ENTRIES[2]),
    ] {
        if !present {
            prefix.push(required.to_string());
        }
    }
    prefix.extend(entries);
    prefix.join(",")
}

fn no_proxy_entry_matches_managed_host(entry: &str) -> bool {
    let trimmed = entry.trim();
    if trimmed.is_empty() || trimmed == "*" {
        return true;
    }
    let Some(stripped) = normalize_no_proxy_host(trimmed) else {
        return true;
    };
    if stripped.is_empty() {
        return true;
    }
    TLS_HOSTS.iter().chain(BLOCKED_HOSTS.iter()).any(|managed| {
        *managed == stripped
            || (managed.len() > stripped.len()
                && managed.ends_with(&stripped)
                && managed.as_bytes()[managed.len() - stripped.len() - 1] == b'.')
    })
}

fn filtered_headers(source: &HeaderMap) -> HeaderMap {
    let mut headers = source.clone();
    for value in source.get_all(CONNECTION) {
        if let Ok(value) = value.to_str() {
            for name in value.split(',') {
                headers.remove(name.trim());
            }
        }
    }
    for name in [
        "connection",
        "keep-alive",
        "proxy-connection",
        "proxy-authenticate",
        "proxy-authorization",
        "te",
        "trailer",
        "transfer-encoding",
        "upgrade",
    ] {
        headers.remove(name);
    }
    headers
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::io::Read;

    #[test]
    fn structured_low_credit_scanner_ignores_http_200_assistant_prose_and_matches_json_errors() {
        // Assistant chat prose mentioning RESOURCE_EXHAUSTED / insufficient_quota must NEVER invalidate.
        let mut scanner = LowCreditStreamScanner::default();
        let prose = br#"data: {"candidates":[{"content":{"parts":[{"text":"If you see RESOURCE_EXHAUSTED or insufficient_quota or Your AI credits balance is too low to continue, check quota."}]}}]}

"#;
        assert!(!scanner.push_chunk(prose));

        // Plain non-JSON text must NEVER invalidate.
        let mut plain = LowCreditStreamScanner::default();
        assert!(!plain.push_chunk(b"RESOURCE_EXHAUSTED\n"));

        // Structured string error in SSE must invalidate.
        let mut sse_str = LowCreditStreamScanner::default();
        assert!(sse_str.push_chunk(
            b"data: {\"error\":\"Your AI credits balance is too low to continue\"}\n\n"
        ));

        // Structured object error split across chunks must invalidate.
        let mut split = LowCreditStreamScanner::default();
        assert!(!split.push_chunk(b"{\"error\":{\"code\":429,\"status\":\"RESOURCE_"));
        assert!(split.push_chunk(b"EXHAUSTED\",\"message\":\"quota\"}}"));
    }

    #[test]
    fn lease_invalidation_only_triggers_on_403_when_header_is_present() {
        assert!(
            stream::classify_gateway_response_headers(
                StatusCode::TOO_MANY_REQUESTS,
                false,
                false,
                None
            )
            .invalidate_lease
        );
        assert!(
            stream::classify_gateway_response_headers(StatusCode::UNAUTHORIZED, false, false, None)
                .invalidate_lease
        );
        assert!(
            !stream::classify_gateway_response_headers(StatusCode::FORBIDDEN, false, false, None)
                .invalidate_lease
        );
        assert!(
            stream::classify_gateway_response_headers(StatusCode::FORBIDDEN, true, false, None)
                .invalidate_lease
        );
    }

    #[test]
    fn no_proxy_always_includes_loopback_and_strips_managed_hosts() {
        assert_eq!(
            sanitize_and_ensure_loopback_no_proxy(None),
            "localhost,127.0.0.1,::1"
        );
        assert_eq!(
            sanitize_and_ensure_loopback_no_proxy(Some(
                "*, .googleapis.com, aicode.googleapis.com, storage.googleapis.com, .corp.internal"
            )),
            "localhost,127.0.0.1,::1,storage.googleapis.com,.corp.internal"
        );
        // oauth2.googleapis.com is no longer MITM-intercepted, so it is not stripped.
        assert_eq!(
            sanitize_and_ensure_loopback_no_proxy(Some("localhost,oauth2.googleapis.com")),
            "127.0.0.1,::1,localhost,oauth2.googleapis.com"
        );
        // www.googleapis.com is no longer MITM-intercepted (userinfo uses USER_INFO_OVERRIDE_URL).
        assert!(!TLS_HOSTS.contains(&"www.googleapis.com"));
        assert!(!GATEWAY_HOSTS.contains(&"www.googleapis.com"));
        assert_eq!(
            sanitize_and_ensure_loopback_no_proxy(Some("localhost,www.googleapis.com")),
            "127.0.0.1,::1,localhost,www.googleapis.com"
        );
    }

    #[test]
    fn clearcut_telemetry_stub_returns_200_for_protobuf_and_json() {
        let empty_headers = HeaderMap::new();
        let proto = telemetry_stub_response(&Method::POST, None, &empty_headers);
        assert_eq!(proto.status(), StatusCode::OK);
        assert_eq!(
            proto.headers().get(CONTENT_TYPE).unwrap(),
            "application/x-protobuf"
        );
        assert_eq!(proto.headers().get(CONTENT_LENGTH).unwrap(), "0");

        let json_q = telemetry_stub_response(
            &Method::POST,
            Some("format=json&hasfast=true"),
            &empty_headers,
        );
        assert_eq!(json_q.status(), StatusCode::OK);
        assert_eq!(
            json_q.headers().get(CONTENT_TYPE).unwrap(),
            "application/json"
        );
        assert_eq!(json_q.headers().get(CONTENT_LENGTH).unwrap(), "2");

        let mut json_hdrs = HeaderMap::new();
        json_hdrs.insert(
            CONTENT_TYPE,
            hyper::header::HeaderValue::from_static("application/json; charset=utf-8"),
        );
        let json_h = telemetry_stub_response(&Method::POST, None, &json_hdrs);
        assert_eq!(json_h.status(), StatusCode::OK);
        assert_eq!(
            json_h.headers().get(CONTENT_TYPE).unwrap(),
            "application/json"
        );

        let mut accept_q0 = HeaderMap::new();
        accept_q0.insert(
            ACCEPT,
            hyper::header::HeaderValue::from_static("application/json;q=0, application/x-protobuf"),
        );
        let proto_q0 = telemetry_stub_response(&Method::POST, None, &accept_q0);
        assert_eq!(
            proto_q0.headers().get(CONTENT_TYPE).unwrap(),
            "application/x-protobuf"
        );

        let mut accept_json = HeaderMap::new();
        accept_json.insert(
            ACCEPT,
            hyper::header::HeaderValue::from_static("application/json;q=0.9"),
        );
        let json_acc = telemetry_stub_response(&Method::POST, None, &accept_json);
        assert_eq!(
            json_acc.headers().get(CONTENT_TYPE).unwrap(),
            "application/json"
        );

        let head_json = telemetry_stub_response(&Method::HEAD, Some("format=json"), &empty_headers);
        assert_eq!(head_json.status(), StatusCode::OK);
        assert_eq!(head_json.headers().get(CONTENT_LENGTH).unwrap(), "2");
        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap();
        let head_bytes = rt
            .block_on(head_json.into_body().collect())
            .unwrap()
            .to_bytes();
        assert!(
            head_bytes.is_empty(),
            "HEAD response must carry an empty wire body"
        );
    }

    #[test]
    fn upstream_error_sanitization_strips_urls_queries_and_secrets() {
        let raw = "error sending request for url (https://user:pddg_secret_999@accounts.example/v1/agy-gateway/lease-1?key=AIzaSuperSecretKey): connection reset by peer with pddg_secret_999 and proxypass123";
        let detail = sanitize_single_line_detail(raw, &["pddg_secret_999", "proxypass123"], 240);
        assert!(
            !detail.contains("pddg_secret_999"),
            "leaked grant: {detail}"
        );
        assert!(
            !detail.contains("proxypass123"),
            "leaked proxy pass: {detail}"
        );
        assert!(
            !detail.contains("AIzaSuperSecretKey"),
            "leaked query key: {detail}"
        );
        assert!(!detail.contains("user:"), "leaked userinfo: {detail}");
        assert!(detail.contains("connection reset by peer"), "{detail}");

        assert_eq!(
            safe_path_for_diagnostic("/v1internal:streamGenerateContent?alt=sse&key=secret", &[]),
            "/v1internal:streamGenerateContent"
        );
    }

    #[test]
    fn stale_keepalive_recovers_on_get_and_never_double_sends_streaming_post() {
        use std::io::Read as _;
        use std::sync::atomic::{AtomicUsize, Ordering as AtomicOrdering};

        let listener = std::net::TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
        let upstream_addr = listener.local_addr().unwrap();
        let get_hits = Arc::new(AtomicUsize::new(0));
        let post_hits = Arc::new(AtomicUsize::new(0));
        let get_hits_srv = Arc::clone(&get_hits);
        let post_hits_srv = Arc::clone(&post_hits);

        let stale_drops = Arc::new(AtomicUsize::new(0));
        let stale_drops_srv = Arc::clone(&stale_drops);
        let stop = Arc::new(AtomicBool::new(false));
        let stop_srv = Arc::clone(&stop);
        let server = thread::spawn(move || {
            // Connection 1: serve GET 1 with keep-alive, then wait for GET 2 on the same pooled
            // socket and drop it without replying (exact ALB/edge half-closed keep-alive race).
            {
                let (mut sock, _) = listener.accept().unwrap();
                sock.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
                let mut buf = [0u8; 4096];
                let n = sock.read(&mut buf).unwrap();
                assert!(n > 0);
                get_hits_srv.fetch_add(1, AtomicOrdering::SeqCst);
                let _ = sock.write_all(
                    b"HTTP/1.1 200 OK\r\nContent-Length: 3\r\nConnection: keep-alive\r\n\r\nok1",
                );
                let _ = sock.flush();
                let n2 = sock.read(&mut buf).unwrap_or(0);
                assert!(n2 > 0, "expected GET 2 to reuse pooled keep-alive socket");
                stale_drops_srv.fetch_add(1, AtomicOrdering::SeqCst);
                drop(sock);
            }
            // Connection 2: fresh connection opened by stale-pool retry for GET 2 -> 200 OK.
            {
                let (mut sock, _) = listener.accept().unwrap();
                sock.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
                let mut buf = [0u8; 4096];
                let n = sock.read(&mut buf).unwrap();
                assert!(n > 0);
                get_hits_srv.fetch_add(1, AtomicOrdering::SeqCst);
                let _ = sock.write_all(
                    b"HTTP/1.1 200 OK\r\nContent-Length: 3\r\nConnection: close\r\n\r\nok2",
                );
                let _ = sock.flush();
            }
            // Keep accepting until signaled so any accidental POST retry is accepted and counted!
            listener.set_nonblocking(true).unwrap();
            let deadline = Instant::now() + Duration::from_secs(10);
            while !stop_srv.load(AtomicOrdering::SeqCst) && Instant::now() < deadline {
                match listener.accept() {
                    Ok((mut sock, _)) => {
                        let _ = sock.set_nonblocking(false);
                        let _ = sock.set_read_timeout(Some(Duration::from_secs(2)));
                        let mut buf = [0u8; 4096];
                        if let Ok(n) = sock.read(&mut buf) {
                            if n > 0 && buf[..n].starts_with(b"POST ") {
                                post_hits_srv.fetch_add(1, AtomicOrdering::SeqCst);
                            }
                        }
                        drop(sock);
                    }
                    Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(5));
                    }
                    Err(_) => break,
                }
            }
        });

        let dir = tempfile::tempdir().unwrap();
        let route = Url::parse(&format!(
            "http://{upstream_addr}/v1/agy-gateway/lse_stale_test"
        ))
        .unwrap();
        let secret_grant = "pddg_super_secret_grant_do_not_leak";
        let proxy = SessionProxy::start(
            dir.path(),
            route,
            secret_grant.to_string(),
            None,
            None,
            None,
            UpstreamProxyConfig::default(),
        )
        .unwrap();

        let ca_pem = std::fs::read(&proxy.ca_cert).unwrap();
        let client = reqwest::blocking::Client::builder()
            .proxy(reqwest::Proxy::https(&proxy.url).unwrap())
            .add_root_certificate(reqwest::Certificate::from_pem(&ca_pem).unwrap())
            .timeout(Duration::from_secs(10))
            .build()
            .unwrap();

        // 1. Prime keep-alive pool.
        let r1 = client
            .get("https://daily-cloudcode-pa.googleapis.com/v1internal:prime")
            .bearer_auth(PLACEHOLDER)
            .send()
            .unwrap();
        assert_eq!(r1.status().as_u16(), 200);
        assert_eq!(r1.text().unwrap(), "ok1");

        // 2. Second GET reuses the pooled socket, hits the half-closed drop, and recovers via 1 safe retry.
        let r2 = client
            .get("https://daily-cloudcode-pa.googleapis.com/v1internal:afterIdle")
            .bearer_auth(PLACEHOLDER)
            .send()
            .unwrap();
        assert_eq!(r2.status().as_u16(), 200);
        assert_eq!(r2.text().unwrap(), "ok2");
        assert_eq!(stale_drops.load(AtomicOrdering::SeqCst), 1);
        assert_eq!(get_hits.load(AtomicOrdering::SeqCst), 2);

        // 3. Non-idempotent streaming POST dropped after receipt: MUST NOT retry and MUST return structured JSON 502!
        let r3 = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:streamGenerateContent?alt=sse&key=AIzaLeakCheck")
            .bearer_auth(PLACEHOLDER)
            .body(r#"{"contents":[{"parts":[{"text":"hello"}]}]}"#)
            .send()
            .unwrap();
        assert_eq!(r3.status().as_u16(), 502);
        assert_eq!(
            r3.headers().get(CONTENT_TYPE).and_then(|v| v.to_str().ok()),
            Some("application/json")
        );
        let body_text = r3.text().unwrap();
        assert!(!body_text.is_empty(), "502 body must never be empty");
        assert!(
            !body_text.contains(secret_grant),
            "leaked grant: {body_text}"
        );
        assert!(
            !body_text.contains("AIzaLeakCheck"),
            "leaked query key: {body_text}"
        );
        let body_json: serde_json::Value = serde_json::from_str(&body_text).unwrap();
        assert_eq!(body_json["error"]["code"], 502);
        assert_eq!(body_json["error"]["status"], "BAD_GATEWAY");
        assert!(body_json["error"]["pdd_proxy_error"].is_string());
        assert!(body_json["error"]["message"]
            .as_str()
            .unwrap()
            .contains("pdd agy proxy"));
        assert_eq!(
            post_hits.load(AtomicOrdering::SeqCst),
            1,
            "streaming POST must never be double-sent"
        );

        // Wait briefly while the listener stays open to prove no spurious retry arrives.
        thread::sleep(Duration::from_millis(80));
        assert_eq!(
            post_hits.load(AtomicOrdering::SeqCst),
            1,
            "streaming POST must never be double-sent while listener remains open"
        );

        // 4. HTTP/2 ALPN HEAD against Clearcut JSON, failing gateway, and failing direct upstream
        // must never trigger an HTTP/2 wire-framing error.
        let head_tel = client
            .head("https://play.googleapis.com/log?format=json")
            .send()
            .unwrap();
        assert_eq!(head_tel.status().as_u16(), 200);
        assert_eq!(head_tel.headers().get(CONTENT_LENGTH).unwrap(), "2");
        assert!(head_tel.bytes().unwrap().is_empty());

        let head_gw = client
            .head("https://daily-cloudcode-pa.googleapis.com/v1internal:headDrop")
            .bearer_auth(PLACEHOLDER)
            .send()
            .unwrap();
        assert_eq!(head_gw.status().as_u16(), 502);
        assert_eq!(
            head_gw
                .headers()
                .get(CONTENT_TYPE)
                .and_then(|v| v.to_str().ok()),
            Some("application/json")
        );
        assert!(head_gw.bytes().unwrap().is_empty());

        stop.store(true, AtomicOrdering::SeqCst);
        drop(proxy);
        server.join().unwrap();

        // Also test HEAD against failing direct upstream (no placeholder auth).
        let dir2 = tempfile::tempdir().unwrap();
        let closed_direct = Url::parse("http://127.0.0.1:9").unwrap();
        let proxy2 = SessionProxy::start(
            dir2.path(),
            Url::parse("http://127.0.0.1:9/v1/agy-gateway/lse_direct_head").unwrap(),
            "grant_direct_head".to_string(),
            None,
            None,
            Some(closed_direct),
            UpstreamProxyConfig::default(),
        )
        .unwrap();
        let ca2 = std::fs::read(&proxy2.ca_cert).unwrap();
        let c2 = reqwest::blocking::Client::builder()
            .proxy(reqwest::Proxy::https(&proxy2.url).unwrap())
            .add_root_certificate(reqwest::Certificate::from_pem(&ca2).unwrap())
            .timeout(Duration::from_secs(10))
            .build()
            .unwrap();
        let head_direct = c2
            .head("https://daily-cloudcode-pa.googleapis.com/v1internal:directHead")
            .send()
            .unwrap();
        assert_eq!(head_direct.status().as_u16(), 502);
        assert_eq!(
            head_direct
                .headers()
                .get(CONTENT_TYPE)
                .and_then(|v| v.to_str().ok()),
            Some("application/json")
        );
        assert!(head_direct.bytes().unwrap().is_empty());
        drop(proxy2);
    }

    #[test]
    fn connect_via_http_proxy_rejects_https_scheme_without_dialing() {
        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap();
        let proxy_url = Url::parse("https://corp-proxy.example.invalid:8443").unwrap();
        let err = rt
            .block_on(connect_via_http_proxy(
                &proxy_url,
                "external.example.invalid",
                443,
            ))
            .expect_err("https:// upstream proxy must fail closed for plaintext CONNECT");
        assert_eq!(err.kind(), io::ErrorKind::Unsupported);
    }

    #[test]
    fn userinfo_override_uses_unique_per_session_token_and_rejects_missing_or_wrong_token() {
        assert!(constant_time_eq(b"abc123", b"abc123"));
        assert!(!constant_time_eq(b"abc123", b"abc124"));
        assert!(!constant_time_eq(b"abc123", b"abc12"));

        let dir1 = tempfile::tempdir().unwrap();
        let dir2 = tempfile::tempdir().unwrap();
        let route = Url::parse("http://127.0.0.1:9/v1/agy-gateway/lse_test").unwrap();
        let proxy1 = SessionProxy::start(
            dir1.path(),
            route.clone(),
            "grant_test".into(),
            None,
            None,
            None,
            UpstreamProxyConfig::default(),
        )
        .unwrap();
        let proxy2 = SessionProxy::start(
            dir2.path(),
            route,
            "grant_test".into(),
            None,
            None,
            None,
            UpstreamProxyConfig::default(),
        )
        .unwrap();

        let parsed1 = Url::parse(&proxy1.userinfo_url).unwrap();
        let parsed2 = Url::parse(&proxy2.userinfo_url).unwrap();
        let token1 = parsed1
            .path()
            .strip_prefix(USERINFO_OVERRIDE_PREFIX)
            .expect("userinfo_url must include per-session random path token");
        let token2 = parsed2
            .path()
            .strip_prefix(USERINFO_OVERRIDE_PREFIX)
            .expect("userinfo_url must include per-session random path token");
        assert_eq!(token1.len(), 32);
        assert!(token1.bytes().all(|b| b.is_ascii_hexdigit()));
        assert_ne!(
            token1, token2,
            "each session must get a distinct path token"
        );

        let origin = format!("http://127.0.0.1:{}", parsed1.port().unwrap());
        let client = reqwest::blocking::Client::builder()
            .no_proxy()
            .build()
            .unwrap();
        let bare = client
            .get(format!("{origin}{USERINFO_OVERRIDE_PATH}"))
            .header("authorization", format!("Bearer {PLACEHOLDER}"))
            .send()
            .unwrap();
        assert_eq!(bare.status().as_u16(), 403);

        let wrong_token = client
            .get(format!(
                "{origin}{USERINFO_OVERRIDE_PREFIX}00000000000000000000000000000000"
            ))
            .header("authorization", format!("Bearer {PLACEHOLDER}"))
            .send()
            .unwrap();
        assert_eq!(wrong_token.status().as_u16(), 403);

        let other_path = client
            .get(format!("{origin}/unrelated"))
            .header("authorization", format!("Bearer {PLACEHOLDER}"))
            .send()
            .unwrap();
        assert_eq!(other_path.status().as_u16(), 405);
    }
    #[test]
    fn clearcut_media_type_parsing_rejects_json_in_parameters_and_respects_q_zero() {
        let mut hdrs_param = HeaderMap::new();
        hdrs_param.insert(
            CONTENT_TYPE,
            hyper::header::HeaderValue::from_static("application/x-protobuf; profile=\"json\""),
        );
        hdrs_param.insert(
            ACCEPT,
            hyper::header::HeaderValue::from_static("application/json;q=0, application/x-protobuf"),
        );
        assert!(
            !clearcut_requests_json(None, &hdrs_param),
            "protobuf with profile=\"json\" and Accept application/json;q=0 must stay protobuf"
        );

        let mut hdrs_quoted_q0 = HeaderMap::new();
        hdrs_quoted_q0.insert(
            ACCEPT,
            hyper::header::HeaderValue::from_static(
                "application/json; foo=\"a,b\"; q=0, application/x-protobuf",
            ),
        );
        assert!(!clearcut_requests_json(None, &hdrs_quoted_q0));

        let mut hdrs_plus_json = HeaderMap::new();
        hdrs_plus_json.insert(
            ACCEPT,
            hyper::header::HeaderValue::from_static("application/vnd.clearcut+json;q=0.9"),
        );
        assert!(clearcut_requests_json(None, &hdrs_plus_json));

        let mut hdrs_ct_json = HeaderMap::new();
        hdrs_ct_json.insert(
            CONTENT_TYPE,
            hyper::header::HeaderValue::from_static("application/json; charset=utf-8"),
        );
        assert!(clearcut_requests_json(None, &hdrs_ct_json));

        let mut hdrs_malformed = HeaderMap::new();
        hdrs_malformed.insert(
            ACCEPT,
            hyper::header::HeaderValue::from_static(
                "application/x-protobuf, application/not a type+json",
            ),
        );
        assert!(
            !clearcut_requests_json(None, &hdrs_malformed),
            "malformed MIME token containing spaces must be rejected"
        );
    }

    #[test]
    fn strip_urls_from_text_redacts_earliest_https_and_signed_query_commas_parens_apostrophes() {
        let raw = "failed https://api.example.test/v1/secret?key=TOPSECRET via http://proxy.local:8080/p?tok=PROXYTOK";
        let stripped = strip_urls_from_text(raw);
        assert_eq!(
            stripped,
            "failed https://api.example.test via http://proxy.local"
        );
        assert!(!stripped.contains("TOPSECRET"));
        assert!(!stripped.contains("PROXYTOK"));

        let signed =
            "peer goaway: https://api.example/x?fields=a,b&sig=o'k(1)&access_token=opaque123";
        let stripped_signed = strip_urls_from_text(signed);
        assert_eq!(stripped_signed, "peer goaway: https://api.example");
        assert!(!stripped_signed.contains("opaque123"));
        assert!(!stripped_signed.contains("access_token"));
    }

    #[test]
    fn stderr_rate_limiter_allows_first_and_suppresses_immediate_burst() {
        let limiter = StderrRateLimiter::new();
        assert!(limiter.allow_now(), "first error in window must emit");
        assert!(
            !limiter.allow_now(),
            "immediate burst error within 5s window must be suppressed"
        );
    }

    #[test]
    fn head_requests_verify_explicit_http1_and_http2_versions_with_empty_wire_body() {
        let dir = tempfile::tempdir().unwrap();
        let closed_listener = std::net::TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
        let closed_port = closed_listener.local_addr().unwrap().port();
        drop(closed_listener);
        let route = Url::parse(&format!(
            "http://127.0.0.1:{closed_port}/v1/agy-gateway/lse_head_ver"
        ))
        .unwrap();
        let proxy = SessionProxy::start(
            dir.path(),
            route,
            "grant_head_ver_secret".to_string(),
            None,
            None,
            Some(Url::parse(&format!("http://127.0.0.1:{closed_port}")).unwrap()),
            UpstreamProxyConfig::default(),
        )
        .unwrap();
        let ca = reqwest::Certificate::from_pem(&fs::read(&proxy.ca_cert).unwrap()).unwrap();

        // Explicit HTTP/1.1 client
        let h1_client = reqwest::blocking::Client::builder()
            .http1_only()
            .proxy(reqwest::Proxy::https(proxy.url.as_str()).unwrap())
            .add_root_certificate(ca.clone())
            .no_gzip()
            .build()
            .unwrap();
        let h1_clearcut = h1_client
            .head("https://play.googleapis.com/log?format=json")
            .send()
            .unwrap();
        assert_eq!(h1_clearcut.version(), reqwest::Version::HTTP_11);
        assert_eq!(h1_clearcut.status(), StatusCode::OK);
        assert_eq!(
            h1_clearcut
                .headers()
                .get(CONTENT_TYPE)
                .and_then(|v| v.to_str().ok()),
            Some("application/json")
        );
        assert_eq!(
            h1_clearcut
                .headers()
                .get(CONTENT_LENGTH)
                .and_then(|v| v.to_str().ok()),
            Some("2")
        );
        assert!(h1_clearcut.bytes().unwrap().is_empty());

        let h1_gw_502 = h1_client
            .head("https://cloudcode-pa.googleapis.com/v1internal:fetch")
            .header("authorization", format!("Bearer {PLACEHOLDER}"))
            .send()
            .unwrap();
        assert_eq!(h1_gw_502.version(), reqwest::Version::HTTP_11);
        assert_eq!(h1_gw_502.status(), StatusCode::BAD_GATEWAY);
        assert_eq!(
            h1_gw_502
                .headers()
                .get(CONTENT_TYPE)
                .and_then(|v| v.to_str().ok()),
            Some("application/json")
        );
        let h1_cl: usize = h1_gw_502
            .headers()
            .get(CONTENT_LENGTH)
            .unwrap()
            .to_str()
            .unwrap()
            .parse()
            .unwrap();
        assert!(h1_cl > 10);
        assert!(h1_gw_502.bytes().unwrap().is_empty());

        // Explicit HTTP/2 client (ALPN h2 negotiated over MITM TLS)
        let h2_client = reqwest::blocking::Client::builder()
            .proxy(reqwest::Proxy::https(proxy.url.as_str()).unwrap())
            .add_root_certificate(ca)
            .no_gzip()
            .build()
            .unwrap();
        let h2_clearcut = h2_client
            .head("https://play.googleapis.com/log?format=json")
            .send()
            .unwrap();
        assert_eq!(
            h2_clearcut.version(),
            reqwest::Version::HTTP_2,
            "Clearcut HEAD test must negotiate HTTP/2"
        );
        assert_eq!(h2_clearcut.status(), StatusCode::OK);
        assert_eq!(
            h2_clearcut
                .headers()
                .get(CONTENT_LENGTH)
                .and_then(|v| v.to_str().ok()),
            Some("2")
        );
        assert!(h2_clearcut.bytes().unwrap().is_empty());

        let h2_gw_502 = h2_client
            .head("https://cloudcode-pa.googleapis.com/v1internal:fetch")
            .header("authorization", format!("Bearer {PLACEHOLDER}"))
            .send()
            .unwrap();
        assert_eq!(h2_gw_502.version(), reqwest::Version::HTTP_2);
        assert_eq!(h2_gw_502.status(), StatusCode::BAD_GATEWAY);
        assert!(h2_gw_502.bytes().unwrap().is_empty());

        let h2_direct_502 = h2_client
            .head("https://cloudcode-pa.googleapis.com/v1internal:direct")
            .send()
            .unwrap();
        assert_eq!(h2_direct_502.version(), reqwest::Version::HTTP_2);
        assert_eq!(h2_direct_502.status(), StatusCode::BAD_GATEWAY);
        assert!(h2_direct_502.bytes().unwrap().is_empty());
    }

    #[test]
    fn consecutive_get_drops_cap_at_one_retry_and_bodyless_post_never_replays_and_stderr_is_redacted(
    ) {
        let dir = tempfile::tempdir().unwrap();
        let upstream = std::net::TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
        let up_port = upstream.local_addr().unwrap().port();
        let get_hits = Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let post_hits = Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let get_hits_srv = Arc::clone(&get_hits);
        let post_hits_srv = Arc::clone(&post_hits);
        let stop = Arc::new(AtomicBool::new(false));
        let stop_srv = Arc::clone(&stop);
        upstream.set_nonblocking(true).unwrap();

        let srv = std::thread::spawn(move || {
            while !stop_srv.load(Ordering::SeqCst) {
                let Ok((mut sock, _)) = upstream.accept() else {
                    std::thread::sleep(Duration::from_millis(5));
                    continue;
                };
                let _ = sock.set_nonblocking(false);
                let _ = sock.set_read_timeout(Some(Duration::from_secs(2)));
                let mut buf = [0u8; 4096];
                let Ok(n) = sock.read(&mut buf) else {
                    continue;
                };
                if n == 0 {
                    continue;
                }
                let req_str = String::from_utf8_lossy(&buf[..n]);
                let first_line = req_str.lines().next().unwrap_or("");
                if first_line.contains("prime") {
                    // Keep-alive response, then wait for second request on the SAME socket and drop it!
                    let resp = "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: 11\r\nConnection: keep-alive\r\n\r\n{\"ok\":true}";
                    let _ = sock.write_all(resp.as_bytes());
                    let _ = sock.flush();
                    let mut buf2 = [0u8; 4096];
                    if let Ok(n2) = sock.read(&mut buf2) {
                        if n2 > 0 {
                            let s2 = String::from_utf8_lossy(&buf2[..n2]);
                            if s2.starts_with("POST ") {
                                post_hits_srv.fetch_add(1, Ordering::SeqCst);
                            }
                        }
                    }
                    drop(sock);
                } else if first_line.starts_with("GET ") && first_line.contains("always-drop") {
                    get_hits_srv.fetch_add(1, Ordering::SeqCst);
                    drop(sock);
                } else if first_line.starts_with("POST ") {
                    post_hits_srv.fetch_add(1, Ordering::SeqCst);
                    drop(sock);
                }
            }
        });

        let secret_grant = "pddg_super_secret_agy_grant_99999";
        let route = Url::parse(&format!(
            "http://127.0.0.1:{up_port}/v1/agy-gateway/lse_retry_cap"
        ))
        .unwrap();
        let proxy = SessionProxy::start(
            dir.path(),
            route,
            secret_grant.to_string(),
            None,
            None,
            None,
            UpstreamProxyConfig::default(),
        )
        .unwrap();
        let ca = reqwest::Certificate::from_pem(&fs::read(&proxy.ca_cert).unwrap()).unwrap();
        let client = reqwest::blocking::Client::builder()
            .proxy(reqwest::Proxy::https(proxy.url.as_str()).unwrap())
            .add_root_certificate(ca)
            .no_gzip()
            .build()
            .unwrap();

        let _capture_lock = TEST_STDERR_CAPTURE_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        {
            let mut guard = TEST_CAPTURED_STDERR.lock().unwrap();
            *guard = Some(Vec::new());
        }

        // 1. Prime keep-alive, then send an EMPTY-BODY POST on the reused connection.
        // Server reads the bodyless POST and drops the socket -> MUST NOT replay (`post_hits == 1`)!
        let prime = client
            .get("https://cloudcode-pa.googleapis.com/v1internal:prime")
            .header("authorization", format!("Bearer {PLACEHOLDER}"))
            .send()
            .unwrap();
        assert_eq!(prime.status(), StatusCode::OK);

        let bodyless_post = client
            .post(format!(
                "https://cloudcode-pa.googleapis.com/v1internal:mutate/{secret_grant}?key=SECRETKEY77"
            ))
            .header("authorization", format!("Bearer {PLACEHOLDER}"))
            .send()
            .unwrap();
        assert_eq!(bodyless_post.status(), StatusCode::BAD_GATEWAY);
        let post_json: serde_json::Value = bodyless_post.json().unwrap();
        assert_eq!(post_json["error"]["code"], 502);
        assert!(
            !post_json.to_string().contains(secret_grant),
            "502 JSON must not leak grant"
        );
        assert!(
            !post_json.to_string().contains("SECRETKEY77"),
            "502 JSON must not leak query key"
        );
        assert_eq!(
            post_hits.load(Ordering::SeqCst),
            1,
            "bodyless POST dropped after receipt MUST NOT be retried"
        );

        // Verify actual stderr captured for the failure redacted grant, query key, proxy_pass, and userinfo_token!
        let captured = {
            let mut guard = TEST_CAPTURED_STDERR.lock().unwrap();
            guard.take().unwrap_or_default()
        };
        assert!(
            !captured.is_empty(),
            "first upstream failure must emit a diagnostic line to stderr"
        );
        for line in &captured {
            assert!(
                !line.contains(secret_grant),
                "stderr leaked secret grant: {line}"
            );
            assert!(
                !line.contains("SECRETKEY77"),
                "stderr leaked query key: {line}"
            );
            assert!(
                !line.contains(&proxy.url),
                "stderr leaked proxy credentials: {line}"
            );
        }

        // 2. Repeatedly dropping GET must cap strictly at 2 total attempts (1 initial + 1 retry).
        let dropped_get = client
            .get("https://cloudcode-pa.googleapis.com/v1internal:always-drop")
            .header("authorization", format!("Bearer {PLACEHOLDER}"))
            .send()
            .unwrap();
        assert_eq!(dropped_get.status(), StatusCode::BAD_GATEWAY);
        assert_eq!(
            get_hits.load(Ordering::SeqCst),
            2,
            "GET retry must be strictly capped at 1 retry (2 total upstream hits)"
        );

        stop.store(true, Ordering::SeqCst);
        let _ = srv.join();
    }

    #[test]
    fn h2_goaway_no_error_and_refused_stream_retry_once_and_queued_post_cancel_never_replays() {
        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap();
        rt.block_on(async {
            // Case A: Raw HTTP/2 wire remote GOAWAY(NO_ERROR, last_stream_id=0) with ZERO REFUSED_STREAM
            // plus untrusted secret-bearing debug data -> proves GOAWAY-specific typed match AND typed summary
            // redacts peer debug data!
            {
                use tokio::io::{AsyncReadExt, AsyncWriteExt};
                let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).await.unwrap();
                let addr = listener.local_addr().unwrap();
                let srv = tokio::spawn(async move {
                    if let Ok((mut sock, _)) = listener.accept().await {
                        let mut preface = [0u8; 24];
                        let _ = sock.read_exact(&mut preface).await;
                        let _ = sock.write_all(&[0, 0, 0, 4, 0, 0, 0, 0, 0]).await;
                        let mut tmp = [0u8; 512];
                        let _ = tokio::time::timeout(
                            Duration::from_millis(100),
                            sock.read(&mut tmp),
                        )
                        .await;
                        let debug = b"https://api.example/x?fields=a,b&access_token=GOAWAY_SECRET_42";
                        let payload_len = 8 + debug.len();
                        let mut frame = Vec::with_capacity(9 + payload_len);
                        frame.push(((payload_len >> 16) & 0xff) as u8);
                        frame.push(((payload_len >> 8) & 0xff) as u8);
                        frame.push((payload_len & 0xff) as u8);
                        frame.push(0x07); // GOAWAY
                        frame.push(0x00);
                        frame.extend_from_slice(&0u32.to_be_bytes());
                        frame.extend_from_slice(&0u32.to_be_bytes()); // last_stream_id = 0
                        frame.extend_from_slice(&0u32.to_be_bytes()); // NO_ERROR
                        frame.extend_from_slice(debug);
                        let _ = sock.write_all(&frame).await;
                        let _ = sock.flush().await;
                        tokio::time::sleep(Duration::from_millis(50)).await;
                        drop(sock);
                    }
                    if let Ok((sock, _)) = listener.accept().await {
                        if let Ok(mut conn) = h2::server::handshake(sock).await {
                            if let Some(Ok((_req, mut respond))) = conn.accept().await {
                                let resp = hyper::Response::builder().status(200).body(()).unwrap();
                                if let Ok(mut send) = respond.send_response(resp, false) {
                                    let _ = send.send_data(Bytes::from_static(b"ok-goaway"), true);
                                }
                            }
                            let _ = futures_util::future::poll_fn(|cx| conn.poll_closed(cx)).await;
                        }
                    }
                });

                let client = reqwest::Client::builder()
                    .http2_prior_knowledge()
                    .retry(reqwest::retry::never())
                    .build()
                    .unwrap();
                let url = format!("http://{addr}/v1alpha:fetchConfig");
                let mut attempt = 0u8;
                let resp = loop {
                    match client
                        .post(&url)
                        .body(Bytes::from_static(b"{}"))
                        .send()
                        .await
                    {
                        Ok(r) => break r,
                        Err(err) => {
                            let mut saw_goaway = false;
                            let mut cur: Option<&(dyn StdError + 'static)> = err.source();
                            while let Some(s) = cur {
                                if let Some(h2e) = s.downcast_ref::<h2::Error>() {
                                    if h2e.is_go_away()
                                        && h2e.is_remote()
                                        && h2e.reason() == Some(h2::Reason::NO_ERROR)
                                    {
                                        saw_goaway = true;
                                    }
                                }
                                cur = s.source();
                            }
                            assert!(
                                saw_goaway,
                                "Case A must exercise explicit remote GOAWAY(NO_ERROR) without REFUSED_STREAM: {err:?}"
                            );
                            let summary = format_redacted_reqwest_error(&err, &[]);
                            assert!(
                                !summary.contains("GOAWAY_SECRET_42"),
                                "typed h2 error summary must never echo peer GOAWAY debug data: {summary}"
                            );
                            let (kind, guaranteed_unprocessed, _) = classify_upstream_error(&err);
                            assert_eq!(kind, UpstreamErrorKind::StaleConnection);
                            assert!(guaranteed_unprocessed);
                            assert!(should_retry_upstream_send(&err, true, false));
                            if attempt == 0 {
                                attempt += 1;
                                continue;
                            }
                            panic!("unexpected second failure: {err:?}");
                        }
                    }
                };
                assert_eq!(resp.status(), StatusCode::OK);
                assert_eq!(resp.text().await.unwrap(), "ok-goaway");
                assert_eq!(attempt, 1);
                drop(client);
                let _ = srv.await;
            }

            // Case D: Explicit remote RST_STREAM(CANCEL) MUST NOT be retried even for GET (P2-3)!
            {
                let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).await.unwrap();
                let addr = listener.local_addr().unwrap();
                let srv = tokio::spawn(async move {
                    if let Ok((sock, _)) = listener.accept().await {
                        if let Ok(mut conn) = h2::server::handshake(sock).await {
                            if let Some(Ok((_req, mut respond))) = conn.accept().await {
                                respond.send_reset(h2::Reason::CANCEL);
                                // Drive the h2 connection so the queued RST_STREAM(CANCEL) frame flushes to the wire!
                                let _ = tokio::time::timeout(
                                    Duration::from_millis(200),
                                    futures_util::future::poll_fn(|cx| conn.poll_closed(cx)),
                                )
                                .await;
                            }
                        }
                    }
                });
                let client = reqwest::Client::builder()
                    .http2_prior_knowledge()
                    .retry(reqwest::retry::never())
                    .build()
                    .unwrap();
                let err = client
                    .get(format!("http://{addr}/v1/cancel-test"))
                    .send()
                    .await
                    .expect_err("expected RST_STREAM(CANCEL) error");
                let (kind, guaranteed_unprocessed, stale) = classify_upstream_error(&err);
                assert_eq!(kind, UpstreamErrorKind::Request);
                assert!(!guaranteed_unprocessed);
                assert!(!stale);
                assert!(
                    !should_retry_upstream_send(&err, true, true),
                    "ambiguous RST_STREAM(CANCEL) MUST NOT retry even for GET"
                );
                drop(client);
                let _ = srv.await;
            }

            // Case B: Consecutive REFUSED_STREAM caps strictly at 2 total attempts (1 initial + 1 retry).
            {
                let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).await.unwrap();
                let addr = listener.local_addr().unwrap();
                let stream_hits = Arc::new(std::sync::atomic::AtomicUsize::new(0));
                let hits_srv = Arc::clone(&stream_hits);
                let srv = tokio::spawn(async move {
                    if let Ok((sock, _)) = listener.accept().await {
                        if let Ok(mut conn) = h2::server::handshake(sock).await {
                            while let Some(Ok((_req, mut respond))) = conn.accept().await {
                                hits_srv.fetch_add(1, Ordering::SeqCst);
                                respond.send_reset(h2::Reason::REFUSED_STREAM);
                            }
                        }
                    }
                });

                let client = reqwest::Client::builder()
                    .http2_prior_knowledge()
                    .retry(reqwest::retry::never())
                    .build()
                    .unwrap();
                let url = format!("http://{addr}/v1/always-refused");
                let mut attempt = 0u8;
                let final_err = loop {
                    match client.post(&url).body(Bytes::from_static(b"{}")).send().await {
                        Ok(_) => panic!("expected REFUSED_STREAM failure"),
                        Err(err) => {
                            if attempt == 0 && should_retry_upstream_send(&err, true, false) {
                                attempt += 1;
                                continue;
                            }
                            break err;
                        }
                    }
                };
                let (kind, guaranteed_unprocessed, _) = classify_upstream_error(&final_err);
                assert_eq!(kind, UpstreamErrorKind::StaleConnection);
                assert!(guaranteed_unprocessed);
                assert_eq!(
                    stream_hits.load(Ordering::SeqCst),
                    2,
                    "consecutive REFUSED_STREAM must cap strictly at 2 attempts (never reqwest's 3)"
                );
                srv.abort();
            }

            // Case C: HTTP/2 MAX_CONCURRENT_STREAMS=1 queued bodyless POST abrupt disconnect
            // MUST NOT be classified guaranteed_unprocessed and MUST NOT replay!
            {
                let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).await.unwrap();
                let addr = listener.local_addr().unwrap();
                let (stream1_arrived_tx, stream1_arrived_rx) = oneshot::channel::<()>();
                let srv = tokio::spawn(async move {
                    if let Ok((sock, _)) = listener.accept().await {
                        let mut builder = h2::server::Builder::new();
                        builder.max_concurrent_streams(1);
                        if let Ok(mut conn) = builder.handshake::<_, Bytes>(sock).await {
                            if let Some(Ok((_req1, _respond1))) = conn.accept().await {
                                let _ = stream1_arrived_tx.send(());
                                // Hold stream 1 open briefly so stream 2 queues, then abruptly drop socket!
                                tokio::time::sleep(Duration::from_millis(80)).await;
                                drop(conn);
                            }
                        }
                    }
                });

                let client = reqwest::Client::builder()
                    .http2_prior_knowledge()
                    .retry(reqwest::retry::never())
                    .build()
                    .unwrap();
                let url1 = format!("http://{addr}/hold");
                let url2 = format!("http://{addr}/bodyless-post");
                let c1 = client.clone();
                let req1 = tokio::spawn(async move { c1.get(&url1).send().await });
                let _ = stream1_arrived_rx.await;
                let err2 = client
                    .post(&url2)
                    .send()
                    .await
                    .expect_err("queued bodyless POST must fail when h2 socket abruptly closes");
                assert!(
                    !should_retry_upstream_send(&err2, true, false),
                    "abrupt HTTP/2 disconnect on queued bodyless POST MUST NOT replay: {err2:?}"
                );
                let _ = req1.await;
                let _ = srv.await;
            }

            // Case D: Explicit HTTP/2 protocol failures (GOAWAY(PROTOCOL_ERROR),
            // GOAWAY(ENHANCE_YOUR_CALM), RST_STREAM(NO_ERROR)) MUST NOT be classified
            // as stale connections and MUST NOT retry even for idempotent GET.
            for (label, goaway_code) in [
                ("goaway_protocol_error", Some(0x01u32)),
                ("goaway_enhance_your_calm", Some(0x0bu32)),
                ("rst_stream_no_error", None),
            ] {
                let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).await.unwrap();
                let addr = listener.local_addr().unwrap();
                let srv = tokio::spawn(async move {
                    if let Ok((mut sock, _)) = listener.accept().await {
                        if let Some(code) = goaway_code {
                            let mut preface = [0u8; 24];
                            let _ = sock.read_exact(&mut preface).await;
                            let _ = sock.write_all(&[0, 0, 0, 4, 0, 0, 0, 0, 0]).await;
                            let mut tmp = [0u8; 512];
                            let _ = tokio::time::timeout(
                                Duration::from_millis(100),
                                sock.read(&mut tmp),
                            )
                            .await;
                            let mut frame = Vec::with_capacity(17);
                            frame.extend_from_slice(&[0, 0, 8, 0x07, 0x00, 0, 0, 0, 0]);
                            frame.extend_from_slice(&0u32.to_be_bytes());
                            frame.extend_from_slice(&code.to_be_bytes());
                            let _ = sock.write_all(&frame).await;
                            let _ = sock.flush().await;
                            tokio::time::sleep(Duration::from_millis(50)).await;
                        } else if let Ok(mut conn) = h2::server::handshake(sock).await {
                            if let Some(Ok((_req, mut respond))) = conn.accept().await {
                                respond.send_reset(h2::Reason::NO_ERROR);
                                let _ = tokio::time::timeout(
                                    Duration::from_millis(250),
                                    futures_util::future::poll_fn(|cx| conn.poll_closed(cx)),
                                )
                                .await;
                            }
                        }
                    }
                });

                let client = reqwest::Client::builder()
                    .http2_prior_knowledge()
                    .retry(reqwest::retry::never())
                    .build()
                    .unwrap();
                let err = client
                    .get(format!("http://{addr}/v1/{label}"))
                    .send()
                    .await
                    .expect_err("expected HTTP/2 protocol error");
                let (kind, guaranteed, stale_candidate) = classify_upstream_error(&err);
                assert_eq!(
                    kind,
                    UpstreamErrorKind::Request,
                    "{label}: expected Request kind, got {kind:?} ({err:?})"
                );
                assert!(!guaranteed, "{label} must not be guaranteed_unprocessed");
                assert!(!stale_candidate, "{label} must not be stale_candidate");
                assert!(
                    !should_retry_upstream_send(&err, true, true),
                    "{label} must never retry even idempotent GET: {err:?}"
                );
                let _ = srv.await;
            }
        });
    }

    #[test]
    fn strip_urls_redacts_ipv6_authorities_and_uppercase_schemes_with_opaque_queries() {
        let ipv6 = strip_urls_from_text("failed on https://[::1]/private?opaque=privatevalue");
        assert_eq!(ipv6, "failed on https://[::1]");
        assert!(!ipv6.contains("opaque"));
        assert!(!ipv6.contains("privatevalue"));

        let upper_ipv6 = strip_urls_from_text(
            "failed on HTTPS://[2001:db8::1]:8443/v1/secret?custom_param=hiddenval&next=2",
        );
        assert_eq!(upper_ipv6, "failed on https://[2001:db8::1]");
        assert!(!upper_ipv6.contains("hiddenval"));

        let upper_ws =
            strip_urls_from_text("ws error WSS://[::1]:9443/realtime?opaque=ws_secret_val");
        assert_eq!(upper_ws, "ws error wss://[::1]");
        assert!(!upper_ws.contains("ws_secret_val"));

        let bracketed =
            strip_urls_from_text("see [https://[::1]/path] and [https://example.com/p]");
        assert_eq!(bracketed, "see [https://[::1]] and [https://example.com]");
    }

    #[test]
    fn agy_proxy_spilled_chunked_get_on_allowlisted_url_preserves_body_over_http1() {
        use std::io::Write as _;
        use std::net::TcpListener as StdTcpListener;

        let gw_listener = StdTcpListener::bind("127.0.0.1:0").unwrap();
        let gw_addr = gw_listener.local_addr().unwrap();
        let seen_req = Arc::new(std::sync::Mutex::new(String::new()));
        let seen_req_c = Arc::clone(&seen_req);
        let gw = std::thread::spawn(move || {
            if let Ok((mut stream, _)) = gw_listener.accept() {
                let _ = stream.set_read_timeout(Some(Duration::from_secs(3)));
                let mut buf = [0u8; 4096];
                let mut acc = String::new();
                while let Ok(n) = stream.read(&mut buf) {
                    if n == 0 {
                        break;
                    }
                    acc.push_str(&String::from_utf8_lossy(&buf[..n]));
                    if acc.contains("agy-chunked-get-body") {
                        break;
                    }
                }
                *seen_req_c.lock().unwrap() = acc;
                let _ = stream.write_all(
                    b"HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: 11\r\nConnection: close\r\n\r\n{\"ok\":true}",
                );
                let _ = stream.flush();
            }
        });

        let dir = tempfile::tempdir().unwrap();
        let route =
            Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/lse_chunked_get")).unwrap();
        let proxy = SessionProxy::start(
            dir.path(),
            route,
            "pddg_chunked_get_secret".to_string(),
            None,
            None,
            None,
            UpstreamProxyConfig::default(),
        )
        .unwrap();

        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap();
        rt.block_on(async {
            use rustls::pki_types::{pem::PemObject, CertificateDer};
            let ca_pem = fs::read(&proxy.ca_cert).unwrap();
            let mut root_store = rustls::RootCertStore::empty();
            for cert in CertificateDer::pem_slice_iter(&ca_pem) {
                root_store.add(cert.unwrap()).unwrap();
            }
            let tls_cfg = Arc::new(
                rustls::ClientConfig::builder()
                    .with_root_certificates(root_store)
                    .with_no_client_auth(),
            );
            let connector = tokio_rustls::TlsConnector::from(tls_cfg);

            let proxy_url = Url::parse(proxy.url.as_str()).unwrap();
            let mut tcp = tokio::net::TcpStream::connect((
                proxy_url.host_str().unwrap(),
                proxy_url.port().unwrap(),
            ))
            .await
            .unwrap();
            let auth = STANDARD.encode(format!(
                "{}:{}",
                proxy_url.username(),
                proxy_url.password().unwrap_or("")
            ));
            let connect_req = format!(
                "CONNECT aicode.googleapis.com:443 HTTP/1.1\r\nHost: aicode.googleapis.com:443\r\nProxy-Authorization: Basic {auth}\r\n\r\n"
            );
            tcp.write_all(connect_req.as_bytes()).await.unwrap();
            let mut hdr_buf = [0u8; 256];
            let n = tcp.read(&mut hdr_buf).await.unwrap();
            assert!(
                std::str::from_utf8(&hdr_buf[..n])
                    .unwrap()
                    .starts_with("HTTP/1.1 200"),
                "CONNECT failed"
            );

            let server_name =
                rustls::pki_types::ServerName::try_from("aicode.googleapis.com").unwrap();
            let mut tls = connector.connect(server_name, tcp).await.unwrap();
            let payload = "agy-chunked-get-body";
            let raw_get = format!(
                "GET /v1alpha:fetchConfig HTTP/1.1\r\nHost: aicode.googleapis.com\r\nAuthorization: Bearer {PLACEHOLDER}\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n{:x}\r\n{payload}\r\n0\r\n\r\n",
                payload.len()
            );
            tls.write_all(raw_get.as_bytes()).await.unwrap();
            tls.flush().await.unwrap();
            let mut resp = Vec::new();
            let _ = tls.read_to_end(&mut resp).await;
            let resp_str = String::from_utf8_lossy(&resp);
            assert!(
                resp_str.starts_with("HTTP/1.1 200"),
                "expected 200 OK for spilled chunked GET, got: {resp_str:?}"
            );
        });
        drop(proxy);
        let _ = gw.join();
        let captured = seen_req.lock().unwrap();
        assert!(
            captured.contains("agy-chunked-get-body"),
            "upstream gateway must receive full chunked GET body on spilled allowlisted URL, got: {captured:?}"
        );
    }

    #[test]
    fn is_loopback_url_uses_typed_url_host_for_ipv4_ipv6_and_localhost() {
        for ok in [
            "http://localhost:8080/v1",
            "http://LOCALHOST/v1",
            "http://127.0.0.1:443/v1",
            "http://127.0.0.2:443/v1",
            "http://[::1]:8443/v1",
            "http://[0:0:0:0:0:0:0:1]:8443/v1",
        ] {
            let parsed = Url::parse(ok).unwrap();
            assert!(is_loopback_url(&parsed), "expected loopback for {ok}");
        }
        for bad in [
            "https://localhost.evil.test/v1",
            "https://127.0.0.1.evil.test/v1",
            "http://[::2]:8443/v1",
            "http://169.254.169.254/latest",
            "https://cloud.promptdriven.ai/v1",
        ] {
            let parsed = Url::parse(bad).unwrap();
            assert!(!is_loopback_url(&parsed), "expected non-loopback for {bad}");
        }
    }

    #[test]
    fn commit_lease_invalidation_returns_401_immediately_while_reacquire_blocks_and_next_request_uses_rotated_route(
    ) {
        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap();

        let (gw_addr, hit_paths) = rt.block_on(async {
            let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).await.unwrap();
            let addr = listener.local_addr().unwrap();
            let hit_paths = Arc::new(std::sync::Mutex::new(Vec::<String>::new()));
            let hit_paths_srv = Arc::clone(&hit_paths);
            tokio::spawn(async move {
                loop {
                    let Ok((stream, _)) = listener.accept().await else {
                        break;
                    };
                    let hit_paths_conn = Arc::clone(&hit_paths_srv);
                    tokio::spawn(async move {
                        let service = service_fn(move |req: Request<Incoming>| {
                            let hit_paths_req = Arc::clone(&hit_paths_conn);
                            async move {
                                let path = req.uri().path().to_string();
                                hit_paths_req.lock().unwrap().push(path.clone());
                                if path.starts_with("/v1/agy-gateway/lse_old/") {
                                    let mut resp = Response::new(
                                        Full::new(Bytes::from_static(b"{\"error\":\"expired\"}"))
                                            .map_err(|never| match never {})
                                            .boxed_unsync(),
                                    );
                                    *resp.status_mut() = StatusCode::UNAUTHORIZED;
                                    resp.headers_mut().insert(
                                        LEASE_INVALID_HEADER,
                                        hyper::header::HeaderValue::from_static("1"),
                                    );
                                    Ok::<_, Infallible>(resp)
                                } else {
                                    Ok::<_, Infallible>(Response::new(
                                        Full::new(Bytes::from_static(b"{\"rotated\":true}"))
                                            .map_err(|never| match never {})
                                            .boxed_unsync(),
                                    ))
                                }
                            }
                        });
                        let _ = http1::Builder::new()
                            .serve_connection(TokioIo::new(stream), service)
                            .await;
                    });
                }
            });
            (addr, hit_paths)
        });

        let (entered_tx, entered_rx) = std::sync::mpsc::channel::<()>();
        let (release_tx, release_rx) = std::sync::mpsc::channel::<()>();
        let release_rx = Arc::new(std::sync::Mutex::new(release_rx));
        let route_old = Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/lse_old")).unwrap();
        let route_new = Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/lse_new")).unwrap();

        let dir = tempfile::tempdir().unwrap();
        let proxy = SessionProxy::start(
            dir.path(),
            route_old,
            "grant_old_secret".into(),
            None,
            Some(Arc::new(move |failed_lease_id: &str| {
                assert_eq!(failed_lease_id, "lse_old");
                let _ = entered_tx.send(());
                let _ = release_rx
                    .lock()
                    .unwrap()
                    .recv_timeout(Duration::from_secs(5));
                Some(LeaseRoute {
                    lease_id: "lse_new".into(),
                    route: route_new.clone(),
                    grant: "grant_new_secret".into(),
                })
            })),
            None,
            UpstreamProxyConfig::default(),
        )
        .unwrap();

        let ca_cert = reqwest::Certificate::from_pem(&fs::read(&proxy.ca_cert).unwrap()).unwrap();
        let client = reqwest::Client::builder()
            .no_gzip()
            .proxy(reqwest::Proxy::all(&proxy.url).unwrap())
            .add_root_certificate(ca_cert)
            .build()
            .unwrap();

        rt.block_on(async {
            // Request #1 gets 401 IMMEDIATELY even while reacquire_lease is still blocked!
            let r1 = tokio::time::timeout(
                Duration::from_secs(2),
                client
                    .post("https://daily-cloudcode-pa.googleapis.com/v1internal:generateContent")
                    .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                    .body("{}")
                    .send(),
            )
            .await
            .expect("401 response must be delivered immediately without awaiting reacquire_lease")
            .unwrap();
            assert_eq!(r1.status(), StatusCode::UNAUTHORIZED);
            assert_eq!(r1.text().await.unwrap(), "{\"error\":\"expired\"}");

            // Confirm reacquire_lease is running and blocked right now.
            entered_rx
                .recv_timeout(Duration::from_secs(2))
                .expect("detached reacquire_lease must start in background");

            // Launch Request #2 while rotation is in flight, then unblock rotation.
            let c2 = client.clone();
            let req2 = tokio::spawn(async move {
                c2.post("https://daily-cloudcode-pa.googleapis.com/v1internal:generateContent")
                    .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                    .body("{}")
                    .send()
                    .await
                    .unwrap()
            });
            tokio::time::sleep(Duration::from_millis(40)).await;
            let _ = release_tx.send(());

            let r2 = tokio::time::timeout(Duration::from_secs(3), req2)
                .await
                .expect("request 2 must resume once rotation completes")
                .unwrap();
            assert_eq!(r2.status(), StatusCode::OK);
            assert_eq!(r2.text().await.unwrap(), "{\"rotated\":true}");
        });

        let paths = hit_paths.lock().unwrap().clone();
        assert_eq!(
            paths,
            vec![
                "/v1/agy-gateway/lse_old/daily-cloudcode-pa.googleapis.com/v1internal:generateContent",
                "/v1/agy-gateway/lse_new/daily-cloudcode-pa.googleapis.com/v1internal:generateContent",
            ]
        );
        drop(proxy);
    }

    #[test]
    fn post_header_stream_error_logs_include_sanitized_host_and_path_without_leaking_secrets() {
        let _capture_lock = TEST_STDERR_CAPTURE_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let listener = std::net::TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
        let upstream_addr = listener.local_addr().unwrap();
        let gw = thread::spawn(move || {
            for _ in 0..2 {
                let Ok((mut stream, _)) = listener.accept() else {
                    break;
                };
                let mut req_buf = [0u8; 4096];
                let _ = stream.read(&mut req_buf);
                // Write HTTP 200 headers promising 512 bytes, then truncate mid-body to trigger post-header stream error!
                let _ = stream.write_all(
                    b"HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nContent-Length: 512\r\nConnection: close\r\n\r\npartial-chunk",
                );
                let _ = stream.flush();
                drop(stream);
            }
        });

        let dir = tempfile::tempdir().unwrap();
        let route = Url::parse(&format!(
            "http://{upstream_addr}/v1/agy-gateway/lse_stream_diag"
        ))
        .unwrap();
        let direct = Url::parse(&format!("http://{upstream_addr}/direct")).unwrap();
        let secret_grant = "pddg_stream_secret_grant_xyz";
        let proxy = SessionProxy::start(
            dir.path(),
            route,
            secret_grant.to_string(),
            None,
            None,
            Some(direct),
            UpstreamProxyConfig::default(),
        )
        .unwrap();
        let ca_cert = reqwest::Certificate::from_pem(&fs::read(&proxy.ca_cert).unwrap()).unwrap();
        let client = reqwest::blocking::Client::builder()
            .proxy(reqwest::Proxy::https(proxy.url.as_str()).unwrap())
            .add_root_certificate(ca_cert)
            .no_gzip()
            .build()
            .unwrap();

        {
            let mut guard = TEST_CAPTURED_STDERR.lock().unwrap();
            *guard = Some(Vec::new());
        }

        // Gateway post-header stream truncation (query secret must be stripped; host+path included).
        let gw_resp = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:streamGenerateContent?key=secret_q_param")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .unwrap();
        assert_eq!(gw_resp.status(), StatusCode::OK);
        let _ = gw_resp.bytes();

        let captured = {
            let mut guard = TEST_CAPTURED_STDERR.lock().unwrap();
            guard.take().unwrap_or_default()
        };
        assert!(
            captured.iter().any(|line| line.contains("proxy upstream gateway stream error")
                && line.contains("for POST daily-cloudcode-pa.googleapis.com/v1internal:streamGenerateContent:")),
            "gateway post-header stream error must log method, host, and sanitized path, got: {captured:?}"
        );
        for line in &captured {
            assert!(
                !line.contains("secret_q_param"),
                "query secret leaked: {line}"
            );
            assert!(!line.contains(secret_grant), "grant leaked: {line}");
        }

        // Also directly test direct-stream formatting helper to avoid the 5s stderr rate-limiter wait.
        let direct_line = format_upstream_stream_error_log_line(
            "direct",
            &Method::GET,
            &safe_host_for_diagnostic("aicode.googleapis.com", &[secret_grant]),
            &safe_path_for_diagnostic("/v1alpha:fetchConfig?key=secret_q_param", &[secret_grant]),
            UpstreamErrorKind::Body,
            "unexpected EOF while reading body with pddg_stream_secret_grant_xyz",
            &[secret_grant],
        );
        assert!(direct_line.contains("proxy upstream direct stream error (body) for GET aicode.googleapis.com/v1alpha:fetchConfig:"));
        assert!(!direct_line.contains("secret_q_param"));
        assert!(!direct_line.contains(secret_grant));

        drop(proxy);
        // Unblock second accept if server is still waiting.
        let _ = std::net::TcpStream::connect(upstream_addr);
        let _ = gw.join();
    }

    #[test]
    fn concurrent_failed_rotations_coalesce_to_single_reacquire_attempt() {
        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap();
        let gw_addr = rt.block_on(async {
            let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).await.unwrap();
            let addr = listener.local_addr().unwrap();
            tokio::spawn(async move {
                loop {
                    let Ok((stream, _)) = listener.accept().await else {
                        break;
                    };
                    tokio::spawn(async move {
                        let service = service_fn(move |_req: Request<Incoming>| async move {
                            let mut resp = Response::new(
                                Full::new(Bytes::from_static(b"{\"error\":\"expired\"}"))
                                    .map_err(|never| match never {})
                                    .boxed_unsync(),
                            );
                            *resp.status_mut() = StatusCode::UNAUTHORIZED;
                            resp.headers_mut().insert(
                                LEASE_INVALID_HEADER,
                                hyper::header::HeaderValue::from_static("1"),
                            );
                            Ok::<_, Infallible>(resp)
                        });
                        let _ = http1::Builder::new()
                            .serve_connection(TokioIo::new(stream), service)
                            .await;
                    });
                }
            });
            addr
        });

        let reacquire_calls = Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let reacquire_calls_cb = Arc::clone(&reacquire_calls);
        let (entered_tx, entered_rx) = std::sync::mpsc::channel::<()>();
        let (release_tx, release_rx) = std::sync::mpsc::channel::<()>();
        let release_rx = Arc::new(std::sync::Mutex::new(release_rx));

        let dir = tempfile::tempdir().unwrap();
        let route = Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/lse_coalesce")).unwrap();
        let proxy = SessionProxy::start(
            dir.path(),
            route,
            "grant_coalesce".into(),
            None,
            Some(Arc::new(move |_failed_lease_id: &str| {
                reacquire_calls_cb.fetch_add(1, Ordering::SeqCst);
                let _ = entered_tx.send(());
                let _ = release_rx
                    .lock()
                    .unwrap()
                    .recv_timeout(Duration::from_secs(5));
                None // Simulate failed reacquisition (route unchanged!)
            })),
            None,
            UpstreamProxyConfig::default(),
        )
        .unwrap();

        let ca_cert = reqwest::Certificate::from_pem(&fs::read(&proxy.ca_cert).unwrap()).unwrap();
        let client = reqwest::Client::builder()
            .no_gzip()
            .proxy(reqwest::Proxy::all(&proxy.url).unwrap())
            .add_root_certificate(ca_cert)
            .build()
            .unwrap();

        rt.block_on(async {
            // Fire 4 concurrent POSTs that all get 401 + X-PDD-Lease-Invalid: 1 while
            // the first failed reacquire is still running; all 4 must coalesce into 1 attempt!
            let futs: Vec<_> = (0..4)
                .map(|_| {
                    let c = client.clone();
                    tokio::spawn(async move {
                        c.post(
                            "https://daily-cloudcode-pa.googleapis.com/v1internal:generateContent",
                        )
                        .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                        .body("{}")
                        .send()
                        .await
                        .unwrap()
                        .status()
                    })
                })
                .collect();
            for f in futs {
                assert_eq!(f.await.unwrap(), StatusCode::UNAUTHORIZED);
            }
            entered_rx
                .recv_timeout(Duration::from_secs(2))
                .expect("first reacquire must start");
            let _ = release_tx.send(());
            tokio::time::sleep(Duration::from_millis(80)).await;
        });

        assert_eq!(
            reacquire_calls.load(Ordering::SeqCst),
            1,
            "concurrent 401s must coalesce to one reacquire attempt even when reacquire returns None"
        );
        drop(proxy);
    }

    #[test]
    fn singleflight_waiter_waits_for_pending_rotation_after_leader_401() {
        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap();
        let leader_entered = Arc::new(tokio::sync::Notify::new());
        let release_leader = Arc::new(tokio::sync::Notify::new());
        let leader_entered_srv = Arc::clone(&leader_entered);
        let release_leader_srv = Arc::clone(&release_leader);

        let (gw_addr, hit_paths) = rt.block_on(async {
            let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).await.unwrap();
            let addr = listener.local_addr().unwrap();
            let hit_paths = Arc::new(std::sync::Mutex::new(Vec::<String>::new()));
            let hit_paths_srv = Arc::clone(&hit_paths);
            tokio::spawn(async move {
                loop {
                    let Ok((stream, _)) = listener.accept().await else {
                        break;
                    };
                    let hit_paths_conn = Arc::clone(&hit_paths_srv);
                    let le = Arc::clone(&leader_entered_srv);
                    let rl = Arc::clone(&release_leader_srv);
                    tokio::spawn(async move {
                        let service = service_fn(move |req: Request<Incoming>| {
                            let hit_paths_req = Arc::clone(&hit_paths_conn);
                            let le_req = Arc::clone(&le);
                            let rl_req = Arc::clone(&rl);
                            async move {
                                let path = req.uri().path().to_string();
                                hit_paths_req.lock().unwrap().push(path.clone());
                                if path.starts_with("/v1/agy-gateway/lse_sf_old/") {
                                    le_req.notify_one();
                                    rl_req.notified().await;
                                    let mut resp = Response::new(
                                        Full::new(Bytes::from_static(b"{\"error\":\"expired\"}"))
                                            .map_err(|never| match never {})
                                            .boxed_unsync(),
                                    );
                                    *resp.status_mut() = StatusCode::UNAUTHORIZED;
                                    resp.headers_mut().insert(
                                        LEASE_INVALID_HEADER,
                                        hyper::header::HeaderValue::from_static("1"),
                                    );
                                    Ok::<_, Infallible>(resp)
                                } else {
                                    Ok::<_, Infallible>(Response::new(
                                        Full::new(Bytes::from_static(b"{\"ok\":true}"))
                                            .map_err(|never| match never {})
                                            .boxed_unsync(),
                                    ))
                                }
                            }
                        });
                        let _ = http1::Builder::new()
                            .serve_connection(TokioIo::new(stream), service)
                            .await;
                    });
                }
            });
            (addr, hit_paths)
        });

        let (reacq_entered_tx, reacq_entered_rx) = std::sync::mpsc::channel::<()>();
        let (reacq_release_tx, reacq_release_rx) = std::sync::mpsc::channel::<()>();
        let reacq_release_rx = Arc::new(std::sync::Mutex::new(reacq_release_rx));
        let route_old = Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/lse_sf_old")).unwrap();
        let route_new = Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/lse_sf_new")).unwrap();

        let dir = tempfile::tempdir().unwrap();
        let proxy = SessionProxy::start(
            dir.path(),
            route_old,
            "grant_sf_old".into(),
            None,
            Some(Arc::new(move |_failed_lease_id: &str| {
                let _ = reacq_entered_tx.send(());
                let _ = reacq_release_rx
                    .lock()
                    .unwrap()
                    .recv_timeout(Duration::from_secs(5));
                Some(LeaseRoute {
                    lease_id: "lse_sf_new".into(),
                    route: route_new.clone(),
                    grant: "grant_sf_new".into(),
                })
            })),
            None,
            UpstreamProxyConfig::default(),
        )
        .unwrap();

        let ca_cert = reqwest::Certificate::from_pem(&fs::read(&proxy.ca_cert).unwrap()).unwrap();
        let client = reqwest::Client::builder()
            .no_gzip()
            .proxy(reqwest::Proxy::all(&proxy.url).unwrap())
            .add_root_certificate(ca_cert)
            .build()
            .unwrap();

        rt.block_on(async {
            let c1 = client.clone();
            let f1 = tokio::spawn(async move {
                c1.get("https://aicode.googleapis.com/v1alpha:fetchConfig")
                    .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                    .send()
                    .await
                    .unwrap()
            });
            tokio::time::timeout(Duration::from_secs(3), leader_entered.notified())
                .await
                .expect("leader must reach upstream");

            let c2 = client.clone();
            let f2 = tokio::spawn(async move {
                c2.get("https://aicode.googleapis.com/v1alpha:fetchConfig")
                    .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                    .send()
                    .await
                    .unwrap()
            });
            tokio::time::sleep(Duration::from_millis(40)).await;
            release_leader.notify_one();

            // Leader gets 401 immediately while rotation is still blocked!
            let r1 = tokio::time::timeout(Duration::from_secs(2), f1)
                .await
                .expect("leader must receive 401 immediately")
                .unwrap();
            assert_eq!(r1.status(), StatusCode::UNAUTHORIZED);

            reacq_entered_rx
                .recv_timeout(Duration::from_secs(2))
                .expect("rotation must start");
            tokio::time::sleep(Duration::from_millis(40)).await;
            let _ = reacq_release_tx.send(());

            // Waiter must have waited for rotation and hit lse_sf_new with 200 OK!
            let r2 = tokio::time::timeout(Duration::from_secs(3), f2)
                .await
                .expect("singleflight waiter must resume after rotation")
                .unwrap();
            assert_eq!(r2.status(), StatusCode::OK);
            assert_eq!(r2.text().await.unwrap(), "{\"ok\":true}");
        });

        let paths = hit_paths.lock().unwrap().clone();
        assert_eq!(
            paths,
            vec![
                "/v1/agy-gateway/lse_sf_old/aicode.googleapis.com/v1alpha:fetchConfig",
                "/v1/agy-gateway/lse_sf_new/aicode.googleapis.com/v1alpha:fetchConfig",
            ]
        );
        drop(proxy);
    }
}

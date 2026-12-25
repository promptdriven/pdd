// Prompt: prompts/cli/pdd-agy.prompt.md

//! Shared HTTP/1.1 + HTTP/2 upstream error classification, retry policy, URL/secret
//! redaction, bounded unknown-length GET/HEAD buffering, and tunnel local-IO tracking
//! used by both `codex_proxy` and `wrappers::agy_proxy`.

use bytes::Bytes;
use http_body_util::BodyExt;
use hyper::body::Incoming;
use hyper::{Method, StatusCode};
use pdd_infra::redact::redact_secrets;
use std::error::Error as StdError;
use std::io;
use std::sync::atomic::Ordering;
use std::sync::Arc;
use std::time::{Duration, Instant};
use url::Url;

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

pub(crate) async fn buffer_unknown_len_body_with_prefix(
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

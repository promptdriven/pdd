// Prompt: prompts/cli/agy-proxy-stream.prompt.md

use flate2::write::MultiGzDecoder;
use hyper::header::{HeaderName, HeaderValue, ACCEPT_ENCODING, CONTENT_ENCODING};
use hyper::{HeaderMap, StatusCode};
use serde_json::Value;
use std::io::{self, Write};

pub(super) const GZIP_RESPONSE_HEADER: &str = "x-pdd-agy-gzip-response";
pub(super) const LEASE_INVALID_HEADER: &str = "x-pdd-lease-invalid";
pub(super) const NO_RETRY_HEADER: &str = "x-pdd-no-retry";
pub(super) const MAX_SCAN_LINE_BYTES: usize = 64 * 1024;
pub(super) const MAX_DECOMPRESSED_SCAN_BYTES: usize = 4 * 1024 * 1024;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct GatewayGzipHeaders {
    pub accept_encoding: Option<String>,
    pub advertise_gzip_response: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum StreamScanMode {
    Plain,
    Gzip,
    PassthroughOnly,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct GatewayResponseDecision {
    pub invalidate_lease: bool,
    pub reacquire_lease: bool,
    pub stream_scan_mode: StreamScanMode,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct StreamScanOutcome {
    pub invalidate_lease: bool,
    pub disable_scanner: bool,
    pub pass_through_raw_bytes: bool,
    pub stop_reason: Option<&'static str>,
}

fn parse_q_value(params: &[&str]) -> Option<f64> {
    for param in params {
        if let Some((k, v)) = param.split_once('=') {
            if k.trim().eq_ignore_ascii_case("q") {
                return v.trim().parse::<f64>().ok();
            }
        }
    }
    None
}

fn is_zero_q(q: Option<f64>) -> bool {
    q.is_some_and(|val| !val.is_finite() || val <= 0.0)
}

pub(super) fn prepare_gateway_gzip_headers(
    is_gateway_route: bool,
    accept_encoding: Option<&str>,
) -> GatewayGzipHeaders {
    if !is_gateway_route {
        return GatewayGzipHeaders {
            accept_encoding: accept_encoding.map(str::to_string),
            advertise_gzip_response: false,
        };
    }

    let Some(raw) = accept_encoding else {
        return GatewayGzipHeaders {
            accept_encoding: Some("gzip".to_string()),
            advertise_gzip_response: true,
        };
    };
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return GatewayGzipHeaders {
            accept_encoding: Some("gzip".to_string()),
            advertise_gzip_response: true,
        };
    }

    let mut saw_any = false;
    let mut all_identity = true;
    let mut gzip_allowed = false;
    let mut gzip_forbidden = false;
    let mut star_forbidden = false;

    for part in trimmed.split(',') {
        let item = part.trim();
        if item.is_empty() {
            continue;
        }
        saw_any = true;
        let mut segments = item.split(';');
        let coding = segments.next().unwrap_or("").trim().to_ascii_lowercase();
        if coding.is_empty() {
            continue;
        }
        let params: Vec<&str> = segments.collect();
        let q = parse_q_value(&params);
        let zero = is_zero_q(q);

        if coding != "identity" {
            all_identity = false;
        }
        if coding == "gzip" || coding == "x-gzip" {
            if zero {
                gzip_forbidden = true;
            } else {
                gzip_allowed = true;
            }
        } else if coding == "*" && zero {
            star_forbidden = true;
        }
    }

    if !saw_any {
        return GatewayGzipHeaders {
            accept_encoding: Some("gzip".to_string()),
            advertise_gzip_response: true,
        };
    }
    if gzip_forbidden || all_identity || (star_forbidden && !gzip_allowed) {
        return GatewayGzipHeaders {
            accept_encoding: Some(raw.to_string()),
            advertise_gzip_response: false,
        };
    }
    if gzip_allowed {
        return GatewayGzipHeaders {
            accept_encoding: Some(raw.to_string()),
            advertise_gzip_response: true,
        };
    }

    GatewayGzipHeaders {
        accept_encoding: Some(format!("{trimmed}, gzip")),
        advertise_gzip_response: true,
    }
}

pub(super) fn apply_gateway_gzip_request_headers(headers: &mut HeaderMap) {
    headers.remove(GZIP_RESPONSE_HEADER);
    let incoming_ae = join_header_values(headers, &ACCEPT_ENCODING);
    let plan = prepare_gateway_gzip_headers(true, incoming_ae.as_deref());
    if plan.advertise_gzip_response {
        if let Some(ae) = plan.accept_encoding {
            if incoming_ae.as_deref() != Some(ae.as_str()) {
                if let Ok(val) = HeaderValue::from_str(&ae) {
                    headers.insert(ACCEPT_ENCODING, val);
                }
            }
        }
        headers.insert(
            HeaderName::from_static(GZIP_RESPONSE_HEADER),
            HeaderValue::from_static("1"),
        );
    }
}

pub(super) fn join_header_values(headers: &HeaderMap, name: &HeaderName) -> Option<String> {
    let mut parts = Vec::new();
    for val in headers.get_all(name) {
        if let Ok(s) = val.to_str() {
            let trimmed = s.trim();
            if !trimmed.is_empty() {
                parts.push(trimmed);
            }
        }
    }
    if parts.is_empty() {
        None
    } else {
        Some(parts.join(", "))
    }
}

pub(super) fn response_has_flag_header(headers: &HeaderMap, name: &str) -> bool {
    headers
        .get_all(name)
        .iter()
        .any(|v| v.to_str().ok().is_some_and(|s| s.trim() == "1"))
}

pub(super) fn classify_content_encoding(content_encoding: Option<&str>) -> StreamScanMode {
    let Some(raw) = content_encoding else {
        return StreamScanMode::Plain;
    };
    let tokens: Vec<String> = raw
        .split(',')
        .map(|t| t.trim().to_ascii_lowercase())
        .filter(|t| !t.is_empty())
        .collect();
    match tokens.as_slice() {
        [] => StreamScanMode::Plain,
        [single] if single == "identity" => StreamScanMode::Plain,
        [single] if single == "gzip" || single == "x-gzip" => StreamScanMode::Gzip,
        _ => StreamScanMode::PassthroughOnly,
    }
}

pub(super) fn classify_gateway_response_headers(
    status: StatusCode,
    lease_invalid_header: bool,
    no_retry_header: bool,
    content_encoding: Option<&str>,
) -> GatewayResponseDecision {
    let (invalidate_lease, reacquire_lease) = if lease_invalid_header {
        (true, !no_retry_header)
    } else if matches!(
        status,
        StatusCode::TOO_MANY_REQUESTS | StatusCode::UNAUTHORIZED
    ) {
        (true, false)
    } else {
        (false, false)
    };

    GatewayResponseDecision {
        invalidate_lease,
        reacquire_lease,
        stream_scan_mode: classify_content_encoding(content_encoding),
    }
}

pub(super) fn classify_gateway_response(
    status: StatusCode,
    headers: &HeaderMap,
) -> GatewayResponseDecision {
    let lease_invalid = response_has_flag_header(headers, LEASE_INVALID_HEADER);
    let no_retry = response_has_flag_header(headers, NO_RETRY_HEADER);
    let content_encoding = join_header_values(headers, &CONTENT_ENCODING);
    classify_gateway_response_headers(status, lease_invalid, no_retry, content_encoding.as_deref())
}

pub(super) fn evaluate_stream_scan_event(
    scan_mode: StreamScanMode,
    decoded_bytes_so_far: usize,
    incoming_decoded_bytes: usize,
    max_decoded_bytes: usize,
    decode_error: bool,
    structured_low_credit_match: bool,
) -> StreamScanOutcome {
    if scan_mode == StreamScanMode::PassthroughOnly {
        return StreamScanOutcome {
            invalidate_lease: false,
            disable_scanner: true,
            pass_through_raw_bytes: true,
            stop_reason: Some("unsupported-encoding"),
        };
    }
    if decode_error {
        return StreamScanOutcome {
            invalidate_lease: false,
            disable_scanner: true,
            pass_through_raw_bytes: true,
            stop_reason: Some("decode-error"),
        };
    }
    if decoded_bytes_so_far.saturating_add(incoming_decoded_bytes) > max_decoded_bytes {
        return StreamScanOutcome {
            invalidate_lease: false,
            disable_scanner: true,
            pass_through_raw_bytes: true,
            stop_reason: Some("decode-cap-exceeded"),
        };
    }
    if structured_low_credit_match {
        return StreamScanOutcome {
            invalidate_lease: true,
            disable_scanner: true,
            pass_through_raw_bytes: true,
            stop_reason: Some("low-credit-detected"),
        };
    }
    StreamScanOutcome {
        invalidate_lease: false,
        disable_scanner: false,
        pass_through_raw_bytes: true,
        stop_reason: None,
    }
}

const STRUCTURED_LOW_CREDIT_MARKERS: [&str; 5] = [
    "your ai credits balance is too low to continue",
    "ai credits balance is too low",
    "resource_exhausted",
    "insufficient_quota",
    "quota_exhausted",
];

fn text_matches_low_credit_marker(raw: &str) -> bool {
    let lower = raw.to_ascii_lowercase();
    STRUCTURED_LOW_CREDIT_MARKERS
        .iter()
        .any(|marker| lower.contains(marker))
}

fn error_field_reports_low_credit(err: &Value) -> bool {
    match err {
        Value::String(s) => text_matches_low_credit_marker(s),
        Value::Object(obj) => {
            for key in ["status", "code", "message", "reason", "error", "type"] {
                if let Some(val) = obj.get(key) {
                    match val {
                        Value::String(s) if text_matches_low_credit_marker(s) => return true,
                        Value::Object(_) if error_field_reports_low_credit(val) => return true,
                        _ => {}
                    }
                }
            }
            if let Some(details) = obj.get("details").and_then(Value::as_array) {
                for detail in details {
                    if error_field_reports_low_credit(detail) {
                        return true;
                    }
                }
            }
            false
        }
        _ => false,
    }
}

/// Returns true ONLY when `val` is a structured JSON error payload (never assistant
/// chat prose under `candidates`/`content`/`parts`/`text`) whose `error` member
/// signals low credits or quota exhaustion.
fn json_value_reports_low_credit_error(val: &Value) -> bool {
    match val {
        Value::Array(items) => items.iter().any(json_value_reports_low_credit_error),
        Value::Object(obj) => {
            if let Some(err) = obj.get("error") {
                if error_field_reports_low_credit(err) {
                    return true;
                }
            }
            if let Some(resp) = obj.get("response").and_then(Value::as_object) {
                if let Some(err) = resp.get("error") {
                    if error_field_reports_low_credit(err) {
                        return true;
                    }
                }
            }
            false
        }
        _ => false,
    }
}

fn json_line_reports_low_credit(line: &str) -> bool {
    let trimmed = line.trim();
    let payload = trimmed
        .strip_prefix("data:")
        .map(str::trim)
        .unwrap_or(trimmed);
    if !(payload.starts_with('{') || payload.starts_with('[')) {
        return false;
    }
    serde_json::from_str::<Value>(payload)
        .ok()
        .is_some_and(|val| json_value_reports_low_credit_error(&val))
}

struct LineScanSink {
    line_buf: Vec<u8>,
    overflowed: bool,
    decoded_bytes: usize,
    max_decoded_bytes: usize,
    cap_exceeded: bool,
    matched: bool,
}

impl LineScanSink {
    fn new(max_decoded_bytes: usize) -> Self {
        Self {
            line_buf: Vec::new(),
            overflowed: false,
            decoded_bytes: 0,
            max_decoded_bytes,
            cap_exceeded: false,
            matched: false,
        }
    }

    fn scan_bytes(&mut self, chunk: &[u8]) -> Result<bool, &'static str> {
        let outcome = evaluate_stream_scan_event(
            StreamScanMode::Plain,
            self.decoded_bytes,
            chunk.len(),
            self.max_decoded_bytes,
            false,
            false,
        );
        if outcome.disable_scanner {
            self.cap_exceeded = true;
            self.line_buf.clear();
            return Err("decode-cap-exceeded");
        }
        self.decoded_bytes += chunk.len();

        for &byte in chunk {
            if byte == b'\n' {
                let matched = !self.overflowed
                    && std::str::from_utf8(&self.line_buf)
                        .ok()
                        .is_some_and(json_line_reports_low_credit);
                self.line_buf.clear();
                self.overflowed = false;
                if matched {
                    self.matched = true;
                    return Ok(true);
                }
            } else if !self.overflowed {
                if self.line_buf.len() < MAX_SCAN_LINE_BYTES {
                    self.line_buf.push(byte);
                } else {
                    self.overflowed = true;
                    self.line_buf.clear();
                }
            }
        }
        // Also inspect complete non-newline-terminated JSON error bodies (e.g. unary JSON errors).
        if !self.overflowed
            && !self.line_buf.is_empty()
            && std::str::from_utf8(&self.line_buf)
                .ok()
                .is_some_and(json_line_reports_low_credit)
        {
            self.line_buf.clear();
            self.matched = true;
            return Ok(true);
        }
        Ok(false)
    }
}

impl Write for LineScanSink {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        if self.matched || self.cap_exceeded {
            return Err(io::Error::new(
                io::ErrorKind::WriteZero,
                "stream scanner stopped",
            ));
        }
        match self.scan_bytes(buf) {
            Ok(_) => Ok(buf.len()),
            Err(reason) => Err(io::Error::new(io::ErrorKind::WriteZero, reason)),
        }
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

enum ScannerInner {
    Plain(LineScanSink),
    Gzip(Box<MultiGzDecoder<LineScanSink>>),
    Disabled,
}

pub(super) struct LowCreditStreamScanner {
    inner: ScannerInner,
    stop_reason: Option<&'static str>,
}

impl Default for LowCreditStreamScanner {
    fn default() -> Self {
        Self::for_mode(StreamScanMode::Plain)
    }
}

impl LowCreditStreamScanner {
    pub(super) fn for_mode(mode: StreamScanMode) -> Self {
        Self::for_mode_with_cap(mode, MAX_DECOMPRESSED_SCAN_BYTES)
    }

    pub(super) fn for_mode_with_cap(mode: StreamScanMode, max_decoded_bytes: usize) -> Self {
        match mode {
            StreamScanMode::Plain => Self {
                inner: ScannerInner::Plain(LineScanSink::new(max_decoded_bytes)),
                stop_reason: None,
            },
            StreamScanMode::Gzip => Self {
                inner: ScannerInner::Gzip(Box::new(MultiGzDecoder::new(LineScanSink::new(
                    max_decoded_bytes,
                )))),
                stop_reason: None,
            },
            StreamScanMode::PassthroughOnly => Self {
                inner: ScannerInner::Disabled,
                stop_reason: Some("unsupported-encoding"),
            },
        }
    }

    #[cfg(test)]
    pub(super) fn stop_reason(&self) -> Option<&'static str> {
        self.stop_reason
    }

    pub(super) fn is_scan_unsafe(&self) -> bool {
        matches!(
            self.stop_reason,
            Some("decode-error" | "decode-cap-exceeded")
        )
    }

    pub(super) fn finish(&mut self) -> bool {
        let inner = std::mem::replace(&mut self.inner, ScannerInner::Disabled);
        match inner {
            ScannerInner::Disabled => self.stop_reason == Some("low-credit-detected"),
            ScannerInner::Plain(sink) => {
                if sink.matched {
                    self.stop_reason = Some("low-credit-detected");
                    true
                } else {
                    false
                }
            }
            ScannerInner::Gzip(decoder) => match decoder.finish() {
                Ok(sink) => {
                    if sink.matched {
                        self.stop_reason = Some("low-credit-detected");
                        true
                    } else if sink.cap_exceeded {
                        self.stop_reason = Some("decode-cap-exceeded");
                        false
                    } else {
                        false
                    }
                }
                Err(_) => {
                    self.stop_reason = Some("decode-error");
                    false
                }
            },
        }
    }

    pub(super) fn push_chunk(&mut self, chunk: &[u8]) -> bool {
        if chunk.is_empty() {
            return false;
        }
        match &mut self.inner {
            ScannerInner::Disabled => false,
            ScannerInner::Plain(sink) => match sink.scan_bytes(chunk) {
                Ok(true) => {
                    self.inner = ScannerInner::Disabled;
                    self.stop_reason = Some("low-credit-detected");
                    true
                }
                Ok(false) => false,
                Err(reason) => {
                    self.inner = ScannerInner::Disabled;
                    self.stop_reason = Some(reason);
                    false
                }
            },
            ScannerInner::Gzip(decoder) => {
                let write_res = decoder.write_all(chunk).and_then(|()| decoder.flush());
                let matched = decoder.get_ref().matched;
                let cap_exceeded = decoder.get_ref().cap_exceeded;
                if matched {
                    self.inner = ScannerInner::Disabled;
                    self.stop_reason = Some("low-credit-detected");
                    return true;
                }
                if cap_exceeded {
                    self.inner = ScannerInner::Disabled;
                    self.stop_reason = Some("decode-cap-exceeded");
                    return false;
                }
                if write_res.is_err() {
                    self.inner = ScannerInner::Disabled;
                    self.stop_reason = Some("decode-error");
                    return false;
                }
                false
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::*;
    use super::*;
    use flate2::read::GzDecoder as ReadGzDecoder;
    use flate2::write::GzEncoder;
    use flate2::{Compression, GzBuilder};
    use std::io::Read;
    use std::sync::atomic::AtomicUsize;

    /// Builds a valid single-member gzip stream flushed with `Z_SYNC_FLUSH` after
    /// each input slice, returning the exact compressed wire bytes emitted per slice
    /// plus a final trailer chunk.
    fn gzip_sync_flush_chunks(chunks: &[&[u8]]) -> Vec<Vec<u8>> {
        let mut enc = GzEncoder::new(Vec::<u8>::new(), Compression::default());
        let mut out_chunks = Vec::with_capacity(chunks.len() + 1);
        for plain in chunks {
            enc.write_all(plain).unwrap();
            enc.flush().unwrap();
            let produced = std::mem::take(enc.get_mut());
            assert!(!produced.is_empty(), "Z_SYNC_FLUSH must emit wire bytes");
            out_chunks.push(produced);
        }
        let trailer = enc.finish().unwrap();
        if !trailer.is_empty() {
            out_chunks.push(trailer);
        }
        out_chunks
    }

    fn gzip_whole(plain: &[u8]) -> Vec<u8> {
        let mut enc = GzBuilder::new().write(Vec::new(), Compression::default());
        enc.write_all(plain).unwrap();
        enc.finish().unwrap()
    }

    #[test]
    fn prepare_gateway_gzip_headers_honors_opt_in_identity_and_passthrough() {
        assert_eq!(
            prepare_gateway_gzip_headers(true, None),
            GatewayGzipHeaders {
                accept_encoding: Some("gzip".into()),
                advertise_gzip_response: true,
            }
        );
        assert_eq!(
            prepare_gateway_gzip_headers(true, Some("deflate, br")),
            GatewayGzipHeaders {
                accept_encoding: Some("deflate, br, gzip".into()),
                advertise_gzip_response: true,
            }
        );
        assert_eq!(
            prepare_gateway_gzip_headers(true, Some("gzip, deflate")),
            GatewayGzipHeaders {
                accept_encoding: Some("gzip, deflate".into()),
                advertise_gzip_response: true,
            }
        );
        assert_eq!(
            prepare_gateway_gzip_headers(true, Some("identity")),
            GatewayGzipHeaders {
                accept_encoding: Some("identity".into()),
                advertise_gzip_response: false,
            }
        );
        assert_eq!(
            prepare_gateway_gzip_headers(true, Some("gzip;q=0, br")),
            GatewayGzipHeaders {
                accept_encoding: Some("gzip;q=0, br".into()),
                advertise_gzip_response: false,
            }
        );
        assert_eq!(
            prepare_gateway_gzip_headers(true, Some("*;q=0")),
            GatewayGzipHeaders {
                accept_encoding: Some("*;q=0".into()),
                advertise_gzip_response: false,
            }
        );
        assert_eq!(
            prepare_gateway_gzip_headers(false, Some("deflate")),
            GatewayGzipHeaders {
                accept_encoding: Some("deflate".into()),
                advertise_gzip_response: false,
            }
        );
    }

    #[test]
    fn classify_gateway_response_headers_covers_no_retry_and_encodings() {
        assert_eq!(
            classify_gateway_response_headers(StatusCode::FORBIDDEN, true, true, Some("gzip")),
            GatewayResponseDecision {
                invalidate_lease: true,
                reacquire_lease: false,
                stream_scan_mode: StreamScanMode::Gzip,
            }
        );
        assert_eq!(
            classify_gateway_response_headers(StatusCode::FORBIDDEN, true, false, Some("x-gzip")),
            GatewayResponseDecision {
                invalidate_lease: true,
                reacquire_lease: true,
                stream_scan_mode: StreamScanMode::Gzip,
            }
        );
        assert_eq!(
            classify_gateway_response_headers(StatusCode::FORBIDDEN, false, true, None),
            GatewayResponseDecision {
                invalidate_lease: false,
                reacquire_lease: false,
                stream_scan_mode: StreamScanMode::Plain,
            }
        );
        assert_eq!(
            classify_gateway_response_headers(StatusCode::OK, false, false, Some("gzip, br")),
            GatewayResponseDecision {
                invalidate_lease: false,
                reacquire_lease: false,
                stream_scan_mode: StreamScanMode::PassthroughOnly,
            }
        );
        assert_eq!(
            classify_gateway_response_headers(
                StatusCode::TOO_MANY_REQUESTS,
                false,
                false,
                Some("identity")
            ),
            GatewayResponseDecision {
                invalidate_lease: true,
                reacquire_lease: false,
                stream_scan_mode: StreamScanMode::Plain,
            }
        );
    }

    #[test]
    fn gzip_scanner_detects_split_sync_flush_error_and_ignores_prose() {
        // 1. Split Z_SYNC_FLUSH gzipped SSE error triggers immediately on chunk 2 (before EOF).
        let parts = gzip_sync_flush_chunks(&[
            b"data: {\"candidates\":[{\"content\":{\"parts\":[{\"text\":\"RESOURCE_EXHAUSTED prose\"}]}}]}\n\n",
            b"data: {\"error\":{\"code\":429,\"status\":\"RESOURCE_",
            b"EXHAUSTED\",\"message\":\"quota\"}}\n\n",
        ]);
        let mut scanner = LowCreditStreamScanner::for_mode(StreamScanMode::Gzip);
        assert!(!scanner.push_chunk(&parts[0]));
        assert!(!scanner.push_chunk(&parts[1]));
        assert!(scanner.push_chunk(&parts[2]));
        assert_eq!(scanner.stop_reason(), Some("low-credit-detected"));

        // 2. Unary non-newline gzipped JSON error also triggers.
        let unary = gzip_whole(br#"{"error":"Your AI credits balance is too low to continue"}"#);
        let mut unary_scanner = LowCreditStreamScanner::for_mode(StreamScanMode::Gzip);
        assert!(unary_scanner.push_chunk(&unary));

        // 3. Normal gzipped prose mentioning RESOURCE_EXHAUSTED never invalidates.
        let prose = gzip_whole(
            br#"data: {"candidates":[{"content":{"parts":[{"text":"RESOURCE_EXHAUSTED insufficient_quota"}]}}]}

"#,
        );
        let mut prose_scanner = LowCreditStreamScanner::for_mode(StreamScanMode::Gzip);
        assert!(!prose_scanner.push_chunk(&prose));
        assert_eq!(prose_scanner.stop_reason(), None);
    }

    #[test]
    fn gzip_scanner_fails_safe_on_bomb_cap_and_corrupt_bytes() {
        // Highly compressible 256 KiB of 'a' bytes exceeds a 64 KiB test cap.
        let bomb = gzip_whole(&vec![b'a'; 256 * 1024]);
        let mut bomb_scanner =
            LowCreditStreamScanner::for_mode_with_cap(StreamScanMode::Gzip, 64 * 1024);
        assert!(!bomb_scanner.push_chunk(&bomb));
        assert_eq!(bomb_scanner.stop_reason(), Some("decode-cap-exceeded"));

        // Corrupt non-gzip bytes fail safe without panic or invalidation.
        let mut corrupt_scanner = LowCreditStreamScanner::for_mode(StreamScanMode::Gzip);
        assert!(!corrupt_scanner.push_chunk(b"not-valid-gzip-bytes\x00\xff"));
        assert_eq!(corrupt_scanner.stop_reason(), Some("decode-error"));
    }

    #[test]
    fn live_session_proxy_streams_z_sync_flush_gzip_detects_low_credit_and_honors_no_retry() {
        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap();

        let chunk1_received = Arc::new(tokio::sync::Notify::new());
        let chunk1_received_srv = Arc::clone(&chunk1_received);
        let seen_headers = Arc::new(std::sync::Mutex::new(Vec::<(
            String,
            Option<String>,
            Option<String>,
        )>::new()));
        let seen_headers_srv = Arc::clone(&seen_headers);

        // Start a real loopback HTTP/1.1 mock AGY gateway.
        let gateway_addr = rt.block_on(async move {
            let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).await.unwrap();
            let addr = listener.local_addr().unwrap();
            tokio::spawn(async move {
                loop {
                    let Ok((stream, _)) = listener.accept().await else {
                        break;
                    };
                    let notify = Arc::clone(&chunk1_received_srv);
                    let seen = Arc::clone(&seen_headers_srv);
                    tokio::spawn(async move {
                        let io = TokioIo::new(stream);
                        let svc = service_fn(move |req: Request<Incoming>| {
                            let notify = Arc::clone(&notify);
                            let seen = Arc::clone(&seen);
                            async move {
                                let path = req.uri().path().to_string();
                                let gzip_opt = req
                                    .headers()
                                    .get(GZIP_RESPONSE_HEADER)
                                    .and_then(|v| v.to_str().ok())
                                    .map(str::to_string);
                                let ae = req
                                    .headers()
                                    .get(ACCEPT_ENCODING)
                                    .and_then(|v| v.to_str().ok())
                                    .map(str::to_string);
                                seen.lock().unwrap().push((path.clone(), gzip_opt, ae));

                                if path.ends_with("/v1internal:streamGzipError") {
                                    let gz_chunks = gzip_sync_flush_chunks(&[
                                        b"data: {\"candidates\":[{\"content\":{\"parts\":[{\"text\":\"hello\"}]}}]}\n\n",
                                        b"data: {\"error\":{\"code\":429,\"status\":\"RESOURCE_",
                                        b"EXHAUSTED\",\"message\":\"Your AI credits balance is too low\"}}\n\n",
                                    ]);
                                    let (tx, rx) = tokio::sync::mpsc::channel::<Result<Frame<Bytes>, Infallible>>(8);
                                    tokio::spawn(async move {
                                        let _ = tx.send(Ok(Frame::data(Bytes::from(gz_chunks[0].clone())))).await;
                                        // Prove zero buffering: do NOT send chunk 2 until client receives chunk 1!
                                        let _ = tokio::time::timeout(Duration::from_secs(5), notify.notified()).await;
                                        for c in gz_chunks.into_iter().skip(1) {
                                            let _ = tx.send(Ok(Frame::data(Bytes::from(c)))).await;
                                        }
                                    });
                                    let body = StreamBody::new(
                                        futures_util::stream::unfold(rx, |mut rx| async move {
                                            rx.recv().await.map(|item| (item, rx))
                                        }),
                                    )
                                    .boxed_unsync();
                                    let mut resp = Response::new(body);
                                    resp.headers_mut().insert(CONTENT_ENCODING, HeaderValue::from_static("gzip"));
                                    resp.headers_mut().insert("content-type", HeaderValue::from_static("text/event-stream"));
                                    return Ok::<_, Infallible>(resp);
                                }

                                if path.ends_with("/v1internal:streamGzipNormal") {
                                    let gz = gzip_whole(
                                        b"data: {\"candidates\":[{\"content\":{\"parts\":[{\"text\":\"RESOURCE_EXHAUSTED in prose\"}]}}]}\n\n",
                                    );
                                    let mut resp = Response::new(
                                        Full::new(Bytes::from(gz))
                                            .map_err(|never| match never {})
                                            .boxed_unsync(),
                                    );
                                    resp.headers_mut().insert(CONTENT_ENCODING, HeaderValue::from_static("gzip"));
                                    return Ok::<_, Infallible>(resp);
                                }

                                if path.ends_with("/v1internal:terminalNoRetry") {
                                    let mut resp = Response::new(
                                        Full::new(Bytes::from_static(b"{\"error\":\"lease_expired\"}"))
                                            .map_err(|never| match never {})
                                            .boxed_unsync(),
                                    );
                                    *resp.status_mut() = StatusCode::FORBIDDEN;
                                    resp.headers_mut().insert(
                                        HeaderName::from_static(LEASE_INVALID_HEADER),
                                        HeaderValue::from_static("1"),
                                    );
                                    resp.headers_mut().insert(
                                        HeaderName::from_static(NO_RETRY_HEADER),
                                        HeaderValue::from_static("1"),
                                    );
                                    return Ok::<_, Infallible>(resp);
                                }

                                if path.ends_with("/v1internal:plainError") {
                                    let resp = Response::new(
                                        Full::new(Bytes::from_static(
                                            b"data: {\"error\":{\"status\":\"insufficient_quota\"}}\n\n",
                                        ))
                                        .map_err(|never| match never {})
                                        .boxed_unsync(),
                                    );
                                    return Ok::<_, Infallible>(resp);
                                }

                                Ok::<_, Infallible>(Response::new(
                                    Full::new(Bytes::from_static(b"{\"ok\":true}"))
                                        .map_err(|never| match never {})
                                        .boxed_unsync(),
                                ))
                            }
                        });
                        let _ = http1::Builder::new().serve_connection(io, svc).await;
                    });
                }
            });
            addr
        });

        let dir = tempfile::tempdir().unwrap();
        let route = Url::parse(&format!("http://{gateway_addr}/v1/agy-gateway/lse_gzip")).unwrap();
        let invalidations = Arc::new(AtomicUsize::new(0));
        let invalidations_cb = Arc::clone(&invalidations);
        let reacquires = Arc::new(AtomicUsize::new(0));
        let reacquires_cb = Arc::clone(&reacquires);

        let direct_url = Url::parse(&format!("http://{gateway_addr}/direct")).unwrap();
        let proxy = SessionProxy::start(
            dir.path(),
            route,
            "grant_gzip_test".into(),
            Some(Arc::new(move |_lease_id: &str| {
                invalidations_cb.fetch_add(1, Ordering::SeqCst);
                true
            })),
            Some(Arc::new(move || {
                reacquires_cb.fetch_add(1, Ordering::SeqCst);
                None
            })),
            Some(direct_url),
            UpstreamProxyConfig::default(),
        )
        .unwrap();

        let ca_pem = std::fs::read(&proxy.ca_cert).unwrap();
        let ca_cert = reqwest::Certificate::from_pem(&ca_pem).unwrap();
        let client = reqwest::Client::builder()
            .no_gzip()
            .proxy(reqwest::Proxy::all(&proxy.url).unwrap())
            .add_root_certificate(ca_cert)
            .build()
            .unwrap();

        // 1. Normal gzipped response: prose must NOT invalidate; compressed bytes pass through intact.
        rt.block_on(async {
            let resp = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:streamGzipNormal")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap();
            assert_eq!(resp.status(), StatusCode::OK);
            assert_eq!(
                resp.headers()
                    .get(CONTENT_ENCODING)
                    .and_then(|v| v.to_str().ok()),
                Some("gzip")
            );
            let raw_gz = resp.bytes().await.unwrap();
            assert_eq!(
                &raw_gz[..2],
                &[0x1f, 0x8b],
                "raw gzip bytes must pass through untouched"
            );
            let mut decoded = String::new();
            ReadGzDecoder::new(&raw_gz[..])
                .read_to_string(&mut decoded)
                .unwrap();
            assert!(decoded.contains("RESOURCE_EXHAUSTED in prose"));
            tokio::time::sleep(Duration::from_millis(50)).await;
            assert_eq!(invalidations.load(Ordering::SeqCst), 0);
        });

        // 2. Z_SYNC_FLUSH gzipped SSE stream with split low-credit error + zero-buffering barrier!
        rt.block_on(async {
            let resp = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:streamGzipError")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .header(ACCEPT_ENCODING, "deflate, br")
                .body("{}")
                .send()
                .await
                .unwrap();
            assert_eq!(resp.status(), StatusCode::OK);
            assert_eq!(
                resp.headers()
                    .get(CONTENT_ENCODING)
                    .and_then(|v| v.to_str().ok()),
                Some("gzip")
            );
            let mut stream = resp.bytes_stream();
            let first_chunk = tokio::time::timeout(Duration::from_secs(3), stream.next())
                .await
                .expect("chunk 1 must reach client immediately with zero buffering delay")
                .unwrap()
                .unwrap();
            assert!(!first_chunk.is_empty());
            // Release chunk 2 + chunk 3 only AFTER chunk 1 was received by client!
            chunk1_received.notify_one();

            let mut all_raw = first_chunk.to_vec();
            while let Some(next) = stream.next().await {
                all_raw.extend_from_slice(&next.unwrap());
            }
            let mut decoded = String::new();
            ReadGzDecoder::new(&all_raw[..])
                .read_to_string(&mut decoded)
                .unwrap();
            assert!(decoded.contains("RESOURCE_EXHAUSTED"));
            assert!(decoded.contains("Your AI credits balance is too low"));

            // Wait briefly for spawn_blocking invalidation callback to run.
            for _ in 0..40 {
                if invalidations.load(Ordering::SeqCst) >= 1 {
                    break;
                }
                tokio::time::sleep(Duration::from_millis(25)).await;
            }
            assert_eq!(invalidations.load(Ordering::SeqCst), 1);
        });

        // 3. Explicit Accept-Encoding: identity must strip spoofed X-PDD-Agy-Gzip-Response: 1 and not advertise gzip.
        rt.block_on(async {
            let resp = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:identityCheck")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .header(ACCEPT_ENCODING, "identity")
                .header(GZIP_RESPONSE_HEADER, "1")
                .body("{}")
                .send()
                .await
                .unwrap();
            assert_eq!(resp.status(), StatusCode::OK);
        });

        // 4. Non-gzip plain error stream continues working identically while lease is active.
        rt.block_on(async {
            let before_inv = invalidations.load(Ordering::SeqCst);
            let resp = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:plainError")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap();
            assert_eq!(resp.status(), StatusCode::OK);
            let _ = resp.bytes().await.unwrap();
            for _ in 0..40 {
                if invalidations.load(Ordering::SeqCst) > before_inv {
                    break;
                }
                tokio::time::sleep(Duration::from_millis(25)).await;
            }
            assert_eq!(invalidations.load(Ordering::SeqCst), before_inv + 1);
        });

        // 5. Terminal 403 with X-PDD-Lease-Invalid: 1 + X-PDD-No-Retry: 1 invalidates WITHOUT
        // reacquiring and latches the session so subsequent gateway polls stay local!
        rt.block_on(async {
            let before_inv = invalidations.load(Ordering::SeqCst);
            let resp = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:terminalNoRetry")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap();
            assert_eq!(resp.status(), StatusCode::FORBIDDEN);
            assert_eq!(
                resp.headers()
                    .get(NO_RETRY_HEADER)
                    .and_then(|v| v.to_str().ok()),
                Some("1")
            );
            assert_eq!(invalidations.load(Ordering::SeqCst), before_inv + 1);
            assert_eq!(
                reacquires.load(Ordering::SeqCst),
                0,
                "X-PDD-No-Retry: 1 must block mid-session lease re-acquisition storms"
            );

            // Subsequent gateway poll on the ended lease must return local HTTP 403 with zero upstream call.
            let seen_before = seen_headers.lock().unwrap().len();
            let blocked = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:listExperiments")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap();
            assert_eq!(blocked.status(), StatusCode::FORBIDDEN);
            assert_eq!(seen_headers.lock().unwrap().len(), seen_before);
        });

        // 6. Direct passthrough (no placeholder bearer) must NEVER inject X-PDD-Agy-Gzip-Response or rewrite Accept-Encoding.
        rt.block_on(async {
            let resp = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:directPassthrough")
                .header(AUTHORIZATION, "Bearer user-own-token")
                .header(ACCEPT_ENCODING, "deflate")
                .body("{}")
                .send()
                .await
                .unwrap();
            assert_eq!(resp.status(), StatusCode::OK);
        });

        // Verify exact request headers observed by the gateway and direct upstream!
        let recorded = seen_headers.lock().unwrap();
        let find = |suffix: &str| {
            recorded
                .iter()
                .find(|(p, _, _)| p.ends_with(suffix))
                .cloned()
                .expect(suffix)
        };
        assert_eq!(
            find("/v1internal:streamGzipNormal"),
            (
                "/v1/agy-gateway/lse_gzip/daily-cloudcode-pa.googleapis.com/v1internal:streamGzipNormal".into(),
                Some("1".into()),
                Some("gzip".into())
            )
        );
        assert_eq!(
            find("/v1internal:streamGzipError"),
            (
                "/v1/agy-gateway/lse_gzip/daily-cloudcode-pa.googleapis.com/v1internal:streamGzipError".into(),
                Some("1".into()),
                Some("deflate, br, gzip".into())
            )
        );
        assert_eq!(
            find("/v1internal:identityCheck"),
            (
                "/v1/agy-gateway/lse_gzip/daily-cloudcode-pa.googleapis.com/v1internal:identityCheck".into(),
                None,
                Some("identity".into())
            )
        );
        assert_eq!(
            find("/v1internal:directPassthrough"),
            (
                "/direct/daily-cloudcode-pa.googleapis.com/v1internal:directPassthrough".into(),
                None,
                Some("deflate".into())
            )
        );
    }
}

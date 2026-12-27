// Prompt: prompts/cli/agy-proxy-session-end.prompt.md

use super::stream::{
    classify_content_encoding, StreamScanMode, LEASE_INVALID_HEADER, NO_RETRY_HEADER,
};
use super::ProxyBody;
use bytes::Bytes;
use flate2::read::MultiGzDecoder;
use http_body_util::{BodyExt, Full};
use hyper::header::{HeaderName, HeaderValue, CACHE_CONTROL, CONTENT_LENGTH, CONTENT_TYPE};
use hyper::{Response, StatusCode};
use serde_json::{json, Value};
use std::io::Read;

pub(super) const MAX_ERROR_BODY_BYTES: usize = 16_384;
pub(super) const SESSION_ENDED_STDERR_NOTICE: &str =
    "pdd agy: this session has ended on the server. Start a new pdd agy session.";
pub(super) const LOCAL_ENDED_MESSAGE: &str =
    "Your PDD Antigravity session has ended. Start a new pdd agy session.";
pub(super) const DEFAULT_ENDED_REASON_CODE: &str = "gateway_grant_revoked";

pub(super) const DEFINITIVE_SESSION_ENDED_CODES: [&str; 7] = [
    "gateway_grant_revoked",
    "gateway_grant_expired",
    "lease_expired",
    "lease_revoked",
    "lease_not_found",
    "invalid_lease",
    "share_revoked",
];

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct SessionEndState {
    pub ended: bool,
    pub ended_lease_id: Option<String>,
    pub reason_code: Option<String>,
    pub notice_emitted: bool,
    pub blocked_request_count: u64,
}

impl SessionEndState {
    pub(super) fn reset(&mut self) {
        *self = Self::default();
    }
}

#[derive(Clone, Debug)]
pub(super) struct RecordGatewayResponseInput<'a> {
    pub is_gateway_route: bool,
    pub lease_id: Option<&'a str>,
    pub active_lease_id: Option<&'a str>,
    pub status: Option<u16>,
    pub network_error: bool,
    pub lease_invalid_header: bool,
    pub no_retry_header: bool,
    pub error_code: Option<&'a str>,
    pub reacquire_succeeded: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct RecordGatewayResponseOutput {
    pub latched_now: bool,
    pub session_ended: bool,
    pub invalidate_lease: bool,
    pub purge_dedupe_cache: bool,
    pub stop_heartbeat: bool,
    pub emit_stderr_notice: bool,
    pub stderr_notice: Option<&'static str>,
    pub reason_code: Option<String>,
}

impl RecordGatewayResponseOutput {
    pub(super) fn unchanged(state: &SessionEndState) -> Self {
        Self {
            latched_now: false,
            session_ended: state.ended,
            invalidate_lease: false,
            purge_dedupe_cache: false,
            stop_heartbeat: false,
            emit_stderr_notice: false,
            stderr_notice: None,
            reason_code: state.reason_code.clone(),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum SessionGateAction {
    ForwardUpstream,
    RespondLocalEnded,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct LocalEndedResponse {
    pub status: u16,
    pub headers: [(&'static str, &'static str); 4],
    pub reason_code: &'static str,
    pub body: Value,
}

impl LocalEndedResponse {
    fn for_code(safe_code: &'static str) -> Self {
        Self {
            status: 403,
            headers: [
                ("content-type", "application/json"),
                ("cache-control", "no-store"),
                (LEASE_INVALID_HEADER, "1"),
                (NO_RETRY_HEADER, "1"),
            ],
            reason_code: safe_code,
            body: json!({
                "code": safe_code,
                "message": LOCAL_ENDED_MESSAGE,
                "error": {
                    "code": safe_code,
                    "message": LOCAL_ENDED_MESSAGE,
                },
                "detail": {
                    "error": safe_code,
                    "message": LOCAL_ENDED_MESSAGE,
                },
            }),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct SessionGateDecision {
    pub action: SessionGateAction,
    pub forward_upstream: bool,
    pub local_response: Option<LocalEndedResponse>,
}

fn normalize_optional_str(raw: Option<&str>) -> Option<&str> {
    raw.map(str::trim).filter(|s| !s.is_empty())
}

pub(super) fn canonical_definitive_code(raw: Option<&str>) -> Option<&'static str> {
    let trimmed = normalize_optional_str(raw)?;
    let lower = trimmed.to_ascii_lowercase();
    DEFINITIVE_SESSION_ENDED_CODES
        .iter()
        .copied()
        .find(|&candidate| candidate == lower)
}

fn nonblank_lowercase_str(val: Option<&Value>) -> Option<String> {
    val.and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_ascii_lowercase)
}

/// Extracts a structured JSON string error code from a bounded (<= 16384 bytes)
/// gateway HTTP 403 error response body.
pub(super) fn extract_gateway_error_code(
    body_text: Option<&str>,
    body_bytes: Option<usize>,
) -> Option<String> {
    if body_bytes.is_some_and(|n| n > MAX_ERROR_BODY_BYTES) {
        return None;
    }
    let text = body_text?;
    if text.len() > MAX_ERROR_BODY_BYTES || text.trim().is_empty() {
        return None;
    }
    let Value::Object(obj) = serde_json::from_str::<Value>(text).ok()? else {
        return None;
    };
    if let Some(code) = nonblank_lowercase_str(obj.get("code")) {
        return Some(code);
    }
    if let Some(err) = nonblank_lowercase_str(obj.get("error")) {
        return Some(err);
    }
    if let Some(err_obj) = obj.get("error").and_then(Value::as_object) {
        if let Some(code) = nonblank_lowercase_str(err_obj.get("code")) {
            return Some(code);
        }
    }
    if let Some(detail_obj) = obj.get("detail").and_then(Value::as_object) {
        if let Some(err) = nonblank_lowercase_str(detail_obj.get("error")) {
            return Some(err);
        }
        if let Some(code) = nonblank_lowercase_str(detail_obj.get("code")) {
            return Some(code);
        }
    }
    None
}

/// Wire-level helper that bounds raw and (when gzipped) inflated inspection at 16384 bytes
/// while never altering the original wire bytes returned to `agy`.
pub(super) fn extract_gateway_error_code_from_wire(
    raw: &[u8],
    content_encoding: Option<&str>,
) -> Option<String> {
    if raw.len() > MAX_ERROR_BODY_BYTES {
        return extract_gateway_error_code(None, Some(raw.len()));
    }
    match classify_content_encoding(content_encoding) {
        StreamScanMode::Plain => std::str::from_utf8(raw)
            .ok()
            .and_then(|text| extract_gateway_error_code(Some(text), Some(raw.len()))),
        StreamScanMode::Gzip => {
            let mut decoder = MultiGzDecoder::new(raw);
            let mut decoded = Vec::new();
            let mut limited = Read::take(&mut decoder, (MAX_ERROR_BODY_BYTES + 1) as u64);
            if limited.read_to_end(&mut decoded).is_err() {
                return None;
            }
            if decoded.len() > MAX_ERROR_BODY_BYTES {
                return extract_gateway_error_code(None, Some(decoded.len()));
            }
            std::str::from_utf8(&decoded)
                .ok()
                .and_then(|text| extract_gateway_error_code(Some(text), Some(decoded.len())))
        }
        StreamScanMode::PassthroughOnly => None,
    }
}

pub(super) fn record_gateway_response(
    state: &mut SessionEndState,
    input: &RecordGatewayResponseInput<'_>,
) -> RecordGatewayResponseOutput {
    let lease_id = normalize_optional_str(input.lease_id);
    let active_lease_id = normalize_optional_str(input.active_lease_id);
    let normalized_code = normalize_optional_str(input.error_code).map(str::to_ascii_lowercase);

    // Pre-step: if a genuinely new active lease arrives on a gateway route, clear any older latch.
    if input.is_gateway_route
        && lease_id.is_some()
        && active_lease_id.is_none_or(|active| Some(active) == lease_id)
        && state.ended
        && state.ended_lease_id.as_deref() != lease_id
    {
        state.reset();
    }

    // Rule 1: Non-gateway, missing lease_id, or stale retired lease.
    if !input.is_gateway_route
        || lease_id.is_none()
        || active_lease_id.is_some_and(|active| Some(active) != lease_id)
    {
        return RecordGatewayResponseOutput::unchanged(state);
    }
    let lease_id = lease_id.unwrap();

    // Rule 2: Successful mid-session lease re-acquisition resets to active state.
    if input.reacquire_succeeded {
        state.reset();
        return RecordGatewayResponseOutput {
            latched_now: false,
            session_ended: false,
            invalidate_lease: false,
            purge_dedupe_cache: false,
            stop_heartbeat: false,
            emit_stderr_notice: false,
            stderr_notice: None,
            reason_code: None,
        };
    }

    // Rule 3: Transport/network errors and non-403 statuses never latch.
    if input.network_error || input.status != Some(403) {
        return RecordGatewayResponseOutput::unchanged(state);
    }

    // Rule 4: Require either one of the 7 definitive codes OR both terminal headers.
    let definitive_code = canonical_definitive_code(normalized_code.as_deref());
    let terminal_headers = input.lease_invalid_header && input.no_retry_header;
    if definitive_code.is_none() && !terminal_headers {
        return RecordGatewayResponseOutput::unchanged(state);
    }

    // Rule 5: Already latched for this lease — stay ended, preserve original reason, suppress notice.
    if state.ended && state.ended_lease_id.as_deref() == Some(lease_id) {
        return RecordGatewayResponseOutput {
            latched_now: false,
            session_ended: true,
            invalidate_lease: false,
            purge_dedupe_cache: false,
            stop_heartbeat: false,
            emit_stderr_notice: false,
            stderr_notice: None,
            reason_code: state.reason_code.clone(),
        };
    }

    // Rule 6: First definitive revocation on this lease — latch once and emit single notice.
    let effective_reason = definitive_code.unwrap_or(DEFAULT_ENDED_REASON_CODE);
    *state = SessionEndState {
        ended: true,
        ended_lease_id: Some(lease_id.to_string()),
        reason_code: Some(effective_reason.to_string()),
        notice_emitted: true,
        blocked_request_count: 0,
    };
    RecordGatewayResponseOutput {
        latched_now: true,
        session_ended: true,
        invalidate_lease: true,
        purge_dedupe_cache: true,
        stop_heartbeat: true,
        emit_stderr_notice: true,
        stderr_notice: Some(SESSION_ENDED_STDERR_NOTICE),
        reason_code: Some(effective_reason.to_string()),
    }
}

/// Evaluates whether an outgoing gateway call may forward upstream or must be answered locally.
/// `_method`, `_host`, and `_path` are intentionally never interpolated into `local_response`.
pub(super) fn check_session_gate(
    state: &mut SessionEndState,
    is_gateway_route: bool,
    lease_id: Option<&str>,
    _method: &str,
    _host: &str,
    _path: &str,
) -> SessionGateDecision {
    let lease_id = normalize_optional_str(lease_id);

    // Rule 1: Direct passthrough is never blocked or altered.
    if !is_gateway_route {
        return SessionGateDecision {
            action: SessionGateAction::ForwardUpstream,
            forward_upstream: true,
            local_response: None,
        };
    }

    // Rule 2: Ended latch blocks matching lease_id and cleared null/blank lease_id locally.
    if state.ended && (lease_id.is_none() || state.ended_lease_id.as_deref() == lease_id) {
        state.blocked_request_count = state.blocked_request_count.saturating_add(1);
        let safe_code = canonical_definitive_code(state.reason_code.as_deref())
            .unwrap_or(DEFAULT_ENDED_REASON_CODE);
        return SessionGateDecision {
            action: SessionGateAction::RespondLocalEnded,
            forward_upstream: false,
            local_response: Some(LocalEndedResponse::for_code(safe_code)),
        };
    }

    // Rule 3: Genuinely new non-blank lease_id clears the old ended latch and forwards.
    if state.ended {
        state.reset();
        return SessionGateDecision {
            action: SessionGateAction::ForwardUpstream,
            forward_upstream: true,
            local_response: None,
        };
    }

    // Rule 4: Active unlatched session forwards normally.
    SessionGateDecision {
        action: SessionGateAction::ForwardUpstream,
        forward_upstream: true,
        local_response: None,
    }
}

pub(super) fn local_ended_response_to_http(local: &LocalEndedResponse) -> Response<ProxyBody> {
    let body_bytes = Bytes::from(serde_json::to_vec(&local.body).unwrap_or_default());
    let mut response = Response::new(
        Full::new(body_bytes.clone())
            .map_err(|never| match never {})
            .boxed_unsync(),
    );
    *response.status_mut() = StatusCode::from_u16(local.status).unwrap_or(StatusCode::FORBIDDEN);
    let headers = response.headers_mut();
    headers.insert(CONTENT_TYPE, HeaderValue::from_static("application/json"));
    headers.insert(CACHE_CONTROL, HeaderValue::from_static("no-store"));
    headers.insert(
        HeaderName::from_static(LEASE_INVALID_HEADER),
        HeaderValue::from_static("1"),
    );
    headers.insert(
        HeaderName::from_static(NO_RETRY_HEADER),
        HeaderValue::from_static("1"),
    );
    if let Ok(cl) = HeaderValue::from_str(&body_bytes.len().to_string()) {
        headers.insert(CONTENT_LENGTH, cl);
    }
    response
}

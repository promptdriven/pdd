// Prompt: prompts/cli/pdd-agy.prompt.md

use super::{respond_with_body, ProxyBody};
use crate::proxy_http::{sanitize_single_line_detail, StderrRateLimiter, UpstreamErrorKind};
use bytes::Bytes;
use hyper::{Method, Response, StatusCode};
use std::io::{self, Write};

#[cfg(test)]
pub(super) static TEST_CAPTURED_STDERR: std::sync::Mutex<Option<Vec<String>>> =
    std::sync::Mutex::new(None);
#[cfg(test)]
pub(super) static TEST_STDERR_CAPTURE_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

pub(super) fn emit_proxy_stderr(limiter: &StderrRateLimiter, line: &str) {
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

pub(super) fn safe_path_for_diagnostic(suffix: &str, extra_secrets: &[&str]) -> String {
    let path_only = suffix.split(['?', '#']).next().unwrap_or("/");
    let clean = sanitize_single_line_detail(path_only, extra_secrets, 120);
    if clean.is_empty() {
        "/".to_string()
    } else {
        clean
    }
}

pub(super) fn safe_host_for_diagnostic(host: &str, extra_secrets: &[&str]) -> String {
    let clean = sanitize_single_line_detail(host, extra_secrets, 120);
    if clean.is_empty() {
        "upstream".to_string()
    } else {
        clean
    }
}

pub(super) fn format_upstream_error_log_line(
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

pub(super) fn format_upstream_stream_error_log_line(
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
pub(super) fn bad_gateway_diagnostic_response(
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

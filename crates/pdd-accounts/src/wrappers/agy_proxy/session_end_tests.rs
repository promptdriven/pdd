// Prompt: prompts/cli/agy-proxy-session-end.prompt.md

use super::session_end::{
    canonical_definitive_code, check_session_gate, extract_gateway_error_code,
    extract_gateway_error_code_from_wire, record_gateway_response, RecordGatewayResponseInput,
    SessionEndState, SessionGateAction, DEFAULT_ENDED_REASON_CODE, DEFINITIVE_SESSION_ENDED_CODES,
    LOCAL_ENDED_MESSAGE, MAX_ERROR_BODY_BYTES, SESSION_ENDED_STDERR_NOTICE,
};
use super::stream::{LEASE_INVALID_HEADER, NO_RETRY_HEADER};
use super::{
    DedupeCache, LeaseRoute, SessionProxy, SessionProxyHooks, UpstreamProxyConfig, PLACEHOLDER,
};
use bytes::Bytes;
use flate2::write::GzEncoder;
use flate2::Compression;
use http_body_util::{BodyExt, Full};
use hyper::header::{HeaderName, HeaderValue, ACCEPT_ENCODING, AUTHORIZATION, CONTENT_ENCODING};
use hyper::server::conn::http1;
use hyper::service::service_fn;
use hyper::{Request, Response, StatusCode};
use hyper_util::rt::TokioIo;
use serde_json::Value;
use std::convert::Infallible;
use std::io::Write;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;
use tokio::net::TcpListener;
use tokio::sync::Notify;
use url::Url;

fn gzip_bytes(input: &[u8]) -> Vec<u8> {
    let mut enc = GzEncoder::new(Vec::new(), Compression::default());
    enc.write_all(input).unwrap();
    enc.finish().unwrap()
}

// ============================================================================
// Criterion 1: extract-structured-403-error-codes (1:1 with extract.json + edges)
// ============================================================================

#[test]
fn story_ac1_extract_structured_403_error_codes_and_boundaries() {
    // 1. PDD Cloud dual envelope at exact 16384-byte cap.
    let envelope = r#"{"detail":{"error":"gateway_grant_revoked","message":"Gateway grant was revoked"},"error":{"code":"gateway_grant_revoked","message":"Gateway grant was revoked"},"code":"gateway_grant_revoked","message":"Gateway grant was revoked"}"#;
    assert_eq!(
        extract_gateway_error_code(Some(envelope), Some(MAX_ERROR_BODY_BYTES)),
        Some("gateway_grant_revoked".into())
    );

    // 2. Nested detail.error -> lease_expired.
    assert_eq!(
        extract_gateway_error_code(
            Some(r#"{"detail":{"error":"lease_expired","message":"Lease expired"}}"#),
            Some(62),
        ),
        Some("lease_expired".into())
    );

    // 3. Numeric top-level code skipped; nested trimmed ASCII-lowercased error.code returned.
    assert_eq!(
        extract_gateway_error_code(
            Some(r#"{"code":403,"error":{"code":" LEASE_REVOKED "}}"#),
            Some(47),
        ),
        Some("lease_revoked".into())
    );

    // 4. Integer code + prose message containing sentinel & code -> None.
    assert_eq!(
        extract_gateway_error_code(
            Some(r#"{"error":{"code":403,"message":"tok_secret_999 gateway_grant_revoked"}}"#),
            Some(70),
        ),
        None
    );

    // 5. String detail (non-object) -> None.
    assert_eq!(
        extract_gateway_error_code(Some(r#"{"detail":"gateway_grant_revoked"}"#), Some(34)),
        None
    );

    // 6. Oversized body_bytes (16385) -> None.
    assert_eq!(
        extract_gateway_error_code(
            Some(r#"{"code":"gateway_grant_revoked"}"#),
            Some(MAX_ERROR_BODY_BYTES + 1),
        ),
        None
    );

    // 7. Non-JSON HTML error page -> None.
    assert_eq!(
        extract_gateway_error_code(
            Some("<html><body>403 gateway_grant_revoked</body></html>"),
            Some(51),
        ),
        None
    );

    // Additional precedence & boundary cases:
    // Top-level string error beats nested detail.code; blank earlier fields skipped.
    assert_eq!(
        extract_gateway_error_code(Some(r#"{"code":"   ","error":" INVALID_LEASE "}"#), None),
        Some("invalid_lease".into())
    );
    assert_eq!(
        extract_gateway_error_code(
            Some(
                r#"{"code":null,"error":{"code":""},"detail":{"error":"  ","code":" Share_Revoked "}}"#
            ),
            None,
        ),
        Some("share_revoked".into())
    );

    // Exact 16384-byte UTF-8 JSON succeeds; 16385-byte UTF-8 JSON returns None even with body_bytes=None.
    let prefix = r#"{"code":"lease_not_found","pad":""#;
    let suffix = r#""}"#;
    let pad_exact = MAX_ERROR_BODY_BYTES - prefix.len() - suffix.len();
    let exact_body = format!("{prefix}{}{suffix}", "a".repeat(pad_exact));
    assert_eq!(exact_body.len(), MAX_ERROR_BODY_BYTES);
    assert_eq!(
        extract_gateway_error_code(Some(&exact_body), None),
        Some("lease_not_found".into())
    );
    let oversized_body = format!("{prefix}{}{suffix}", "a".repeat(pad_exact + 1));
    assert_eq!(oversized_body.len(), MAX_ERROR_BODY_BYTES + 1);
    assert_eq!(
        extract_gateway_error_code(Some(&oversized_body), None),
        None
    );

    // Non-object JSON, blank, None -> None.
    assert_eq!(
        extract_gateway_error_code(Some(r#"["gateway_grant_revoked"]"#), None),
        None
    );
    assert_eq!(
        extract_gateway_error_code(Some(r#""gateway_grant_revoked""#), None),
        None
    );
    assert_eq!(extract_gateway_error_code(Some("   \n\t  "), None), None);
    assert_eq!(extract_gateway_error_code(None, Some(0)), None);

    // Wire-level gzipped 403 extraction & 16 KiB gzip-bomb cap.
    let gz_exact = gzip_bytes(exact_body.as_bytes());
    assert_eq!(
        extract_gateway_error_code_from_wire(&gz_exact, Some("gzip")),
        Some("lease_not_found".into())
    );
    assert_eq!(
        extract_gateway_error_code_from_wire(&gz_exact, Some("x-gzip")),
        Some("lease_not_found".into())
    );
    let gz_oversized = gzip_bytes(oversized_body.as_bytes());
    assert!(
        gz_oversized.len() < 1024,
        "gzip bomb test fixture must be tiny on the wire while inflating > 16384 bytes"
    );
    assert_eq!(
        extract_gateway_error_code_from_wire(&gz_oversized, Some("gzip")),
        None
    );
    // Corrupt gzip & unsupported encoding -> None.
    assert_eq!(
        extract_gateway_error_code_from_wire(b"\x1f\x8bnot-real-gzip", Some("gzip")),
        None
    );
    assert_eq!(
        extract_gateway_error_code_from_wire(br#"{"code":"lease_revoked"}"#, Some("br")),
        None
    );
    // Invalid UTF-8 -> None.
    assert_eq!(
        extract_gateway_error_code_from_wire(&[0xff, 0xfe, 0xfd], None),
        None
    );
}

// ============================================================================
// Criteria 2, 3, 6: lifecycle (1:1 with agy-proxy-session-ended.json)
// ============================================================================

#[test]
fn story_ac2_ac3_ac6_full_lifecycle_latch_local_403_and_new_lease_recovery() {
    let mut state = SessionEndState::default();

    // Step 1: fresh-session-forwards-upstream
    let gate0 = check_session_gate(
        &mut state,
        true,
        Some("ls-1"),
        "POST",
        "daily-cloudcode-pa.googleapis.com",
        "/v1internal:loadCodeAssist",
    );
    assert_eq!(gate0.action, SessionGateAction::ForwardUpstream);
    assert!(gate0.forward_upstream);
    assert!(gate0.local_response.is_none());
    assert!(!state.ended);
    assert_eq!(state.blocked_request_count, 0);

    // Step 2: latch-on-403-gateway-grant-revoked (without headers — definitive code alone latches)
    let r1 = record_gateway_response(
        &mut state,
        &RecordGatewayResponseInput {
            is_gateway_route: true,
            lease_id: Some("ls-1"),
            active_lease_id: Some("ls-1"),
            status: Some(403),
            network_error: false,
            lease_invalid_header: false,
            no_retry_header: false,
            error_code: Some("gateway_grant_revoked"),
            reacquire_succeeded: false,
        },
    );
    assert!(r1.latched_now);
    assert!(r1.session_ended);
    assert!(r1.invalidate_lease);
    assert!(r1.purge_dedupe_cache);
    assert!(r1.stop_heartbeat);
    assert!(r1.emit_stderr_notice);
    assert_eq!(r1.stderr_notice, Some(SESSION_ENDED_STDERR_NOTICE));
    assert!(!r1.stderr_notice.unwrap().contains("ls-1"));
    assert_eq!(r1.reason_code.as_deref(), Some("gateway_grant_revoked"));
    assert!(state.ended);
    assert_eq!(state.ended_lease_id.as_deref(), Some("ls-1"));
    assert!(state.notice_emitted);
    assert_eq!(state.blocked_request_count, 0);

    // Step 3: concurrent-403-no-duplicate-notice (preserves original reason_code)
    let r2 = record_gateway_response(
        &mut state,
        &RecordGatewayResponseInput {
            is_gateway_route: true,
            lease_id: Some("ls-1"),
            active_lease_id: Some("ls-1"),
            status: Some(403),
            network_error: false,
            lease_invalid_header: true,
            no_retry_header: true,
            error_code: Some("lease_expired"),
            reacquire_succeeded: false,
        },
    );
    assert!(!r2.latched_now);
    assert!(r2.session_ended);
    assert!(!r2.invalidate_lease);
    assert!(!r2.purge_dedupe_cache);
    assert!(!r2.stop_heartbeat);
    assert!(!r2.emit_stderr_notice);
    assert_eq!(r2.stderr_notice, None);
    assert_eq!(r2.reason_code.as_deref(), Some("gateway_grant_revoked"));

    // Steps 4-8: answer all 4 recurring polls + cleared null lease_id locally with HTTP 403.
    let polls: [(Option<&str>, &str); 5] = [
        (Some("ls-1"), "/v1internal:listExperiments?key=secret_q_777"),
        (Some("ls-1"), "/v1internal:loadCodeAssist"),
        (Some("ls-1"), "/v1internal:fetchAvailableModels"),
        (Some("ls-1"), "/v1internal:fetchUserInfo"),
        (None, "/v1internal:listExperiments"),
    ];
    for (idx, (lid, path)) in polls.iter().enumerate() {
        let g = check_session_gate(
            &mut state,
            true,
            *lid,
            "POST",
            "daily-cloudcode-pa.googleapis.com",
            path,
        );
        assert_eq!(g.action, SessionGateAction::RespondLocalEnded);
        assert!(!g.forward_upstream);
        let local = g.local_response.expect("local 403 response");
        assert_eq!(local.status, 403);
        assert_eq!(
            local.headers,
            [
                ("content-type", "application/json"),
                ("cache-control", "no-store"),
                (LEASE_INVALID_HEADER, "1"),
                (NO_RETRY_HEADER, "1"),
            ]
        );
        assert_eq!(local.body["code"], "gateway_grant_revoked");
        assert_eq!(local.body["detail"]["error"], "gateway_grant_revoked");
        assert_eq!(local.body["error"]["code"], "gateway_grant_revoked");
        assert_eq!(local.body["message"], LOCAL_ENDED_MESSAGE);
        let serialized = local.body.to_string();
        assert!(!serialized.contains("ls-1"));
        assert!(!serialized.contains("secret_q_777"));
        assert_eq!(state.blocked_request_count, (idx + 1) as u64);
    }

    // Blank whitespace lease_id also stays blocked when ended.
    let g_blank = check_session_gate(
        &mut state,
        true,
        Some("   "),
        "POST",
        "daily-cloudcode-pa.googleapis.com",
        "/v1internal:listExperiments",
    );
    assert_eq!(g_blank.action, SessionGateAction::RespondLocalEnded);
    assert_eq!(state.blocked_request_count, 6);

    // Step 9: recover-on-new-lease-ls-2
    let g_recover = check_session_gate(
        &mut state,
        true,
        Some("ls-2"),
        "POST",
        "daily-cloudcode-pa.googleapis.com",
        "/v1internal:loadCodeAssist",
    );
    assert_eq!(g_recover.action, SessionGateAction::ForwardUpstream);
    assert!(g_recover.forward_upstream);
    assert!(g_recover.local_response.is_none());
    assert!(!state.ended);
    assert_eq!(state.ended_lease_id, None);
    assert_eq!(state.reason_code, None);
    assert!(!state.notice_emitted);
    assert_eq!(state.blocked_request_count, 0);

    // Step 10: new-lease-ls-2-latches-with-lease-revoked
    let r_ls2 = record_gateway_response(
        &mut state,
        &RecordGatewayResponseInput {
            is_gateway_route: true,
            lease_id: Some("ls-2"),
            active_lease_id: Some("ls-2"),
            status: Some(403),
            network_error: false,
            lease_invalid_header: true,
            no_retry_header: true,
            error_code: Some(" LEASE_REVOKED "),
            reacquire_succeeded: false,
        },
    );
    assert!(r_ls2.latched_now);
    assert!(r_ls2.session_ended);
    assert!(r_ls2.emit_stderr_notice);
    assert_eq!(r_ls2.stderr_notice, Some(SESSION_ENDED_STDERR_NOTICE));
    assert_eq!(r_ls2.reason_code.as_deref(), Some("lease_revoked"));
    assert_eq!(state.ended_lease_id.as_deref(), Some("ls-2"));

    // Step 11: local-response-uses-non-default-lease-revoked
    let g_ls2 = check_session_gate(
        &mut state,
        true,
        Some("ls-2"),
        "POST",
        "daily-cloudcode-pa.googleapis.com",
        "/v1internal:fetchUserInfo",
    );
    assert_eq!(g_ls2.action, SessionGateAction::RespondLocalEnded);
    assert!(!g_ls2.forward_upstream);
    let local2 = g_ls2.local_response.unwrap();
    assert_eq!(local2.body["code"], "lease_revoked");
    assert_eq!(local2.body["detail"]["error"], "lease_revoked");
    assert_eq!(local2.body["error"]["code"], "lease_revoked");
    assert_eq!(state.blocked_request_count, 1);
}

#[test]
fn all_seven_definitive_codes_latch_and_non_allowlisted_reason_falls_back_safely() {
    const EXPECTED_SEVEN_CODES: [&str; 7] = [
        "gateway_grant_revoked",
        "gateway_grant_expired",
        "lease_expired",
        "lease_revoked",
        "lease_not_found",
        "invalid_lease",
        "share_revoked",
    ];
    assert_eq!(DEFINITIVE_SESSION_ENDED_CODES, EXPECTED_SEVEN_CODES);
    for &code in &EXPECTED_SEVEN_CODES {
        assert_eq!(
            canonical_definitive_code(Some(&format!("  {}  ", code.to_ascii_uppercase()))),
            Some(code)
        );
        let mut state = SessionEndState::default();
        let out = record_gateway_response(
            &mut state,
            &RecordGatewayResponseInput {
                is_gateway_route: true,
                lease_id: Some("ls-all"),
                active_lease_id: Some("ls-all"),
                status: Some(403),
                network_error: false,
                lease_invalid_header: false,
                no_retry_header: false,
                error_code: Some(code),
                reacquire_succeeded: false,
            },
        );
        assert!(out.latched_now, "code {code} must latch");
        assert_eq!(out.reason_code.as_deref(), Some(code));
        let gate = check_session_gate(
            &mut state,
            true,
            Some("ls-all"),
            "POST",
            "daily-cloudcode-pa.googleapis.com",
            "/v1internal:listExperiments",
        );
        assert_eq!(gate.local_response.unwrap().body["code"], code);
    }

    // Defensive allowlist check: if state.reason_code ever held an unallowlisted string,
    // check_session_gate falls back to DEFAULT_ENDED_REASON_CODE and never leaks it.
    let mut tainted = SessionEndState {
        ended: true,
        ended_lease_id: Some("ls-1".into()),
        reason_code: Some("tok_secret_unallowlisted".into()),
        notice_emitted: true,
        blocked_request_count: 0,
    };
    let gate = check_session_gate(
        &mut tainted,
        true,
        Some("ls-1"),
        "POST",
        "daily-cloudcode-pa.googleapis.com",
        "/v1internal:listExperiments",
    );
    let local = gate.local_response.unwrap();
    assert_eq!(local.body["code"], DEFAULT_ENDED_REASON_CODE);
    assert!(!local.body.to_string().contains("tok_secret_unallowlisted"));
}

// ============================================================================
// Criteria 4 & 5: guards (1:1 with agy-proxy-session-ended.guards.json)
// ============================================================================

#[test]
fn story_ac4_ac5_non_regression_guards_transient_policy_stale_passthrough_and_reacquire() {
    // 1. Both terminal headers without body code -> latches with default gateway_grant_revoked.
    let mut ended_state = SessionEndState::default();
    let latched = record_gateway_response(
        &mut ended_state,
        &RecordGatewayResponseInput {
            is_gateway_route: true,
            lease_id: Some("ls-9-secret-sentinel"),
            active_lease_id: Some("ls-9-secret-sentinel"),
            status: Some(403),
            network_error: false,
            lease_invalid_header: true,
            no_retry_header: true,
            error_code: None,
            reacquire_succeeded: false,
        },
    );
    assert!(latched.latched_now);
    assert!(latched.session_ended);
    assert!(latched.invalidate_lease);
    assert!(latched.purge_dedupe_cache);
    assert!(latched.stop_heartbeat);
    assert!(latched.emit_stderr_notice);
    assert_eq!(latched.stderr_notice, Some(SESSION_ENDED_STDERR_NOTICE));
    assert!(!latched
        .stderr_notice
        .unwrap()
        .contains("ls-9-secret-sentinel"));
    assert_eq!(
        latched.reason_code.as_deref(),
        Some("gateway_grant_revoked")
    );

    // 2-7. All non-latching error classes keep a healthy session active.
    let mut healthy = SessionEndState::default();
    let non_latching_cases = [
        // Rotatable 403 (lease_invalid only, no no_retry, no definitive code)
        RecordGatewayResponseInput {
            is_gateway_route: true,
            lease_id: Some("ls-1"),
            active_lease_id: Some("ls-1"),
            status: Some(403),
            network_error: false,
            lease_invalid_header: true,
            no_retry_header: false,
            error_code: None,
            reacquire_succeeded: false,
        },
        // Single transient 403 without revocation code
        RecordGatewayResponseInput {
            is_gateway_route: true,
            lease_id: Some("ls-1"),
            active_lease_id: Some("ls-1"),
            status: Some(403),
            network_error: false,
            lease_invalid_header: false,
            no_retry_header: false,
            error_code: Some("permission_denied"),
            reacquire_succeeded: false,
        },
        // Policy denial 403 gateway_request_rejected with X-PDD-No-Retry: 1 only
        RecordGatewayResponseInput {
            is_gateway_route: true,
            lease_id: Some("ls-1"),
            active_lease_id: Some("ls-1"),
            status: Some(403),
            network_error: false,
            lease_invalid_header: false,
            no_retry_header: true,
            error_code: Some("gateway_request_rejected"),
            reacquire_succeeded: false,
        },
        // Policy denial 403 owner_only_endpoint with X-PDD-No-Retry: 1 only
        RecordGatewayResponseInput {
            is_gateway_route: true,
            lease_id: Some("ls-1"),
            active_lease_id: Some("ls-1"),
            status: Some(403),
            network_error: false,
            lease_invalid_header: false,
            no_retry_header: true,
            error_code: Some("owner_only_endpoint"),
            reacquire_succeeded: false,
        },
        // Network error even with terminal headers & definitive code
        RecordGatewayResponseInput {
            is_gateway_route: true,
            lease_id: Some("ls-1"),
            active_lease_id: Some("ls-1"),
            status: None,
            network_error: true,
            lease_invalid_header: true,
            no_retry_header: true,
            error_code: Some("gateway_grant_revoked"),
            reacquire_succeeded: false,
        },
        // HTTP 401, 429, 502, 200 even with terminal headers & definitive code
        RecordGatewayResponseInput {
            is_gateway_route: true,
            lease_id: Some("ls-1"),
            active_lease_id: Some("ls-1"),
            status: Some(401),
            network_error: false,
            lease_invalid_header: true,
            no_retry_header: true,
            error_code: Some("gateway_grant_revoked"),
            reacquire_succeeded: false,
        },
        RecordGatewayResponseInput {
            is_gateway_route: true,
            lease_id: Some("ls-1"),
            active_lease_id: Some("ls-1"),
            status: Some(429),
            network_error: false,
            lease_invalid_header: true,
            no_retry_header: true,
            error_code: Some("gateway_grant_revoked"),
            reacquire_succeeded: false,
        },
        RecordGatewayResponseInput {
            is_gateway_route: true,
            lease_id: Some("ls-1"),
            active_lease_id: Some("ls-1"),
            status: Some(502),
            network_error: false,
            lease_invalid_header: true,
            no_retry_header: true,
            error_code: Some("gateway_grant_revoked"),
            reacquire_succeeded: false,
        },
        RecordGatewayResponseInput {
            is_gateway_route: true,
            lease_id: Some("ls-1"),
            active_lease_id: Some("ls-1"),
            status: Some(200),
            network_error: false,
            lease_invalid_header: true,
            no_retry_header: true,
            error_code: Some("gateway_grant_revoked"),
            reacquire_succeeded: false,
        },
    ];
    for case in &non_latching_cases {
        let out = record_gateway_response(&mut healthy, case);
        assert!(!out.latched_now, "must not latch: {case:?}");
        assert!(!out.session_ended, "must stay active: {case:?}");
        assert!(!out.invalidate_lease);
        assert!(!out.stop_heartbeat);
        assert!(!out.emit_stderr_notice);
        assert_eq!(out.stderr_notice, None);
        assert!(!healthy.ended);
    }

    // 8. Healthy gate still forwards after all transient errors.
    let gate_healthy = check_session_gate(
        &mut healthy,
        true,
        Some("ls-1"),
        "POST",
        "daily-cloudcode-pa.googleapis.com",
        "/v1internal:listExperiments",
    );
    assert_eq!(gate_healthy.action, SessionGateAction::ForwardUpstream);
    assert!(gate_healthy.forward_upstream);
    assert!(gate_healthy.local_response.is_none());

    // 9. Stale retired-lease 403 ignored after rotation.
    let mut fresh = SessionEndState::default();
    let stale = record_gateway_response(
        &mut fresh,
        &RecordGatewayResponseInput {
            is_gateway_route: true,
            lease_id: Some("ls-1"),
            active_lease_id: Some("ls-2"),
            status: Some(403),
            network_error: false,
            lease_invalid_header: true,
            no_retry_header: true,
            error_code: Some("lease_expired"),
            reacquire_succeeded: false,
        },
    );
    assert!(!stale.latched_now);
    assert!(!stale.session_ended);
    assert!(!stale.invalidate_lease);
    assert!(!stale.stop_heartbeat);
    assert!(!stale.emit_stderr_notice);
    assert_eq!(stale.stderr_notice, None);

    // 10. Direct passthrough 403 never latches.
    let direct_403 = record_gateway_response(
        &mut fresh,
        &RecordGatewayResponseInput {
            is_gateway_route: false,
            lease_id: Some("ls-1"),
            active_lease_id: Some("ls-1"),
            status: Some(403),
            network_error: false,
            lease_invalid_header: true,
            no_retry_header: true,
            error_code: Some("gateway_grant_revoked"),
            reacquire_succeeded: false,
        },
    );
    assert!(!direct_403.latched_now);
    assert!(!direct_403.session_ended);
    assert!(!direct_403.invalidate_lease);
    assert!(!direct_403.emit_stderr_notice);
    assert_eq!(direct_403.stderr_notice, None);

    // 11. Direct passthrough is NOT blocked even when ended_state is latched.
    let direct_gate = check_session_gate(
        &mut ended_state,
        false,
        Some("ls-9-secret-sentinel"),
        "POST",
        "daily-cloudcode-pa.googleapis.com",
        "/v1internal:loadCodeAssist",
    );
    assert_eq!(direct_gate.action, SessionGateAction::ForwardUpstream);
    assert!(direct_gate.forward_upstream);
    assert!(direct_gate.local_response.is_none());
    assert!(ended_state.ended);
    assert_eq!(ended_state.blocked_request_count, 0);

    // 12. reacquire_succeeded resets ended_state cleanly and never latches.
    let reacquired = record_gateway_response(
        &mut ended_state,
        &RecordGatewayResponseInput {
            is_gateway_route: true,
            lease_id: Some("ls-9-secret-sentinel"),
            active_lease_id: Some("ls-9-secret-sentinel"),
            status: Some(403),
            network_error: false,
            lease_invalid_header: true,
            no_retry_header: false,
            error_code: Some("gateway_grant_revoked"),
            reacquire_succeeded: true,
        },
    );
    assert!(!reacquired.latched_now);
    assert!(!reacquired.session_ended);
    assert!(!reacquired.invalidate_lease);
    assert!(!reacquired.emit_stderr_notice);
    assert_eq!(reacquired.stderr_notice, None);
    assert!(!ended_state.ended);
}

// ============================================================================
// Deterministic Code-Bound Formal Property Fuzz (500 worlds x 40 ops)
// ============================================================================

#[test]
fn formal_property_invariants_across_500_seeded_worlds() {
    struct XorShift64(u64);
    impl XorShift64 {
        fn next(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            x
        }
        fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
            &items[(self.next() as usize) % items.len()]
        }
    }

    let leases = [
        None,
        Some(""),
        Some("   "),
        Some("ls-secret-1"),
        Some("ls-secret-2"),
        Some("ls-secret-3"),
    ];
    let statuses = [None, Some(200), Some(401), Some(403), Some(429), Some(502)];
    let codes = [
        None,
        Some(""),
        Some("permission_denied"),
        Some("gateway_request_rejected"),
        Some("owner_only_endpoint"),
        Some("gateway_grant_revoked"),
        Some("GATEWAY_GRANT_EXPIRED"),
        Some(" lease_expired "),
        Some("lease_revoked"),
        Some("lease_not_found"),
        Some("invalid_lease"),
        Some("share_revoked"),
    ];

    let mut rng = XorShift64(0x4387_cafe_babe_1234);
    for _world in 0..500 {
        let mut state = SessionEndState::default();
        let mut notices_for_current_latch: u32 = 0;

        for _step in 0..40 {
            let prev_ended = state.ended;
            let prev_ended_lease = state.ended_lease_id.clone();

            if rng.next().is_multiple_of(2) {
                let is_gw = !rng.next().is_multiple_of(5);
                let lid = *rng.pick(&leases);
                let active = *rng.pick(&leases);
                let status = *rng.pick(&statuses);
                let net_err = rng.next().is_multiple_of(6);
                let lease_inv = rng.next().is_multiple_of(3);
                let no_retry = rng.next().is_multiple_of(3);
                let code = *rng.pick(&codes);
                let reacquired = rng.next().is_multiple_of(7);

                let out = record_gateway_response(
                    &mut state,
                    &RecordGatewayResponseInput {
                        is_gateway_route: is_gw,
                        lease_id: lid,
                        active_lease_id: active,
                        status,
                        network_error: net_err,
                        lease_invalid_header: lease_inv,
                        no_retry_header: no_retry,
                        error_code: code,
                        reacquire_succeeded: reacquired,
                    },
                );

                // Invariant 1: Non-definitive / non-gateway / stale / network / non-403 / reacquire NEVER latch.
                let lid_norm = lid.map(str::trim).filter(|s| !s.is_empty());
                let active_norm = active.map(str::trim).filter(|s| !s.is_empty());
                let is_definitive =
                    canonical_definitive_code(code).is_some() || (lease_inv && no_retry);
                if !is_gw
                    || lid_norm.is_none()
                    || active_norm.is_some_and(|a| Some(a) != lid_norm)
                    || reacquired
                    || net_err
                    || status != Some(403)
                    || !is_definitive
                {
                    assert!(!out.latched_now, "must never latch on non-definitive input");
                    assert!(!out.emit_stderr_notice);
                    assert_eq!(out.stderr_notice, None);
                }

                // Invariant 2: Notice emitted at most once per latched lease epoch, and zero secret leaks.
                if !state.ended || state.ended_lease_id != prev_ended_lease {
                    notices_for_current_latch = 0;
                }
                if out.emit_stderr_notice {
                    notices_for_current_latch += 1;
                    assert_eq!(notices_for_current_latch, 1);
                    let notice = out.stderr_notice.expect("notice must be Some");
                    assert_eq!(notice, SESSION_ENDED_STDERR_NOTICE);
                    assert!(!notice.contains("ls-secret"));
                }
                if prev_ended && state.ended && state.ended_lease_id == prev_ended_lease {
                    assert!(!out.latched_now);
                    assert!(!out.emit_stderr_notice);
                }
            } else {
                let is_gw = !rng.next().is_multiple_of(4);
                let lid = *rng.pick(&leases);
                let prev_blocked = state.blocked_request_count;
                let g = check_session_gate(
                    &mut state,
                    is_gw,
                    lid,
                    "POST",
                    "daily-cloudcode-pa.googleapis.com",
                    "/v1internal:listExperiments?token=secret_tok_999",
                );

                let lid_norm = lid.map(str::trim).filter(|s| !s.is_empty());
                if !is_gw {
                    assert!(g.forward_upstream);
                    assert!(g.local_response.is_none());
                    assert_eq!(state.blocked_request_count, prev_blocked);
                } else if prev_ended
                    && (lid_norm.is_none() || prev_ended_lease.as_deref() == lid_norm)
                {
                    assert!(!g.forward_upstream);
                    assert_eq!(g.action, SessionGateAction::RespondLocalEnded);
                    assert_eq!(state.blocked_request_count, prev_blocked + 1);
                    let local = g.local_response.expect("local ended response");
                    assert!(DEFINITIVE_SESSION_ENDED_CODES.contains(&local.reason_code));
                    let body = local.body.to_string();
                    assert!(!body.contains("ls-secret"));
                    assert!(!body.contains("secret_tok_999"));
                } else {
                    assert!(g.forward_upstream);
                    assert!(g.local_response.is_none());
                    if !state.ended {
                        notices_for_current_latch = 0;
                    }
                }
            }
        }
    }
}

// ============================================================================
// Live Loopback SessionProxy Integration Tests
// ============================================================================

#[test]
fn live_proxy_concurrent_buffered_and_streaming_403_latches_once_and_blocks_subsequent_polls() {
    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    let gateway_hits = Arc::new(Mutex::new(Vec::<String>::new()));
    let direct_hits = Arc::new(AtomicUsize::new(0));
    let leader_entered = Arc::new(Notify::new());
    let stream_entered = Arc::new(Notify::new());
    let release_both = Arc::new(Notify::new());

    let gateway_addr = rt.block_on(async {
        let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let gw_hits = Arc::clone(&gateway_hits);
        let d_hits = Arc::clone(&direct_hits);
        let l_entered = Arc::clone(&leader_entered);
        let s_entered = Arc::clone(&stream_entered);
        let release = Arc::clone(&release_both);

        tokio::spawn(async move {
            loop {
                let Ok((stream, _)) = listener.accept().await else {
                    break;
                };
                let gw_hits = Arc::clone(&gw_hits);
                let d_hits = Arc::clone(&d_hits);
                let l_entered = Arc::clone(&l_entered);
                let s_entered = Arc::clone(&s_entered);
                let release = Arc::clone(&release);
                tokio::spawn(async move {
                    let io = TokioIo::new(stream);
                    let svc = service_fn(move |req: Request<hyper::body::Incoming>| {
                        let gw_hits = Arc::clone(&gw_hits);
                        let d_hits = Arc::clone(&d_hits);
                        let l_entered = Arc::clone(&l_entered);
                        let s_entered = Arc::clone(&s_entered);
                        let release = Arc::clone(&release);
                        async move {
                            let path = req.uri().path().to_string();
                            let _ = req.into_body().collect().await;

                            if path.starts_with("/direct/") {
                                d_hits.fetch_add(1, Ordering::SeqCst);
                                return Ok::<_, Infallible>(Response::new(
                                    Full::new(Bytes::from_static(br#"{"direct":true}"#))
                                        .map_err(|never| match never {})
                                        .boxed_unsync(),
                                ));
                            }

                            if path.ends_with("/v1alpha:fetchConfig") {
                                return Ok::<_, Infallible>(Response::new(
                                    Full::new(Bytes::from_static(br#"{"cfg":true}"#))
                                        .map_err(|never| match never {})
                                        .boxed_unsync(),
                                ));
                            }

                            gw_hits.lock().unwrap().push(path.clone());
                            if path.ends_with("/v1internal:loadCodeAssist") {
                                l_entered.notify_one();
                                release.notified().await;
                            } else if path.ends_with("/v1internal:listExperiments") {
                                s_entered.notify_one();
                                release.notified().await;
                            }

                            let body = Bytes::from_static(
                                br#"{"code":"gateway_grant_revoked","message":"Revoked","error":{"code":"gateway_grant_revoked"},"detail":{"error":"gateway_grant_revoked"}}"#,
                            );
                            let mut resp = Response::new(
                                Full::new(body)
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
                            Ok::<_, Infallible>(resp)
                        }
                    });
                    let _ = http1::Builder::new().serve_connection(io, svc).await;
                });
            }
        });
        addr
    });

    let dir = tempfile::tempdir().unwrap();
    let dedupe = Arc::new(DedupeCache::new());
    let invalidated_leases = Arc::new(Mutex::new(Vec::<String>::new()));
    let hb_stops = Arc::new(Mutex::new(Vec::<String>::new()));
    let notices = Arc::new(Mutex::new(Vec::<String>::new()));

    let inv_cb = Arc::clone(&invalidated_leases);
    let hb_cb = Arc::clone(&hb_stops);
    let notice_cb = Arc::clone(&notices);

    let proxy = SessionProxy::start_with_hooks(
        dir.path(),
        LeaseRoute {
            lease_id: "ls-live-1".into(),
            route: Url::parse(&format!("http://{gateway_addr}/v1/agy-gateway/ls-live-1")).unwrap(),
            grant: "pddg_live_secret".into(),
        },
        SessionProxyHooks {
            invalidate_lease: Some(Arc::new(move |lid: &str| {
                inv_cb.lock().unwrap().push(lid.to_string());
            })),
            invalidate_ended_lease: None,
            reacquire_lease: None,
            stop_heartbeat: Some(Arc::new(move |lid| {
                hb_cb.lock().unwrap().push(lid.to_string());
            })),
            notice_sink: Some(Arc::new(move |msg| {
                notice_cb.lock().unwrap().push(msg.to_string());
            })),
        },
        Some(Url::parse(&format!("http://{gateway_addr}/direct")).unwrap()),
        UpstreamProxyConfig::default(),
        Arc::clone(&dedupe),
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
    let plain_client = reqwest::Client::builder()
        .no_proxy()
        .no_gzip()
        .build()
        .unwrap();

    rt.block_on(async {
        // Prepopulate dedupe cache so purging to 0 is non-vacuous!
        let cfg = client
            .get("https://aicode.googleapis.com/v1alpha:fetchConfig")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .send()
            .await
            .unwrap();
        assert_eq!(cfg.status(), StatusCode::OK);
        let _ = cfg.bytes().await.unwrap();
        assert_eq!(
            dedupe.entry_count(),
            1,
            "cache must be populated before latch"
        );

        // Launch buffered dedupe leader + singleflight waiter on loadCodeAssist AND streaming
        // listExperiments concurrently, barriered so BOTH reach upstream before either finishes!
        let c1 = client.clone();
        let c2 = client.clone();
        let c3 = client.clone();
        let f_leader = tokio::spawn(async move {
            c1.post("https://daily-cloudcode-pa.googleapis.com/v1internal:loadCodeAssist")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap()
        });
        tokio::time::timeout(Duration::from_secs(3), leader_entered.notified())
            .await
            .expect("loadCodeAssist leader must reach upstream");
        let f_waiter = tokio::spawn(async move {
            c2.post("https://daily-cloudcode-pa.googleapis.com/v1internal:loadCodeAssist")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap()
        });
        // Give waiter time to coalesce into singleflight before releasing upstream barriers.
        tokio::time::sleep(Duration::from_millis(30)).await;
        let f_stream = tokio::spawn(async move {
            c3.post("https://daily-cloudcode-pa.googleapis.com/v1internal:listExperiments")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap()
        });
        tokio::time::timeout(Duration::from_secs(3), stream_entered.notified())
            .await
            .expect("listExperiments stream must reach upstream concurrently");
        release_both.notify_waiters();

        let (r_leader, r_waiter, r_stream) = tokio::join!(f_leader, f_waiter, f_stream);
        assert_eq!(r_leader.unwrap().status(), StatusCode::FORBIDDEN);
        assert_eq!(r_waiter.unwrap().status(), StatusCode::FORBIDDEN);
        assert_eq!(r_stream.unwrap().status(), StatusCode::FORBIDDEN);

        // Both buffered leader and streaming path raced on upstream (exact count == 2),
        // while the coalesced singleflight waiter stayed strictly local (loadCodeAssist hits == 1).
        let lca_hits = gateway_hits
            .lock()
            .unwrap()
            .iter()
            .filter(|p| p.ends_with("/v1internal:loadCodeAssist"))
            .count();
        assert_eq!(
            lca_hits, 1,
            "singleflight waiter must be answered locally after leader latches"
        );
        assert_eq!(
            gateway_hits.lock().unwrap().len(),
            2,
            "both concurrent buffered and streaming requests must have raced on upstream"
        );

        // Exact-once stderr notice, heartbeat stop, invalidation callback, and dedupe purge!
        assert_eq!(
            notices.lock().unwrap().as_slice(),
            &[SESSION_ENDED_STDERR_NOTICE.to_string()]
        );
        assert_eq!(
            hb_stops.lock().unwrap().as_slice(),
            &["ls-live-1".to_string()]
        );
        assert_eq!(
            invalidated_leases.lock().unwrap().as_slice(),
            &["ls-live-1".to_string()],
            "duplicate concurrent terminal 403 must NOT invoke invalidation twice"
        );
        assert_eq!(dedupe.entry_count(), 0);

        // Fire 12 follow-up background polls + USER_INFO_OVERRIDE_URL -> ZERO additional upstream hits!
        for _ in 0..3 {
            for ep in [
                "/v1internal:listExperiments?key=secret_q_999",
                "/v1internal:loadCodeAssist",
                "/v1internal:fetchAvailableModels",
                "/v1internal:fetchUserInfo",
            ] {
                let resp = client
                    .post(format!("https://daily-cloudcode-pa.googleapis.com{ep}"))
                    .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                    .body("{}")
                    .send()
                    .await
                    .unwrap();
                assert_eq!(resp.status(), StatusCode::FORBIDDEN);
                assert_eq!(
                    resp.headers()
                        .get(LEASE_INVALID_HEADER)
                        .and_then(|v| v.to_str().ok()),
                    Some("1")
                );
                assert_eq!(
                    resp.headers()
                        .get(NO_RETRY_HEADER)
                        .and_then(|v| v.to_str().ok()),
                    Some("1")
                );
                assert_eq!(
                    resp.headers()
                        .get("cache-control")
                        .and_then(|v| v.to_str().ok()),
                    Some("no-store")
                );
                let text = resp.text().await.unwrap();
                let parsed: Value = serde_json::from_str(&text).unwrap();
                assert_eq!(parsed["code"], "gateway_grant_revoked");
                assert_eq!(parsed["error"]["code"], "gateway_grant_revoked");
                assert_eq!(parsed["detail"]["error"], "gateway_grant_revoked");
                assert_eq!(parsed["message"], LOCAL_ENDED_MESSAGE);
                assert!(!text.contains("ls-live-1"));
                assert!(!text.contains("pddg_live_secret"));
                assert!(!text.contains("secret_q_999"));
            }
        }
        let uinfo = plain_client
            .get(&proxy.userinfo_url)
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .send()
            .await
            .unwrap();
        assert_eq!(uinfo.status(), StatusCode::FORBIDDEN);
        assert_eq!(
            gateway_hits.lock().unwrap().len(),
            2,
            "ZERO follow-up gateway polls or userinfo calls may reach upstream after latch"
        );
        assert_eq!(notices.lock().unwrap().len(), 1);
        assert_eq!(invalidated_leases.lock().unwrap().len(), 1);

        // Telemetry 204 and direct passthrough MUST stay completely unblocked after latch!
        let tel = client
            .post("https://play.googleapis.com/log")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(tel.status(), StatusCode::NO_CONTENT);

        let direct = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:directOk")
            .header(AUTHORIZATION, "Bearer personal-user-token")
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(direct.status(), StatusCode::OK);
        assert_eq!(direct_hits.load(Ordering::SeqCst), 1);
    });
}

#[test]
fn live_proxy_gzipped_403_latches_and_oversized_403_spills_without_latching() {
    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    let hits = Arc::new(AtomicUsize::new(0));
    let gzip_payload = Bytes::from(gzip_bytes(
        br#"{"detail":{"error":"lease_revoked","message":"Revoked on server"}}"#,
    ));
    let big_403_body = Bytes::from(format!(
        r#"{{"code":"gateway_grant_revoked","pad":"{}"}}"#,
        "x".repeat(17_000)
    ));
    let gz_bomb_403 = Bytes::from(gzip_bytes(big_403_body.as_ref()));

    let gw_addr = rt.block_on({
        let hits = Arc::clone(&hits);
        let gz = gzip_payload.clone();
        let big = big_403_body.clone();
        let bomb = gz_bomb_403.clone();
        async move {
            let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let addr = listener.local_addr().unwrap();
            tokio::spawn(async move {
                loop {
                    let Ok((stream, _)) = listener.accept().await else {
                        break;
                    };
                    let hits = Arc::clone(&hits);
                    let gz = gz.clone();
                    let big = big.clone();
                    let bomb = bomb.clone();
                    tokio::spawn(async move {
                        let io = TokioIo::new(stream);
                        let svc = service_fn(move |req: Request<hyper::body::Incoming>| {
                            let hits = Arc::clone(&hits);
                            let gz = gz.clone();
                            let big = big.clone();
                            let bomb = bomb.clone();
                            async move {
                                let path = req.uri().path().to_string();
                                let _ = req.into_body().collect().await;
                                hits.fetch_add(1, Ordering::SeqCst);
                                if path.ends_with("/v1internal:gzipRevoked") {
                                    let mut resp = Response::new(
                                        Full::new(gz)
                                            .map_err(|never| match never {})
                                            .boxed_unsync(),
                                    );
                                    *resp.status_mut() = StatusCode::FORBIDDEN;
                                    resp.headers_mut()
                                        .insert(CONTENT_ENCODING, HeaderValue::from_static("gzip"));
                                    return Ok::<_, Infallible>(resp);
                                }
                                if path.ends_with("/v1internal:oversized403") {
                                    let mut resp = Response::new(
                                        Full::new(big)
                                            .map_err(|never| match never {})
                                            .boxed_unsync(),
                                    );
                                    *resp.status_mut() = StatusCode::FORBIDDEN;
                                    return Ok::<_, Infallible>(resp);
                                }
                                if path.ends_with("/v1internal:gzipBomb403") {
                                    let mut resp = Response::new(
                                        Full::new(bomb)
                                            .map_err(|never| match never {})
                                            .boxed_unsync(),
                                    );
                                    *resp.status_mut() = StatusCode::FORBIDDEN;
                                    resp.headers_mut()
                                        .insert(CONTENT_ENCODING, HeaderValue::from_static("gzip"));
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
        }
    });

    // Proxy 1: Gzipped 403 (no terminal headers!) latches with lease_revoked and preserves raw gzip bytes.
    let dir1 = tempfile::tempdir().unwrap();
    let notices1 = Arc::new(Mutex::new(Vec::<String>::new()));
    let n1_cb = Arc::clone(&notices1);
    let proxy1 = SessionProxy::start_with_hooks(
        dir1.path(),
        LeaseRoute {
            lease_id: "ls-gz".into(),
            route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-gz")).unwrap(),
            grant: "pddg_gz".into(),
        },
        SessionProxyHooks {
            notice_sink: Some(Arc::new(move |m| n1_cb.lock().unwrap().push(m.to_string()))),
            ..Default::default()
        },
        None,
        UpstreamProxyConfig::default(),
        Arc::new(DedupeCache::new()),
    )
    .unwrap();
    let ca1 = reqwest::Certificate::from_pem(&std::fs::read(&proxy1.ca_cert).unwrap()).unwrap();
    let client1 = reqwest::Client::builder()
        .no_gzip()
        .proxy(reqwest::Proxy::all(&proxy1.url).unwrap())
        .add_root_certificate(ca1)
        .build()
        .unwrap();

    rt.block_on(async {
        let resp = client1
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:gzipRevoked")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .header(ACCEPT_ENCODING, "gzip")
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(resp.status(), StatusCode::FORBIDDEN);
        assert_eq!(
            resp.headers()
                .get(CONTENT_ENCODING)
                .and_then(|v| v.to_str().ok()),
            Some("gzip")
        );
        let raw = resp.bytes().await.unwrap();
        assert_eq!(
            raw, gzip_payload,
            "proxy must forward original compressed gzip bytes untouched"
        );
        assert_eq!(
            notices1.lock().unwrap().as_slice(),
            &[SESSION_ENDED_STDERR_NOTICE.to_string()]
        );

        let before = hits.load(Ordering::SeqCst);
        let follow = client1
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:okAfter")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(follow.status(), StatusCode::FORBIDDEN);
        let parsed: Value = serde_json::from_str(&follow.text().await.unwrap()).unwrap();
        assert_eq!(parsed["code"], "lease_revoked");
        assert_eq!(hits.load(Ordering::SeqCst), before);
    });

    // Proxy 2: >16 KiB plain 403 and >16 KiB gzip-bomb 403 spill untouched without latching!
    let dir2 = tempfile::tempdir().unwrap();
    let notices2 = Arc::new(Mutex::new(Vec::<String>::new()));
    let n2_cb = Arc::clone(&notices2);
    let proxy2 = SessionProxy::start_with_hooks(
        dir2.path(),
        LeaseRoute {
            lease_id: "ls-big".into(),
            route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-big")).unwrap(),
            grant: "pddg_big".into(),
        },
        SessionProxyHooks {
            notice_sink: Some(Arc::new(move |m| n2_cb.lock().unwrap().push(m.to_string()))),
            ..Default::default()
        },
        None,
        UpstreamProxyConfig::default(),
        Arc::new(DedupeCache::new()),
    )
    .unwrap();
    let ca2 = reqwest::Certificate::from_pem(&std::fs::read(&proxy2.ca_cert).unwrap()).unwrap();
    let client2 = reqwest::Client::builder()
        .no_gzip()
        .proxy(reqwest::Proxy::all(&proxy2.url).unwrap())
        .add_root_certificate(ca2)
        .build()
        .unwrap();

    rt.block_on(async {
        let r_big = client2
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:oversized403")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(r_big.status(), StatusCode::FORBIDDEN);
        assert_eq!(r_big.bytes().await.unwrap(), big_403_body);

        let r_bomb = client2
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:gzipBomb403")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(r_bomb.status(), StatusCode::FORBIDDEN);
        assert_eq!(r_bomb.bytes().await.unwrap(), gz_bomb_403);

        assert!(notices2.lock().unwrap().is_empty());

        // Session stays healthy and reaches upstream 200 OK!
        let r_ok = client2
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:healthyCheck")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(r_ok.status(), StatusCode::OK);
    });
}

#[test]
fn live_proxy_rotation_ignores_stale_retired_lease_403_and_latches_new_lease_cleanly() {
    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    let stale_entered = Arc::new(Notify::new());
    let release_stale = Arc::new(Notify::new());

    let gw_addr = rt.block_on({
        let stale_entered = Arc::clone(&stale_entered);
        let release_stale = Arc::clone(&release_stale);
        async move {
            let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let addr = listener.local_addr().unwrap();
            tokio::spawn(async move {
                loop {
                    let Ok((stream, _)) = listener.accept().await else {
                        break;
                    };
                    let stale_entered = Arc::clone(&stale_entered);
                    let release_stale = Arc::clone(&release_stale);
                    tokio::spawn(async move {
                        let io = TokioIo::new(stream);
                        let svc = service_fn(move |req: Request<hyper::body::Incoming>| {
                            let stale_entered = Arc::clone(&stale_entered);
                            let release_stale = Arc::clone(&release_stale);
                            async move {
                                let path = req.uri().path().to_string();
                                let _ = req.into_body().collect().await;

                                if path.ends_with("/v1internal:policyDenied") {
                                    let mut resp = Response::new(
                                        Full::new(Bytes::from_static(
                                            br#"{"code":"gateway_request_rejected"}"#,
                                        ))
                                        .map_err(|never| match never {})
                                        .boxed_unsync(),
                                    );
                                    *resp.status_mut() = StatusCode::FORBIDDEN;
                                    resp.headers_mut().insert(
                                        HeaderName::from_static(NO_RETRY_HEADER),
                                        HeaderValue::from_static("1"),
                                    );
                                    return Ok::<_, Infallible>(resp);
                                }
                                if path.ends_with("/v1internal:staleSlow") {
                                    stale_entered.notify_one();
                                    release_stale.notified().await;
                                    let mut resp = Response::new(
                                        Full::new(Bytes::from_static(
                                            br#"{"code":"gateway_grant_revoked"}"#,
                                        ))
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
                                if path.ends_with("/v1internal:rotateMe") {
                                    let mut resp = Response::new(
                                        Full::new(Bytes::from_static(
                                            br#"{"code":"lease_expired"}"#,
                                        ))
                                        .map_err(|never| match never {})
                                        .boxed_unsync(),
                                    );
                                    *resp.status_mut() = StatusCode::FORBIDDEN;
                                    resp.headers_mut().insert(
                                        HeaderName::from_static(LEASE_INVALID_HEADER),
                                        HeaderValue::from_static("1"),
                                    );
                                    return Ok::<_, Infallible>(resp);
                                }
                                if path.starts_with("/v1/agy-gateway/ls-rot-2/")
                                    && path.ends_with("/v1internal:revokeNew")
                                {
                                    let mut resp = Response::new(
                                        Full::new(Bytes::from_static(
                                            br#"{"detail":{"code":"share_revoked"}}"#,
                                        ))
                                        .map_err(|never| match never {})
                                        .boxed_unsync(),
                                    );
                                    *resp.status_mut() = StatusCode::FORBIDDEN;
                                    return Ok::<_, Infallible>(resp);
                                }
                                Ok::<_, Infallible>(Response::new(
                                    Full::new(Bytes::from(format!(r#"{{"path":"{path}"}}"#)))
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
        }
    });

    let dir = tempfile::tempdir().unwrap();
    let hb_stops = Arc::new(Mutex::new(Vec::<String>::new()));
    let notices = Arc::new(Mutex::new(Vec::<String>::new()));
    let hb_cb = Arc::clone(&hb_stops);
    let notice_cb = Arc::clone(&notices);
    let route2 = Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-rot-2")).unwrap();

    let proxy = SessionProxy::start_with_hooks(
        dir.path(),
        LeaseRoute {
            lease_id: "ls-rot-1".into(),
            route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-rot-1")).unwrap(),
            grant: "pddg_rot_1".into(),
        },
        SessionProxyHooks {
            invalidate_lease: None,
            invalidate_ended_lease: None,
            reacquire_lease: Some(Arc::new(move || {
                Some(LeaseRoute {
                    lease_id: "ls-rot-2".into(),
                    route: route2.clone(),
                    grant: "pddg_rot_2".into(),
                })
            })),
            stop_heartbeat: Some(Arc::new(move |lid| {
                hb_cb.lock().unwrap().push(lid.to_string());
            })),
            notice_sink: Some(Arc::new(move |m| {
                notice_cb.lock().unwrap().push(m.to_string());
            })),
        },
        None,
        UpstreamProxyConfig::default(),
        Arc::new(DedupeCache::new()),
    )
    .unwrap();

    let ca = reqwest::Certificate::from_pem(&std::fs::read(&proxy.ca_cert).unwrap()).unwrap();
    let client = reqwest::Client::builder()
        .no_gzip()
        .proxy(reqwest::Proxy::all(&proxy.url).unwrap())
        .add_root_certificate(ca)
        .build()
        .unwrap();

    rt.block_on(async {
        // 1. Policy denial 403 leaves ls-rot-1 healthy.
        let r_pol = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:policyDenied")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(r_pol.status(), StatusCode::FORBIDDEN);
        assert!(notices.lock().unwrap().is_empty());

        // 2. Start slow in-flight request on ls-rot-1.
        let c_stale = client.clone();
        let f_stale = tokio::spawn(async move {
            c_stale
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:staleSlow")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap()
        });
        tokio::time::timeout(Duration::from_secs(3), stale_entered.notified())
            .await
            .expect("stale request must reach upstream under ls-rot-1");

        // 3. Rotate ls-rot-1 -> ls-rot-2 via rotatable 403 (X-PDD-Lease-Invalid without X-PDD-No-Retry).
        let r_rot = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:rotateMe")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(r_rot.status(), StatusCode::FORBIDDEN);
        assert!(notices.lock().unwrap().is_empty());
        assert!(hb_stops.lock().unwrap().is_empty());

        // 4. Release stale ls-rot-1 terminal 403 AFTER rotation -> MUST NOT latch ls-rot-2!
        release_stale.notify_one();
        assert_eq!(f_stale.await.unwrap().status(), StatusCode::FORBIDDEN);
        assert!(notices.lock().unwrap().is_empty());
        assert!(hb_stops.lock().unwrap().is_empty());

        // 5. Healthy request under ls-rot-2 succeeds!
        let r_ok = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:okOnNewLease")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(r_ok.status(), StatusCode::OK);
        assert!(r_ok
            .text()
            .await
            .unwrap()
            .contains("/v1/agy-gateway/ls-rot-2/"));

        // 6. Now revoke ls-rot-2 -> latches with share_revoked and stops ls-rot-2 heartbeat!
        let r_rev = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:revokeNew")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(r_rev.status(), StatusCode::FORBIDDEN);
        assert_eq!(
            notices.lock().unwrap().as_slice(),
            &[SESSION_ENDED_STDERR_NOTICE.to_string()]
        );
        assert_eq!(
            hb_stops.lock().unwrap().as_slice(),
            &["ls-rot-2".to_string()]
        );

        let r_blocked = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:listExperiments")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(r_blocked.status(), StatusCode::FORBIDDEN);
        let body: Value = serde_json::from_str(&r_blocked.text().await.unwrap()).unwrap();
        assert_eq!(body["code"], "share_revoked");
    });
}

#[test]
fn live_proxy_late_rotatable_403_cannot_resurrect_already_ended_session() {
    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    let rotatable_entered = Arc::new(Notify::new());
    let release_rotatable = Arc::new(Notify::new());

    let gw_addr = rt.block_on({
        let rotatable_entered = Arc::clone(&rotatable_entered);
        let release_rotatable = Arc::clone(&release_rotatable);
        async move {
            let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let addr = listener.local_addr().unwrap();
            tokio::spawn(async move {
                loop {
                    let Ok((stream, _)) = listener.accept().await else {
                        break;
                    };
                    let rotatable_entered = Arc::clone(&rotatable_entered);
                    let release_rotatable = Arc::clone(&release_rotatable);
                    tokio::spawn(async move {
                        let io = TokioIo::new(stream);
                        let svc = service_fn(move |req: Request<hyper::body::Incoming>| {
                            let rotatable_entered = Arc::clone(&rotatable_entered);
                            let release_rotatable = Arc::clone(&release_rotatable);
                            async move {
                                let path = req.uri().path().to_string();
                                let _ = req.into_body().collect().await;
                                if path.ends_with("/v1internal:slowRotatable") {
                                    rotatable_entered.notify_one();
                                    release_rotatable.notified().await;
                                    let mut resp = Response::new(
                                        Full::new(Bytes::from_static(b"{}"))
                                            .map_err(|never| match never {})
                                            .boxed_unsync(),
                                    );
                                    *resp.status_mut() = StatusCode::FORBIDDEN;
                                    resp.headers_mut().insert(
                                        HeaderName::from_static(LEASE_INVALID_HEADER),
                                        HeaderValue::from_static("1"),
                                    );
                                    return Ok::<_, Infallible>(resp);
                                }
                                let mut resp = Response::new(
                                    Full::new(Bytes::from_static(
                                        br#"{"code":"gateway_grant_revoked"}"#,
                                    ))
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
                                Ok::<_, Infallible>(resp)
                            }
                        });
                        let _ = http1::Builder::new().serve_connection(io, svc).await;
                    });
                }
            });
            addr
        }
    });

    let dir = tempfile::tempdir().unwrap();
    let reacquire_calls = Arc::new(AtomicUsize::new(0));
    let invalidations = Arc::new(AtomicUsize::new(0));
    let notices = Arc::new(Mutex::new(Vec::<String>::new()));
    let r_cb = Arc::clone(&reacquire_calls);
    let i_cb = Arc::clone(&invalidations);
    let n_cb = Arc::clone(&notices);
    let route2 = Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-resurrected")).unwrap();

    let proxy = SessionProxy::start_with_hooks(
        dir.path(),
        LeaseRoute {
            lease_id: "ls-ended".into(),
            route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-ended")).unwrap(),
            grant: "pddg_ended".into(),
        },
        SessionProxyHooks {
            invalidate_lease: Some(Arc::new(move |_| {
                i_cb.fetch_add(1, Ordering::SeqCst);
            })),
            invalidate_ended_lease: None,
            reacquire_lease: Some(Arc::new(move || {
                r_cb.fetch_add(1, Ordering::SeqCst);
                Some(LeaseRoute {
                    lease_id: "ls-resurrected".into(),
                    route: route2.clone(),
                    grant: "pddg_resurrected".into(),
                })
            })),
            stop_heartbeat: None,
            notice_sink: Some(Arc::new(move |m| n_cb.lock().unwrap().push(m.to_string()))),
        },
        None,
        UpstreamProxyConfig::default(),
        Arc::new(DedupeCache::new()),
    )
    .unwrap();

    let ca = reqwest::Certificate::from_pem(&std::fs::read(&proxy.ca_cert).unwrap()).unwrap();
    let client = reqwest::Client::builder()
        .no_gzip()
        .proxy(reqwest::Proxy::all(&proxy.url).unwrap())
        .add_root_certificate(ca)
        .build()
        .unwrap();

    rt.block_on(async {
        // 1. Start in-flight rotatable 403 on ls-ended.
        let c1 = client.clone();
        let f_rot = tokio::spawn(async move {
            c1.post("https://daily-cloudcode-pa.googleapis.com/v1internal:slowRotatable")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap()
        });
        tokio::time::timeout(Duration::from_secs(3), rotatable_entered.notified())
            .await
            .expect("slowRotatable must reach upstream");

        // 2. Terminal 403 arrives and latches ls-ended first.
        let r_term = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:revokeNow")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(r_term.status(), StatusCode::FORBIDDEN);
        assert_eq!(notices.lock().unwrap().len(), 1);
        assert_eq!(invalidations.load(Ordering::SeqCst), 1);

        // 3. Release late rotatable 403 -> MUST NOT re-acquire or resurrect ended session!
        release_rotatable.notify_one();
        assert_eq!(f_rot.await.unwrap().status(), StatusCode::FORBIDDEN);
        assert_eq!(
            reacquire_calls.load(Ordering::SeqCst),
            0,
            "late rotatable 403 must never restart an already-ended session"
        );
        assert_eq!(invalidations.load(Ordering::SeqCst), 1);

        // 4. Subsequent poll stays blocked locally!
        let r_after = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:listExperiments")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(r_after.status(), StatusCode::FORBIDDEN);
        let body: Value = serde_json::from_str(&r_after.text().await.unwrap()).unwrap();
        assert_eq!(body["message"], LOCAL_ENDED_MESSAGE);
    });
}

#[test]
fn live_proxy_rotation_in_progress_evicts_cache_immediately_and_serializes_terminal_403() {
    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    let terminal_entered = Arc::new(Notify::new());
    let release_terminal = Arc::new(Notify::new());

    let gw_addr = rt.block_on({
        let terminal_entered = Arc::clone(&terminal_entered);
        let release_terminal = Arc::clone(&release_terminal);
        async move {
            let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let addr = listener.local_addr().unwrap();
            tokio::spawn(async move {
                loop {
                    let Ok((stream, _)) = listener.accept().await else {
                        break;
                    };
                    let terminal_entered = Arc::clone(&terminal_entered);
                    let release_terminal = Arc::clone(&release_terminal);
                    tokio::spawn(async move {
                        let io = TokioIo::new(stream);
                        let svc = service_fn(move |req: Request<hyper::body::Incoming>| {
                            let terminal_entered = Arc::clone(&terminal_entered);
                            let release_terminal = Arc::clone(&release_terminal);
                            async move {
                                let path = req.uri().path().to_string();
                                let _ = req.into_body().collect().await;
                                if path.ends_with("/v1alpha:fetchConfig") {
                                    return Ok::<_, Infallible>(Response::new(
                                        Full::new(Bytes::from_static(br#"{"cfg":1}"#))
                                            .map_err(|never| match never {})
                                            .boxed_unsync(),
                                    ));
                                }
                                if path.ends_with("/v1internal:startRotate") {
                                    let mut resp = Response::new(
                                        Full::new(Bytes::from_static(b"{}"))
                                            .map_err(|never| match never {})
                                            .boxed_unsync(),
                                    );
                                    *resp.status_mut() = StatusCode::FORBIDDEN;
                                    resp.headers_mut().insert(
                                        HeaderName::from_static(LEASE_INVALID_HEADER),
                                        HeaderValue::from_static("1"),
                                    );
                                    return Ok::<_, Infallible>(resp);
                                }
                                if path.ends_with("/v1internal:racingTerminal") {
                                    terminal_entered.notify_one();
                                    release_terminal.notified().await;
                                    let mut resp = Response::new(
                                        Full::new(Bytes::from_static(
                                            br#"{"code":"gateway_grant_revoked"}"#,
                                        ))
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
                                Ok::<_, Infallible>(Response::new(
                                    Full::new(Bytes::from(format!(r#"{{"path":"{path}"}}"#)))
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
        }
    });

    let dir = tempfile::tempdir().unwrap();
    let dedupe = Arc::new(DedupeCache::new());
    let (reacq_started_tx, reacq_started_rx) = std::sync::mpsc::channel::<()>();
    let (reacq_release_tx, reacq_release_rx) = std::sync::mpsc::channel::<()>();
    let reacq_started_tx = Arc::new(Mutex::new(Some(reacq_started_tx)));
    let reacq_release_rx = Arc::new(Mutex::new(reacq_release_rx));
    let invalidated = Arc::new(Mutex::new(Vec::<String>::new()));
    let notices = Arc::new(Mutex::new(Vec::<String>::new()));
    let hb_stops = Arc::new(Mutex::new(Vec::<String>::new()));

    let inv_cb = Arc::clone(&invalidated);
    let n_cb = Arc::clone(&notices);
    let hb_cb = Arc::clone(&hb_stops);
    let route2 = Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-rot-new")).unwrap();

    let proxy = SessionProxy::start_with_hooks(
        dir.path(),
        LeaseRoute {
            lease_id: "ls-rot-old".into(),
            route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-rot-old")).unwrap(),
            grant: "pddg_old".into(),
        },
        SessionProxyHooks {
            invalidate_lease: Some(Arc::new(move |lid: &str| {
                inv_cb.lock().unwrap().push(lid.to_string());
            })),
            invalidate_ended_lease: None,
            reacquire_lease: Some(Arc::new(move || {
                if let Some(tx) = reacq_started_tx.lock().unwrap().take() {
                    let _ = tx.send(());
                }
                let _ = reacq_release_rx
                    .lock()
                    .unwrap()
                    .recv_timeout(Duration::from_secs(5));
                Some(LeaseRoute {
                    lease_id: "ls-rot-new".into(),
                    route: route2.clone(),
                    grant: "pddg_new".into(),
                })
            })),
            stop_heartbeat: Some(Arc::new(move |lid| {
                hb_cb.lock().unwrap().push(lid.to_string());
            })),
            notice_sink: Some(Arc::new(move |m| n_cb.lock().unwrap().push(m.to_string()))),
        },
        None,
        UpstreamProxyConfig::default(),
        Arc::clone(&dedupe),
    )
    .unwrap();

    let ca = reqwest::Certificate::from_pem(&std::fs::read(&proxy.ca_cert).unwrap()).unwrap();
    let client = reqwest::Client::builder()
        .no_gzip()
        .proxy(reqwest::Proxy::all(&proxy.url).unwrap())
        .add_root_certificate(ca)
        .build()
        .unwrap();

    rt.block_on(async {
        // 1. Prepopulate cache under ls-rot-old.
        let cfg = client
            .get("https://aicode.googleapis.com/v1alpha:fetchConfig")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .send()
            .await
            .unwrap();
        assert_eq!(cfg.status(), StatusCode::OK);
        let _ = cfg.bytes().await.unwrap();
        assert_eq!(dedupe.entry_count(), 1);

        // 2. Start in-flight terminal 403 on ls-rot-old and hold it at the gateway.
        let c_term = client.clone();
        let f_term = tokio::spawn(async move {
            c_term
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:racingTerminal")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap()
        });
        tokio::time::timeout(Duration::from_secs(3), terminal_entered.notified())
            .await
            .expect("racingTerminal must enter under ls-rot-old");

        // 3. Trigger rotatable 403 -> pauses INSIDE reacquire_lease!
        let c_rot = client.clone();
        let f_rot = tokio::spawn(async move {
            c_rot
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:startRotate")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap()
        });
        tokio::task::spawn_blocking(move || {
            reacq_started_rx
                .recv_timeout(Duration::from_secs(3))
                .expect("reacquire must start");
        })
        .await
        .unwrap();

        // Cache must ALREADY be evicted while reacquire is still running (zero stale cache window)!
        assert_eq!(
            dedupe.entry_count(),
            0,
            "rotatable 403 must evict cached entries before awaiting reacquire"
        );

        // 4. Release the racing terminal 403 WHILE reacquire is still in progress!
        // Serialization under reacquire_lock must force it to wait for ls-rot-new to publish.
        release_terminal.notify_one();
        tokio::time::sleep(Duration::from_millis(40)).await;
        assert!(
            notices.lock().unwrap().is_empty(),
            "terminal 403 must not emit a misleading notice while rotation is in progress"
        );

        // 5. Complete reacquire -> ls-rot-new becomes active; stale ls-rot-old 403 is ignored!
        let _ = reacq_release_tx.send(());
        let (r_rot, r_term) = tokio::join!(f_rot, f_term);
        assert_eq!(r_rot.unwrap().status(), StatusCode::FORBIDDEN);
        assert_eq!(r_term.unwrap().status(), StatusCode::FORBIDDEN);
        assert!(notices.lock().unwrap().is_empty());
        assert!(hb_stops.lock().unwrap().is_empty());
        assert_eq!(
            invalidated.lock().unwrap().as_slice(),
            &["ls-rot-old".to_string()],
            "only the failed old lease may be passed to the invalidator"
        );

        // 6. Follow-up request runs cleanly on ls-rot-new!
        let r_ok = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:checkNew")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(r_ok.status(), StatusCode::OK);
        assert!(r_ok
            .text()
            .await
            .unwrap()
            .contains("/v1/agy-gateway/ls-rot-new/"));
    });
}

#[test]
fn live_proxy_slow_chunked_403_body_times_out_peek_latches_and_streams_without_stalling() {
    use http_body_util::StreamBody;
    use hyper::body::Frame;

    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    let release_tail = Arc::new(Notify::new());
    let gw_hits = Arc::new(AtomicUsize::new(0));

    let gw_addr = rt.block_on({
        let release_tail = Arc::clone(&release_tail);
        let gw_hits = Arc::clone(&gw_hits);
        async move {
            let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let addr = listener.local_addr().unwrap();
            tokio::spawn(async move {
                loop {
                    let Ok((stream, _)) = listener.accept().await else {
                        break;
                    };
                    let release_tail = Arc::clone(&release_tail);
                    let gw_hits = Arc::clone(&gw_hits);
                    tokio::spawn(async move {
                        let io = TokioIo::new(stream);
                        let svc = service_fn(move |req: Request<hyper::body::Incoming>| {
                            let release_tail = Arc::clone(&release_tail);
                            let gw_hits = Arc::clone(&gw_hits);
                            async move {
                                let _ = req.into_body().collect().await;
                                gw_hits.fetch_add(1, Ordering::SeqCst);
                                let tail_notify = Arc::clone(&release_tail);
                                let body_stream = futures_util::stream::unfold(0u8, move |step| {
                                    let tail_notify = Arc::clone(&tail_notify);
                                    async move {
                                        match step {
                                            0 => Some((
                                                Ok::<Frame<Bytes>, Infallible>(Frame::data(
                                                    Bytes::from_static(br#"{"partial":"#),
                                                )),
                                                1,
                                            )),
                                            1 => {
                                                tail_notify.notified().await;
                                                Some((
                                                    Ok::<Frame<Bytes>, Infallible>(Frame::data(
                                                        Bytes::from_static(b"true}"),
                                                    )),
                                                    2,
                                                ))
                                            }
                                            _ => None,
                                        }
                                    }
                                });
                                let mut resp =
                                    Response::new(StreamBody::new(body_stream).boxed_unsync());
                                *resp.status_mut() = StatusCode::FORBIDDEN;
                                resp.headers_mut().insert(
                                    HeaderName::from_static(LEASE_INVALID_HEADER),
                                    HeaderValue::from_static("1"),
                                );
                                resp.headers_mut().insert(
                                    HeaderName::from_static(NO_RETRY_HEADER),
                                    HeaderValue::from_static("1"),
                                );
                                Ok::<_, Infallible>(resp)
                            }
                        });
                        let _ = http1::Builder::new().serve_connection(io, svc).await;
                    });
                }
            });
            addr
        }
    });

    let dir = tempfile::tempdir().unwrap();
    let notices = Arc::new(Mutex::new(Vec::<String>::new()));
    let hb_stops = Arc::new(Mutex::new(Vec::<String>::new()));
    let n_cb = Arc::clone(&notices);
    let hb_cb = Arc::clone(&hb_stops);

    let proxy = SessionProxy::start_with_hooks(
        dir.path(),
        LeaseRoute {
            lease_id: "ls-slow".into(),
            route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-slow")).unwrap(),
            grant: "pddg_slow".into(),
        },
        SessionProxyHooks {
            stop_heartbeat: Some(Arc::new(move |lid| {
                hb_cb.lock().unwrap().push(lid.to_string());
            })),
            notice_sink: Some(Arc::new(move |m| n_cb.lock().unwrap().push(m.to_string()))),
            ..Default::default()
        },
        None,
        UpstreamProxyConfig::default(),
        Arc::new(DedupeCache::new()),
    )
    .unwrap();

    let ca = reqwest::Certificate::from_pem(&std::fs::read(&proxy.ca_cert).unwrap()).unwrap();
    let client = reqwest::Client::builder()
        .no_gzip()
        .proxy(reqwest::Proxy::all(&proxy.url).unwrap())
        .add_root_certificate(ca)
        .build()
        .unwrap();

    rt.block_on(async {
        let start = std::time::Instant::now();
        // Headers MUST return promptly after the bounded peek timeout (~500ms) even while tail stays open!
        let resp = tokio::time::timeout(
            Duration::from_secs(2),
            client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:slowChunked")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send(),
        )
        .await
        .expect("slow chunked 403 must not stall forwarding")
        .unwrap();
        assert_eq!(resp.status(), StatusCode::FORBIDDEN);
        assert!(start.elapsed() < Duration::from_secs(2));
        // Terminal headers must ALREADY have latched and stopped heartbeats!
        assert_eq!(
            notices.lock().unwrap().as_slice(),
            &[SESSION_ENDED_STDERR_NOTICE.to_string()]
        );
        assert_eq!(
            hb_stops.lock().unwrap().as_slice(),
            &["ls-slow".to_string()]
        );

        // Follow-up poll is ALREADY answered locally with zero extra upstream hit!
        let follow = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:listExperiments")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(follow.status(), StatusCode::FORBIDDEN);
        assert_eq!(gw_hits.load(Ordering::SeqCst), 1);

        // Release tail chunk -> client still receives the complete untouched original body!
        release_tail.notify_one();
        let body = resp.text().await.unwrap();
        assert_eq!(body, r#"{"partial":true}"#);
    });
}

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
                } else {
                    // Positive half of Invariant 1: definitive active-lease gateway 403 ALWAYS ends
                    // the session and latches with a single notice when not already latched for lid.
                    assert!(out.session_ended);
                    assert!(state.ended);
                    assert_eq!(state.ended_lease_id.as_deref(), lid_norm);
                    let was_already_latched_for_lid =
                        prev_ended && prev_ended_lease.as_deref() == lid_norm;
                    assert_eq!(out.latched_now, !was_already_latched_for_lid);
                    assert_eq!(out.emit_stderr_notice, !was_already_latched_for_lid);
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
                            } else if path.ends_with("/v1internal:streamGenerateContent") {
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
                true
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
        // Wait deterministically for the waiter to register in singleflight before releasing
        // upstream barriers so the singleflight fallback path is guaranteed to execute.
        let waiter_deadline = std::time::Instant::now() + Duration::from_secs(3);
        while dedupe.singleflight_waiter_count() < 1 {
            assert!(
                std::time::Instant::now() < waiter_deadline,
                "singleflight waiter must register before releasing upstream barriers"
            );
            tokio::time::sleep(Duration::from_millis(2)).await;
        }
        let f_stream = tokio::spawn(async move {
            c3.post("https://daily-cloudcode-pa.googleapis.com/v1internal:streamGenerateContent")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap()
        });
        tokio::time::timeout(Duration::from_secs(3), stream_entered.notified())
            .await
            .expect("non-allowlisted streamGenerateContent must reach upstream concurrently via streaming adapter");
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

        // Clearcut telemetry stub (200 OK per #4393) and direct passthrough MUST stay unblocked!
        let tel = client
            .post("https://play.googleapis.com/log")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(tel.status(), StatusCode::OK);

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
                true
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
                true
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

#[test]
fn live_proxy_slow_body_only_403_revocation_completing_after_peek_timeout_latches_at_eof() {
    use http_body_util::StreamBody;
    use hyper::body::Frame;

    // Subcase A: Plaintext slow body-only 403 (NO X-PDD-Lease-Invalid, NO X-PDD-No-Retry)
    // completing AFTER the 500ms peek timeout must stream without stalling AND still latch at EOF.
    {
        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap();

        let gw_hits = Arc::new(AtomicUsize::new(0));
        let release_tail = Arc::new(Notify::new());
        let gw_addr = rt.block_on({
            let gw_hits = Arc::clone(&gw_hits);
            let release_tail = Arc::clone(&release_tail);
            async move {
                let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
                let addr = listener.local_addr().unwrap();
                tokio::spawn(async move {
                    loop {
                        let Ok((socket, _)) = listener.accept().await else {
                            break;
                        };
                        let gw_hits = Arc::clone(&gw_hits);
                        let release_tail = Arc::clone(&release_tail);
                        tokio::spawn(async move {
                            let io = TokioIo::new(socket);
                            let svc = service_fn(move |_req: Request<hyper::body::Incoming>| {
                                let gw_hits = Arc::clone(&gw_hits);
                                let release_tail = Arc::clone(&release_tail);
                                async move {
                                    gw_hits.fetch_add(1, Ordering::SeqCst);
                                    let body_stream = futures_util::stream::unfold(
                                        (0u8, release_tail),
                                        |(step, rel)| async move {
                                            match step {
                                                0 => Some((
                                                    Ok::<_, Infallible>(Frame::data(
                                                        Bytes::from_static(br#"{"code":"lease_"#),
                                                    )),
                                                    (1, rel),
                                                )),
                                                1 => {
                                                    rel.notified().await;
                                                    Some((
                                                        Ok::<_, Infallible>(Frame::data(
                                                            Bytes::from_static(br#"revoked"}"#),
                                                        )),
                                                        (2, rel),
                                                    ))
                                                }
                                                _ => None,
                                            }
                                        },
                                    );
                                    let mut resp =
                                        Response::new(StreamBody::new(body_stream).boxed_unsync());
                                    *resp.status_mut() = StatusCode::FORBIDDEN;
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
        let invalidated = Arc::new(Mutex::new(Vec::<String>::new()));
        let n_cb = Arc::clone(&notices);
        let hb_cb = Arc::clone(&hb_stops);
        let inv_cb = Arc::clone(&invalidated);
        let dedupe = Arc::new(DedupeCache::new());

        let proxy = SessionProxy::start_with_hooks(
            dir.path(),
            LeaseRoute {
                lease_id: "ls-slow-body".into(),
                route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-slow-body"))
                    .unwrap(),
                grant: "pddg_slow_body".into(),
            },
            SessionProxyHooks {
                invalidate_ended_lease: Some(Arc::new(move |lid| {
                    inv_cb.lock().unwrap().push(lid.to_string());
                    true
                })),
                stop_heartbeat: Some(Arc::new(move |lid| {
                    hb_cb.lock().unwrap().push(lid.to_string());
                })),
                notice_sink: Some(Arc::new(move |m| n_cb.lock().unwrap().push(m.to_string()))),
                ..Default::default()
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
            let start = std::time::Instant::now();
            // Headers arrive promptly once the 500ms peek deadline expires even while tail stays held!
            let resp = tokio::time::timeout(
                Duration::from_secs(2),
                client
                    .post("https://daily-cloudcode-pa.googleapis.com/v1internal:slowBodyOnly")
                    .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                    .body("{}")
                    .send(),
            )
            .await
            .expect("slow body-only 403 must not stall forwarding")
            .unwrap();
            assert_eq!(resp.status(), StatusCode::FORBIDDEN);
            assert!(start.elapsed() < Duration::from_secs(2));
            // Not yet latched while second half of the body has not arrived.
            assert!(notices.lock().unwrap().is_empty());

            // Release tail chunk -> EOF must commit the latch BEFORE signaling EOF to client!
            release_tail.notify_one();
            let body = resp.text().await.unwrap();
            assert_eq!(body, r#"{"code":"lease_revoked"}"#);

            assert_eq!(
                notices.lock().unwrap().as_slice(),
                &[SESSION_ENDED_STDERR_NOTICE.to_string()]
            );
            assert_eq!(
                hb_stops.lock().unwrap().as_slice(),
                &["ls-slow-body".to_string()]
            );
            assert_eq!(
                invalidated.lock().unwrap().as_slice(),
                &["ls-slow-body".to_string()]
            );

            // Immediate follow-up poll MUST be answered locally with lease_revoked and ZERO upstream hits!
            let follow = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:listExperiments")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap();
            assert_eq!(follow.status(), StatusCode::FORBIDDEN);
            let follow_json: Value = follow.json().await.unwrap();
            assert_eq!(follow_json["code"], "lease_revoked");
            assert_eq!(gw_hits.load(Ordering::SeqCst), 1);
        });
    }

    // Subcase B: Gzipped slow body-only 403 completing after 500ms latches at EOF with untouched wire bytes.
    {
        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap();

        let gw_hits = Arc::new(AtomicUsize::new(0));
        let release_tail = Arc::new(Notify::new());
        let gz_payload = gzip_bytes(br#"{"detail":{"error":"gateway_grant_expired"}}"#);
        let split_at = gz_payload.len() / 2;
        let part1 = Bytes::copy_from_slice(&gz_payload[..split_at]);
        let part2 = Bytes::copy_from_slice(&gz_payload[split_at..]);

        let gw_addr = rt.block_on({
            let gw_hits = Arc::clone(&gw_hits);
            let release_tail = Arc::clone(&release_tail);
            let part1 = part1.clone();
            let part2 = part2.clone();
            async move {
                let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
                let addr = listener.local_addr().unwrap();
                tokio::spawn(async move {
                    loop {
                        let Ok((socket, _)) = listener.accept().await else {
                            break;
                        };
                        let gw_hits = Arc::clone(&gw_hits);
                        let release_tail = Arc::clone(&release_tail);
                        let part1 = part1.clone();
                        let part2 = part2.clone();
                        tokio::spawn(async move {
                            let io = TokioIo::new(socket);
                            let svc = service_fn(move |_req: Request<hyper::body::Incoming>| {
                                let gw_hits = Arc::clone(&gw_hits);
                                let release_tail = Arc::clone(&release_tail);
                                let part1 = part1.clone();
                                let part2 = part2.clone();
                                async move {
                                    gw_hits.fetch_add(1, Ordering::SeqCst);
                                    let body_stream = futures_util::stream::unfold(
                                        (0u8, release_tail, part1, part2),
                                        |(step, rel, p1, p2)| async move {
                                            match step {
                                                0 => Some((
                                                    Ok::<_, Infallible>(Frame::data(p1.clone())),
                                                    (1, rel, p1, p2),
                                                )),
                                                1 => {
                                                    rel.notified().await;
                                                    Some((
                                                        Ok::<_, Infallible>(Frame::data(
                                                            p2.clone(),
                                                        )),
                                                        (2, rel, p1, p2),
                                                    ))
                                                }
                                                _ => None,
                                            }
                                        },
                                    );
                                    let mut resp =
                                        Response::new(StreamBody::new(body_stream).boxed_unsync());
                                    *resp.status_mut() = StatusCode::FORBIDDEN;
                                    resp.headers_mut()
                                        .insert(CONTENT_ENCODING, HeaderValue::from_static("gzip"));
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
        let n_cb = Arc::clone(&notices);

        let proxy = SessionProxy::start_with_hooks(
            dir.path(),
            LeaseRoute {
                lease_id: "ls-slow-gz".into(),
                route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-slow-gz")).unwrap(),
                grant: "pddg_slow_gz".into(),
            },
            SessionProxyHooks {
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
            let resp = tokio::time::timeout(
                Duration::from_secs(2),
                client
                    .post("https://daily-cloudcode-pa.googleapis.com/v1internal:slowGzipBody")
                    .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                    .header(ACCEPT_ENCODING, "gzip")
                    .body("{}")
                    .send(),
            )
            .await
            .unwrap()
            .unwrap();
            assert_eq!(resp.status(), StatusCode::FORBIDDEN);
            assert_eq!(
                resp.headers()
                    .get(CONTENT_ENCODING)
                    .and_then(|v| v.to_str().ok()),
                Some("gzip")
            );
            release_tail.notify_one();
            let raw = resp.bytes().await.unwrap();
            assert_eq!(raw.as_ref(), gz_payload.as_slice());

            assert_eq!(
                notices.lock().unwrap().as_slice(),
                &[SESSION_ENDED_STDERR_NOTICE.to_string()]
            );
            let follow = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:listExperiments")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap();
            assert_eq!(follow.status(), StatusCode::FORBIDDEN);
            assert_eq!(
                follow.json::<Value>().await.unwrap()["code"],
                "gateway_grant_expired"
            );
            assert_eq!(gw_hits.load(Ordering::SeqCst), 1);
        });
    }

    // Subcase C: Slow body-only 403 that overflows >16384 bytes after 500ms does NOT latch,
    // and slow body-only 403 that resets mid-stream after 500ms does NOT latch.
    {
        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap();

        let gw_hits = Arc::new(AtomicUsize::new(0));
        let release_tail = Arc::new(Notify::new());
        let gw_addr = rt.block_on({
            let gw_hits = Arc::clone(&gw_hits);
            let release_tail = Arc::clone(&release_tail);
            async move {
                let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
                let addr = listener.local_addr().unwrap();
                tokio::spawn(async move {
                    loop {
                        let Ok((socket, _)) = listener.accept().await else {
                            break;
                        };
                        let gw_hits = Arc::clone(&gw_hits);
                        let release_tail = Arc::clone(&release_tail);
                        tokio::spawn(async move {
                            let io = TokioIo::new(socket);
                            let svc = service_fn(move |req: Request<hyper::body::Incoming>| {
                                let gw_hits = Arc::clone(&gw_hits);
                                let release_tail = Arc::clone(&release_tail);
                                async move {
                                    gw_hits.fetch_add(1, Ordering::SeqCst);
                                    let path = req.uri().path().to_string();
                                    if path.contains("slowOversized") {
                                        let p1 = Bytes::from(format!(
                                            "{{\"code\":\"lease_revoked\",\"pad\":\"{}",
                                            "x".repeat(8_192)
                                        ));
                                        let p2 = Bytes::from(format!("{}\"}}", "y".repeat(9_000)));
                                        let body_stream = futures_util::stream::unfold(
                                            (0u8, release_tail, p1, p2),
                                            |(step, rel, p1, p2)| async move {
                                                match step {
                                                    0 => Some((
                                                        Ok::<_, std::io::Error>(Frame::data(
                                                            p1.clone(),
                                                        )),
                                                        (1, rel, p1, p2),
                                                    )),
                                                    1 => {
                                                        rel.notified().await;
                                                        Some((
                                                            Ok::<_, std::io::Error>(Frame::data(
                                                                p2.clone(),
                                                            )),
                                                            (2, rel, p1, p2),
                                                        ))
                                                    }
                                                    _ => None,
                                                }
                                            },
                                        );
                                        let mut resp = Response::new(
                                            StreamBody::new(body_stream).boxed_unsync(),
                                        );
                                        *resp.status_mut() = StatusCode::FORBIDDEN;
                                        return Ok::<_, Infallible>(resp);
                                    }
                                    if path.contains("slowAbort") {
                                        let body_stream = futures_util::stream::unfold(
                                            (0u8, release_tail),
                                            |(step, rel)| async move {
                                                match step {
                                                    0 => Some((
                                                        Ok::<_, std::io::Error>(Frame::data(
                                                            Bytes::from_static(
                                                                br#"{"code":"lease_revoked"}"#,
                                                            ),
                                                        )),
                                                        (1, rel),
                                                    )),
                                                    1 => {
                                                        rel.notified().await;
                                                        Some((
                                                            Err(std::io::Error::new(
                                                                std::io::ErrorKind::ConnectionReset,
                                                                "simulated mid-stream reset",
                                                            )),
                                                            (2, rel),
                                                        ))
                                                    }
                                                    _ => None,
                                                }
                                            },
                                        );
                                        let mut resp = Response::new(
                                            StreamBody::new(body_stream).boxed_unsync(),
                                        );
                                        *resp.status_mut() = StatusCode::FORBIDDEN;
                                        return Ok::<_, Infallible>(resp);
                                    }
                                    let resp = Response::new(
                                        Full::new(Bytes::from_static(br#"{"ok":true}"#))
                                            .map_err(|never| match never {})
                                            .boxed_unsync(),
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
        let n_cb = Arc::clone(&notices);
        let proxy = SessionProxy::start_with_hooks(
            dir.path(),
            LeaseRoute {
                lease_id: "ls-slow-neg".into(),
                route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-slow-neg")).unwrap(),
                grant: "pddg_slow_neg".into(),
            },
            SessionProxyHooks {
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
            // 1. Slow oversized >16 KiB body-only 403 must NOT latch.
            let resp = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:slowOversized")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap();
            assert_eq!(resp.status(), StatusCode::FORBIDDEN);
            release_tail.notify_one();
            let body = resp.bytes().await.unwrap();
            assert!(body.len() > MAX_ERROR_BODY_BYTES);
            assert!(notices.lock().unwrap().is_empty());

            // 2. Slow mid-stream aborted 403 must NOT latch.
            let resp_abort = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:slowAbort")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap();
            assert_eq!(resp_abort.status(), StatusCode::FORBIDDEN);
            release_tail.notify_one();
            assert!(resp_abort.bytes().await.is_err());
            assert!(notices.lock().unwrap().is_empty());

            // 3. Session remains healthy and forwards upstream!
            let healthy = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:healthy")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap();
            assert_eq!(healthy.status(), StatusCode::OK);
            assert_eq!(gw_hits.load(Ordering::SeqCst), 3);
        });
    }
}

#[test]
fn live_proxy_terminal_header_403_evicts_cache_immediately_during_body_peek() {
    use http_body_util::StreamBody;
    use hyper::body::Frame;

    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    let body_peek_started = Arc::new(Notify::new());
    let release_body = Arc::new(Notify::new());
    let fetch_hits = Arc::new(AtomicUsize::new(0));
    let gw_addr = rt.block_on({
        let body_peek_started = Arc::clone(&body_peek_started);
        let release_body = Arc::clone(&release_body);
        let fetch_hits = Arc::clone(&fetch_hits);
        async move {
            let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let addr = listener.local_addr().unwrap();
            tokio::spawn(async move {
                loop {
                    let Ok((socket, _)) = listener.accept().await else {
                        break;
                    };
                    let body_peek_started = Arc::clone(&body_peek_started);
                    let release_body = Arc::clone(&release_body);
                    let fetch_hits = Arc::clone(&fetch_hits);
                    tokio::spawn(async move {
                        let io = TokioIo::new(socket);
                        let svc = service_fn(move |req: Request<hyper::body::Incoming>| {
                            let body_peek_started = Arc::clone(&body_peek_started);
                            let release_body = Arc::clone(&release_body);
                            let fetch_hits = Arc::clone(&fetch_hits);
                            async move {
                                let path = req.uri().path().to_string();
                                if path.contains("fetchConfig") {
                                    fetch_hits.fetch_add(1, Ordering::SeqCst);
                                    let resp = Response::new(
                                        Full::new(Bytes::from_static(br#"{"cfg":"v1"}"#))
                                            .map_err(|never| match never {})
                                            .boxed_unsync(),
                                    );
                                    return Ok::<_, Infallible>(resp);
                                }
                                let body_stream = futures_util::stream::unfold(
                                    (0u8, body_peek_started, release_body),
                                    |(step, started, rel)| async move {
                                        match step {
                                            0 => {
                                                started.notify_one();
                                                Some((
                                                    Ok::<_, Infallible>(Frame::data(
                                                        Bytes::from_static(br#"{"code":"#),
                                                    )),
                                                    (1, started, rel),
                                                ))
                                            }
                                            1 => {
                                                rel.notified().await;
                                                Some((
                                                    Ok::<_, Infallible>(Frame::data(
                                                        Bytes::from_static(
                                                            br#""gateway_grant_revoked"}"#,
                                                        ),
                                                    )),
                                                    (2, started, rel),
                                                ))
                                            }
                                            _ => None,
                                        }
                                    },
                                );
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
    let dedupe = Arc::new(DedupeCache::new());
    let notices = Arc::new(Mutex::new(Vec::<String>::new()));
    let n_cb = Arc::clone(&notices);

    let proxy = SessionProxy::start_with_hooks(
        dir.path(),
        LeaseRoute {
            lease_id: "ls-term-evict".into(),
            route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-term-evict")).unwrap(),
            grant: "pddg_term_evict".into(),
        },
        SessionProxyHooks {
            notice_sink: Some(Arc::new(move |m| n_cb.lock().unwrap().push(m.to_string()))),
            ..Default::default()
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
        // 1. Prepopulate cache.
        let cfg = client
            .get("https://aicode.googleapis.com/v1alpha:fetchConfig")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .send()
            .await
            .unwrap();
        assert_eq!(cfg.status(), StatusCode::OK);
        let _ = cfg.bytes().await.unwrap();
        assert_eq!(dedupe.entry_count(), 1);
        assert_eq!(fetch_hits.load(Ordering::SeqCst), 1);

        // 2. Start terminal-header 403 whose body stalls inside the 500ms peek.
        let c_term = client.clone();
        let f_term = tokio::spawn(async move {
            c_term
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:slowTerminal")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap()
        });
        tokio::time::timeout(Duration::from_secs(2), body_peek_started.notified())
            .await
            .expect("terminal 403 headers must be received");

        // 3. Cache MUST already be evicted WHILE the body peek is still paused (before 500ms)!
        let deadline = tokio::time::Instant::now() + Duration::from_millis(250);
        while dedupe.entry_count() != 0 && tokio::time::Instant::now() < deadline {
            tokio::time::sleep(Duration::from_millis(5)).await;
        }
        assert_eq!(
            dedupe.entry_count(),
            0,
            "terminal header pair (X-PDD-Lease-Invalid + X-PDD-No-Retry) must evict cached entries immediately before body peek finishes"
        );

        // 4. Finish body peek -> latch commits cleanly.
        release_body.notify_one();
        let r_term = f_term.await.unwrap();
        assert_eq!(r_term.status(), StatusCode::FORBIDDEN);
        let _ = r_term.bytes().await.unwrap();
        assert_eq!(
            notices.lock().unwrap().as_slice(),
            &[SESSION_ENDED_STDERR_NOTICE.to_string()]
        );
    });
}

#[test]
fn live_proxy_rotatable_403_evicts_cache_after_intervening_mutation_repopulates_same_lease() {
    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    let req_a_entered = Arc::new(Notify::new());
    let release_req_a = Arc::new(Notify::new());
    let gw_addr = rt.block_on({
        let req_a_entered = Arc::clone(&req_a_entered);
        let release_req_a = Arc::clone(&release_req_a);
        async move {
            let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let addr = listener.local_addr().unwrap();
            tokio::spawn(async move {
                loop {
                    let Ok((socket, _)) = listener.accept().await else {
                        break;
                    };
                    let req_a_entered = Arc::clone(&req_a_entered);
                    let release_req_a = Arc::clone(&release_req_a);
                    tokio::spawn(async move {
                        let io = TokioIo::new(socket);
                        let svc = service_fn(move |req: Request<hyper::body::Incoming>| {
                            let req_a_entered = Arc::clone(&req_a_entered);
                            let release_req_a = Arc::clone(&release_req_a);
                            async move {
                                let path = req.uri().path().to_string();
                                if path.contains("slowRotatable") {
                                    req_a_entered.notify_one();
                                    release_req_a.notified().await;
                                    let mut resp = Response::new(
                                        Full::new(Bytes::from_static(br#"{"error":"rotate"}"#))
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
                                let resp = Response::new(
                                    Full::new(Bytes::from(format!(r#"{{"path":"{path}"}}"#)))
                                        .map_err(|never| match never {})
                                        .boxed_unsync(),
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

    let (reacq_started_tx, reacq_started_rx) = std::sync::mpsc::channel::<()>();
    let (reacq_release_tx, reacq_release_rx) = std::sync::mpsc::channel::<()>();
    let reacq_release_rx = Arc::new(Mutex::new(reacq_release_rx));
    let dedupe = Arc::new(DedupeCache::new());
    let dir = tempfile::tempdir().unwrap();

    let proxy = SessionProxy::start_with_hooks(
        dir.path(),
        LeaseRoute {
            lease_id: "ls-mut-evict".into(),
            route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-mut-evict")).unwrap(),
            grant: "pddg_mut_old".into(),
        },
        SessionProxyHooks {
            reacquire_lease: Some(Arc::new(move || {
                let _ = reacq_started_tx.send(());
                let _ = reacq_release_rx
                    .lock()
                    .unwrap()
                    .recv_timeout(Duration::from_secs(5));
                Some(LeaseRoute {
                    lease_id: "ls-mut-new".into(),
                    route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-mut-new"))
                        .unwrap(),
                    grant: "pddg_mut_new".into(),
                })
            })),
            ..Default::default()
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
        let initial_gen = dedupe.generation();

        // 1. Start Request A at `initial_gen` and hold it upstream.
        let c_a = client.clone();
        let f_a = tokio::spawn(async move {
            c_a.post("https://daily-cloudcode-pa.googleapis.com/v1internal:slowRotatable")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap()
        });
        tokio::time::timeout(Duration::from_secs(2), req_a_entered.notified())
            .await
            .unwrap();

        // 2. Intervening mutation advances dedupe.generation while SAME lease stays active!
        let mut_resp = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:onboardUser")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(mut_resp.status(), StatusCode::OK);
        let _ = mut_resp.bytes().await.unwrap();
        assert!(dedupe.generation() > initial_gen);

        // 3. Repopulate cache under the SAME lease at the newer generation!
        let cfg = client
            .get("https://aicode.googleapis.com/v1alpha:fetchConfig")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .send()
            .await
            .unwrap();
        assert_eq!(cfg.status(), StatusCode::OK);
        let _ = cfg.bytes().await.unwrap();
        assert_eq!(dedupe.entry_count(), 1);

        // 4. Release Request A -> rotatable 403 pauses inside reacquire_lease.
        release_req_a.notify_one();
        tokio::task::spawn_blocking(move || {
            reacq_started_rx
                .recv_timeout(Duration::from_secs(3))
                .expect("reacquire must start");
        })
        .await
        .unwrap();

        // Cache MUST be evicted immediately even though generation advanced past start_generation!
        assert_eq!(
            dedupe.entry_count(),
            0,
            "rotatable 403 must evict repopulated cache on the same active lease despite intervening generation bump"
        );

        let _ = reacq_release_tx.send(());
        assert_eq!(f_a.await.unwrap().status(), StatusCode::FORBIDDEN);
        let check_new = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:afterRotate")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert!(check_new
            .text()
            .await
            .unwrap()
            .contains("/v1/agy-gateway/ls-mut-new/"));
    });
}

#[test]
fn live_proxy_cancelled_rotatable_request_still_publishes_new_lease_and_blocks_stale_latch() {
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
                    let Ok((socket, _)) = listener.accept().await else {
                        break;
                    };
                    let terminal_entered = Arc::clone(&terminal_entered);
                    let release_terminal = Arc::clone(&release_terminal);
                    tokio::spawn(async move {
                        let io = TokioIo::new(socket);
                        let svc = service_fn(move |req: Request<hyper::body::Incoming>| {
                            let terminal_entered = Arc::clone(&terminal_entered);
                            let release_terminal = Arc::clone(&release_terminal);
                            async move {
                                let path = req.uri().path().to_string();
                                if path.contains("racingTerminal") {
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
                                if path.contains("startRotate") {
                                    let mut resp = Response::new(
                                        Full::new(Bytes::from_static(br#"{"error":"rotate"}"#))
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
                                if path.contains("endNewLease") {
                                    let mut resp = Response::new(
                                        Full::new(Bytes::from_static(
                                            br#"{"code":"lease_revoked"}"#,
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
                                let resp = Response::new(
                                    Full::new(Bytes::from(format!(r#"{{"path":"{path}"}}"#)))
                                        .map_err(|never| match never {})
                                        .boxed_unsync(),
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

    let (reacq_started_tx, reacq_started_rx) = std::sync::mpsc::channel::<()>();
    let (reacq_release_tx, reacq_release_rx) = std::sync::mpsc::channel::<()>();
    let reacq_release_rx = Arc::new(Mutex::new(reacq_release_rx));
    let active_hb_lease = Arc::new(Mutex::new(Some("ls-cancel-old".to_string())));
    let hb_stops = Arc::new(Mutex::new(Vec::<String>::new()));
    let notices = Arc::new(Mutex::new(Vec::<String>::new()));
    let active_hb_for_reacq = Arc::clone(&active_hb_lease);
    let active_hb_for_stop = Arc::clone(&active_hb_lease);
    let hb_stops_cb = Arc::clone(&hb_stops);
    let n_cb = Arc::clone(&notices);

    let dir = tempfile::tempdir().unwrap();
    let proxy = SessionProxy::start_with_hooks(
        dir.path(),
        LeaseRoute {
            lease_id: "ls-cancel-old".into(),
            route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-cancel-old")).unwrap(),
            grant: "pddg_cancel_old".into(),
        },
        SessionProxyHooks {
            reacquire_lease: Some(Arc::new(move || {
                let _ = reacq_started_tx.send(());
                let _ = reacq_release_rx
                    .lock()
                    .unwrap()
                    .recv_timeout(Duration::from_secs(5));
                // Simulate agy.rs replacing membership + active heartbeat with the fresh lease.
                *active_hb_for_reacq.lock().unwrap() = Some("ls-cancel-new".into());
                Some(LeaseRoute {
                    lease_id: "ls-cancel-new".into(),
                    route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-cancel-new"))
                        .unwrap(),
                    grant: "pddg_cancel_new".into(),
                })
            })),
            stop_heartbeat: Some(Arc::new(move |lid| {
                hb_stops_cb.lock().unwrap().push(lid.to_string());
                let mut cur = active_hb_for_stop.lock().unwrap();
                if cur.as_deref() == Some(lid) {
                    *cur = None;
                }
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
        .add_root_certificate(ca.clone())
        .build()
        .unwrap();

    rt.block_on(async {
        // 1. Start in-flight terminal 403 on ls-cancel-old and hold it at gateway.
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
        tokio::time::timeout(Duration::from_secs(2), terminal_entered.notified())
            .await
            .unwrap();

        // 2. Start rotatable 403 on a separate client so aborting it closes its TCP socket!
        let cancellable_client = reqwest::Client::builder()
            .no_gzip()
            .proxy(reqwest::Proxy::all(&proxy.url).unwrap())
            .add_root_certificate(ca)
            .build()
            .unwrap();
        let f_rot = tokio::spawn(async move {
            let _ = cancellable_client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:startRotate")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await;
        });
        tokio::task::spawn_blocking(move || {
            reacq_started_rx
                .recv_timeout(Duration::from_secs(3))
                .expect("reacquire must start");
        })
        .await
        .unwrap();

        // 3. Cancel/abort the triggering request future + drop its connection mid-reacquire!
        f_rot.abort();
        let _ = f_rot.await;
        tokio::time::sleep(Duration::from_millis(50)).await;

        // 4. Release the racing terminal 403 on ls-cancel-old while reacquire is STILL running.
        // Because rotation holds OwnedMutexGuard inside spawn_blocking, it MUST stay serialized!
        release_terminal.notify_one();
        tokio::time::sleep(Duration::from_millis(50)).await;
        assert!(
            notices.lock().unwrap().is_empty(),
            "stale terminal 403 must not latch ls-cancel-old while cancelled rotation is in progress"
        );

        // 5. Complete reacquire -> ls-cancel-new MUST still be published!
        let _ = reacq_release_tx.send(());
        let r_term = f_term.await.unwrap();
        assert_eq!(r_term.status(), StatusCode::FORBIDDEN);
        assert!(notices.lock().unwrap().is_empty());
        assert!(hb_stops.lock().unwrap().is_empty());
        assert_eq!(
            active_hb_lease.lock().unwrap().as_deref(),
            Some("ls-cancel-new")
        );

        // 6. Follow-up request routes through ls-cancel-new (NOT stuck on ls-cancel-old)!
        let r_ok = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:verifyPublished")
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
            .contains("/v1/agy-gateway/ls-cancel-new/"));

        // 7. Real terminal 403 on ls-cancel-new latches cleanly and stops ls-cancel-new's heartbeat!
        let r_end = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:endNewLease")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(r_end.status(), StatusCode::FORBIDDEN);
        assert_eq!(
            notices.lock().unwrap().as_slice(),
            &[SESSION_ENDED_STDERR_NOTICE.to_string()]
        );
        assert_eq!(
            hb_stops.lock().unwrap().as_slice(),
            &["ls-cancel-new".to_string()]
        );
        assert_eq!(*active_hb_lease.lock().unwrap(), None);
    });
}

#[test]
fn live_proxy_stale_concurrent_rotatable_403_does_not_purge_new_lease_cache() {
    use http_body_util::StreamBody;
    use hyper::body::Frame;

    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    let stale_b_peek_started = Arc::new(Notify::new());
    let release_stale_b = Arc::new(Notify::new());
    let fetch_hits = Arc::new(AtomicUsize::new(0));
    let gw_addr = rt.block_on({
        let stale_b_peek_started = Arc::clone(&stale_b_peek_started);
        let release_stale_b = Arc::clone(&release_stale_b);
        let fetch_hits = Arc::clone(&fetch_hits);
        async move {
            let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let addr = listener.local_addr().unwrap();
            tokio::spawn(async move {
                loop {
                    let Ok((socket, _)) = listener.accept().await else {
                        break;
                    };
                    let stale_b_peek_started = Arc::clone(&stale_b_peek_started);
                    let release_stale_b = Arc::clone(&release_stale_b);
                    let fetch_hits = Arc::clone(&fetch_hits);
                    tokio::spawn(async move {
                        let io = TokioIo::new(socket);
                        let svc = service_fn(move |req: Request<hyper::body::Incoming>| {
                            let stale_b_peek_started = Arc::clone(&stale_b_peek_started);
                            let release_stale_b = Arc::clone(&release_stale_b);
                            let fetch_hits = Arc::clone(&fetch_hits);
                            async move {
                                let path = req.uri().path().to_string();
                                if path.contains("staleRotatableB") {
                                    let body_stream = futures_util::stream::unfold(
                                        (0u8, stale_b_peek_started, release_stale_b),
                                        |(step, started, rel)| async move {
                                            match step {
                                                0 => {
                                                    started.notify_one();
                                                    Some((
                                                        Ok::<_, Infallible>(Frame::data(
                                                            Bytes::from_static(br#"{"err":"#),
                                                        )),
                                                        (1, started, rel),
                                                    ))
                                                }
                                                1 => {
                                                    rel.notified().await;
                                                    Some((
                                                        Ok::<_, Infallible>(Frame::data(
                                                            Bytes::from_static(br#""old"}"#),
                                                        )),
                                                        (2, started, rel),
                                                    ))
                                                }
                                                _ => None,
                                            }
                                        },
                                    );
                                    let mut resp =
                                        Response::new(StreamBody::new(body_stream).boxed_unsync());
                                    *resp.status_mut() = StatusCode::FORBIDDEN;
                                    resp.headers_mut().insert(
                                        HeaderName::from_static(LEASE_INVALID_HEADER),
                                        HeaderValue::from_static("1"),
                                    );
                                    return Ok::<_, Infallible>(resp);
                                }
                                if path.contains("fastRotatableA") {
                                    let mut resp = Response::new(
                                        Full::new(Bytes::from_static(br#"{"err":"rotate"}"#))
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
                                if path.contains("fetchConfig") {
                                    fetch_hits.fetch_add(1, Ordering::SeqCst);
                                    let resp = Response::new(
                                        Full::new(Bytes::from(format!(r#"{{"path":"{path}"}}"#)))
                                            .map_err(|never| match never {})
                                            .boxed_unsync(),
                                    );
                                    return Ok::<_, Infallible>(resp);
                                }
                                let resp = Response::new(
                                    Full::new(Bytes::from_static(br#"{"ok":true}"#))
                                        .map_err(|never| match never {})
                                        .boxed_unsync(),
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

    let rot_count = Arc::new(AtomicUsize::new(0));
    let rot_count_cb = Arc::clone(&rot_count);
    let dedupe = Arc::new(DedupeCache::new());
    let dir = tempfile::tempdir().unwrap();

    let proxy = SessionProxy::start_with_hooks(
        dir.path(),
        LeaseRoute {
            lease_id: "ls-stale-old".into(),
            route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-stale-old")).unwrap(),
            grant: "pddg_stale_old".into(),
        },
        SessionProxyHooks {
            reacquire_lease: Some(Arc::new(move || {
                let n = rot_count_cb.fetch_add(1, Ordering::SeqCst) + 1;
                let lid = format!("ls-stale-v{n}");
                Some(LeaseRoute {
                    route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/{lid}")).unwrap(),
                    lease_id: lid,
                    grant: format!("pddg_stale_v{n}"),
                })
            })),
            ..Default::default()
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
        .add_root_certificate(ca.clone())
        .build()
        .unwrap();

    rt.block_on(async {
        let gen_before = dedupe.generation();

        // 1. Start stale rotatable B on ls-stale-old: receives headers -> arms RecoveryPurgeGuard
        //    and pauses inside the body peek.
        let c_b = client.clone();
        let f_b = tokio::spawn(async move {
            c_b.post("https://daily-cloudcode-pa.googleapis.com/v1internal:staleRotatableB")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap()
        });
        tokio::time::timeout(Duration::from_secs(2), stale_b_peek_started.notified())
            .await
            .unwrap();
        // Wait for proxy to process B's headers and arm its guard (bumping generation) before A rotates.
        let wait_deadline = tokio::time::Instant::now() + Duration::from_secs(1);
        while dedupe.generation() == gen_before && tokio::time::Instant::now() < wait_deadline {
            tokio::time::sleep(Duration::from_millis(5)).await;
        }
        assert!(dedupe.generation() > gen_before);

        // 2. Fast rotatable A rotates ls-stale-old -> ls-stale-v1!
        let r_a = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:fastRotatableA")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(r_a.status(), StatusCode::FORBIDDEN);
        let _ = r_a.bytes().await.unwrap();

        // 3. Populate ls-stale-v1's cache with fetchConfig!
        let cfg1 = client
            .get("https://aicode.googleapis.com/v1alpha:fetchConfig")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .send()
            .await
            .unwrap();
        assert_eq!(cfg1.status(), StatusCode::OK);
        assert!(cfg1
            .text()
            .await
            .unwrap()
            .contains("/v1/agy-gateway/ls-stale-v1/"));
        assert_eq!(dedupe.entry_count(), 1);
        assert_eq!(fetch_hits.load(Ordering::SeqCst), 1);

        // 4. Release stale rotatable B -> finishes AFTER rotation to ls-stale-v1!
        release_stale_b.notify_one();
        let r_b = f_b.await.unwrap();
        assert_eq!(r_b.status(), StatusCode::FORBIDDEN);
        let _ = r_b.bytes().await.unwrap();

        // ls-stale-v1's cache MUST NOT have been purged by stale B!
        assert_eq!(
            dedupe.entry_count(),
            1,
            "stale concurrent rotatable 403 from retired lease must never purge new lease's cache"
        );
        let cfg2 = client
            .get("https://aicode.googleapis.com/v1alpha:fetchConfig")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .send()
            .await
            .unwrap();
        assert_eq!(cfg2.status(), StatusCode::OK);
        let _ = cfg2.bytes().await.unwrap();
        assert_eq!(
            fetch_hits.load(Ordering::SeqCst),
            1,
            "second fetchConfig under ls-stale-v1 must still hit cache"
        );

        // 5. Repeat with CANCELLED stale rotatable C -> Drop for RecoveryPurgeGuard must ALSO
        //    never purge the newly rotated ls-stale-v2's cache!
        let gen_before_c = dedupe.generation();
        let cancellable_client = reqwest::Client::builder()
            .no_gzip()
            .proxy(reqwest::Proxy::all(&proxy.url).unwrap())
            .add_root_certificate(ca)
            .build()
            .unwrap();
        let f_c = tokio::spawn(async move {
            let _ = cancellable_client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:staleRotatableB")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await;
        });
        tokio::time::timeout(Duration::from_secs(2), stale_b_peek_started.notified())
            .await
            .unwrap();
        let wait_deadline_c = tokio::time::Instant::now() + Duration::from_secs(1);
        while dedupe.generation() == gen_before_c && tokio::time::Instant::now() < wait_deadline_c {
            tokio::time::sleep(Duration::from_millis(5)).await;
        }
        assert!(dedupe.generation() > gen_before_c);

        // Rotate ls-stale-v1 -> ls-stale-v2 and populate ls-stale-v2's cache!
        let r_a2 = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:fastRotatableA")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(r_a2.status(), StatusCode::FORBIDDEN);
        let _ = r_a2.bytes().await.unwrap();
        let cfg3 = client
            .get("https://aicode.googleapis.com/v1alpha:fetchConfig")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .send()
            .await
            .unwrap();
        assert_eq!(cfg3.status(), StatusCode::OK);
        assert!(cfg3
            .text()
            .await
            .unwrap()
            .contains("/v1/agy-gateway/ls-stale-v2/"));
        assert_eq!(dedupe.entry_count(), 1);
        assert_eq!(fetch_hits.load(Ordering::SeqCst), 2);

        // Abort C mid-peek AND let its detached pump complete AFTER rotation to ls-stale-v2 so
        // its RecoveryPurgeGuard actually finishes/drops and cannot hide a delayed erroneous purge!
        f_c.abort();
        let _ = f_c.await;
        release_stale_b.notify_one();
        tokio::time::sleep(Duration::from_millis(80)).await;
        assert_eq!(
            dedupe.entry_count(),
            1,
            "completing/dropping stale RecoveryPurgeGuard after rotation must never purge new lease's cache"
        );
        let cfg4 = client
            .get("https://aicode.googleapis.com/v1alpha:fetchConfig")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .send()
            .await
            .unwrap();
        assert_eq!(cfg4.status(), StatusCode::OK);
        let _ = cfg4.bytes().await.unwrap();
        assert_eq!(
            fetch_hits.load(Ordering::SeqCst),
            2,
            "ls-stale-v2 cache must still serve hits after cancelled stale pump completes"
        );
    });
}

#[test]
fn live_proxy_pinned_slow_rotatable_header_403_invalidates_private_lease_at_eof() {
    use http_body_util::StreamBody;
    use hyper::body::Frame;

    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    let gw_hits = Arc::new(AtomicUsize::new(0));
    let release_tail = Arc::new(Notify::new());
    let gw_addr = rt.block_on({
        let gw_hits = Arc::clone(&gw_hits);
        let release_tail = Arc::clone(&release_tail);
        async move {
            let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let addr = listener.local_addr().unwrap();
            tokio::spawn(async move {
                loop {
                    let Ok((socket, _)) = listener.accept().await else {
                        break;
                    };
                    let gw_hits = Arc::clone(&gw_hits);
                    let release_tail = Arc::clone(&release_tail);
                    tokio::spawn(async move {
                        let io = TokioIo::new(socket);
                        let svc = service_fn(move |_req: Request<hyper::body::Incoming>| {
                            let gw_hits = Arc::clone(&gw_hits);
                            let release_tail = Arc::clone(&release_tail);
                            async move {
                                gw_hits.fetch_add(1, Ordering::SeqCst);
                                let body_stream = futures_util::stream::unfold(
                                    (0u8, release_tail),
                                    |(step, rel)| async move {
                                        match step {
                                            0 => Some((
                                                Ok::<_, Infallible>(Frame::data(
                                                    Bytes::from_static(br#"{"code":"lease_"#),
                                                )),
                                                (1, rel),
                                            )),
                                            1 => {
                                                rel.notified().await;
                                                Some((
                                                    Ok::<_, Infallible>(Frame::data(
                                                        Bytes::from_static(br#"revoked"}"#),
                                                    )),
                                                    (2, rel),
                                                ))
                                            }
                                            _ => None,
                                        }
                                    },
                                );
                                let mut resp =
                                    Response::new(StreamBody::new(body_stream).boxed_unsync());
                                *resp.status_mut() = StatusCode::FORBIDDEN;
                                // Rotatable header ONLY (no X-PDD-No-Retry) on a pinned session!
                                resp.headers_mut().insert(
                                    HeaderName::from_static(LEASE_INVALID_HEADER),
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
    let ended_invalidated = Arc::new(Mutex::new(Vec::<String>::new()));
    let hb_stops = Arc::new(Mutex::new(Vec::<String>::new()));
    let notices = Arc::new(Mutex::new(Vec::<String>::new()));
    let inv_cb = Arc::clone(&ended_invalidated);
    let hb_cb = Arc::clone(&hb_stops);
    let n_cb = Arc::clone(&notices);

    // Pinned session wiring: invalidate_lease = None, reacquire_lease = None,
    // invalidate_ended_lease = Some(private lease invalidator)!
    let proxy = SessionProxy::start_with_hooks(
        dir.path(),
        LeaseRoute {
            lease_id: "ls-pinned-slow".into(),
            route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-pinned-slow")).unwrap(),
            grant: "pddg_pinned_slow".into(),
        },
        SessionProxyHooks {
            invalidate_lease: None,
            invalidate_ended_lease: Some(Arc::new(move |lid| {
                inv_cb.lock().unwrap().push(lid.to_string());
                true
            })),
            reacquire_lease: None,
            stop_heartbeat: Some(Arc::new(move |lid| {
                hb_cb.lock().unwrap().push(lid.to_string());
            })),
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
        let resp = tokio::time::timeout(
            Duration::from_secs(2),
            client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:pinnedSlow")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send(),
        )
        .await
        .expect("pinned slow 403 must not stall forwarding")
        .unwrap();
        assert_eq!(resp.status(), StatusCode::FORBIDDEN);
        assert!(ended_invalidated.lock().unwrap().is_empty());

        release_tail.notify_one();
        let body = resp.text().await.unwrap();
        assert_eq!(body, r#"{"code":"lease_revoked"}"#);

        // Private lease invalidator MUST have been invoked at EOF (NOT skipped by ran_invalidation_cb)!
        assert_eq!(
            ended_invalidated.lock().unwrap().as_slice(),
            &["ls-pinned-slow".to_string()],
            "pinned session must invoke invalidate_ended_lease at EOF of slow rotatable-header 403"
        );
        assert_eq!(
            hb_stops.lock().unwrap().as_slice(),
            &["ls-pinned-slow".to_string()]
        );
        assert_eq!(
            notices.lock().unwrap().as_slice(),
            &[SESSION_ENDED_STDERR_NOTICE.to_string()]
        );

        let follow = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:listExperiments")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(follow.status(), StatusCode::FORBIDDEN);
        assert_eq!(
            follow.json::<Value>().await.unwrap()["code"],
            "lease_revoked"
        );
        assert_eq!(gw_hits.load(Ordering::SeqCst), 1);
    });
}

#[test]
fn live_proxy_cancelled_rotatable_403_with_definitive_code_latches_when_reacquire_fails() {
    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    let gw_hits = Arc::new(AtomicUsize::new(0));
    let gw_addr = rt.block_on({
        let gw_hits = Arc::clone(&gw_hits);
        async move {
            let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let addr = listener.local_addr().unwrap();
            tokio::spawn(async move {
                loop {
                    let Ok((socket, _)) = listener.accept().await else {
                        break;
                    };
                    let gw_hits = Arc::clone(&gw_hits);
                    tokio::spawn(async move {
                        let io = TokioIo::new(socket);
                        let svc = service_fn(move |_req: Request<hyper::body::Incoming>| {
                            let gw_hits = Arc::clone(&gw_hits);
                            async move {
                                gw_hits.fetch_add(1, Ordering::SeqCst);
                                let mut resp = Response::new(
                                    Full::new(Bytes::from_static(br#"{"code":"lease_revoked"}"#))
                                        .map_err(|never| match never {})
                                        .boxed_unsync(),
                                );
                                *resp.status_mut() = StatusCode::FORBIDDEN;
                                // Rotatable header (no X-PDD-No-Retry) WITH definitive body code!
                                resp.headers_mut().insert(
                                    HeaderName::from_static(LEASE_INVALID_HEADER),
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

    let (reacq_started_tx, reacq_started_rx) = std::sync::mpsc::channel::<()>();
    let (reacq_release_tx, reacq_release_rx) = std::sync::mpsc::channel::<()>();
    let reacq_release_rx = Arc::new(Mutex::new(reacq_release_rx));
    let invalidated = Arc::new(Mutex::new(Vec::<String>::new()));
    let hb_stops = Arc::new(Mutex::new(Vec::<String>::new()));
    let notices = Arc::new(Mutex::new(Vec::<String>::new()));
    let inv_cb = Arc::clone(&invalidated);
    let hb_cb = Arc::clone(&hb_stops);
    let n_cb = Arc::clone(&notices);

    let dir = tempfile::tempdir().unwrap();
    let proxy = SessionProxy::start_with_hooks(
        dir.path(),
        LeaseRoute {
            lease_id: "ls-cancel-fail".into(),
            route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-cancel-fail")).unwrap(),
            grant: "pddg_cancel_fail".into(),
        },
        SessionProxyHooks {
            invalidate_lease: Some(Arc::new(move |lid| {
                inv_cb.lock().unwrap().push(lid.to_string());
                true
            })),
            invalidate_ended_lease: None,
            reacquire_lease: Some(Arc::new(move || {
                let _ = reacq_started_tx.send(());
                let _ = reacq_release_rx
                    .lock()
                    .unwrap()
                    .recv_timeout(Duration::from_secs(5));
                // Simulate re-acquisition failure!
                None
            })),
            stop_heartbeat: Some(Arc::new(move |lid| {
                hb_cb.lock().unwrap().push(lid.to_string());
            })),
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
        .add_root_certificate(ca.clone())
        .build()
        .unwrap();

    rt.block_on(async {
        let cancellable_client = reqwest::Client::builder()
            .no_gzip()
            .proxy(reqwest::Proxy::all(&proxy.url).unwrap())
            .add_root_certificate(ca)
            .build()
            .unwrap();

        let f_rot = tokio::spawn(async move {
            let _ = cancellable_client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:rotatableRevoked")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await;
        });

        tokio::task::spawn_blocking(move || {
            reacq_started_rx
                .recv_timeout(Duration::from_secs(3))
                .expect("reacquire must start");
        })
        .await
        .unwrap();

        // Abort/drop the triggering request future + TCP socket WHILE reacquire is blocked!
        f_rot.abort();
        let _ = f_rot.await;
        tokio::time::sleep(Duration::from_millis(50)).await;

        // Release reacquire returning None -> definitive lease_revoked MUST STILL latch!
        let _ = reacq_release_tx.send(());
        let deadline = tokio::time::Instant::now() + Duration::from_secs(2);
        while notices.lock().unwrap().is_empty() && tokio::time::Instant::now() < deadline {
            tokio::time::sleep(Duration::from_millis(10)).await;
        }

        assert_eq!(
            notices.lock().unwrap().as_slice(),
            &[SESSION_ENDED_STDERR_NOTICE.to_string()],
            "cancelled rotatable 403 carrying lease_revoked must still latch when reacquire fails"
        );
        assert_eq!(
            hb_stops.lock().unwrap().as_slice(),
            &["ls-cancel-fail".to_string()]
        );
        assert_eq!(
            invalidated.lock().unwrap().as_slice(),
            &["ls-cancel-fail".to_string()]
        );

        // Follow-up poll MUST stay local with ZERO extra upstream hit!
        let follow = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:listExperiments")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(follow.status(), StatusCode::FORBIDDEN);
        assert_eq!(
            follow.json::<Value>().await.unwrap()["code"],
            "lease_revoked"
        );
        assert_eq!(gw_hits.load(Ordering::SeqCst), 1);
    });
}

#[test]
fn live_proxy_delayed_429_purges_cache_after_intervening_mutation_repopulates_same_lease() {
    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    let req_429_entered = Arc::new(Notify::new());
    let release_429 = Arc::new(Notify::new());
    let gw_addr = rt.block_on({
        let req_429_entered = Arc::clone(&req_429_entered);
        let release_429 = Arc::clone(&release_429);
        async move {
            let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let addr = listener.local_addr().unwrap();
            tokio::spawn(async move {
                loop {
                    let Ok((socket, _)) = listener.accept().await else {
                        break;
                    };
                    let req_429_entered = Arc::clone(&req_429_entered);
                    let release_429 = Arc::clone(&release_429);
                    tokio::spawn(async move {
                        let io = TokioIo::new(socket);
                        let svc = service_fn(move |req: Request<hyper::body::Incoming>| {
                            let req_429_entered = Arc::clone(&req_429_entered);
                            let release_429 = Arc::clone(&release_429);
                            async move {
                                let path = req.uri().path().to_string();
                                if path.contains("delayed429") {
                                    req_429_entered.notify_one();
                                    release_429.notified().await;
                                    let mut resp = Response::new(
                                        Full::new(Bytes::from_static(br#"{"error":"quota"}"#))
                                            .map_err(|never| match never {})
                                            .boxed_unsync(),
                                    );
                                    *resp.status_mut() = StatusCode::TOO_MANY_REQUESTS;
                                    return Ok::<_, Infallible>(resp);
                                }
                                let resp = Response::new(
                                    Full::new(Bytes::from_static(br#"{"ok":true}"#))
                                        .map_err(|never| match never {})
                                        .boxed_unsync(),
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

    let dedupe = Arc::new(DedupeCache::new());
    let dir = tempfile::tempdir().unwrap();
    let proxy = SessionProxy::start_with_hooks(
        dir.path(),
        LeaseRoute {
            lease_id: "ls-429-mut".into(),
            route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-429-mut")).unwrap(),
            grant: "pddg_429_mut".into(),
        },
        SessionProxyHooks::default(),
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
        let initial_gen = dedupe.generation();
        let c_429 = client.clone();
        let f_429 = tokio::spawn(async move {
            c_429
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:delayed429")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap()
        });
        tokio::time::timeout(Duration::from_secs(2), req_429_entered.notified())
            .await
            .unwrap();

        // Intervening mutation advances generation, then fetchConfig repopulates same lease's cache.
        let m = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:onboardUser")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(m.status(), StatusCode::OK);
        let _ = m.bytes().await.unwrap();
        assert!(dedupe.generation() > initial_gen);

        let cfg = client
            .get("https://aicode.googleapis.com/v1alpha:fetchConfig")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .send()
            .await
            .unwrap();
        assert_eq!(cfg.status(), StatusCode::OK);
        let _ = cfg.bytes().await.unwrap();
        assert_eq!(dedupe.entry_count(), 1);

        // Release delayed 429 on the SAME active lease -> MUST purge the repopulated cache!
        release_429.notify_one();
        let r_429 = f_429.await.unwrap();
        assert_eq!(r_429.status(), StatusCode::TOO_MANY_REQUESTS);
        let _ = r_429.bytes().await.unwrap();
        assert_eq!(
            dedupe.entry_count(),
            0,
            "delayed 429 on still-active lease must purge cache even after intervening generation bump"
        );
    });
}

#[test]
fn live_proxy_slow_fixed_content_length_403_body_only_latches_without_eof_poll() {
    use tokio::io::{AsyncReadExt, AsyncWriteExt};

    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    let gw_hits = Arc::new(AtomicUsize::new(0));
    let release_tail = Arc::new(Notify::new());
    // Raw TCP HTTP/1.1 server sending explicit fixed `Content-Length: 24` split across >500ms!
    let gw_addr = rt.block_on({
        let gw_hits = Arc::clone(&gw_hits);
        let release_tail = Arc::clone(&release_tail);
        async move {
            let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let addr = listener.local_addr().unwrap();
            tokio::spawn(async move {
                loop {
                    let Ok((mut socket, _)) = listener.accept().await else {
                        break;
                    };
                    let gw_hits = Arc::clone(&gw_hits);
                    let release_tail = Arc::clone(&release_tail);
                    tokio::spawn(async move {
                        let mut req_buf = Vec::new();
                        let mut tmp = [0u8; 1024];
                        loop {
                            let Ok(n) = socket.read(&mut tmp).await else {
                                return;
                            };
                            if n == 0 {
                                return;
                            }
                            req_buf.extend_from_slice(&tmp[..n]);
                            if req_buf.windows(4).any(|w| w == b"\r\n\r\n") {
                                break;
                            }
                        }
                        gw_hits.fetch_add(1, Ordering::SeqCst);
                        let part1 = br#"{"code":"lease_"#;
                        let part2 = br#"revoked"}"#;
                        let total_len = part1.len() + part2.len();
                        let head = format!(
                            "HTTP/1.1 403 Forbidden\r\nContent-Type: application/json\r\nContent-Length: {total_len}\r\nConnection: close\r\n\r\n"
                        );
                        let _ = socket.write_all(head.as_bytes()).await;
                        let _ = socket.write_all(part1).await;
                        let _ = socket.flush().await;
                        release_tail.notified().await;
                        let _ = socket.write_all(part2).await;
                        let _ = socket.flush().await;
                        // Keep socket open briefly after exact Content-Length bytes to verify we
                        // do NOT depend on TCP FIN or a post-Content-Length None poll from hyper!
                        tokio::time::sleep(Duration::from_millis(200)).await;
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
            lease_id: "ls-fixed-cl".into(),
            route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-fixed-cl")).unwrap(),
            grant: "pddg_fixed_cl".into(),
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
        let resp = tokio::time::timeout(
            Duration::from_secs(2),
            client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:slowFixedCl")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send(),
        )
        .await
        .expect("slow fixed-length 403 must not stall headers past 500ms peek timeout")
        .unwrap();
        assert_eq!(resp.status(), StatusCode::FORBIDDEN);
        assert_eq!(
            resp.headers()
                .get("content-length")
                .and_then(|v| v.to_str().ok()),
            Some("24")
        );
        assert!(notices.lock().unwrap().is_empty());

        release_tail.notify_one();
        let body = resp.text().await.unwrap();
        assert_eq!(body, r#"{"code":"lease_revoked"}"#);

        // Latch MUST already be committed even though hyper stopped polling at byte 24!
        assert_eq!(
            notices.lock().unwrap().as_slice(),
            &[SESSION_ENDED_STDERR_NOTICE.to_string()]
        );
        assert_eq!(
            hb_stops.lock().unwrap().as_slice(),
            &["ls-fixed-cl".to_string()]
        );

        let follow = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:listExperiments")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(follow.status(), StatusCode::FORBIDDEN);
        assert_eq!(
            follow.json::<Value>().await.unwrap()["code"],
            "lease_revoked"
        );
        assert_eq!(gw_hits.load(Ordering::SeqCst), 1);
    });
}

#[test]
fn live_proxy_cancelled_terminal_403_waiting_on_failed_rotation_still_latches() {
    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    let gw_hits = Arc::new(AtomicUsize::new(0));
    let terminal_sent = Arc::new(Notify::new());
    let gw_addr = rt.block_on({
        let gw_hits = Arc::clone(&gw_hits);
        let terminal_sent = Arc::clone(&terminal_sent);
        async move {
            let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let addr = listener.local_addr().unwrap();
            tokio::spawn(async move {
                loop {
                    let Ok((socket, _)) = listener.accept().await else {
                        break;
                    };
                    let gw_hits = Arc::clone(&gw_hits);
                    let terminal_sent = Arc::clone(&terminal_sent);
                    tokio::spawn(async move {
                        let io = TokioIo::new(socket);
                        let svc = service_fn(move |req: Request<hyper::body::Incoming>| {
                            let gw_hits = Arc::clone(&gw_hits);
                            let terminal_sent = Arc::clone(&terminal_sent);
                            async move {
                                gw_hits.fetch_add(1, Ordering::SeqCst);
                                let path = req.uri().path().to_string();
                                if path.contains("startFailedRotate") {
                                    let mut resp = Response::new(
                                        Full::new(Bytes::from_static(br#"{"error":"rotate"}"#))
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
                                if path.contains("cancelledTerminal") {
                                    terminal_sent.notify_one();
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
                                let resp = Response::new(
                                    Full::new(Bytes::from_static(br#"{"ok":true}"#))
                                        .map_err(|never| match never {})
                                        .boxed_unsync(),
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

    let (reacq_started_tx, reacq_started_rx) = std::sync::mpsc::channel::<()>();
    let (reacq_release_tx, reacq_release_rx) = std::sync::mpsc::channel::<()>();
    let reacq_release_rx = Arc::new(Mutex::new(reacq_release_rx));
    let notices = Arc::new(Mutex::new(Vec::<String>::new()));
    let hb_stops = Arc::new(Mutex::new(Vec::<String>::new()));
    let n_cb = Arc::clone(&notices);
    let hb_cb = Arc::clone(&hb_stops);

    let dir = tempfile::tempdir().unwrap();
    let proxy = SessionProxy::start_with_hooks(
        dir.path(),
        LeaseRoute {
            lease_id: "ls-term-cancel".into(),
            route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-term-cancel")).unwrap(),
            grant: "pddg_term_cancel".into(),
        },
        SessionProxyHooks {
            reacquire_lease: Some(Arc::new(move || {
                let _ = reacq_started_tx.send(());
                let _ = reacq_release_rx
                    .lock()
                    .unwrap()
                    .recv_timeout(Duration::from_secs(5));
                // Concurrent rotation fails without a definitive code!
                None
            })),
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
        .add_root_certificate(ca.clone())
        .build()
        .unwrap();

    rt.block_on(async {
        // 1. Start rotatable 403 -> holds `reacquire_lock` while reacquire is blocked.
        let c_rot = client.clone();
        let f_rot = tokio::spawn(async move {
            c_rot
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:startFailedRotate")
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

        // 2. Send a completed terminal 403 on a cancellable client -> finishes body peek and
        //    queues on `reacquire_lock` behind `f_rot`.
        let cancellable_client = reqwest::Client::builder()
            .no_gzip()
            .proxy(reqwest::Proxy::all(&proxy.url).unwrap())
            .add_root_certificate(ca)
            .build()
            .unwrap();
        let f_term = tokio::spawn(async move {
            let _ = cancellable_client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:cancelledTerminal")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await;
        });
        tokio::time::timeout(Duration::from_secs(2), terminal_sent.notified())
            .await
            .unwrap();
        // Give proxy a moment to read the completed terminal body and queue its commit task on reacquire_lock.
        tokio::time::sleep(Duration::from_millis(60)).await;

        // 3. Cancel/drop the terminal 403 HTTP request future WHILE reacquire_lock is STILL held!
        f_term.abort();
        let _ = f_term.await;
        tokio::time::sleep(Duration::from_millis(40)).await;

        // 4. Release the failing rotation -> the detached terminal commit task MUST acquire
        //    reacquire_lock and latch ls-term-cancel!
        let _ = reacq_release_tx.send(());
        let r_rot = f_rot.await.unwrap();
        assert_eq!(r_rot.status(), StatusCode::FORBIDDEN);

        let deadline = tokio::time::Instant::now() + Duration::from_secs(2);
        while notices.lock().unwrap().is_empty() && tokio::time::Instant::now() < deadline {
            tokio::time::sleep(Duration::from_millis(10)).await;
        }
        assert_eq!(
            notices.lock().unwrap().as_slice(),
            &[SESSION_ENDED_STDERR_NOTICE.to_string()],
            "cancelled completed terminal 403 waiting on reacquire_lock must still commit latch when rotation fails"
        );
        assert_eq!(
            hb_stops.lock().unwrap().as_slice(),
            &["ls-term-cancel".to_string()]
        );

        let hits_before_follow = gw_hits.load(Ordering::SeqCst);
        let follow = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:listExperiments")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(follow.status(), StatusCode::FORBIDDEN);
        assert_eq!(
            follow.json::<Value>().await.unwrap()["code"],
            "gateway_grant_revoked"
        );
        assert_eq!(gw_hits.load(Ordering::SeqCst), hits_before_follow);
    });
}

#[test]
fn live_proxy_truncated_403_body_preserves_header_invalidation_rotation_and_terminal_latch() {
    use tokio::io::{AsyncReadExt, AsyncWriteExt};

    async fn spawn_truncating_gateway(
        extra_headers: &'static str,
        partial_prefix: &'static [u8],
        hits: Arc<AtomicUsize>,
    ) -> std::net::SocketAddr {
        let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        tokio::spawn(async move {
            loop {
                let Ok((mut socket, _)) = listener.accept().await else {
                    break;
                };
                let hits = Arc::clone(&hits);
                tokio::spawn(async move {
                    let mut req_buf = Vec::new();
                    let mut tmp = [0u8; 1024];
                    loop {
                        let Ok(n) = socket.read(&mut tmp).await else {
                            return;
                        };
                        if n == 0 {
                            return;
                        }
                        req_buf.extend_from_slice(&tmp[..n]);
                        if req_buf.windows(4).any(|w| w == b"\r\n\r\n") {
                            break;
                        }
                    }
                    let req_head = String::from_utf8_lossy(&req_buf);
                    let first_line = req_head.lines().next().unwrap_or("");
                    hits.fetch_add(1, Ordering::SeqCst);
                    if first_line.contains("trunc403") {
                        // Declare Content-Length: 64, send 0 body bytes, and immediately close TCP
                        // so reqwest's body stream yields a read error during the initial peek!
                        let resp = format!(
                            "HTTP/1.1 403 Forbidden\r\nContent-Type: application/json\r\nContent-Length: 64\r\n{extra_headers}Connection: close\r\n\r\n"
                        );
                        let _ = socket.write_all(resp.as_bytes()).await;
                        if !partial_prefix.is_empty() {
                            let _ = socket.write_all(partial_prefix).await;
                        }
                        let _ = socket.flush().await;
                        drop(socket);
                        return;
                    }
                    let body = format!(r#"{{"line":"{first_line}"}}"#);
                    let resp = format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                        body.len()
                    );
                    let _ = socket.write_all(resp.as_bytes()).await;
                    let _ = socket.flush().await;
                });
            }
        });
        addr
    }

    // Subcase A: Truncated rotatable 403 (X-PDD-Lease-Invalid: 1) STILL invalidates and rotates!
    {
        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap();
        let hits = Arc::new(AtomicUsize::new(0));
        let gw_addr = rt.block_on(spawn_truncating_gateway(
            "X-PDD-Lease-Invalid: 1\r\n",
            b"",
            Arc::clone(&hits),
        ));
        let invalidated = Arc::new(Mutex::new(Vec::<String>::new()));
        let inv_cb = Arc::clone(&invalidated);
        let dir = tempfile::tempdir().unwrap();
        let proxy = SessionProxy::start_with_hooks(
            dir.path(),
            LeaseRoute {
                lease_id: "ls-trunc-old".into(),
                route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-trunc-old"))
                    .unwrap(),
                grant: "pddg_trunc_old".into(),
            },
            SessionProxyHooks {
                invalidate_lease: Some(Arc::new(move |lid| {
                    inv_cb.lock().unwrap().push(lid.to_string());
                    true
                })),
                reacquire_lease: Some(Arc::new(move || {
                    Some(LeaseRoute {
                        lease_id: "ls-trunc-new".into(),
                        route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-trunc-new"))
                            .unwrap(),
                        grant: "pddg_trunc_new".into(),
                    })
                })),
                ..Default::default()
            },
            None,
            UpstreamProxyConfig::default(),
            Arc::new(DedupeCache::new()),
        )
        .unwrap();

        let ca = reqwest::Certificate::from_pem(&std::fs::read(&proxy.ca_cert).unwrap()).unwrap();
        let client = reqwest::Client::builder()
            .http1_only()
            .no_gzip()
            .proxy(reqwest::Proxy::all(&proxy.url).unwrap())
            .add_root_certificate(ca)
            .build()
            .unwrap();

        rt.block_on(async {
            if let Ok(r1) = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:trunc403")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
            {
                assert_eq!(r1.status(), StatusCode::FORBIDDEN);
                assert!(r1.bytes().await.is_err());
            }
            assert_eq!(
                invalidated.lock().unwrap().as_slice(),
                &["ls-trunc-old".to_string()]
            );

            // Follow-up request routes through ls-trunc-new!
            let r2 = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:afterTrunc")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap();
            assert_eq!(r2.status(), StatusCode::OK);
            assert!(r2
                .text()
                .await
                .unwrap()
                .contains("/v1/agy-gateway/ls-trunc-new/"));
        });
    }

    // Subcase B: Truncated terminal-header 403 (X-PDD-Lease-Invalid: 1 + X-PDD-No-Retry: 1)
    // STILL invalidates, stops heartbeats, prints 1 notice, and latches locally!
    {
        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap();
        let hits = Arc::new(AtomicUsize::new(0));
        let gw_addr = rt.block_on(spawn_truncating_gateway(
            "X-PDD-Lease-Invalid: 1\r\nX-PDD-No-Retry: 1\r\n",
            br#"{"partial":"#,
            Arc::clone(&hits),
        ));
        let invalidated = Arc::new(Mutex::new(Vec::<String>::new()));
        let hb_stops = Arc::new(Mutex::new(Vec::<String>::new()));
        let notices = Arc::new(Mutex::new(Vec::<String>::new()));
        let inv_cb = Arc::clone(&invalidated);
        let hb_cb = Arc::clone(&hb_stops);
        let n_cb = Arc::clone(&notices);
        let dir = tempfile::tempdir().unwrap();
        let proxy = SessionProxy::start_with_hooks(
            dir.path(),
            LeaseRoute {
                lease_id: "ls-trunc-term".into(),
                route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-trunc-term"))
                    .unwrap(),
                grant: "pddg_trunc_term".into(),
            },
            SessionProxyHooks {
                invalidate_ended_lease: Some(Arc::new(move |lid| {
                    inv_cb.lock().unwrap().push(lid.to_string());
                    true
                })),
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
            .http1_only()
            .no_gzip()
            .proxy(reqwest::Proxy::all(&proxy.url).unwrap())
            .add_root_certificate(ca)
            .build()
            .unwrap();

        rt.block_on(async {
            if let Ok(r1) = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:trunc403")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
            {
                assert_eq!(r1.status(), StatusCode::FORBIDDEN);
                assert!(r1.bytes().await.is_err());
            }

            assert_eq!(
                notices.lock().unwrap().as_slice(),
                &[SESSION_ENDED_STDERR_NOTICE.to_string()]
            );
            assert_eq!(
                hb_stops.lock().unwrap().as_slice(),
                &["ls-trunc-term".to_string()]
            );
            assert_eq!(
                invalidated.lock().unwrap().as_slice(),
                &["ls-trunc-term".to_string()]
            );

            let follow = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:listExperiments")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap();
            assert_eq!(follow.status(), StatusCode::FORBIDDEN);
            assert_eq!(
                follow.json::<Value>().await.unwrap()["code"],
                "gateway_grant_revoked"
            );
            assert_eq!(hits.load(Ordering::SeqCst), 1);
        });
    }

    // Subcase C: Truncated body-only 403 (NO X-PDD-Lease-Invalid header) NEVER latches or invalidates!
    {
        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap();
        let hits = Arc::new(AtomicUsize::new(0));
        let gw_addr = rt.block_on(spawn_truncating_gateway("", b"", Arc::clone(&hits)));
        let notices = Arc::new(Mutex::new(Vec::<String>::new()));
        let invalidated = Arc::new(Mutex::new(Vec::<String>::new()));
        let n_cb = Arc::clone(&notices);
        let inv_cb = Arc::clone(&invalidated);
        let dir = tempfile::tempdir().unwrap();
        let proxy = SessionProxy::start_with_hooks(
            dir.path(),
            LeaseRoute {
                lease_id: "ls-trunc-body-only".into(),
                route: Url::parse(&format!(
                    "http://{gw_addr}/v1/agy-gateway/ls-trunc-body-only"
                ))
                .unwrap(),
                grant: "pddg_trunc_body_only".into(),
            },
            SessionProxyHooks {
                invalidate_lease: Some(Arc::new(move |lid| {
                    inv_cb.lock().unwrap().push(lid.to_string());
                    true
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
            .http1_only()
            .no_gzip()
            .proxy(reqwest::Proxy::all(&proxy.url).unwrap())
            .add_root_certificate(ca)
            .build()
            .unwrap();

        rt.block_on(async {
            if let Ok(r1) = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:trunc403")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
            {
                assert_eq!(r1.status(), StatusCode::FORBIDDEN);
                assert!(r1.bytes().await.is_err());
            }
            assert!(notices.lock().unwrap().is_empty());
            assert!(invalidated.lock().unwrap().is_empty());

            let healthy = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:healthy")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap();
            assert_eq!(healthy.status(), StatusCode::OK);
            assert_eq!(hits.load(Ordering::SeqCst), 2);
        });
    }
}

#[test]
fn live_proxy_buffered_leader_delayed_429_purges_cache_after_intervening_mutation_repopulates() {
    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    let first_fetch_entered = Arc::new(Notify::new());
    let release_first_fetch = Arc::new(Notify::new());
    let fetch_count = Arc::new(AtomicUsize::new(0));
    let gw_addr = rt.block_on({
        let first_fetch_entered = Arc::clone(&first_fetch_entered);
        let release_first_fetch = Arc::clone(&release_first_fetch);
        let fetch_count = Arc::clone(&fetch_count);
        async move {
            let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let addr = listener.local_addr().unwrap();
            tokio::spawn(async move {
                loop {
                    let Ok((socket, _)) = listener.accept().await else {
                        break;
                    };
                    let first_fetch_entered = Arc::clone(&first_fetch_entered);
                    let release_first_fetch = Arc::clone(&release_first_fetch);
                    let fetch_count = Arc::clone(&fetch_count);
                    tokio::spawn(async move {
                        let io = TokioIo::new(socket);
                        let svc = service_fn(move |req: Request<hyper::body::Incoming>| {
                            let first_fetch_entered = Arc::clone(&first_fetch_entered);
                            let release_first_fetch = Arc::clone(&release_first_fetch);
                            let fetch_count = Arc::clone(&fetch_count);
                            async move {
                                let path = req.uri().path().to_string();
                                if path.contains("fetchConfig") {
                                    let n = fetch_count.fetch_add(1, Ordering::SeqCst);
                                    if n == 0 {
                                        first_fetch_entered.notify_one();
                                        release_first_fetch.notified().await;
                                        let mut resp = Response::new(
                                            Full::new(Bytes::from_static(br#"{"error":"quota"}"#))
                                                .map_err(|never| match never {})
                                                .boxed_unsync(),
                                        );
                                        *resp.status_mut() = StatusCode::TOO_MANY_REQUESTS;
                                        return Ok::<_, Infallible>(resp);
                                    }
                                    let resp = Response::new(
                                        Full::new(Bytes::from_static(br#"{"cfg":"refilled"}"#))
                                            .map_err(|never| match never {})
                                            .boxed_unsync(),
                                    );
                                    return Ok::<_, Infallible>(resp);
                                }
                                let resp = Response::new(
                                    Full::new(Bytes::from_static(br#"{"ok":true}"#))
                                        .map_err(|never| match never {})
                                        .boxed_unsync(),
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

    let dedupe = Arc::new(DedupeCache::new());
    let dir = tempfile::tempdir().unwrap();
    let proxy = SessionProxy::start_with_hooks(
        dir.path(),
        LeaseRoute {
            lease_id: "ls-leader-429".into(),
            route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-leader-429")).unwrap(),
            grant: "pddg_leader_429".into(),
        },
        SessionProxyHooks::default(),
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
        let initial_gen = dedupe.generation();

        // 1. Allowlisted buffered leader (`GET /v1alpha:fetchConfig`) starts at `initial_gen`.
        let c1 = client.clone();
        let f_leader = tokio::spawn(async move {
            c1.get("https://aicode.googleapis.com/v1alpha:fetchConfig")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .send()
                .await
                .unwrap()
        });
        tokio::time::timeout(Duration::from_secs(2), first_fetch_entered.notified())
            .await
            .unwrap();

        // 2. Intervening mutation advances generation, then a new fetchConfig refills cache!
        let m = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:onboardUser")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(m.status(), StatusCode::OK);
        let _ = m.bytes().await.unwrap();
        assert!(dedupe.generation() > initial_gen);

        let cfg = client
            .get("https://aicode.googleapis.com/v1alpha:fetchConfig")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .send()
            .await
            .unwrap();
        assert_eq!(cfg.status(), StatusCode::OK);
        let _ = cfg.bytes().await.unwrap();
        assert_eq!(dedupe.entry_count(), 1);

        // 3. First buffered leader returns delayed 429 on SAME active lease -> MUST purge refilled cache!
        release_first_fetch.notify_one();
        let r_429 = f_leader.await.unwrap();
        assert_eq!(r_429.status(), StatusCode::TOO_MANY_REQUESTS);
        let _ = r_429.bytes().await.unwrap();
        assert_eq!(
            dedupe.entry_count(),
            0,
            "buffered leader delayed 429 on still-active lease must purge refilled cache despite intervening mutation"
        );
    });
}

#[test]
fn live_proxy_cancelled_during_403_body_peek_commits_terminal_latch_and_rotatable_recovery() {
    use http_body_util::StreamBody;
    use hyper::body::Frame;

    // Subcase A: Cancelled during 500ms body peek with terminal header pair (X-PDD-Lease-Invalid + X-PDD-No-Retry)
    // MUST still commit the latch, stop heartbeats, emit 1 notice, invalidate lease, and block follow-ups locally!
    {
        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap();

        let peek_entered = Arc::new(Notify::new());
        let release_body = Arc::new(Notify::new());
        let gw_hits = Arc::new(AtomicUsize::new(0));
        let gw_addr = rt.block_on({
            let peek_entered = Arc::clone(&peek_entered);
            let release_body = Arc::clone(&release_body);
            let gw_hits = Arc::clone(&gw_hits);
            async move {
                let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
                let addr = listener.local_addr().unwrap();
                tokio::spawn(async move {
                    loop {
                        let Ok((socket, _)) = listener.accept().await else {
                            break;
                        };
                        let peek_entered = Arc::clone(&peek_entered);
                        let release_body = Arc::clone(&release_body);
                        let gw_hits = Arc::clone(&gw_hits);
                        tokio::spawn(async move {
                            let io = TokioIo::new(socket);
                            let svc = service_fn(move |_req: Request<hyper::body::Incoming>| {
                                let peek_entered = Arc::clone(&peek_entered);
                                let release_body = Arc::clone(&release_body);
                                let gw_hits = Arc::clone(&gw_hits);
                                async move {
                                    gw_hits.fetch_add(1, Ordering::SeqCst);
                                    let body_stream = futures_util::stream::unfold(
                                        (0u8, peek_entered, release_body),
                                        |(step, entered, rel)| async move {
                                            match step {
                                                0 => {
                                                    entered.notify_one();
                                                    Some((
                                                        Ok::<_, Infallible>(Frame::data(
                                                            Bytes::from_static(br#"{"part":"#),
                                                        )),
                                                        (1, entered, rel),
                                                    ))
                                                }
                                                1 => {
                                                    rel.notified().await;
                                                    Some((
                                                        Ok::<_, Infallible>(Frame::data(
                                                            Bytes::from_static(br#"true}"#),
                                                        )),
                                                        (2, entered, rel),
                                                    ))
                                                }
                                                _ => None,
                                            }
                                        },
                                    );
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
        let invalidated = Arc::new(Mutex::new(Vec::<String>::new()));
        let n_cb = Arc::clone(&notices);
        let hb_cb = Arc::clone(&hb_stops);
        let inv_cb = Arc::clone(&invalidated);

        let proxy = SessionProxy::start_with_hooks(
            dir.path(),
            LeaseRoute {
                lease_id: "ls-peek-cancel-term".into(),
                route: Url::parse(&format!(
                    "http://{gw_addr}/v1/agy-gateway/ls-peek-cancel-term"
                ))
                .unwrap(),
                grant: "pddg_peek_term".into(),
            },
            SessionProxyHooks {
                invalidate_ended_lease: Some(Arc::new(move |lid| {
                    inv_cb.lock().unwrap().push(lid.to_string());
                    true
                })),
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
            .add_root_certificate(ca.clone())
            .build()
            .unwrap();
        let cancellable = reqwest::Client::builder()
            .no_gzip()
            .proxy(reqwest::Proxy::all(&proxy.url).unwrap())
            .add_root_certificate(ca)
            .build()
            .unwrap();

        rt.block_on(async {
            let f = tokio::spawn(async move {
                let _ = cancellable
                    .post("https://daily-cloudcode-pa.googleapis.com/v1internal:slowPeekTerm")
                    .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                    .body("{}")
                    .send()
                    .await;
            });
            tokio::time::timeout(Duration::from_secs(2), peek_entered.notified())
                .await
                .unwrap();
            tokio::time::sleep(Duration::from_millis(25)).await;

            // Cancel downstream request DURING the 500ms peek!
            f.abort();
            let _ = f.await;

            let deadline = tokio::time::Instant::now() + Duration::from_secs(2);
            while notices.lock().unwrap().is_empty() && tokio::time::Instant::now() < deadline {
                tokio::time::sleep(Duration::from_millis(10)).await;
            }
            assert_eq!(
                notices.lock().unwrap().as_slice(),
                &[SESSION_ENDED_STDERR_NOTICE.to_string()],
                "cancelling during 403 peek with terminal headers must still latch"
            );
            assert_eq!(
                hb_stops.lock().unwrap().as_slice(),
                &["ls-peek-cancel-term".to_string()]
            );
            assert_eq!(
                invalidated.lock().unwrap().as_slice(),
                &["ls-peek-cancel-term".to_string()]
            );

            let follow = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:listExperiments")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap();
            assert_eq!(follow.status(), StatusCode::FORBIDDEN);
            assert_eq!(gw_hits.load(Ordering::SeqCst), 1);
            release_body.notify_one();
        });
    }

    // Subcase B: Cancelled during 500ms body peek with rotatable header (X-PDD-Lease-Invalid: 1 only)
    // MUST still trigger invalidation + re-acquisition and publish the fresh lease!
    {
        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap();

        let peek_entered = Arc::new(Notify::new());
        let release_body = Arc::new(Notify::new());
        let gw_addr = rt.block_on({
            let peek_entered = Arc::clone(&peek_entered);
            let release_body = Arc::clone(&release_body);
            async move {
                let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
                let addr = listener.local_addr().unwrap();
                tokio::spawn(async move {
                    loop {
                        let Ok((socket, _)) = listener.accept().await else {
                            break;
                        };
                        let peek_entered = Arc::clone(&peek_entered);
                        let release_body = Arc::clone(&release_body);
                        tokio::spawn(async move {
                            let io = TokioIo::new(socket);
                            let svc = service_fn(move |req: Request<hyper::body::Incoming>| {
                                let peek_entered = Arc::clone(&peek_entered);
                                let release_body = Arc::clone(&release_body);
                                async move {
                                    let path = req.uri().path().to_string();
                                    if path.contains("slowPeekRot") {
                                        let body_stream = futures_util::stream::unfold(
                                            (0u8, peek_entered, release_body),
                                            |(step, entered, rel)| async move {
                                                match step {
                                                    0 => {
                                                        entered.notify_one();
                                                        Some((
                                                            Ok::<_, Infallible>(Frame::data(
                                                                Bytes::from_static(br#"{"part":"#),
                                                            )),
                                                            (1, entered, rel),
                                                        ))
                                                    }
                                                    1 => {
                                                        rel.notified().await;
                                                        Some((
                                                            Ok::<_, Infallible>(Frame::data(
                                                                Bytes::from_static(br#"true}"#),
                                                            )),
                                                            (2, entered, rel),
                                                        ))
                                                    }
                                                    _ => None,
                                                }
                                            },
                                        );
                                        let mut resp = Response::new(
                                            StreamBody::new(body_stream).boxed_unsync(),
                                        );
                                        *resp.status_mut() = StatusCode::FORBIDDEN;
                                        resp.headers_mut().insert(
                                            HeaderName::from_static(LEASE_INVALID_HEADER),
                                            HeaderValue::from_static("1"),
                                        );
                                        return Ok::<_, Infallible>(resp);
                                    }
                                    let resp = Response::new(
                                        Full::new(Bytes::from(format!(r#"{{"path":"{path}"}}"#)))
                                            .map_err(|never| match never {})
                                            .boxed_unsync(),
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
        let rotated = Arc::new(AtomicUsize::new(0));
        let rot_cb = Arc::clone(&rotated);
        let proxy = SessionProxy::start_with_hooks(
            dir.path(),
            LeaseRoute {
                lease_id: "ls-peek-rot-old".into(),
                route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-peek-rot-old"))
                    .unwrap(),
                grant: "pddg_peek_rot_old".into(),
            },
            SessionProxyHooks {
                reacquire_lease: Some(Arc::new(move || {
                    rot_cb.fetch_add(1, Ordering::SeqCst);
                    Some(LeaseRoute {
                        lease_id: "ls-peek-rot-new".into(),
                        route: Url::parse(&format!(
                            "http://{gw_addr}/v1/agy-gateway/ls-peek-rot-new"
                        ))
                        .unwrap(),
                        grant: "pddg_peek_rot_new".into(),
                    })
                })),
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
            .add_root_certificate(ca.clone())
            .build()
            .unwrap();
        let cancellable = reqwest::Client::builder()
            .no_gzip()
            .proxy(reqwest::Proxy::all(&proxy.url).unwrap())
            .add_root_certificate(ca)
            .build()
            .unwrap();

        rt.block_on(async {
            let f = tokio::spawn(async move {
                let _ = cancellable
                    .post("https://daily-cloudcode-pa.googleapis.com/v1internal:slowPeekRot")
                    .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                    .body("{}")
                    .send()
                    .await;
            });
            tokio::time::timeout(Duration::from_secs(2), peek_entered.notified())
                .await
                .unwrap();
            tokio::time::sleep(Duration::from_millis(25)).await;

            // Cancel downstream request DURING the 500ms peek!
            f.abort();
            let _ = f.await;

            let deadline = tokio::time::Instant::now() + Duration::from_secs(2);
            while rotated.load(Ordering::SeqCst) == 0 && tokio::time::Instant::now() < deadline {
                tokio::time::sleep(Duration::from_millis(10)).await;
            }
            assert_eq!(rotated.load(Ordering::SeqCst), 1);

            let check = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:afterPeekCancel")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap();
            assert_eq!(check.status(), StatusCode::OK);
            assert!(check
                .text()
                .await
                .unwrap()
                .contains("/v1/agy-gateway/ls-peek-rot-new/"));
            release_body.notify_one();
        });
    }
}

#[test]
fn live_proxy_slow_allowlisted_post_rechecks_session_gate_after_body_collection() {
    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    let gw_hits = Arc::new(AtomicUsize::new(0));
    let gw_addr = rt.block_on({
        let gw_hits = Arc::clone(&gw_hits);
        async move {
            let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let addr = listener.local_addr().unwrap();
            tokio::spawn(async move {
                loop {
                    let Ok((socket, _)) = listener.accept().await else {
                        break;
                    };
                    let gw_hits = Arc::clone(&gw_hits);
                    tokio::spawn(async move {
                        let io = TokioIo::new(socket);
                        let svc = service_fn(move |_req: Request<hyper::body::Incoming>| {
                            let gw_hits = Arc::clone(&gw_hits);
                            async move {
                                gw_hits.fetch_add(1, Ordering::SeqCst);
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
    let notices = Arc::new(Mutex::new(Vec::<String>::new()));
    let n_cb = Arc::clone(&notices);
    let proxy = SessionProxy::start_with_hooks(
        dir.path(),
        LeaseRoute {
            lease_id: "ls-slow-post".into(),
            route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-slow-post")).unwrap(),
            grant: "pddg_slow_post".into(),
        },
        SessionProxyHooks {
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
        let first_chunk_sent = Arc::new(Notify::new());
        let release_second_chunk = Arc::new(Notify::new());
        let sent_cb = Arc::clone(&first_chunk_sent);
        let rel_cb = Arc::clone(&release_second_chunk);
        let slow_body_stream = futures_util::stream::unfold(0u8, move |step| {
            let sent_cb = Arc::clone(&sent_cb);
            let rel_cb = Arc::clone(&rel_cb);
            async move {
                match step {
                    0 => {
                        sent_cb.notify_one();
                        Some((Ok::<Bytes, std::io::Error>(Bytes::from_static(b"{")), 1))
                    }
                    1 => {
                        rel_cb.notified().await;
                        Some((Ok::<Bytes, std::io::Error>(Bytes::from_static(b"}")), 2))
                    }
                    _ => None,
                }
            }
        });

        // 1. Start allowlisted POST whose request body pauses mid-stream AFTER passing initial gate.
        let c_slow = client.clone();
        let f_slow = tokio::spawn(async move {
            c_slow
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:listExperiments")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body(reqwest::Body::wrap_stream(slow_body_stream))
                .send()
                .await
                .unwrap()
        });
        tokio::time::timeout(Duration::from_secs(2), first_chunk_sent.notified())
            .await
            .unwrap();
        tokio::time::sleep(Duration::from_millis(30)).await;

        // 2. Second request triggers terminal revocation and latches `ls-slow-post`!
        let r_term = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:loadCodeAssist")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(r_term.status(), StatusCode::FORBIDDEN);
        assert_eq!(gw_hits.load(Ordering::SeqCst), 1);
        assert_eq!(notices.lock().unwrap().len(), 1);

        // 3. Finish streaming slow POST body -> re-checked gate MUST block locally with ZERO extra upstream hit!
        release_second_chunk.notify_one();
        let r_slow = f_slow.await.unwrap();
        assert_eq!(r_slow.status(), StatusCode::FORBIDDEN);
        let slow_json: Value = r_slow.json().await.unwrap();
        assert_eq!(slow_json["code"], "gateway_grant_revoked");
        assert_eq!(
            gw_hits.load(Ordering::SeqCst),
            1,
            "slow allowlisted POST must re-check session gate after body collection and never dial upstream after latch"
        );
    });
}

#[test]
fn live_proxy_whitespace_padded_lease_id_is_normalized_and_cannot_resurrect_ended_session() {
    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    let gw_addr = rt.block_on(async {
        let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        tokio::spawn(async move {
            loop {
                let Ok((socket, _)) = listener.accept().await else {
                    break;
                };
                tokio::spawn(async move {
                    let io = TokioIo::new(socket);
                    let svc = service_fn(move |req: Request<hyper::body::Incoming>| async move {
                        let path = req.uri().path().to_string();
                        if path.contains("endNow") {
                            let mut resp = Response::new(
                                Full::new(Bytes::from_static(br#"{"code":"lease_revoked"}"#))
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
                        let mut resp = Response::new(
                            Full::new(Bytes::from_static(br#"{"error":"rotate"}"#))
                                .map_err(|never| match never {})
                                .boxed_unsync(),
                        );
                        *resp.status_mut() = StatusCode::FORBIDDEN;
                        resp.headers_mut().insert(
                            HeaderName::from_static(LEASE_INVALID_HEADER),
                            HeaderValue::from_static("1"),
                        );
                        Ok::<_, Infallible>(resp)
                    });
                    let _ = http1::Builder::new().serve_connection(io, svc).await;
                });
            }
        });
        addr
    });

    let reacq_calls = Arc::new(AtomicUsize::new(0));
    let reacq_cb = Arc::clone(&reacq_calls);
    let dir = tempfile::tempdir().unwrap();
    let proxy = SessionProxy::start_with_hooks(
        dir.path(),
        LeaseRoute {
            lease_id: "  ls-pad  ".into(),
            route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-pad")).unwrap(),
            grant: "pddg_pad".into(),
        },
        SessionProxyHooks {
            reacquire_lease: Some(Arc::new(move || {
                reacq_cb.fetch_add(1, Ordering::SeqCst);
                Some(LeaseRoute {
                    lease_id: "  ls-pad-new  ".into(),
                    route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-pad-new"))
                        .unwrap(),
                    grant: "pddg_pad_new".into(),
                })
            })),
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
        let r1 = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:endNow")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(r1.status(), StatusCode::FORBIDDEN);
        let r2 = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:listExperiments")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(r2.status(), StatusCode::FORBIDDEN);
        assert_eq!(r2.json::<Value>().await.unwrap()["code"], "lease_revoked");
        assert_eq!(reacq_calls.load(Ordering::SeqCst), 0);
    });
}

#[test]
fn live_proxy_cancelled_body_only_and_failed_rotatable_403_preserve_bounded_inspection_to_eof() {
    use http_body_util::StreamBody;
    use hyper::body::Frame;

    // Subcase A: Slow body-only 403 (>500ms) where client receives headers after peek timeout
    // and then DROPS the response body BEFORE chunk 2 arrives -> detached pump STILL latches at EOF!
    {
        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap();

        let gw_hits = Arc::new(AtomicUsize::new(0));
        let release_tail = Arc::new(Notify::new());
        let gw_addr = rt.block_on({
            let gw_hits = Arc::clone(&gw_hits);
            let release_tail = Arc::clone(&release_tail);
            async move {
                let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
                let addr = listener.local_addr().unwrap();
                tokio::spawn(async move {
                    loop {
                        let Ok((socket, _)) = listener.accept().await else {
                            break;
                        };
                        let gw_hits = Arc::clone(&gw_hits);
                        let release_tail = Arc::clone(&release_tail);
                        tokio::spawn(async move {
                            let io = TokioIo::new(socket);
                            let svc = service_fn(move |_req: Request<hyper::body::Incoming>| {
                                let gw_hits = Arc::clone(&gw_hits);
                                let release_tail = Arc::clone(&release_tail);
                                async move {
                                    gw_hits.fetch_add(1, Ordering::SeqCst);
                                    let body_stream = futures_util::stream::unfold(
                                        (0u8, release_tail),
                                        |(step, rel)| async move {
                                            match step {
                                                0 => Some((
                                                    Ok::<_, Infallible>(Frame::data(
                                                        Bytes::from_static(br#"{"code":"lease_"#),
                                                    )),
                                                    (1, rel),
                                                )),
                                                1 => {
                                                    rel.notified().await;
                                                    Some((
                                                        Ok::<_, Infallible>(Frame::data(
                                                            Bytes::from_static(br#"revoked"}"#),
                                                        )),
                                                        (2, rel),
                                                    ))
                                                }
                                                _ => None,
                                            }
                                        },
                                    );
                                    let mut resp =
                                        Response::new(StreamBody::new(body_stream).boxed_unsync());
                                    *resp.status_mut() = StatusCode::FORBIDDEN;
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
        let invalidated = Arc::new(Mutex::new(Vec::<String>::new()));
        let n_cb = Arc::clone(&notices);
        let hb_cb = Arc::clone(&hb_stops);
        let inv_cb = Arc::clone(&invalidated);

        let proxy = SessionProxy::start_with_hooks(
            dir.path(),
            LeaseRoute {
                lease_id: "ls-drop-post-peek".into(),
                route: Url::parse(&format!(
                    "http://{gw_addr}/v1/agy-gateway/ls-drop-post-peek"
                ))
                .unwrap(),
                grant: "pddg_drop_post_peek".into(),
            },
            SessionProxyHooks {
                invalidate_ended_lease: Some(Arc::new(move |lid| {
                    inv_cb.lock().unwrap().push(lid.to_string());
                    true
                })),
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
            .add_root_certificate(ca.clone())
            .build()
            .unwrap();
        let drop_client = reqwest::Client::builder()
            .no_gzip()
            .proxy(reqwest::Proxy::all(&proxy.url).unwrap())
            .add_root_certificate(ca)
            .build()
            .unwrap();

        rt.block_on(async {
            // Receive 403 headers after 500ms peek timeout, then DROP the response + client BEFORE chunk 2!
            let resp = tokio::time::timeout(
                Duration::from_secs(2),
                drop_client
                    .post("https://daily-cloudcode-pa.googleapis.com/v1internal:slowBodyDrop")
                    .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                    .body("{}")
                    .send(),
            )
            .await
            .unwrap()
            .unwrap();
            assert_eq!(resp.status(), StatusCode::FORBIDDEN);
            drop(resp);
            drop(drop_client);
            tokio::time::sleep(Duration::from_millis(40)).await;
            assert!(notices.lock().unwrap().is_empty());

            // Now upstream finishes sending chunk 2 + EOF -> detached pump MUST still latch!
            release_tail.notify_one();
            let deadline = tokio::time::Instant::now() + Duration::from_secs(2);
            while notices.lock().unwrap().is_empty() && tokio::time::Instant::now() < deadline {
                tokio::time::sleep(Duration::from_millis(10)).await;
            }
            assert_eq!(
                notices.lock().unwrap().as_slice(),
                &[SESSION_ENDED_STDERR_NOTICE.to_string()],
                "dropping slow body-only 403 response after 500ms peek must still latch at EOF"
            );
            assert_eq!(
                hb_stops.lock().unwrap().as_slice(),
                &["ls-drop-post-peek".to_string()]
            );
            assert_eq!(
                invalidated.lock().unwrap().as_slice(),
                &["ls-drop-post-peek".to_string()]
            );

            let follow = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:listExperiments")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap();
            assert_eq!(follow.status(), StatusCode::FORBIDDEN);
            assert_eq!(
                follow.json::<Value>().await.unwrap()["code"],
                "lease_revoked"
            );
            assert_eq!(gw_hits.load(Ordering::SeqCst), 1);
        });
    }

    // Subcase B: Body-only 403 cancelled DURING the initial 500ms peek -> detached pump still
    // drains the <=16 KiB body to EOF and latches!
    {
        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap();

        let peek_entered = Arc::new(Notify::new());
        let release_tail = Arc::new(Notify::new());
        let gw_hits = Arc::new(AtomicUsize::new(0));
        let gw_addr = rt.block_on({
            let peek_entered = Arc::clone(&peek_entered);
            let release_tail = Arc::clone(&release_tail);
            let gw_hits = Arc::clone(&gw_hits);
            async move {
                let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
                let addr = listener.local_addr().unwrap();
                tokio::spawn(async move {
                    loop {
                        let Ok((socket, _)) = listener.accept().await else {
                            break;
                        };
                        let peek_entered = Arc::clone(&peek_entered);
                        let release_tail = Arc::clone(&release_tail);
                        let gw_hits = Arc::clone(&gw_hits);
                        tokio::spawn(async move {
                            let io = TokioIo::new(socket);
                            let svc = service_fn(move |_req: Request<hyper::body::Incoming>| {
                                let peek_entered = Arc::clone(&peek_entered);
                                let release_tail = Arc::clone(&release_tail);
                                let gw_hits = Arc::clone(&gw_hits);
                                async move {
                                    gw_hits.fetch_add(1, Ordering::SeqCst);
                                    let body_stream = futures_util::stream::unfold(
                                        (0u8, peek_entered, release_tail),
                                        |(step, entered, rel)| async move {
                                            match step {
                                                0 => {
                                                    entered.notify_one();
                                                    Some((
                                                        Ok::<_, Infallible>(Frame::data(
                                                            Bytes::from_static(
                                                                br#"{"code":"share_"#,
                                                            ),
                                                        )),
                                                        (1, entered, rel),
                                                    ))
                                                }
                                                1 => {
                                                    rel.notified().await;
                                                    Some((
                                                        Ok::<_, Infallible>(Frame::data(
                                                            Bytes::from_static(br#"revoked"}"#),
                                                        )),
                                                        (2, entered, rel),
                                                    ))
                                                }
                                                _ => None,
                                            }
                                        },
                                    );
                                    let mut resp =
                                        Response::new(StreamBody::new(body_stream).boxed_unsync());
                                    *resp.status_mut() = StatusCode::FORBIDDEN;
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
                lease_id: "ls-drop-in-peek".into(),
                route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-drop-in-peek"))
                    .unwrap(),
                grant: "pddg_drop_in_peek".into(),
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
            .add_root_certificate(ca.clone())
            .build()
            .unwrap();
        let cancellable = reqwest::Client::builder()
            .no_gzip()
            .proxy(reqwest::Proxy::all(&proxy.url).unwrap())
            .add_root_certificate(ca)
            .build()
            .unwrap();

        rt.block_on(async {
            let f = tokio::spawn(async move {
                let _ = cancellable
                    .post("https://daily-cloudcode-pa.googleapis.com/v1internal:bodyInPeekCancel")
                    .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                    .body("{}")
                    .send()
                    .await;
            });
            tokio::time::timeout(Duration::from_secs(2), peek_entered.notified())
                .await
                .unwrap();
            tokio::time::sleep(Duration::from_millis(25)).await;

            // Cancel client DURING the initial 500ms peek of a body-only 403!
            f.abort();
            let _ = f.await;
            tokio::time::sleep(Duration::from_millis(25)).await;

            // Release chunk 2 + EOF -> detached pump MUST still latch share_revoked!
            release_tail.notify_one();
            let deadline = tokio::time::Instant::now() + Duration::from_secs(2);
            while notices.lock().unwrap().is_empty() && tokio::time::Instant::now() < deadline {
                tokio::time::sleep(Duration::from_millis(10)).await;
            }
            assert_eq!(
                notices.lock().unwrap().as_slice(),
                &[SESSION_ENDED_STDERR_NOTICE.to_string()],
                "cancelling body-only 403 during initial peek must still latch when body finishes"
            );
            assert_eq!(
                hb_stops.lock().unwrap().as_slice(),
                &["ls-drop-in-peek".to_string()]
            );

            let follow = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:listExperiments")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap();
            assert_eq!(follow.status(), StatusCode::FORBIDDEN);
            assert_eq!(
                follow.json::<Value>().await.unwrap()["code"],
                "share_revoked"
            );
            assert_eq!(gw_hits.load(Ordering::SeqCst), 1);
        });
    }

    // Subcase C: Failed rotatable 403 (X-PDD-Lease-Invalid: 1, reacquire returns None) with
    // slow definitive body completing AFTER 500ms where client drops response before EOF!
    {
        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap();

        let gw_hits = Arc::new(AtomicUsize::new(0));
        let release_tail = Arc::new(Notify::new());
        let gw_addr = rt.block_on({
            let gw_hits = Arc::clone(&gw_hits);
            let release_tail = Arc::clone(&release_tail);
            async move {
                let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
                let addr = listener.local_addr().unwrap();
                tokio::spawn(async move {
                    loop {
                        let Ok((socket, _)) = listener.accept().await else {
                            break;
                        };
                        let gw_hits = Arc::clone(&gw_hits);
                        let release_tail = Arc::clone(&release_tail);
                        tokio::spawn(async move {
                            let io = TokioIo::new(socket);
                            let svc = service_fn(move |_req: Request<hyper::body::Incoming>| {
                                let gw_hits = Arc::clone(&gw_hits);
                                let release_tail = Arc::clone(&release_tail);
                                async move {
                                    gw_hits.fetch_add(1, Ordering::SeqCst);
                                    let body_stream = futures_util::stream::unfold(
                                        (0u8, release_tail),
                                        |(step, rel)| async move {
                                            match step {
                                                0 => Some((
                                                    Ok::<_, Infallible>(Frame::data(
                                                        Bytes::from_static(br#"{"code":"lease_"#),
                                                    )),
                                                    (1, rel),
                                                )),
                                                1 => {
                                                    rel.notified().await;
                                                    Some((
                                                        Ok::<_, Infallible>(Frame::data(
                                                            Bytes::from_static(br#"expired"}"#),
                                                        )),
                                                        (2, rel),
                                                    ))
                                                }
                                                _ => None,
                                            }
                                        },
                                    );
                                    let mut resp =
                                        Response::new(StreamBody::new(body_stream).boxed_unsync());
                                    *resp.status_mut() = StatusCode::FORBIDDEN;
                                    resp.headers_mut().insert(
                                        HeaderName::from_static(LEASE_INVALID_HEADER),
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
                lease_id: "ls-rot-fail-drop".into(),
                route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-rot-fail-drop"))
                    .unwrap(),
                grant: "pddg_rot_fail_drop".into(),
            },
            SessionProxyHooks {
                reacquire_lease: Some(Arc::new(|| None)),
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
            .add_root_certificate(ca.clone())
            .build()
            .unwrap();
        let drop_client = reqwest::Client::builder()
            .no_gzip()
            .proxy(reqwest::Proxy::all(&proxy.url).unwrap())
            .add_root_certificate(ca)
            .build()
            .unwrap();

        rt.block_on(async {
            let resp = tokio::time::timeout(
                Duration::from_secs(2),
                drop_client
                    .post("https://daily-cloudcode-pa.googleapis.com/v1internal:rotFailDrop")
                    .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                    .body("{}")
                    .send(),
            )
            .await
            .unwrap()
            .unwrap();
            assert_eq!(resp.status(), StatusCode::FORBIDDEN);
            drop(resp);
            drop(drop_client);
            tokio::time::sleep(Duration::from_millis(40)).await;
            assert!(notices.lock().unwrap().is_empty());

            release_tail.notify_one();
            let deadline = tokio::time::Instant::now() + Duration::from_secs(2);
            while notices.lock().unwrap().is_empty() && tokio::time::Instant::now() < deadline {
                tokio::time::sleep(Duration::from_millis(10)).await;
            }
            assert_eq!(
                notices.lock().unwrap().as_slice(),
                &[SESSION_ENDED_STDERR_NOTICE.to_string()],
                "dropping failed rotatable 403 with slow definitive body must still latch at EOF"
            );
            assert_eq!(
                hb_stops.lock().unwrap().as_slice(),
                &["ls-rot-fail-drop".to_string()]
            );

            let follow = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:listExperiments")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap();
            assert_eq!(follow.status(), StatusCode::FORBIDDEN);
            assert_eq!(
                follow.json::<Value>().await.unwrap()["code"],
                "lease_expired"
            );
            assert_eq!(gw_hits.load(Ordering::SeqCst), 1);
        });
    }
}

#[test]
fn live_proxy_stale_buffered_leader_429_after_rotation_never_purges_new_lease_cache() {
    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    let old_leader_entered = Arc::new(Notify::new());
    let release_old_leader = Arc::new(Notify::new());
    let new_fetch_hits = Arc::new(AtomicUsize::new(0));
    let gw_addr = rt.block_on({
        let old_leader_entered = Arc::clone(&old_leader_entered);
        let release_old_leader = Arc::clone(&release_old_leader);
        let new_fetch_hits = Arc::clone(&new_fetch_hits);
        async move {
            let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let addr = listener.local_addr().unwrap();
            tokio::spawn(async move {
                loop {
                    let Ok((socket, _)) = listener.accept().await else {
                        break;
                    };
                    let old_leader_entered = Arc::clone(&old_leader_entered);
                    let release_old_leader = Arc::clone(&release_old_leader);
                    let new_fetch_hits = Arc::clone(&new_fetch_hits);
                    tokio::spawn(async move {
                        let io = TokioIo::new(socket);
                        let svc = service_fn(move |req: Request<hyper::body::Incoming>| {
                            let old_leader_entered = Arc::clone(&old_leader_entered);
                            let release_old_leader = Arc::clone(&release_old_leader);
                            let new_fetch_hits = Arc::clone(&new_fetch_hits);
                            async move {
                                let path = req.uri().path().to_string();
                                if path.contains("/ls-atomic-old/") && path.contains("fetchConfig")
                                {
                                    old_leader_entered.notify_one();
                                    release_old_leader.notified().await;
                                    let mut resp = Response::new(
                                        Full::new(Bytes::from_static(br#"{"error":"quota"}"#))
                                            .map_err(|never| match never {})
                                            .boxed_unsync(),
                                    );
                                    *resp.status_mut() = StatusCode::TOO_MANY_REQUESTS;
                                    return Ok::<_, Infallible>(resp);
                                }
                                if path.contains("triggerRotate") {
                                    let mut resp = Response::new(
                                        Full::new(Bytes::from_static(br#"{"error":"rotate"}"#))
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
                                if path.contains("/ls-atomic-new/") && path.contains("fetchConfig")
                                {
                                    new_fetch_hits.fetch_add(1, Ordering::SeqCst);
                                }
                                let resp = Response::new(
                                    Full::new(Bytes::from(format!(r#"{{"path":"{path}"}}"#)))
                                        .map_err(|never| match never {})
                                        .boxed_unsync(),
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

    let dedupe = Arc::new(DedupeCache::new());
    let dir = tempfile::tempdir().unwrap();
    let proxy = SessionProxy::start_with_hooks(
        dir.path(),
        LeaseRoute {
            lease_id: "ls-atomic-old".into(),
            route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-atomic-old")).unwrap(),
            grant: "pddg_atomic_old".into(),
        },
        SessionProxyHooks {
            reacquire_lease: Some(Arc::new(move || {
                Some(LeaseRoute {
                    lease_id: "ls-atomic-new".into(),
                    route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-atomic-new"))
                        .unwrap(),
                    grant: "pddg_atomic_new".into(),
                })
            })),
            ..Default::default()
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
        let c_old = client.clone();
        let f_old = tokio::spawn(async move {
            c_old
                .get("https://aicode.googleapis.com/v1alpha:fetchConfig")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .send()
                .await
                .unwrap()
        });
        tokio::time::timeout(Duration::from_secs(2), old_leader_entered.notified())
            .await
            .unwrap();

        let r_rot = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:triggerRotate")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(r_rot.status(), StatusCode::FORBIDDEN);
        let _ = r_rot.bytes().await.unwrap();

        let cfg_new = client
            .get("https://aicode.googleapis.com/v1alpha:fetchConfig")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .send()
            .await
            .unwrap();
        assert_eq!(cfg_new.status(), StatusCode::OK);
        assert!(cfg_new
            .text()
            .await
            .unwrap()
            .contains("/v1/agy-gateway/ls-atomic-new/"));
        assert_eq!(dedupe.entry_count(), 1);
        assert_eq!(new_fetch_hits.load(Ordering::SeqCst), 1);

        release_old_leader.notify_one();
        let r_old = f_old.await.unwrap();
        assert_eq!(r_old.status(), StatusCode::TOO_MANY_REQUESTS);
        let _ = r_old.bytes().await.unwrap();

        assert_eq!(
            dedupe.entry_count(),
            1,
            "stale leader 429 from retired lease must never purge newly rotated lease's cache"
        );
        let cfg_cached = client
            .get("https://aicode.googleapis.com/v1alpha:fetchConfig")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .send()
            .await
            .unwrap();
        assert_eq!(cfg_cached.status(), StatusCode::OK);
        let _ = cfg_cached.bytes().await.unwrap();
        assert_eq!(new_fetch_hits.load(Ordering::SeqCst), 1);
    });
}

#[test]
fn router_snapshot_gate_and_lookup_dedupe_retains_session_end_lock_through_lookup_or_begin() {
    let dir = tempfile::tempdir().unwrap();
    let (tls, _ca_cert) = super::session_tls(dir.path()).unwrap();
    let dedupe = Arc::new(DedupeCache::new());
    let router = Arc::new(super::Router {
        upstream: reqwest::Client::builder()
            .no_proxy()
            .no_gzip()
            .build()
            .unwrap(),
        lease_route: Arc::new(std::sync::RwLock::new(LeaseRoute {
            lease_id: "ls-atomic-gate".into(),
            route: Url::parse("http://127.0.0.1:9999/v1/agy-gateway/ls-atomic-gate").unwrap(),
            grant: "pddg_atomic_gate".into(),
        })),
        proxy_auth: "Basic dGVzdDp0ZXN0".into(),
        userinfo_path: "/__pdd_agy_userinfo/test".into(),
        tls,
        invalidate_lease: None,
        invalidate_ended_lease: None,
        reacquire_lease: None,
        stop_heartbeat: None,
        notice_sink: None,
        reacquire_lock: Arc::new(tokio::sync::Mutex::new(())),
        direct_upstream: None,
        upstream_proxy: UpstreamProxyConfig::default(),
        dedupe: Arc::clone(&dedupe),
        session_end: Arc::new(Mutex::new(SessionEndState::default())),
        detached_inspection_timeout: super::DETACHED_INSPECTION_TIMEOUT,
        reacquire_waiters: Arc::new(AtomicUsize::new(0)),
        published_403_bodies: Arc::new(AtomicUsize::new(0)),
        overflowed_403_bodies: Arc::new(AtomicUsize::new(0)),
    });

    // Hold `dedupe.inner` so Thread 1 enters `snapshot_gate_and_lookup_dedupe`, passes
    // `check_session_gate`, and blocks at `lookup_or_begin`.
    let dedupe_blocker = dedupe.hold_inner_lock_for_test();
    let (started_tx, started_rx) = std::sync::mpsc::channel();
    let r1 = Arc::clone(&router);
    let t1 = std::thread::spawn(move || {
        started_tx.send(()).unwrap();
        let (_lease, _url, generation, local, lookup) = r1
            .snapshot_gate_and_lookup_dedupe(
                "daily-cloudcode-pa.googleapis.com",
                "/v1internal:loadCodeAssist",
                "POST",
                "/v1internal:loadCodeAssist",
                None,
                super::dedupe::EMPTY_BODY_SHA256,
                0,
                Some("gzip"),
                false,
            )
            .unwrap();
        assert!(local.is_none());
        assert_eq!(generation, 0);
        // Keep the guard alive only long enough to verify it became a FetchLeader in gen 0,
        // then drop cleanly before returning.
        assert!(matches!(
            lookup,
            Some(super::dedupe::LiveLookup::FetchLeader(_))
        ));
    });

    started_rx.recv_timeout(Duration::from_secs(2)).unwrap();
    // Wait until Thread 1 has acquired `session_end` and parked on `dedupe.inner`.
    let wait_deadline = std::time::Instant::now() + Duration::from_secs(2);
    loop {
        if matches!(
            router.session_end.try_lock(),
            Err(std::sync::TryLockError::WouldBlock)
        ) {
            break;
        }
        assert!(
            std::time::Instant::now() < wait_deadline,
            "snapshot_gate_and_lookup_dedupe must retain session_end lock through lookup_or_begin"
        );
        std::thread::sleep(Duration::from_millis(1));
    }
    // Verify it STAYS held (not transiently locked before `drop(end_guard)`).
    std::thread::sleep(Duration::from_millis(30));
    assert!(
        matches!(
            router.session_end.try_lock(),
            Err(std::sync::TryLockError::WouldBlock)
        ),
        "session_end must remain locked while blocked inside dedupe.lookup_or_begin"
    );

    // Concurrently run the terminal latch+purge sequence (same lock order as commit_403_transition:
    // lease_route.read() -> session_end.lock() -> dedupe.purge()).
    let r2 = Arc::clone(&router);
    let t2 = std::thread::spawn(move || {
        let route_guard = r2.lease_route.read().unwrap();
        let mut end_guard = r2.session_end.lock().unwrap();
        let out = record_gateway_response(
            &mut end_guard,
            &RecordGatewayResponseInput {
                is_gateway_route: true,
                lease_id: Some("ls-atomic-gate"),
                active_lease_id: Some(&route_guard.lease_id),
                status: Some(403),
                network_error: false,
                lease_invalid_header: true,
                no_retry_header: false,
                error_code: Some("lease_revoked"),
                reacquire_succeeded: false,
            },
        );
        assert!(out.session_ended);
        assert!(out.purge_dedupe_cache);
        r2.dedupe.purge(super::PurgeReason::LeaseInvalidHeader);
    });

    // Release `dedupe.inner` so Thread 1 registers in gen 0 and drops `end_guard`, followed
    // immediately by Thread 2 latching and purging to gen 1.
    drop(dedupe_blocker);
    t1.join().unwrap();
    t2.join().unwrap();

    assert_eq!(dedupe.generation(), 1);
    assert_eq!(
        dedupe.in_flight_count(),
        0,
        "no pre-latch flight may leak into the post-latch generation"
    );
    let (_lease, _url, gen_after, local_after, lookup_after) = router
        .snapshot_gate_and_lookup_dedupe(
            "daily-cloudcode-pa.googleapis.com",
            "/v1internal:loadCodeAssist",
            "POST",
            "/v1internal:loadCodeAssist",
            None,
            super::dedupe::EMPTY_BODY_SHA256,
            0,
            Some("gzip"),
            false,
        )
        .unwrap();
    assert_eq!(
        gen_after, 0,
        "ended requests must bypass dedupe cache completely without reading generation"
    );
    assert!(local_after.is_some());
    assert!(lookup_after.is_none());
    assert_eq!(dedupe.in_flight_count(), 0);
}

#[test]
fn live_proxy_detached_drain_deadline_anchored_at_disconnect_during_slow_failed_reacquire() {
    use http_body_util::StreamBody;
    use hyper::body::Frame;
    use std::sync::atomic::AtomicBool;

    struct DropNotifier(Arc<Notify>);
    impl Drop for DropNotifier {
        fn drop(&mut self) {
            self.0.notify_one();
        }
    }

    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    let stream_dropped = Arc::new(Notify::new());
    let gw_addr = rt.block_on({
        let stream_dropped = Arc::clone(&stream_dropped);
        async move {
            let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let addr = listener.local_addr().unwrap();
            tokio::spawn(async move {
                loop {
                    let Ok((stream, _)) = listener.accept().await else {
                        break;
                    };
                    let stream_dropped = Arc::clone(&stream_dropped);
                    tokio::spawn(async move {
                        let io = TokioIo::new(stream);
                        let svc = service_fn(move |req: Request<hyper::body::Incoming>| {
                            let stream_dropped = Arc::clone(&stream_dropped);
                            async move {
                                // Drain the request body so hyper's HTTP/1.1 connection enters
                                // keep-alive read watching instead of closing read-side early on a
                                // split TCP packet, ensuring peer FIN drops `body_stream` reliably.
                                let _ = req.into_body().collect().await;
                                let guard = DropNotifier(stream_dropped);
                                let body_stream = futures_util::stream::unfold(
                                    (0u8, guard),
                                    |(step, guard)| async move {
                                        match step {
                                            0 => Some((
                                                Ok::<_, Infallible>(Frame::data(
                                                    Bytes::from_static(br#"{"error":"#),
                                                )),
                                                (1, guard),
                                            )),
                                            _ => {
                                                let _keep_alive = guard;
                                                futures_util::future::pending::<()>().await;
                                                None
                                            }
                                        }
                                    },
                                );
                                let mut resp =
                                    Response::new(StreamBody::new(body_stream).boxed_unsync());
                                *resp.status_mut() = StatusCode::FORBIDDEN;
                                resp.headers_mut().insert(
                                    HeaderName::from_static(LEASE_INVALID_HEADER),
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
    let reacquire_started = Arc::new(Notify::new());
    let reacquire_finished = Arc::new(AtomicBool::new(false));
    let rs_cb = Arc::clone(&reacquire_started);
    let rf_cb = Arc::clone(&reacquire_finished);

    // Detached drain cap = 400ms; blocking failed reacquire = 300ms.
    // Anchoring at disconnect means total upstream hold after disconnect is ~400ms (NOT 700ms).
    let proxy = SessionProxy::start_with_hooks_and_detached_timeout(
        dir.path(),
        LeaseRoute {
            lease_id: "ls-anchor-disc".into(),
            route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-anchor-disc")).unwrap(),
            grant: "pddg_anchor_disc".into(),
        },
        SessionProxyHooks {
            reacquire_lease: Some(Arc::new(move || {
                rs_cb.notify_one();
                std::thread::sleep(Duration::from_millis(300));
                rf_cb.store(true, Ordering::SeqCst);
                None
            })),
            ..Default::default()
        },
        None,
        UpstreamProxyConfig::default(),
        Arc::new(DedupeCache::new()),
        Duration::from_millis(400),
    )
    .unwrap();

    let ca = reqwest::Certificate::from_pem(&std::fs::read(&proxy.ca_cert).unwrap()).unwrap();
    let drop_client = reqwest::Client::builder()
        .no_gzip()
        .pool_max_idle_per_host(0)
        .proxy(reqwest::Proxy::all(&proxy.url).unwrap())
        .add_root_certificate(ca)
        .build()
        .unwrap();

    rt.block_on(async {
        let req_task = tokio::spawn(async move {
            let _ = drop_client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:streamGenerateContent")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await;
        });

        tokio::time::timeout(Duration::from_secs(3), reacquire_started.notified())
            .await
            .expect("blocking reacquire must start after 500ms peek");

        let disconnected_at = std::time::Instant::now();
        req_task.abort();
        let _ = req_task.await;

        tokio::time::timeout(Duration::from_secs(2), stream_dropped.notified())
            .await
            .expect("abandoned upstream stream must be dropped at detached deadline");
        let elapsed = disconnected_at.elapsed();

        assert!(
            reacquire_finished.load(Ordering::SeqCst),
            "blocking reacquire must finish despite downstream disconnect"
        );
        assert!(
            elapsed < Duration::from_millis(600),
            "abandoned upstream drain must be anchored at disconnect (~400ms), not post-commit (~700ms); got {elapsed:?}"
        );
        assert!(
            elapsed >= Duration::from_millis(320),
            "abandoned upstream drain should stay open for the detached window before timing out; got {elapsed:?}"
        );
    });
}

#[test]
fn live_proxy_detached_drain_drops_upstream_at_deadline_even_when_reacquire_outlives_cap() {
    use http_body_util::StreamBody;
    use hyper::body::Frame;

    struct DropNotifier(Arc<Notify>);
    impl Drop for DropNotifier {
        fn drop(&mut self) {
            self.0.notify_one();
        }
    }

    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    let stream_dropped = Arc::new(Notify::new());
    let gw_addr = rt.block_on({
        let stream_dropped = Arc::clone(&stream_dropped);
        async move {
            let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let addr = listener.local_addr().unwrap();
            tokio::spawn(async move {
                loop {
                    let Ok((stream, _)) = listener.accept().await else {
                        break;
                    };
                    let stream_dropped = Arc::clone(&stream_dropped);
                    tokio::spawn(async move {
                        let io = TokioIo::new(stream);
                        let svc = service_fn(move |req: Request<hyper::body::Incoming>| {
                            let stream_dropped = Arc::clone(&stream_dropped);
                            let path = req.uri().path().to_string();
                            async move {
                                // Drain the request body so hyper's HTTP/1.1 connection stays in
                                // read-watch mode even when TCP headers and body arrive in separate
                                // segments, ensuring peer FIN reliably drops `body_stream`.
                                let _ = req.into_body().collect().await;
                                if path.contains("/ls-outlive-2/") {
                                    let body = Full::new(Bytes::from(format!(
                                        r#"{{"rotated_path":"{path}"}}"#
                                    )))
                                    .map_err(|never| match never {})
                                    .boxed_unsync();
                                    let mut resp = Response::new(body);
                                    *resp.status_mut() = StatusCode::OK;
                                    return Ok::<_, Infallible>(resp);
                                }
                                let guard = DropNotifier(stream_dropped);
                                let body_stream = futures_util::stream::unfold(
                                    (0u8, guard),
                                    |(step, guard)| async move {
                                        match step {
                                            0 => Some((
                                                Ok::<_, Infallible>(Frame::data(
                                                    Bytes::from_static(br#"{"error":"#),
                                                )),
                                                (1, guard),
                                            )),
                                            _ => {
                                                let _keep_alive = guard;
                                                futures_util::future::pending::<()>().await;
                                                None
                                            }
                                        }
                                    },
                                );
                                let mut resp =
                                    Response::new(StreamBody::new(body_stream).boxed_unsync());
                                *resp.status_mut() = StatusCode::FORBIDDEN;
                                resp.headers_mut().insert(
                                    HeaderName::from_static(LEASE_INVALID_HEADER),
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
    let reacquire_started = Arc::new(Notify::new());
    let reacquire_done = Arc::new(Notify::new());
    let (release_reacquire_tx, release_reacquire_rx) = std::sync::mpsc::channel::<()>();
    let release_reacquire_rx = Arc::new(Mutex::new(Some(release_reacquire_rx)));
    let rs_cb = Arc::clone(&reacquire_started);
    let rd_cb = Arc::clone(&reacquire_done);
    let gw_route_2 = Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-outlive-2")).unwrap();

    // Detached drain cap = 200ms while blocking reacquire stays parked on a channel barrier.
    let proxy = SessionProxy::start_with_hooks_and_detached_timeout(
        dir.path(),
        LeaseRoute {
            lease_id: "ls-outlive-1".into(),
            route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-outlive-1")).unwrap(),
            grant: "pddg_outlive_1".into(),
        },
        SessionProxyHooks {
            reacquire_lease: Some(Arc::new(move || {
                rs_cb.notify_one();
                if let Some(rx) = release_reacquire_rx.lock().unwrap().take() {
                    let _ = rx.recv_timeout(Duration::from_secs(5));
                }
                rd_cb.notify_one();
                Some(LeaseRoute {
                    lease_id: "ls-outlive-2".into(),
                    route: gw_route_2.clone(),
                    grant: "pddg_outlive_2".into(),
                })
            })),
            ..Default::default()
        },
        None,
        UpstreamProxyConfig::default(),
        Arc::new(DedupeCache::new()),
        Duration::from_millis(200),
    )
    .unwrap();

    let ca = reqwest::Certificate::from_pem(&std::fs::read(&proxy.ca_cert).unwrap()).unwrap();
    let drop_client = reqwest::Client::builder()
        .no_gzip()
        .pool_max_idle_per_host(0)
        .proxy(reqwest::Proxy::all(&proxy.url).unwrap())
        .add_root_certificate(ca.clone())
        .build()
        .unwrap();
    let client = reqwest::Client::builder()
        .no_gzip()
        .proxy(reqwest::Proxy::all(&proxy.url).unwrap())
        .add_root_certificate(ca)
        .build()
        .unwrap();

    rt.block_on(async {
        let req_task = tokio::spawn(async move {
            let _ = drop_client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:streamGenerateContent")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await;
        });

        tokio::time::timeout(Duration::from_secs(3), reacquire_started.notified())
            .await
            .expect("blocking reacquire must start after 500ms peek");

        req_task.abort();
        let _ = req_task.await;

        // Upstream stream MUST be dropped at the 200ms detached deadline WHILE reacquire is still
        // blocked on `release_reacquire_tx`!
        tokio::time::timeout(Duration::from_millis(800), stream_dropped.notified())
            .await
            .expect("abandoned upstream stream must drop at detached deadline even while reacquire is still running");

        // Now release the blocked reacquire -> detached commit task MUST still complete and
        // publish `ls-outlive-2`!
        release_reacquire_tx.send(()).unwrap();
        tokio::time::timeout(Duration::from_secs(2), reacquire_done.notified())
            .await
            .expect("detached reacquire task must complete after upstream drain timed out");

        // Poll until the newly rotated route is published and verify requests use `ls-outlive-2`.
        let publish_deadline = tokio::time::Instant::now() + Duration::from_secs(2);
        let mut rotated_ok = false;
        while tokio::time::Instant::now() < publish_deadline {
            let resp = client
                .get("https://aicode.googleapis.com/v1alpha:fetchConfig")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .send()
                .await
                .unwrap();
            if resp.status() == StatusCode::OK {
                let body = resp.text().await.unwrap();
                if body.contains("/ls-outlive-2/") {
                    rotated_ok = true;
                    break;
                }
            }
            tokio::time::sleep(Duration::from_millis(10)).await;
        }
        assert!(
            rotated_ok,
            "detached rotation commit must still publish ls-outlive-2 after abandoned upstream stream timed out"
        );
    });
}

#[test]
fn live_proxy_detached_completed_revocation_body_survives_failed_reacquire_exceeding_cap() {
    use http_body_util::StreamBody;
    use hyper::body::Frame;

    struct DropNotifier(Arc<Notify>);
    impl Drop for DropNotifier {
        fn drop(&mut self) {
            self.0.notify_one();
        }
    }

    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    let gw_hits = Arc::new(AtomicUsize::new(0));
    let release_body = Arc::new(Notify::new());
    let stream_dropped = Arc::new(Notify::new());
    let gw_addr = rt.block_on({
        let gw_hits = Arc::clone(&gw_hits);
        let release_body = Arc::clone(&release_body);
        let stream_dropped = Arc::clone(&stream_dropped);
        async move {
            let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let addr = listener.local_addr().unwrap();
            tokio::spawn(async move {
                loop {
                    let Ok((stream, _)) = listener.accept().await else {
                        break;
                    };
                    let gw_hits = Arc::clone(&gw_hits);
                    let release_body = Arc::clone(&release_body);
                    let stream_dropped = Arc::clone(&stream_dropped);
                    tokio::spawn(async move {
                        let io = TokioIo::new(stream);
                        let svc = service_fn(move |req: Request<hyper::body::Incoming>| {
                            let gw_hits = Arc::clone(&gw_hits);
                            let release_body = Arc::clone(&release_body);
                            let stream_dropped = Arc::clone(&stream_dropped);
                            async move {
                                let _ = req.into_body().collect().await;
                                gw_hits.fetch_add(1, Ordering::SeqCst);
                                let guard = DropNotifier(stream_dropped);
                                let body_stream = futures_util::stream::unfold(
                                    (0u8, release_body, guard),
                                    |(step, rel, guard)| async move {
                                        match step {
                                            0 => Some((
                                                Ok::<_, Infallible>(Frame::data(
                                                    Bytes::from_static(
                                                        br#"{"error":{"code":"lease_"#,
                                                    ),
                                                )),
                                                (1, rel, guard),
                                            )),
                                            1 => {
                                                rel.notified().await;
                                                Some((
                                                    Ok::<_, Infallible>(Frame::data(
                                                        Bytes::from_static(br#"revoked"}}"#),
                                                    )),
                                                    (2, rel, guard),
                                                ))
                                            }
                                            _ => {
                                                drop(guard);
                                                None
                                            }
                                        }
                                    },
                                );
                                let mut resp =
                                    Response::new(StreamBody::new(body_stream).boxed_unsync());
                                *resp.status_mut() = StatusCode::FORBIDDEN;
                                resp.headers_mut().insert(
                                    HeaderName::from_static(LEASE_INVALID_HEADER),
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
    let invalidated = Arc::new(Mutex::new(Vec::<String>::new()));
    let reacquire_started = Arc::new(Notify::new());
    let (release_reacquire_tx, release_reacquire_rx) = std::sync::mpsc::channel::<()>();
    let release_reacquire_rx = Arc::new(Mutex::new(Some(release_reacquire_rx)));

    let n_cb = Arc::clone(&notices);
    let hb_cb = Arc::clone(&hb_stops);
    let inv_cb = Arc::clone(&invalidated);
    let rs_cb = Arc::clone(&reacquire_started);

    // Detached drain cap = 200ms, while failed re-acquisition will stay blocked >300ms.
    // The definitive JSON body completes inside the 200ms window and MUST be retained until
    // failed recovery resolves so the session latches with `lease_revoked`.
    let proxy = SessionProxy::start_with_hooks_and_detached_timeout(
        dir.path(),
        LeaseRoute {
            lease_id: "ls-survive-cap".into(),
            route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-survive-cap")).unwrap(),
            grant: "pddg_survive_cap".into(),
        },
        SessionProxyHooks {
            invalidate_ended_lease: Some(Arc::new(move |lid| {
                inv_cb.lock().unwrap().push(lid.to_string());
                true
            })),
            reacquire_lease: Some(Arc::new(move || {
                rs_cb.notify_one();
                if let Some(rx) = release_reacquire_rx.lock().unwrap().take() {
                    let _ = rx.recv_timeout(Duration::from_secs(5));
                }
                None
            })),
            stop_heartbeat: Some(Arc::new(move |lid| {
                hb_cb.lock().unwrap().push(lid.to_string());
            })),
            notice_sink: Some(Arc::new(move |m| n_cb.lock().unwrap().push(m.to_string()))),
            ..Default::default()
        },
        None,
        UpstreamProxyConfig::default(),
        Arc::new(DedupeCache::new()),
        Duration::from_millis(200),
    )
    .unwrap();

    let ca = reqwest::Certificate::from_pem(&std::fs::read(&proxy.ca_cert).unwrap()).unwrap();
    let drop_client = reqwest::Client::builder()
        .no_gzip()
        .pool_max_idle_per_host(0)
        .proxy(reqwest::Proxy::all(&proxy.url).unwrap())
        .add_root_certificate(ca.clone())
        .build()
        .unwrap();
    let client = reqwest::Client::builder()
        .no_gzip()
        .proxy(reqwest::Proxy::all(&proxy.url).unwrap())
        .add_root_certificate(ca)
        .build()
        .unwrap();

    rt.block_on(async {
        let req_task = tokio::spawn(async move {
            let _ = drop_client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:streamGenerateContent")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await;
        });

        tokio::time::timeout(Duration::from_secs(3), reacquire_started.notified())
            .await
            .expect("blocking reacquire must start after 500ms peek");

        // 1. Downstream disconnects while re-acquisition is blocked.
        req_task.abort();
        let _ = req_task.await;

        // 2. Upstream completes the definitive `lease_revoked` body inside the 200ms window.
        release_body.notify_one();
        tokio::time::timeout(Duration::from_secs(2), stream_dropped.notified())
            .await
            .expect("upstream stream must finish and drop promptly once body reaches EOF");

        // 3. Keep failed re-acquisition blocked PAST the 200ms detached drain cap.
        tokio::time::sleep(Duration::from_millis(300)).await;
        assert!(
            notices.lock().unwrap().is_empty(),
            "session must not latch before failed recovery resolves"
        );

        // 4. Now let re-acquisition fail -> retained body MUST commit the `lease_revoked` latch,
        // stop heartbeats, invalidate on disk, and emit the single notice!
        release_reacquire_tx.send(()).unwrap();
        let deadline = tokio::time::Instant::now() + Duration::from_secs(2);
        while (notices.lock().unwrap().is_empty()
            || hb_stops.lock().unwrap().is_empty()
            || invalidated.lock().unwrap().is_empty())
            && tokio::time::Instant::now() < deadline
        {
            tokio::time::sleep(Duration::from_millis(10)).await;
        }
        assert_eq!(
            notices.lock().unwrap().as_slice(),
            &[SESSION_ENDED_STDERR_NOTICE.to_string()],
            "completed definitive body drained during recovery must latch once recovery fails past the cap"
        );
        assert_eq!(
            hb_stops.lock().unwrap().as_slice(),
            &["ls-survive-cap".to_string()]
        );
        assert_eq!(
            invalidated.lock().unwrap().as_slice(),
            &["ls-survive-cap".to_string()]
        );

        // 5. Follow-up poll MUST stay strictly local with `lease_revoked` and zero extra upstream hits!
        let follow = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:loadCodeAssist")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(follow.status(), StatusCode::FORBIDDEN);
        let follow_json: Value = follow.json().await.unwrap();
        assert_eq!(follow_json["code"], "lease_revoked");
        assert_eq!(gw_hits.load(Ordering::SeqCst), 1);
    });
}

#[test]
fn live_proxy_singleflight_waiter_revalidates_gate_on_healthy_and_post_latch_paths() {
    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    let lca_hits = Arc::new(AtomicUsize::new(0));
    let leader_entered = Arc::new(Notify::new());
    let release_leader = Arc::new(Notify::new());
    let gw_addr = rt.block_on({
        let lca_hits = Arc::clone(&lca_hits);
        let leader_entered = Arc::clone(&leader_entered);
        let release_leader = Arc::clone(&release_leader);
        async move {
            let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let addr = listener.local_addr().unwrap();
            tokio::spawn(async move {
                loop {
                    let Ok((stream, _)) = listener.accept().await else {
                        break;
                    };
                    let lca_hits = Arc::clone(&lca_hits);
                    let leader_entered = Arc::clone(&leader_entered);
                    let release_leader = Arc::clone(&release_leader);
                    tokio::spawn(async move {
                        let io = TokioIo::new(stream);
                        let svc = service_fn(move |_req: Request<hyper::body::Incoming>| {
                            let lca_hits = Arc::clone(&lca_hits);
                            let leader_entered = Arc::clone(&leader_entered);
                            let release_leader = Arc::clone(&release_leader);
                            async move {
                                lca_hits.fetch_add(1, Ordering::SeqCst);
                                leader_entered.notify_one();
                                release_leader.notified().await;
                                let body = Full::new(Bytes::from_static(br#"{"ok":true}"#))
                                    .map_err(|never| match never {})
                                    .boxed_unsync();
                                let mut resp = Response::new(body);
                                *resp.status_mut() = StatusCode::OK;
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
    let dedupe = Arc::new(DedupeCache::new());
    let proxy = SessionProxy::start_with_hooks(
        dir.path(),
        LeaseRoute {
            lease_id: "ls-sf-reval".into(),
            route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-sf-reval")).unwrap(),
            grant: "pddg_sf_reval".into(),
        },
        SessionProxyHooks::default(),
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
        // Verify healthy singleflight waiter still replays cached 200 after post-wait revalidation
        // (same lease_id, same generation, unlatched) with exactly 1 upstream hit.
        let c1 = client.clone();
        let c2 = client.clone();
        let f1 = tokio::spawn(async move {
            c1.post("https://daily-cloudcode-pa.googleapis.com/v1internal:loadCodeAssist")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap()
        });
        tokio::time::timeout(Duration::from_secs(3), leader_entered.notified())
            .await
            .expect("leader must reach upstream");
        let f2 = tokio::spawn(async move {
            c2.post("https://daily-cloudcode-pa.googleapis.com/v1internal:loadCodeAssist")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap()
        });
        let waiter_deadline = std::time::Instant::now() + Duration::from_secs(3);
        while dedupe.singleflight_waiter_count() < 1 {
            assert!(std::time::Instant::now() < waiter_deadline);
            tokio::time::sleep(Duration::from_millis(2)).await;
        }
        release_leader.notify_one();
        let (r1, r2) = tokio::join!(f1, f2);
        assert_eq!(r1.unwrap().status(), StatusCode::OK);
        assert_eq!(r2.unwrap().status(), StatusCode::OK);
        assert_eq!(
            lca_hits.load(Ordering::SeqCst),
            1,
            "healthy singleflight waiter must replay stored 200 after post-wait revalidation"
        );
    });
}

#[test]
fn live_proxy_blocked_notice_writer_does_not_stall_invalidation_response_or_shutdown() {
    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    let gw_hits = Arc::new(AtomicUsize::new(0));
    let gw_addr = rt.block_on({
        let gw_hits = Arc::clone(&gw_hits);
        async move {
            let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let addr = listener.local_addr().unwrap();
            tokio::spawn(async move {
                loop {
                    let Ok((stream, _)) = listener.accept().await else {
                        break;
                    };
                    let gw_hits = Arc::clone(&gw_hits);
                    tokio::spawn(async move {
                        let io = TokioIo::new(stream);
                        let svc = service_fn(move |_req: Request<hyper::body::Incoming>| {
                            let gw_hits = Arc::clone(&gw_hits);
                            async move {
                                gw_hits.fetch_add(1, Ordering::SeqCst);
                                let body = Full::new(Bytes::from_static(
                                    br#"{"code":"gateway_grant_revoked"}"#,
                                ))
                                .map_err(|never| match never {})
                                .boxed_unsync();
                                let mut resp = Response::new(body);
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
    let invalidated = Arc::new(Mutex::new(Vec::<String>::new()));
    let hb_stops = Arc::new(Mutex::new(Vec::<String>::new()));
    let notice_entered = Arc::new(Notify::new());
    let (unblock_notice_tx, unblock_notice_rx) = std::sync::mpsc::channel::<()>();
    let unblock_notice_rx = Arc::new(Mutex::new(Some(unblock_notice_rx)));

    let inv_cb = Arc::clone(&invalidated);
    let hb_cb = Arc::clone(&hb_stops);
    let ne_cb = Arc::clone(&notice_entered);

    let proxy = SessionProxy::start_with_hooks(
        dir.path(),
        LeaseRoute {
            lease_id: "ls-blocked-notice".into(),
            route: Url::parse(&format!(
                "http://{gw_addr}/v1/agy-gateway/ls-blocked-notice"
            ))
            .unwrap(),
            grant: "pddg_blocked_notice".into(),
        },
        SessionProxyHooks {
            invalidate_ended_lease: Some(Arc::new(move |lid| {
                inv_cb.lock().unwrap().push(lid.to_string());
                true
            })),
            stop_heartbeat: Some(Arc::new(move |lid| {
                hb_cb.lock().unwrap().push(lid.to_string());
            })),
            // Deliberately block notice writer indefinitely until end of test!
            notice_sink: Some(Arc::new(move |_msg| {
                ne_cb.notify_one();
                if let Some(rx) = unblock_notice_rx.lock().unwrap().take() {
                    let _ = rx.recv_timeout(Duration::from_secs(10));
                }
            })),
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
        let resp = tokio::time::timeout(
            Duration::from_secs(2),
            client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:loadCodeAssist")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send(),
        )
        .await
        .expect("403 response must complete promptly even when stderr/notice writer is blocked")
        .unwrap();
        assert_eq!(resp.status(), StatusCode::FORBIDDEN);
        let _ = resp.bytes().await.unwrap();
        assert!(
            start.elapsed() < Duration::from_millis(500),
            "blocked notice writer must not stall response completion; took {:?}",
            start.elapsed()
        );

        // Ensure notice thread actually entered and is currently blocked.
        tokio::time::timeout(Duration::from_secs(1), notice_entered.notified())
            .await
            .expect("notice writer thread must have started");

        // Critical cleanup (invalidation + heartbeat stop + latch) MUST already have completed
        // BEFORE the blocked notice writer ever returns!
        assert_eq!(
            invalidated.lock().unwrap().as_slice(),
            &["ls-blocked-notice".to_string()],
            "disk invalidation must complete before blocked notice writer returns"
        );
        assert_eq!(
            hb_stops.lock().unwrap().as_slice(),
            &["ls-blocked-notice".to_string()],
            "heartbeat stop must complete before blocked notice writer returns"
        );

        // Follow-up poll MUST immediately return local 403 without blocking or hitting upstream.
        let follow = tokio::time::timeout(
            Duration::from_millis(500),
            client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:listExperiments")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send(),
        )
        .await
        .expect("follow-up poll must stay unblocked while notice writer is wedged")
        .unwrap();
        assert_eq!(follow.status(), StatusCode::FORBIDDEN);
        assert_eq!(gw_hits.load(Ordering::SeqCst), 1);
    });

    // Dropping SessionProxy MUST NOT hang waiting on the blocked notice writer!
    let drop_start = std::time::Instant::now();
    drop(proxy);
    assert!(
        drop_start.elapsed() < Duration::from_millis(500),
        "proxy shutdown must not hang on a blocked notice writer; took {:?}",
        drop_start.elapsed()
    );
    let _ = unblock_notice_tx.send(());
}

#[test]
fn live_proxy_completed_body_commits_before_unlock_blocking_queued_rotation() {
    use http_body_util::StreamBody;
    use hyper::body::Frame;

    struct DropNotifier(Arc<Notify>);
    impl Drop for DropNotifier {
        fn drop(&mut self) {
            self.0.notify_one();
        }
    }

    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    let gw_hits = Arc::new(AtomicUsize::new(0));
    let req2_served = Arc::new(Notify::new());
    let release_req1_body = Arc::new(Notify::new());
    let req1_stream_dropped = Arc::new(Notify::new());
    let gw_addr = rt.block_on({
        let gw_hits = Arc::clone(&gw_hits);
        let req2_served = Arc::clone(&req2_served);
        let release_req1_body = Arc::clone(&release_req1_body);
        let req1_stream_dropped = Arc::clone(&req1_stream_dropped);
        async move {
            let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let addr = listener.local_addr().unwrap();
            tokio::spawn(async move {
                loop {
                    let Ok((stream, _)) = listener.accept().await else {
                        break;
                    };
                    let gw_hits = Arc::clone(&gw_hits);
                    let req2_served = Arc::clone(&req2_served);
                    let release_req1_body = Arc::clone(&release_req1_body);
                    let req1_stream_dropped = Arc::clone(&req1_stream_dropped);
                    tokio::spawn(async move {
                        let io = TokioIo::new(stream);
                        let svc = service_fn(move |req: Request<hyper::body::Incoming>| {
                            let gw_hits = Arc::clone(&gw_hits);
                            let req2_served = Arc::clone(&req2_served);
                            let release_req1_body = Arc::clone(&release_req1_body);
                            let req1_stream_dropped = Arc::clone(&req1_stream_dropped);
                            let path = req.uri().path().to_string();
                            async move {
                                let _ = req.into_body().collect().await;
                                gw_hits.fetch_add(1, Ordering::SeqCst);
                                if path.contains("slowFirst") {
                                    let guard = DropNotifier(req1_stream_dropped);
                                    let body_stream = futures_util::stream::unfold(
                                        (0u8, release_req1_body, guard),
                                        |(step, rel, guard)| async move {
                                            match step {
                                                0 => Some((
                                                    Ok::<_, Infallible>(Frame::data(
                                                        Bytes::from_static(
                                                            br#"{"error":{"code":"lease_"#,
                                                        ),
                                                    )),
                                                    (1, rel, guard),
                                                )),
                                                1 => {
                                                    rel.notified().await;
                                                    Some((
                                                        Ok::<_, Infallible>(Frame::data(
                                                            Bytes::from_static(br#"revoked"}}"#),
                                                        )),
                                                        (2, rel, guard),
                                                    ))
                                                }
                                                _ => {
                                                    drop(guard);
                                                    None
                                                }
                                            }
                                        },
                                    );
                                    let mut resp =
                                        Response::new(StreamBody::new(body_stream).boxed_unsync());
                                    *resp.status_mut() = StatusCode::FORBIDDEN;
                                    resp.headers_mut().insert(
                                        HeaderName::from_static(LEASE_INVALID_HEADER),
                                        HeaderValue::from_static("1"),
                                    );
                                    Ok::<_, Infallible>(resp)
                                } else {
                                    req2_served.notify_one();
                                    let body = Full::new(Bytes::from_static(br#"{}"#))
                                        .map_err(|never| match never {})
                                        .boxed_unsync();
                                    let mut resp = Response::new(body);
                                    *resp.status_mut() = StatusCode::FORBIDDEN;
                                    resp.headers_mut().insert(
                                        HeaderName::from_static(LEASE_INVALID_HEADER),
                                        HeaderValue::from_static("1"),
                                    );
                                    Ok::<_, Infallible>(resp)
                                }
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
    let reacquire_started = Arc::new(Notify::new());
    let (release_reacquire_tx, release_reacquire_rx) = std::sync::mpsc::channel::<()>();
    let release_reacquire_rx = Arc::new(Mutex::new(Some(release_reacquire_rx)));
    let notices = Arc::new(Mutex::new(Vec::<String>::new()));
    let hb_stops = Arc::new(Mutex::new(Vec::<String>::new()));
    let invalidated = Arc::new(Mutex::new(Vec::<String>::new()));

    let rc_cb = Arc::clone(&reacquire_calls);
    let rs_cb = Arc::clone(&reacquire_started);
    let n_cb = Arc::clone(&notices);
    let hb_cb = Arc::clone(&hb_stops);
    let inv_cb = Arc::clone(&invalidated);

    let proxy = SessionProxy::start_with_hooks(
        dir.path(),
        LeaseRoute {
            lease_id: "ls-queued-rot".into(),
            route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-queued-rot")).unwrap(),
            grant: "pddg_queued_rot".into(),
        },
        SessionProxyHooks {
            invalidate_ended_lease: Some(Arc::new(move |lid| {
                inv_cb.lock().unwrap().push(lid.to_string());
                true
            })),
            reacquire_lease: Some(Arc::new(move || {
                let n = rc_cb.fetch_add(1, Ordering::SeqCst);
                if n == 0 {
                    rs_cb.notify_one();
                    if let Some(rx) = release_reacquire_rx.lock().unwrap().take() {
                        let _ = rx.recv_timeout(Duration::from_secs(5));
                    }
                }
                None
            })),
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
        let c1 = client.clone();
        let c2 = client.clone();
        let f1 = tokio::spawn(async move {
            c1.post("https://daily-cloudcode-pa.googleapis.com/v1internal:slowFirst")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap()
        });

        // 1. Wait until Req 1 times out the 500ms peek, acquires `reacquire_lock`, and blocks inside `reacquire()`.
        tokio::time::timeout(Duration::from_secs(3), reacquire_started.notified())
            .await
            .expect("req1 must enter blocking reacquire");

        // 2. Launch Req 2 (rotatable 403 with fast `{}` body) so it queues behind Req 1 on `reacquire_lock`.
        let f2 = tokio::spawn(async move {
            c2.post("https://daily-cloudcode-pa.googleapis.com/v1internal:queuedSecond")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap()
        });
        tokio::time::timeout(Duration::from_secs(2), req2_served.notified())
            .await
            .expect("req2 must reach upstream and queue behind req1 on reacquire_lock");
        // Wait deterministically until Req 2 is actually parked waiting on `reacquire_lock`.
        let queue_deadline = std::time::Instant::now() + Duration::from_secs(2);
        while proxy.reacquire_waiters() < 1 {
            assert!(
                std::time::Instant::now() < queue_deadline,
                "req2 must deterministically queue on reacquire_lock before completing req1 body"
            );
            tokio::time::sleep(Duration::from_millis(2)).await;
        }

        // 3. Complete Req 1's definitive `lease_revoked` body WHILE Req 1 still holds `reacquire_lock`.
        release_req1_body.notify_one();
        tokio::time::timeout(Duration::from_secs(2), req1_stream_dropped.notified())
            .await
            .expect("req1 pump must drain completed body concurrently while recovery is running");
        // Wait deterministically until Req 1's pump publishes the extracted code to `shared_body_state`.
        let pub_deadline = std::time::Instant::now() + Duration::from_secs(2);
        while proxy.published_403_bodies() < 1 {
            assert!(
                std::time::Instant::now() < pub_deadline,
                "req1 pump must deterministically publish completed body code before releasing recovery"
            );
            tokio::time::sleep(Duration::from_millis(2)).await;
        }

        // 4. Fail Req 1's recovery -> Req 1 MUST commit `lease_revoked` BEFORE unlocking `reacquire_lock`,
        // so queued Req 2 observes `AlreadyEnded` and NEVER initiates a second `reacquire()` call!
        release_reacquire_tx.send(()).unwrap();
        let (r1, r2) = tokio::join!(f1, f2);
        assert_eq!(r1.unwrap().status(), StatusCode::FORBIDDEN);
        assert_eq!(r2.unwrap().status(), StatusCode::FORBIDDEN);

        assert_eq!(
            reacquire_calls.load(Ordering::SeqCst),
            1,
            "completed body must latch before unlocking reacquire_lock so queued Req 2 never starts a second recovery"
        );
        assert_eq!(
            notices.lock().unwrap().as_slice(),
            &[SESSION_ENDED_STDERR_NOTICE.to_string()]
        );
        assert_eq!(
            hb_stops.lock().unwrap().as_slice(),
            &["ls-queued-rot".to_string()]
        );
        assert_eq!(
            invalidated.lock().unwrap().as_slice(),
            &["ls-queued-rot".to_string()]
        );

        let follow = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:loadCodeAssist")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(follow.status(), StatusCode::FORBIDDEN);
        let body: Value = follow.json().await.unwrap();
        assert_eq!(body["code"], "lease_revoked");
        assert_eq!(gw_hits.load(Ordering::SeqCst), 2);
    });
}

#[test]
fn router_resolve_singleflight_waiter_blocks_stale_replay_after_latch_rotation_or_purge() {
    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    let gw_hits = Arc::new(AtomicUsize::new(0));
    let gw_addr = rt.block_on({
        let gw_hits = Arc::clone(&gw_hits);
        async move {
            let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let addr = listener.local_addr().unwrap();
            tokio::spawn(async move {
                loop {
                    let Ok((stream, _)) = listener.accept().await else {
                        break;
                    };
                    let gw_hits = Arc::clone(&gw_hits);
                    tokio::spawn(async move {
                        let io = TokioIo::new(stream);
                        let svc = service_fn(move |req: Request<hyper::body::Incoming>| {
                            let gw_hits = Arc::clone(&gw_hits);
                            let path = req.uri().path().to_string();
                            async move {
                                gw_hits.fetch_add(1, Ordering::SeqCst);
                                let body =
                                    Full::new(Bytes::from(format!(r#"{{"fresh_path":"{path}"}}"#)))
                                        .map_err(|never| match never {})
                                        .boxed_unsync();
                                let mut resp = Response::new(body);
                                *resp.status_mut() = StatusCode::OK;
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
    let (tls, _ca_cert) = super::session_tls(dir.path()).unwrap();
    let dedupe = Arc::new(DedupeCache::new());
    let lease_1 = LeaseRoute {
        lease_id: "ls-sf-1".into(),
        route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-sf-1")).unwrap(),
        grant: "pddg_sf_1".into(),
    };
    let router = super::Router {
        upstream: reqwest::Client::builder()
            .no_proxy()
            .no_gzip()
            .build()
            .unwrap(),
        lease_route: Arc::new(std::sync::RwLock::new(lease_1.clone())),
        proxy_auth: "Basic dGVzdDp0ZXN0".into(),
        userinfo_path: "/__pdd_agy_userinfo/test".into(),
        tls,
        invalidate_lease: None,
        invalidate_ended_lease: None,
        reacquire_lease: None,
        stop_heartbeat: None,
        notice_sink: None,
        reacquire_lock: Arc::new(tokio::sync::Mutex::new(())),
        direct_upstream: None,
        upstream_proxy: UpstreamProxyConfig::default(),
        dedupe: Arc::clone(&dedupe),
        session_end: Arc::new(Mutex::new(SessionEndState::default())),
        detached_inspection_timeout: super::DETACHED_INSPECTION_TIMEOUT,
        reacquire_waiters: Arc::new(AtomicUsize::new(0)),
        published_403_bodies: Arc::new(AtomicUsize::new(0)),
        overflowed_403_bodies: Arc::new(AtomicUsize::new(0)),
    };

    let mut cached_headers = hyper::HeaderMap::new();
    cached_headers.insert(
        hyper::header::CONTENT_TYPE,
        HeaderValue::from_static("application/json"),
    );
    let cached_200 = super::dedupe::CachedResponse {
        status: 200,
        headers: cached_headers,
        body: Bytes::from_static(br#"{"cached":true}"#),
        response_bytes: 15,
    };

    rt.block_on(async {
        let start_gen = dedupe.generation();

        // 1. Healthy: same lease, same generation, unlatched -> replays cached 200 with 0 upstream hits!
        let r_healthy = router
            .resolve_singleflight_waiter(
                Some(cached_200.clone()),
                &lease_1,
                start_gen,
                "daily-cloudcode-pa.googleapis.com",
                "/v1internal:loadCodeAssist",
                hyper::Method::POST,
                "/v1internal:loadCodeAssist",
                hyper::HeaderMap::new(),
                Bytes::from_static(b"{}"),
            )
            .await;
        assert_eq!(r_healthy.status(), StatusCode::OK);
        let healthy_body = r_healthy.into_body().collect().await.unwrap().to_bytes();
        assert_eq!(&healthy_body[..], br#"{"cached":true}"#);
        assert_eq!(gw_hits.load(Ordering::SeqCst), 0);

        // 2. Intervening generation change (e.g., mutation purge): must NOT replay stale cached 200;
        // must dial upstream fresh instead!
        dedupe.purge(super::PurgeReason::MutationRpc);
        let r_purged = router
            .resolve_singleflight_waiter(
                Some(cached_200.clone()),
                &lease_1,
                start_gen,
                "daily-cloudcode-pa.googleapis.com",
                "/v1internal:loadCodeAssist",
                hyper::Method::POST,
                "/v1internal:loadCodeAssist",
                hyper::HeaderMap::new(),
                Bytes::from_static(b"{}"),
            )
            .await;
        assert_eq!(r_purged.status(), StatusCode::OK);
        let purged_body = String::from_utf8(
            r_purged
                .into_body()
                .collect()
                .await
                .unwrap()
                .to_bytes()
                .to_vec(),
        )
        .unwrap();
        assert!(
            purged_body.contains("fresh_path"),
            "waiter must not replay cached 200 across a generation purge; got {purged_body}"
        );
        assert_eq!(gw_hits.load(Ordering::SeqCst), 1);

        // 3. Intervening lease rotation: must NOT replay cached 200 from ls-sf-1; must dial ls-sf-2!
        let gen_before_rot = dedupe.generation();
        {
            let mut w = router.lease_route.write().unwrap();
            *w = LeaseRoute {
                lease_id: "ls-sf-2".into(),
                route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-sf-2")).unwrap(),
                grant: "pddg_sf_2".into(),
            };
        }
        let r_rotated = router
            .resolve_singleflight_waiter(
                Some(cached_200.clone()),
                &lease_1,
                gen_before_rot,
                "daily-cloudcode-pa.googleapis.com",
                "/v1internal:loadCodeAssist",
                hyper::Method::POST,
                "/v1internal:loadCodeAssist",
                hyper::HeaderMap::new(),
                Bytes::from_static(b"{}"),
            )
            .await;
        assert_eq!(r_rotated.status(), StatusCode::OK);
        let rot_body = String::from_utf8(
            r_rotated
                .into_body()
                .collect()
                .await
                .unwrap()
                .to_bytes()
                .to_vec(),
        )
        .unwrap();
        assert!(
            rot_body.contains("/ls-sf-2/"),
            "waiter must dial newly rotated lease instead of replaying old lease cache; got {rot_body}"
        );
        assert_eq!(gw_hits.load(Ordering::SeqCst), 2);

        // 4. Intervening terminal latch on active lease: must return local 403 ended response
        // with ZERO upstream calls instead of replaying cached 200!
        let lease_2 = router.lease_route.read().unwrap().clone();
        let gen_before_latch = dedupe.generation();
        {
            let mut end = router.session_end.lock().unwrap();
            let out = record_gateway_response(
                &mut end,
                &RecordGatewayResponseInput {
                    is_gateway_route: true,
                    lease_id: Some("ls-sf-2"),
                    active_lease_id: Some("ls-sf-2"),
                    status: Some(403),
                    network_error: false,
                    lease_invalid_header: true,
                    no_retry_header: true,
                    error_code: Some("gateway_grant_revoked"),
                    reacquire_succeeded: false,
                },
            );
            assert!(out.session_ended);
        }
        let r_latched = router
            .resolve_singleflight_waiter(
                Some(cached_200),
                &lease_2,
                gen_before_latch,
                "daily-cloudcode-pa.googleapis.com",
                "/v1internal:loadCodeAssist",
                hyper::Method::POST,
                "/v1internal:loadCodeAssist",
                hyper::HeaderMap::new(),
                Bytes::from_static(b"{}"),
            )
            .await;
        assert_eq!(
            r_latched.status(),
            StatusCode::FORBIDDEN,
            "waiter must return local 403 instead of replaying cached 200 after intervening latch"
        );
        let latched_json: Value =
            serde_json::from_slice(&r_latched.into_body().collect().await.unwrap().to_bytes())
                .unwrap();
        assert_eq!(latched_json["code"], "gateway_grant_revoked");
        assert_eq!(gw_hits.load(Ordering::SeqCst), 2);
    });
}

#[test]
fn live_proxy_slow_rotatable_403_overflowing_16kib_during_recovery_never_latches() {
    use http_body_util::StreamBody;
    use hyper::body::Frame;

    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    let gw_hits = Arc::new(AtomicUsize::new(0));
    let release_overflow = Arc::new(Notify::new());
    let overflow_sent = Arc::new(Notify::new());
    let gw_addr = rt.block_on({
        let gw_hits = Arc::clone(&gw_hits);
        let release_overflow = Arc::clone(&release_overflow);
        let overflow_sent = Arc::clone(&overflow_sent);
        async move {
            let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let addr = listener.local_addr().unwrap();
            tokio::spawn(async move {
                loop {
                    let Ok((stream, _)) = listener.accept().await else {
                        break;
                    };
                    let gw_hits = Arc::clone(&gw_hits);
                    let release_overflow = Arc::clone(&release_overflow);
                    let overflow_sent = Arc::clone(&overflow_sent);
                    tokio::spawn(async move {
                        let io = TokioIo::new(stream);
                        let svc = service_fn(move |req: Request<hyper::body::Incoming>| {
                            let gw_hits = Arc::clone(&gw_hits);
                            let release_overflow = Arc::clone(&release_overflow);
                            let overflow_sent = Arc::clone(&overflow_sent);
                            let path = req.uri().path().to_string();
                            async move {
                                gw_hits.fetch_add(1, Ordering::SeqCst);
                                if path.contains("healthCheck") {
                                    let body = Full::new(Bytes::from_static(br#"{"ok":true}"#))
                                        .map_err(|never| match never {})
                                        .boxed_unsync();
                                    let mut resp = Response::new(body);
                                    *resp.status_mut() = StatusCode::OK;
                                    return Ok::<_, Infallible>(resp);
                                }
                                // Chunk 1 is valid definitive JSON <= 16 KiB; chunk 2 arrives during
                                // blocking failed recovery and pushes total body > 16 KiB!
                                let body_stream = futures_util::stream::unfold(
                                    (0u8, release_overflow, overflow_sent),
                                    |(step, rel, sent)| async move {
                                        match step {
                                            0 => Some((
                                                Ok::<_, Infallible>(Frame::data(
                                                    Bytes::from_static(
                                                        br#"{"code":"lease_revoked"}"#,
                                                    ),
                                                )),
                                                (1, rel, sent),
                                            )),
                                            1 => {
                                                rel.notified().await;
                                                sent.notify_one();
                                                Some((
                                                    Ok::<_, Infallible>(Frame::data(Bytes::from(
                                                        vec![b' '; MAX_ERROR_BODY_BYTES + 32],
                                                    ))),
                                                    (2, rel, sent),
                                                ))
                                            }
                                            _ => None,
                                        }
                                    },
                                );
                                let mut resp =
                                    Response::new(StreamBody::new(body_stream).boxed_unsync());
                                *resp.status_mut() = StatusCode::FORBIDDEN;
                                resp.headers_mut().insert(
                                    HeaderName::from_static(LEASE_INVALID_HEADER),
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
    let reacquire_started = Arc::new(Notify::new());
    let (release_reacquire_tx, release_reacquire_rx) = std::sync::mpsc::channel::<()>();
    let release_reacquire_rx = Arc::new(Mutex::new(Some(release_reacquire_rx)));

    let n_cb = Arc::clone(&notices);
    let hb_cb = Arc::clone(&hb_stops);
    let rs_cb = Arc::clone(&reacquire_started);

    let proxy = SessionProxy::start_with_hooks(
        dir.path(),
        LeaseRoute {
            lease_id: "ls-overflow-commit".into(),
            route: Url::parse(&format!(
                "http://{gw_addr}/v1/agy-gateway/ls-overflow-commit"
            ))
            .unwrap(),
            grant: "pddg_overflow_commit".into(),
        },
        SessionProxyHooks {
            reacquire_lease: Some(Arc::new(move || {
                rs_cb.notify_one();
                if let Some(rx) = release_reacquire_rx.lock().unwrap().take() {
                    let _ = rx.recv_timeout(Duration::from_secs(5));
                }
                None
            })),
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
        let c1 = client.clone();
        let req_task = tokio::spawn(async move {
            let resp = c1
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:overflowCommit")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap();
            assert_eq!(resp.status(), StatusCode::FORBIDDEN);
            let bytes = resp.bytes().await.unwrap();
            assert!(bytes.len() > MAX_ERROR_BODY_BYTES);
        });

        tokio::time::timeout(Duration::from_secs(3), reacquire_started.notified())
            .await
            .expect("blocking reacquire must start after 500ms peek");

        // Send the >16 KiB overflow chunk WHILE recovery is blocked and wait deterministically
        // until the proxy's commit-drain loop records `overflow = Some(chunk2)`.
        release_overflow.notify_one();
        tokio::time::timeout(Duration::from_secs(2), overflow_sent.notified())
            .await
            .expect("overflow chunk must be flushed while recovery is blocked");
        let ovf_deadline = std::time::Instant::now() + Duration::from_secs(2);
        while proxy.overflowed_403_bodies() < 1 {
            assert!(
                std::time::Instant::now() < ovf_deadline,
                "proxy commit-drain loop must deterministically record >16 KiB overflow before recovery resolves"
            );
            tokio::time::sleep(Duration::from_millis(2)).await;
        }

        // Fail recovery -> Phase 2 MUST NOT inspect the <=16 KiB prefix once overflow occurred!
        release_reacquire_tx.send(()).unwrap();
        req_task.await.unwrap();

        assert!(
            notices.lock().unwrap().is_empty(),
            "oversized >16 KiB rotatable 403 overflowing during recovery must NEVER latch"
        );
        assert!(hb_stops.lock().unwrap().is_empty());

        // Subsequent request MUST still forward upstream normally (200 OK).
        let follow = client
            .post("https://daily-cloudcode-pa.googleapis.com/v1internal:healthCheck")
            .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
            .body("{}")
            .send()
            .await
            .unwrap();
        assert_eq!(follow.status(), StatusCode::OK);
        assert_eq!(gw_hits.load(Ordering::SeqCst), 2);
    });
}

#[test]
fn commit_403_transition_linearizes_late_body_publication_before_releasing_waiters_and_lock() {
    use std::sync::atomic::AtomicBool;

    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    let lease_route = Arc::new(std::sync::RwLock::new(LeaseRoute {
        lease_id: "ls-lin-1".into(),
        route: Url::parse("http://127.0.0.1:9999/v1/agy-gateway/ls-lin-1").unwrap(),
        grant: "pddg_lin_1".into(),
    }));
    let session_end = Arc::new(Mutex::new(SessionEndState::default()));
    let reacquire_lock = Arc::new(tokio::sync::Mutex::new(()));
    let dedupe = Arc::new(DedupeCache::new());
    let hb_stops = Arc::new(Mutex::new(Vec::<String>::new()));
    let invalidated = Arc::new(Mutex::new(Vec::<String>::new()));
    let notices = Arc::new(Mutex::new(Vec::<String>::new()));
    let shared_body_state = Arc::new(Mutex::new(super::Shared403BodyState::new(None)));

    // Register a REAL singleflight leader + coalesced waiter on `dedupe`, then evict for recovery
    // and arm `RecoveryPurgeGuard` (mirroring `handle_gateway_403_streaming`).
    let cache_key = super::dedupe::classify_dedupe_request(&super::dedupe::ClassifyInput {
        is_gateway_route: true,
        lease_id: Some("ls-lin-1"),
        method: "POST",
        host: "daily-cloudcode-pa.googleapis.com",
        path: "/v1internal:loadCodeAssist",
        query: None,
        req_body_sha256: Some(super::dedupe::EMPTY_BODY_SHA256),
        req_body_bytes: Some(0),
        accept_encoding: Some("gzip"),
        has_unsafe_request_headers: false,
    })
    .cache_key
    .expect("loadCodeAssist must be dedupe-eligible");

    let (leader_lookup, _gen0) = dedupe.lookup_or_begin(cache_key.clone(), 60);
    let _leader_guard = match leader_lookup {
        super::dedupe::LiveLookup::FetchLeader(g) => g,
        _ => panic!("expected FetchLeader"),
    };
    let (waiter_lookup, _gen0b) = dedupe.lookup_or_begin(cache_key, 60);
    let sf_waiter = match waiter_lookup {
        super::dedupe::LiveLookup::JoinSingleflight(w) => w,
        _ => panic!("expected JoinSingleflight waiter"),
    };
    let evicted_gen = dedupe.evict_cached_entries_for_recovery();
    let mut recovery_purge_guard = super::RecoveryPurgeGuard::new(
        Arc::clone(&lease_route),
        Arc::clone(&dedupe),
        "ls-lin-1".into(),
    );
    recovery_purge_guard.arm(evicted_gen);

    let inv_entered = Arc::new(Notify::new());
    let (release_inv_tx, release_inv_rx) = std::sync::mpsc::channel::<()>();
    let release_inv_rx = Arc::new(Mutex::new(Some(release_inv_rx)));

    // Exercise the EXACT late-publication race with an ARMED RecoveryPurgeGuard and a REAL
    // coalesced SingleflightWaiter:
    // 1. `commit_403_transition` first snapshots `error_code == None` (`session_ended == false`).
    // 2. It enters `invalidate_lease` while holding `transition_guard` AND keeping
    //    `recovery_purge_guard` ARMED (so the real SingleflightWaiter MUST stay parked!).
    // 3. While inside `invalidate_lease` (AFTER initial snapshot, BEFORE unlock), the pump
    //    publishes `Some("lease_revoked")` to `shared_body_state`.
    // 4. Upon release, the pre-unlock linearization loop MUST commit `lease_revoked` + atomic
    //    `dedupe.purge` BEFORE waking the SingleflightWaiter OR unlocking `reacquire_lock`, so
    //    BOTH the coalesced waiter AND a queued `reacquire_lock` waiter observe `ended == true`!
    let ie_cb = Arc::clone(&inv_entered);
    let sbs_cb = Arc::clone(&shared_body_state);
    let hb_cb = Arc::clone(&hb_stops);
    let inv_cb = Arc::clone(&invalidated);
    let n_cb = Arc::clone(&notices);

    let ctx = super::TransitionCommitContext {
        lease_route: Arc::clone(&lease_route),
        session_end: Arc::clone(&session_end),
        reacquire_lock: Arc::clone(&reacquire_lock),
        dedupe: Arc::clone(&dedupe),
        invalidate_lease: Some(Arc::new(move |lid| {
            inv_cb.lock().unwrap().push(format!("inv:{lid}"));
            true
        })),
        invalidate_ended_lease: None,
        reacquire_lease: Some(Arc::new(move || {
            ie_cb.notify_one();
            if let Some(rx) = release_inv_rx.lock().unwrap().take() {
                let _ = rx.recv_timeout(Duration::from_secs(5));
            }
            None
        })),
        stop_heartbeat: Some(Arc::new(move |lid| {
            hb_cb.lock().unwrap().push(lid.to_string());
        })),
        notice_sink: Some(Arc::new(move |m| n_cb.lock().unwrap().push(m.to_string()))),
        reacquire_waiters: Arc::new(AtomicUsize::new(0)),
    };

    let current = lease_route.read().unwrap().clone();

    rt.block_on(async {
        let waiter_woke = Arc::new(AtomicBool::new(false));
        let ww = Arc::clone(&waiter_woke);
        let sf_end = Arc::clone(&session_end);
        let sf_route = Arc::clone(&lease_route);
        let sf_task = tokio::spawn(async move {
            let awaited = sf_waiter.wait(Duration::from_secs(5)).await;
            ww.store(true, Ordering::SeqCst);
            let route = sf_route.read().unwrap().clone();
            let mut end = sf_end.lock().unwrap();
            let gate = check_session_gate(
                &mut end,
                true,
                Some(&route.lease_id),
                "POST",
                "daily-cloudcode-pa.googleapis.com",
                "/v1internal:loadCodeAssist",
            );
            (awaited.is_some(), gate.local_response)
        });

        let mut resp_headers = hyper::HeaderMap::new();
        resp_headers.insert(
            HeaderName::from_static(LEASE_INVALID_HEADER),
            HeaderValue::from_static("1"),
        );
        let decision =
            super::stream::classify_gateway_response(StatusCode::FORBIDDEN, &resp_headers);
        assert!(decision.invalidate_lease && decision.reacquire_lease);
        let commit_task = tokio::spawn(ctx.commit_403_initial(
            current,
            decision,
            true,
            false,
            Arc::clone(&shared_body_state),
            recovery_purge_guard,
            None,
        ));

        // 1. Wait until initial snapshot saw `None` and entered `invalidate_lease`.
        tokio::time::timeout(Duration::from_secs(2), inv_entered.notified())
            .await
            .expect("commit_403_transition must snapshot None and enter invalidate_lease");
        assert!(
            !session_end.lock().unwrap().ended,
            "initial snapshot was None so session must still be unlatched"
        );
        assert!(
            !waiter_woke.load(Ordering::SeqCst),
            "armed RecoveryPurgeGuard must NOT wake singleflight waiters before final late-body check"
        );

        // 2. Park a queued task waiting on `reacquire_lock` with explicit entry notification.
        let lock_waiter = Arc::clone(&reacquire_lock);
        let end_waiter = Arc::clone(&session_end);
        let queued_entering = Arc::new(Notify::new());
        let qe = Arc::clone(&queued_entering);
        let queued_task = tokio::spawn(async move {
            qe.notify_one();
            let _g = lock_waiter.lock().await;
            let state = end_waiter.lock().unwrap();
            (state.ended, state.reason_code.clone())
        });
        tokio::time::timeout(Duration::from_secs(2), queued_entering.notified())
            .await
            .expect("queued task must start waiting on reacquire_lock");
        assert!(
            reacquire_lock.try_lock().is_err(),
            "commit_403_transition must still hold reacquire_lock while queued task waits"
        );

        // 3. Publish `lease_revoked` AFTER the initial snapshot and BEFORE unlock!
        let after_unlock = sbs_cb
            .lock()
            .unwrap()
            .publish(Some("lease_revoked".into()));
        assert!(
            !after_unlock,
            "late publication before transition_unlocked must report after_unlock == false"
        );

        // 4. Release `invalidate_lease` -> pre-unlock loop MUST latch AND atomically purge
        //    so BOTH the coalesced SingleflightWaiter and the queued lock waiter see `lease_revoked`!
        release_inv_tx.send(()).unwrap();
        let (outcome, _ran_inv, _scan_inv, reacquire_ok) = commit_task.await.unwrap();
        assert!(!reacquire_ok);
        assert!(outcome.session_ended);
        assert_eq!(outcome.reason_code.as_deref(), Some("lease_revoked"));

        let (sf_got_cached, sf_local_ended) =
            tokio::time::timeout(Duration::from_secs(2), sf_task)
                .await
                .expect("singleflight waiter must wake once latch+purge commits")
                .unwrap();
        assert!(!sf_got_cached);
        let sf_local = sf_local_ended.expect(
            "coalesced singleflight waiter must immediately observe local ended 403 and never dial upstream",
        );
        assert_eq!(sf_local.reason_code, "lease_revoked");

        let (queued_saw_ended, queued_reason) = queued_task.await.unwrap();
        assert!(
            queued_saw_ended,
            "queued task acquiring reacquire_lock must observe ended == true immediately"
        );
        assert_eq!(queued_reason.as_deref(), Some("lease_revoked"));
        assert!(sbs_cb.lock().unwrap().transition_unlocked);
        assert_eq!(hb_stops.lock().unwrap().as_slice(), &["ls-lin-1".to_string()]);
        assert_eq!(
            notices.lock().unwrap().as_slice(),
            &[SESSION_ENDED_STDERR_NOTICE.to_string()]
        );
    });
}

#[test]
fn live_proxy_cancelled_leader_body_only_403_keeps_singleflight_waiter_parked_until_latch_commits()
{
    use http_body_util::StreamBody;
    use hyper::body::Frame;

    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    let lca_hits = Arc::new(AtomicUsize::new(0));
    let chunk1_sent = Arc::new(Notify::new());
    let release_chunk2 = Arc::new(Notify::new());
    let gw_addr = rt.block_on({
        let lca_hits = Arc::clone(&lca_hits);
        let chunk1_sent = Arc::clone(&chunk1_sent);
        let release_chunk2 = Arc::clone(&release_chunk2);
        async move {
            let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let addr = listener.local_addr().unwrap();
            tokio::spawn(async move {
                loop {
                    let Ok((stream, _)) = listener.accept().await else {
                        break;
                    };
                    let lca_hits = Arc::clone(&lca_hits);
                    let chunk1_sent = Arc::clone(&chunk1_sent);
                    let release_chunk2 = Arc::clone(&release_chunk2);
                    tokio::spawn(async move {
                        let io = TokioIo::new(stream);
                        let svc = service_fn(move |_req: Request<hyper::body::Incoming>| {
                            let lca_hits = Arc::clone(&lca_hits);
                            let chunk1_sent = Arc::clone(&chunk1_sent);
                            let release_chunk2 = Arc::clone(&release_chunk2);
                            async move {
                                let hit = lca_hits.fetch_add(1, Ordering::SeqCst);
                                if hit > 0 {
                                    // Never hang if a regression lets a waiter escape upstream;
                                    // return 200 so assertions fail loudly and immediately.
                                    let body =
                                        Full::new(Bytes::from_static(br#"{"escaped":true}"#))
                                            .map_err(|never| match never {})
                                            .boxed_unsync();
                                    let mut resp = Response::new(body);
                                    *resp.status_mut() = StatusCode::OK;
                                    return Ok::<_, Infallible>(resp);
                                }
                                // Body-only 403 revocation on allowlisted `loadCodeAssist` (NO
                                // X-PDD-Lease-Invalid header -> NO RecoveryPurgeGuard armed!).
                                // Chunk 1 arrives immediately; chunk 2 completes within the 500ms
                                // peek AFTER the leader client disconnects!
                                let body_stream = futures_util::stream::unfold(
                                    (0u8, chunk1_sent, release_chunk2),
                                    |(step, c1, r2)| async move {
                                        match step {
                                            0 => {
                                                c1.notify_one();
                                                Some((
                                                    Ok::<_, Infallible>(Frame::data(
                                                        Bytes::from_static(
                                                            br#"{"error":{"code":"lease_"#,
                                                        ),
                                                    )),
                                                    (1, c1, r2),
                                                ))
                                            }
                                            1 => {
                                                r2.notified().await;
                                                Some((
                                                    Ok::<_, Infallible>(Frame::data(
                                                        Bytes::from_static(br#"revoked"}}"#),
                                                    )),
                                                    (2, c1, r2),
                                                ))
                                            }
                                            _ => None,
                                        }
                                    },
                                );
                                let mut resp =
                                    Response::new(StreamBody::new(body_stream).boxed_unsync());
                                *resp.status_mut() = StatusCode::FORBIDDEN;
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
    let dedupe = Arc::new(DedupeCache::new());
    let notices = Arc::new(Mutex::new(Vec::<String>::new()));
    let hb_stops = Arc::new(Mutex::new(Vec::<String>::new()));
    let invalidated = Arc::new(Mutex::new(Vec::<String>::new()));

    let n_cb = Arc::clone(&notices);
    let hb_cb = Arc::clone(&hb_stops);
    let inv_cb = Arc::clone(&invalidated);

    let proxy = SessionProxy::start_with_hooks(
        dir.path(),
        LeaseRoute {
            lease_id: "ls-cancel-leader".into(),
            route: Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/ls-cancel-leader"))
                .unwrap(),
            grant: "pddg_cancel_leader".into(),
        },
        SessionProxyHooks {
            invalidate_ended_lease: Some(Arc::new(move |lid| {
                inv_cb.lock().unwrap().push(lid.to_string());
                true
            })),
            stop_heartbeat: Some(Arc::new(move |lid| {
                hb_cb.lock().unwrap().push(lid.to_string());
            })),
            notice_sink: Some(Arc::new(move |m| n_cb.lock().unwrap().push(m.to_string()))),
            ..Default::default()
        },
        None,
        UpstreamProxyConfig::default(),
        Arc::clone(&dedupe),
    )
    .unwrap();

    let ca = reqwest::Certificate::from_pem(&std::fs::read(&proxy.ca_cert).unwrap()).unwrap();
    let leader_client = reqwest::Client::builder()
        .no_gzip()
        .pool_max_idle_per_host(0)
        .proxy(reqwest::Proxy::all(&proxy.url).unwrap())
        .add_root_certificate(ca.clone())
        .build()
        .unwrap();
    let client = reqwest::Client::builder()
        .no_gzip()
        .proxy(reqwest::Proxy::all(&proxy.url).unwrap())
        .add_root_certificate(ca)
        .build()
        .unwrap();

    rt.block_on(async {
        // 1. Start allowlisted `loadCodeAssist` leader + coalesced singleflight waiter.
        let f_leader = tokio::spawn(async move {
            let _ = leader_client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:loadCodeAssist")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await;
        });
        tokio::time::timeout(Duration::from_secs(3), chunk1_sent.notified())
            .await
            .expect("leader must receive 403 headers and chunk 1");

        let c_waiter = client.clone();
        let f_waiter = tokio::spawn(async move {
            c_waiter
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:loadCodeAssist")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap()
        });
        let sf_deadline = std::time::Instant::now() + Duration::from_secs(3);
        while dedupe.singleflight_waiter_count() < 1 {
            assert!(std::time::Instant::now() < sf_deadline);
            tokio::time::sleep(Duration::from_millis(2)).await;
        }

        // 2. CANCEL/DISCONNECT the leader client while its body-only 403 revocation is mid-peek
        //    (NO RecoveryPurgeGuard armed!). Because `leader_guard` was transferred into the
        //    detached pump/commit task, the coalesced singleflight waiter MUST STAY PARKED!
        f_leader.abort();
        let _ = f_leader.await;
        tokio::time::sleep(Duration::from_millis(60)).await;
        assert_eq!(
            lca_hits.load(Ordering::SeqCst),
            1,
            "cancelling leader mid-peek on body-only 403 must NOT wake singleflight waiter early to dial upstream"
        );
        assert!(
            !f_waiter.is_finished(),
            "singleflight waiter must remain parked until the detached body-only latch commits"
        );

        // 3. Complete chunk 2 + EOF within the 500ms peek -> detached commit latches `lease_revoked`
        //    and purges -> waiter wakes up and receives local `403 lease_revoked` with `lca_hits == 1`!
        release_chunk2.notify_one();
        let waiter_resp = tokio::time::timeout(Duration::from_secs(3), f_waiter)
            .await
            .expect("singleflight waiter must complete once detached latch commits")
            .unwrap();
        assert_eq!(waiter_resp.status(), StatusCode::FORBIDDEN);
        let waiter_json: Value = waiter_resp.json().await.unwrap();
        assert_eq!(waiter_json["code"], "lease_revoked");
        assert_eq!(
            lca_hits.load(Ordering::SeqCst),
            1,
            "singleflight waiter must be answered locally with zero extra upstream dials"
        );
        let notice_deadline = tokio::time::Instant::now() + Duration::from_secs(2);
        while notices.lock().unwrap().is_empty() && tokio::time::Instant::now() < notice_deadline {
            tokio::time::sleep(Duration::from_millis(5)).await;
        }
        assert_eq!(
            notices.lock().unwrap().as_slice(),
            &[SESSION_ENDED_STDERR_NOTICE.to_string()]
        );
        assert_eq!(
            hb_stops.lock().unwrap().as_slice(),
            &["ls-cancel-leader".to_string()]
        );
        assert_eq!(
            invalidated.lock().unwrap().as_slice(),
            &["ls-cancel-leader".to_string()]
        );
    });
}
#[test]
fn commit_403_transition_propagates_false_on_failed_invalidation_allowing_ended_retry() {
    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    let lease_route = Arc::new(std::sync::RwLock::new(LeaseRoute {
        lease_id: "ls-inv-fail".into(),
        route: Url::parse("http://127.0.0.1:9999/v1/agy-gateway/ls-inv-fail").unwrap(),
        grant: "pddg_inv_fail".into(),
    }));
    let session_end = Arc::new(Mutex::new(SessionEndState::default()));
    let reacquire_lock = Arc::new(tokio::sync::Mutex::new(()));
    let dedupe = Arc::new(DedupeCache::new());
    let attempts = Arc::new(Mutex::new(Vec::<String>::new()));

    let a1 = Arc::clone(&attempts);
    let a2 = Arc::clone(&attempts);
    let ctx = super::TransitionCommitContext {
        lease_route: Arc::clone(&lease_route),
        session_end: Arc::clone(&session_end),
        reacquire_lock: Arc::clone(&reacquire_lock),
        dedupe: Arc::clone(&dedupe),
        invalidate_lease: Some(Arc::new(move |lid| {
            a1.lock().unwrap().push(format!("primary_fail:{lid}"));
            false
        })),
        invalidate_ended_lease: Some(Arc::new(move |lid| {
            a2.lock().unwrap().push(format!("ended_retry_ok:{lid}"));
            true
        })),
        reacquire_lease: Some(Arc::new(|| None)),
        stop_heartbeat: None,
        notice_sink: Some(Arc::new(|_| {})),
        reacquire_waiters: Arc::new(AtomicUsize::new(0)),
    };

    let current = lease_route.read().unwrap().clone();
    let shared_body_state = Arc::new(Mutex::new(super::Shared403BodyState::new(Some(
        "lease_revoked".into(),
    ))));
    let recovery_purge_guard = super::RecoveryPurgeGuard::new(
        Arc::clone(&lease_route),
        Arc::clone(&dedupe),
        current.lease_id.clone(),
    );

    rt.block_on(async {
        let mut resp_headers = hyper::HeaderMap::new();
        resp_headers.insert(
            HeaderName::from_static(LEASE_INVALID_HEADER),
            HeaderValue::from_static("1"),
        );
        let decision =
            super::stream::classify_gateway_response(StatusCode::FORBIDDEN, &resp_headers);
        let (outcome, ran_inv, _scan_inv, reacq_ok) = ctx
            .commit_403_initial(
                current,
                decision,
                true,
                false,
                shared_body_state,
                recovery_purge_guard,
                None,
            )
            .await;
        assert!(!reacq_ok);
        assert!(outcome.session_ended);
        assert!(
            ran_inv,
            "ended-lease retry must succeed and set ran_invalidation_cb == true"
        );
        assert_eq!(
            attempts.lock().unwrap().as_slice(),
            &[
                "primary_fail:ls-inv-fail".to_string(),
                "ended_retry_ok:ls-inv-fail".to_string(),
            ],
            "failed primary invalidation must propagate false so ended-lease invalidation retries"
        );
    });
}

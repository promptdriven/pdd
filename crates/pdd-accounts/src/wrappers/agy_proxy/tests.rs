// Prompt: prompts/cli/pdd-agy.prompt.md

use super::*;
use hyper::header::ACCEPT;
use std::error::Error as StdError;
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
    assert!(sse_str
        .push_chunk(b"data: {\"error\":\"Your AI credits balance is too low to continue\"}\n\n"));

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
            let _ = sock
                .write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 3\r\nConnection: close\r\n\r\nok2");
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

    let signed = "peer goaway: https://api.example/x?fields=a,b&sig=o'k(1)&access_token=opaque123";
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
fn consecutive_get_drops_cap_at_one_retry_and_bodyless_post_never_replays_and_stderr_is_redacted() {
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

    let upper_ws = strip_urls_from_text("ws error WSS://[::1]:9443/realtime?opaque=ws_secret_val");
    assert_eq!(upper_ws, "ws error wss://[::1]");
    assert!(!upper_ws.contains("ws_secret_val"));

    let bracketed = strip_urls_from_text("see [https://[::1]/path] and [https://example.com/p]");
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
    let route = Url::parse(&format!("http://{gw_addr}/v1/agy-gateway/lse_chunked_get")).unwrap();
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
                    c.post("https://daily-cloudcode-pa.googleapis.com/v1internal:generateContent")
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

// Prompt: prompts/cli/pdd-codex.prompt.md

use super::cache::*;
use super::server::*;
use super::*;
use flate2::write::GzEncoder;
use flate2::Compression;
use std::sync::atomic::AtomicUsize;
use tempfile::tempdir;

#[test]
fn replays_all_prompt_space_runtime_scenarios_1_to_1() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let files = [
        "test/runtime/codex-catalog-cache-and-telemetry.json",
        "test/runtime/codex-catalog-cache-and-telemetry.analytics.json",
        "test/runtime/codex-catalog-cache-and-telemetry.security.json",
    ];
    let mut total_steps = 0usize;
    let mut total_checks = 0usize;
    for rel in files {
        let raw = fs::read_to_string(root.join(rel)).unwrap();
        let doc: Value = serde_json::from_str(&raw).unwrap();
        let steps = doc["steps"].as_array().unwrap();
        let mut results: HashMap<String, Value> = HashMap::new();
        for step in steps {
            total_steps += 1;
            let id = step["id"].as_str().unwrap().to_string();
            let op = step["op"].as_str().unwrap();
            let resolved_input = resolve_step_refs(&step["input"], &results);
            let out_val = match op {
                "plan_codex_catalog_request" => {
                    let inp: PlanCodexCatalogRequestInput =
                        serde_json::from_value(resolved_input).unwrap();
                    serde_json::to_value(plan_codex_catalog_request(&inp)).unwrap()
                }
                "apply_codex_catalog_response" => {
                    let inp: ApplyCodexCatalogResponseInput =
                        serde_json::from_value(resolved_input).unwrap();
                    serde_json::to_value(apply_codex_catalog_response(&inp)).unwrap()
                }
                "resolve_codex_analytics_flag" => {
                    let codex_args: Vec<String> =
                        serde_json::from_value(resolved_input["codex_args"].clone()).unwrap();
                    let env_analytics = resolved_input.get("env_analytics").and_then(Value::as_str);
                    let cfg_enabled = resolved_input
                        .get("config_analytics_enabled")
                        .and_then(Value::as_bool);
                    serde_json::to_value(resolve_codex_analytics_flag(
                        &codex_args,
                        env_analytics,
                        cfg_enabled,
                    ))
                    .unwrap()
                }
                other => panic!("unexpected op {other}"),
            };

            if let Some(checks_obj) = step["checks"].as_object() {
                for (_crit, assertions) in checks_obj {
                    for assertion in assertions.as_array().unwrap() {
                        total_checks += 1;
                        let ptr = assertion[1].as_str().unwrap();
                        let op_cmp = assertion[2].as_str().unwrap();
                        let expected = &assertion[3];
                        let actual = out_val.pointer(ptr).unwrap_or(&Value::Null);
                        assert_eq!(op_cmp, "=");
                        assert_eq!(
                            actual, expected,
                            "step {id} ({rel}) pointer {ptr} mismatch: out={out_val}"
                        );
                    }
                }
            }
            results.insert(id, out_val);
        }
    }
    assert_eq!(total_steps, 32);
    assert!(total_checks >= 100);
}

fn resolve_step_refs(val: &Value, results: &HashMap<String, Value>) -> Value {
    match val {
        Value::Object(map) => {
            if map.len() == 1 {
                if let Some(Value::String(spec)) = map.get("$step") {
                    if let Some((step_id, ptr)) = spec.split_once('#') {
                        return results[step_id]
                            .pointer(ptr)
                            .cloned()
                            .unwrap_or(Value::Null);
                    }
                }
            }
            Value::Object(
                map.iter()
                    .map(|(k, v)| (k.clone(), resolve_step_refs(v, results)))
                    .collect(),
            )
        }
        Value::Array(items) => Value::Array(
            items
                .iter()
                .map(|v| resolve_step_refs(v, results))
                .collect(),
        ),
        other => other.clone(),
    }
}

#[test]
fn analytics_flag_parses_toml_semantics_and_ignores_prose_and_value_flags() {
    let args = |parts: &[&str]| parts.iter().map(|s| s.to_string()).collect::<Vec<_>>();

    // Inline table syntax works and last CLI flag wins.
    let r1 = resolve_codex_analytics_flag(
        &args(&[
            "-c",
            "analytics={ enabled = false }",
            "--config=analytics.enabled=true",
            "exec",
            "hi",
        ]),
        Some("0"),
        Some(false),
    );
    assert_eq!(r1.effective_source, "cli");
    assert!(!r1.analytics_disabled);
    assert_eq!(r1.cli_override, None);

    // Unrelated global value flag `-m -c` must not trick scanner into treating next arg as `-c` value.
    let r2 = resolve_codex_analytics_flag(
        &args(&["-m", "-c", "analytics.enabled=true", "exec", "hi"]),
        Some("off"),
        None,
    );
    assert_eq!(r2.effective_source, "env");
    assert!(r2.analytics_disabled);
    assert_eq!(r2.cli_override.as_deref(), Some("analytics.enabled=false"));

    // String literal or nested table must not match top-level analytics.enabled.
    let r3 = resolve_codex_analytics_flag(
        &args(&[
            "-c",
            "note=\"analytics.enabled=true\"",
            "-c",
            "profiles.dev.analytics.enabled=true",
        ]),
        Some("false"),
        None,
    );
    assert_eq!(r3.effective_source, "env");
    assert_eq!(r3.cli_override.as_deref(), Some("analytics.enabled=false"));
}

#[test]
fn safety_predicates_reject_signed_urls_and_secrets_without_prose_false_positives() {
    let benign_models = json!({
        "models": [
            {
                "slug": "gpt-5",
                "instructions": "Use ask-for-approval with disk-backed storage and Bearer token flow."
            }
        ]
    });
    assert!(has_valid_catalog_shape("/codex/models", &benign_models));
    assert!(!has_signed_download_urls(&benign_models));
    assert!(!has_secret_content(&benign_models, &[]));

    let signed = json!({
        "plugins": [
            { "id": "p1", "archive": "https://cdn.example.invalid/p1.tgz?X-Amz-Signature=abc123" }
        ]
    });
    assert!(has_valid_catalog_shape("/ps/plugins/installed", &signed));
    assert!(has_signed_download_urls(&signed));

    let secret = json!({
        "models": [{ "slug": "gpt-5", "note": "leaked pddg_abcdef1234567890" }]
    });
    assert!(has_secret_content(&secret, &[]));
}

#[test]
fn live_loopback_proxy_caches_gzip_dedupes_revalidates_304_purges_401_and_tunnels_websocket() {
    let tmp = tempdir().unwrap();
    let state_dir = tmp.path().join("state");
    fs::create_dir_all(&state_dir).unwrap();

    let models_hits = Arc::new(AtomicUsize::new(0));
    let reval_304_hits = Arc::new(AtomicUsize::new(0));
    let force_401 = Arc::new(AtomicBool::new(false));
    let models_hits_c = Arc::clone(&models_hits);
    let reval_hits_c = Arc::clone(&reval_304_hits);
    let force_401_c = Arc::clone(&force_401);

    // Start a real async upstream HTTP/1.1 + WebSocket test server.
    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();
    let std_up = std::net::TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    std_up.set_nonblocking(true).unwrap();
    let up_port = std_up.local_addr().unwrap().port();
    let (up_stop_tx, mut up_stop_rx) = oneshot::channel::<()>();
    let up_thread = thread::spawn(move || {
        rt.block_on(async move {
            let listener = TcpListener::from_std(std_up).unwrap();
            loop {
                let res = tokio::select! {
                    _ = &mut up_stop_rx => break,
                    r = listener.accept() => r,
                };
                let Ok((sock, _)) = res else { continue };
                let mh = Arc::clone(&models_hits_c);
                let rh = Arc::clone(&reval_hits_c);
                let f401 = Arc::clone(&force_401_c);
                tokio::spawn(async move {
                    let _ = http1::Builder::new()
                        .serve_connection(
                            TokioIo::new(sock),
                            service_fn(move |mut req: Request<Incoming>| {
                                let mh = Arc::clone(&mh);
                                let rh = Arc::clone(&rh);
                                let f401 = Arc::clone(&f401);
                                async move {
                                    let path = req.uri().path().to_string();
                                    if f401.load(Ordering::SeqCst) {
                                        return Ok::<_, Infallible>(empty_response(
                                            StatusCode::UNAUTHORIZED,
                                        ));
                                    }
                                    if path.ends_with("/codex/responses")
                                        && req.headers().contains_key(UPGRADE)
                                    {
                                        let upg = hyper::upgrade::on(&mut req);
                                        tokio::spawn(async move {
                                            if let Ok(upgraded) = upg.await {
                                                let mut io = TokioIo::new(upgraded);
                                                let mut buf = [0u8; 64];
                                                if let Ok(n) =
                                                    tokio::io::AsyncReadExt::read(&mut io, &mut buf)
                                                        .await
                                                {
                                                    let _ = tokio::io::AsyncWriteExt::write_all(
                                                        &mut io,
                                                        &buf[..n],
                                                    )
                                                    .await;
                                                }
                                            }
                                        });
                                        let mut r = empty_response(StatusCode::SWITCHING_PROTOCOLS);
                                        r.headers_mut()
                                            .insert(UPGRADE, HeaderValue::from_static("websocket"));
                                        r.headers_mut().insert(
                                            CONNECTION,
                                            HeaderValue::from_static("Upgrade"),
                                        );
                                        r.headers_mut().insert(
                                            "sec-websocket-accept",
                                            HeaderValue::from_static("test-accept"),
                                        );
                                        r.headers_mut().insert(
                                            "x-models-etag",
                                            HeaderValue::from_static("W/\"ws-v2\""),
                                        );
                                        return Ok(r);
                                    }
                                    if path.ends_with("/codex/models") {
                                        // Slight delay so concurrent requests coalesce via singleflight.
                                        tokio::time::sleep(Duration::from_millis(60)).await;
                                        let inm = req
                                            .headers()
                                            .get(IF_NONE_MATCH)
                                            .and_then(|v| v.to_str().ok())
                                            .map(String::from);
                                        if inm.as_deref() == Some("W/\"m-v1\"") {
                                            rh.fetch_add(1, Ordering::SeqCst);
                                            return Ok(bytes_response(
                                                StatusCode::NOT_MODIFIED,
                                                &[("etag".into(), "W/\"m-v1\"".into())],
                                                Bytes::new(),
                                            ));
                                        }
                                        mh.fetch_add(1, Ordering::SeqCst);
                                        let body =
                                            br#"{"models":[{"slug":"gpt-5.4","name":"GPT"}]}"#;
                                        let mut gz =
                                            GzEncoder::new(Vec::new(), Compression::default());
                                        gz.write_all(body).unwrap();
                                        let compressed = gz.finish().unwrap();
                                        return Ok(bytes_response(
                                            StatusCode::OK,
                                            &[
                                                ("content-type".into(), "application/json".into()),
                                                ("content-encoding".into(), "gzip".into()),
                                                ("etag".into(), "W/\"m-v1\"".into()),
                                                ("x-models-etag".into(), "W/\"m-v1\"".into()),
                                            ],
                                            Bytes::from(compressed),
                                        ));
                                    }
                                    Ok(empty_response(StatusCode::NOT_FOUND))
                                }
                            }),
                        )
                        .with_upgrades()
                        .await;
                });
            }
        });
    });

    let mut env = BTreeMap::new();
    env.insert(
        "PDD_STATE_DIR".to_string(),
        state_dir.to_string_lossy().into_owned(),
    );
    let grant = "pddg_lse_proxy_test_grant";
    let mut stderr = Vec::new();
    let proxy = CodexCatalogProxy::start(
        CodexCatalogProxyConfig {
            upstream_backend_api_url: format!(
                "http://127.0.0.1:{up_port}/v1/codex-gateway/backend-api"
            ),
            lease_id: Some("lse_proxy_1".into()),
            account_id: Some("acc_proxy_1".into()),
            plan_type: Some("pro".into()),
            owner_solo_mode: false,
            grant_token: grant.into(),
            runtime_dir: None,
            env: env.clone(),
        },
        &mut stderr,
    )
    .unwrap();
    assert!(
        stderr.is_empty(),
        "stderr={}",
        String::from_utf8_lossy(&stderr)
    );

    let client = reqwest::blocking::Client::builder()
        .no_proxy()
        .no_gzip()
        .build()
        .unwrap();
    let models_url = format!(
        "{}/codex/models?client_version=0.179.0",
        proxy.local_backend_api_url()
    );

    // 1. Reject spoofed caller (bad grant, browser Origin, bad nonce).
    let r_bad_grant = client
        .get(&models_url)
        .bearer_auth("pddg_wrong")
        .send()
        .unwrap();
    assert_eq!(r_bad_grant.status(), 403);
    let r_origin = client
        .get(&models_url)
        .bearer_auth(grant)
        .header("Origin", "https://evil.example")
        .send()
        .unwrap();
    assert_eq!(r_origin.status(), 403);

    // 2. Two concurrent startup fetches coalesce via singleflight -> 1 upstream hit!
    let u1 = models_url.clone();
    let u2 = models_url.clone();
    let c1 = client.clone();
    let c2 = client.clone();
    let t1 = thread::spawn(move || c1.get(&u1).bearer_auth(grant).send().unwrap());
    let t2 = thread::spawn(move || c2.get(&u2).bearer_auth(grant).send().unwrap());
    let resp1 = t1.join().unwrap();
    let resp2 = t2.join().unwrap();
    assert_eq!(resp1.status(), 200);
    assert_eq!(resp2.status(), 200);
    assert!(resp1.headers().get(CONTENT_ENCODING).is_none());
    assert_eq!(
        resp1.text().unwrap(),
        r#"{"models":[{"slug":"gpt-5.4","name":"GPT"}]}"#
    );
    assert_eq!(
        resp2.text().unwrap(),
        r#"{"models":[{"slug":"gpt-5.4","name":"GPT"}]}"#
    );
    assert_eq!(models_hits.load(Ordering::SeqCst), 1);

    // 3. Follow-up request serves fresh local disk cache (0 additional upstream hits).
    let resp3 = client.get(&models_url).bearer_auth(grant).send().unwrap();
    assert_eq!(resp3.status(), 200);
    assert_eq!(models_hits.load(Ordering::SeqCst), 1);

    // 4. WebSocket upgrade tunnels bidirectionally AND detects changed X-Models-Etag ("ws-v2") -> marks models stale!
    let ws_url = Url::parse(&format!(
        "{}/codex/responses",
        proxy.local_backend_api_url()
    ))
    .unwrap();
    let port = ws_url.port().unwrap();
    let mut raw_sock = std::net::TcpStream::connect(("127.0.0.1", port)).unwrap();
    raw_sock
        .set_read_timeout(Some(Duration::from_secs(3)))
        .unwrap();
    let ws_req = format!(
        "GET {} HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nAuthorization: Bearer {grant}\r\nConnection: Upgrade\r\nUpgrade: websocket\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n\r\n",
        ws_url.path()
    );
    raw_sock.write_all(ws_req.as_bytes()).unwrap();
    let mut hdr_buf = Vec::new();
    let mut byte = [0u8; 1];
    while !hdr_buf.ends_with(b"\r\n\r\n") {
        raw_sock.read_exact(&mut byte).unwrap();
        hdr_buf.push(byte[0]);
    }
    let hdr_text = String::from_utf8_lossy(&hdr_buf);
    assert!(hdr_text.starts_with("HTTP/1.1 101"), "{hdr_text}");
    raw_sock.write_all(b"ping-ws").unwrap();
    let mut echo = [0u8; 7];
    raw_sock.read_exact(&mut echo).unwrap();
    assert_eq!(&echo, b"ping-ws");
    drop(raw_sock);

    // 5. Next /codex/models request sees stale entry (marked by WS X-Models-Etag!) -> sends If-None-Match -> upstream 304 -> client gets 200!
    let resp4 = client.get(&models_url).bearer_auth(grant).send().unwrap();
    assert_eq!(resp4.status(), 200);
    assert_eq!(
        resp4.text().unwrap(),
        r#"{"models":[{"slug":"gpt-5.4","name":"GPT"}]}"#
    );
    assert_eq!(reval_304_hits.load(Ordering::SeqCst), 1);

    // 6. Upstream 401 immediately purges account cache & disables caching while keeping passthrough working.
    force_401.store(true, Ordering::SeqCst);
    let resp5 = client
        .get(format!("{}/wham/usage", proxy.local_backend_api_url()))
        .bearer_auth(grant)
        .send()
        .unwrap();
    assert_eq!(resp5.status(), 401);
    assert!(!proxy.state.lease_valid.load(Ordering::SeqCst));
    let mut remaining_entries = Vec::new();
    for _ in 0..40 {
        remaining_entries = fs::read_dir(codex_cache_dir_path(&env))
            .unwrap()
            .flatten()
            .filter(|e| {
                let n = e.file_name().to_string_lossy().into_owned();
                n.ends_with(".json") && n != CACHE_EPOCHS_FILE
            })
            .collect();
        if remaining_entries.is_empty() {
            break;
        }
        std::thread::sleep(std::time::Duration::from_millis(25));
    }
    assert!(remaining_entries.is_empty());

    drop(proxy);
    let _ = up_stop_tx.send(());
    let _ = up_thread.join();
}

#[test]
fn live_tls_loopback_proxy_serves_https_preserves_existing_ca_and_cleans_up_pem() {
    let tmp = tempdir().unwrap();
    let rt_dir = tmp.path().join("rt");
    fs::create_dir_all(&rt_dir).unwrap();
    let existing_ca_path = tmp.path().join("corp-ca.pem");
    let corp_marker = "-----BEGIN CERTIFICATE-----\nMIIB_CORP_MARKER\n-----END CERTIFICATE-----\n";
    fs::write(&existing_ca_path, corp_marker).unwrap();

    let mut env = BTreeMap::new();
    env.insert(
        "PDD_STATE_DIR".to_string(),
        tmp.path().join("state").display().to_string(),
    );
    env.insert(
        "CODEX_CA_CERTIFICATE".to_string(),
        existing_ca_path.display().to_string(),
    );

    let mut stderr = Vec::new();
    let proxy = CodexCatalogProxy::start(
        CodexCatalogProxyConfig {
            upstream_backend_api_url:
                "https://accounts.promptdriven.ai/v1/codex-gateway/backend-api".to_string(),
            lease_id: Some("lse_tls".to_string()),
            account_id: Some("acc_tls".to_string()),
            plan_type: Some("team".to_string()),
            owner_solo_mode: false,
            grant_token: "pddg_tls_grant".to_string(),
            runtime_dir: Some(rt_dir.clone()),
            env,
        },
        &mut stderr,
    )
    .unwrap();

    assert!(
        proxy
            .local_backend_api_url()
            .starts_with("https://127.0.0.1:"),
        "HTTPS upstream must expose https:// loopback origin: {}",
        proxy.local_backend_api_url()
    );
    let ca_path = proxy
        .ca_cert_path()
        .expect("HTTPS loopback proxy must produce ephemeral CA PEM")
        .to_path_buf();
    assert!(ca_path.starts_with(rt_dir.join("tmp")));
    let pem_text = fs::read_to_string(&ca_path).unwrap();
    assert!(
        pem_text.contains("MIIB_CORP_MARKER"),
        "existing user CODEX_CA_CERTIFICATE PEM must be preserved"
    );
    assert_eq!(
        pem_text.matches("-----BEGIN CERTIFICATE-----").count(),
        2,
        "bundle must contain existing CA + generated session CA"
    );

    // Extract only the generated session CA (second PEM block) and prove real TLS handshake
    // against https://127.0.0.1:<port> validates its IP SAN cleanly!
    let generated_pem = pem_text.split_once(corp_marker).unwrap().1;
    let cert = reqwest::Certificate::from_pem(generated_pem.as_bytes()).unwrap();
    let client = reqwest::blocking::Client::builder()
        .no_gzip()
        .no_proxy()
        .tls_built_in_root_certs(false)
        .add_root_certificate(cert)
        .build()
        .unwrap();
    // Spoofed/unauthenticated request still completes full TLS handshake and returns 403.
    let resp = client
        .get(format!("{}/codex/models", proxy.local_backend_api_url()))
        .send()
        .unwrap();
    assert_eq!(resp.status(), 403);

    drop(proxy);
    assert!(
        !ca_path.exists(),
        "ephemeral proxy CA PEM must be unlinked on drop: {}",
        ca_path.display()
    );
}

#[test]
fn codex_proxy_502_diagnostics_redact_nonce_preserve_head_and_handle_ws_and_401_truncation() {
    let dir = tempdir().unwrap();
    let rt_dir = dir.path().join("rt");
    fs::create_dir_all(&rt_dir).unwrap();

    // Start a raw TCP server that simulates:
    // 1. /backend-api/codex/models (stale idle drop on 1st conn, 200 on 2nd; or always-drop on /always-drop)
    // 2. /backend-api/responses (reads POST and drops socket -> 502, post_hits == 1)
    // 3. /backend-api/codex/models?trunc401=1 -> sends 401 headers with Content-Length: 500 then drops after 5 bytes!
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let up_port = listener.local_addr().unwrap().port();
    listener.set_nonblocking(true).unwrap();
    let stop = Arc::new(AtomicBool::new(false));
    let stop_srv = Arc::clone(&stop);
    let post_hits = Arc::new(AtomicUsize::new(0));
    let post_hits_srv = Arc::clone(&post_hits);
    let drop_get_hits = Arc::new(AtomicUsize::new(0));
    let drop_get_hits_srv = Arc::clone(&drop_get_hits);
    let models_hits = Arc::new(AtomicUsize::new(0));
    let models_hits_srv = Arc::clone(&models_hits);

    let srv = thread::spawn(move || {
        while !stop_srv.load(Ordering::SeqCst) {
            let Ok((mut sock, _)) = listener.accept() else {
                thread::sleep(Duration::from_millis(5));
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
            let text = String::from_utf8_lossy(&buf[..n]);
            let first = text.lines().next().unwrap_or("");
            if first.contains("/prime-stale") {
                let resp = "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: 11\r\nConnection: keep-alive\r\n\r\n{\"ok\":true}";
                let _ = sock.write_all(resp.as_bytes());
                let _ = sock.flush();
                // Close immediately after brief idle to leave a half-closed socket in the pool.
                thread::sleep(Duration::from_millis(20));
                drop(sock);
            } else if first.starts_with("GET ") && first.contains("/always-drop") {
                drop_get_hits_srv.fetch_add(1, Ordering::SeqCst);
                drop(sock);
            } else if first.starts_with("GET ") && first.contains("client_version=0.99.9") {
                // Truncated 401 body: header declares 500 bytes, only 5 bytes written before EOF.
                let resp = "HTTP/1.1 401 Unauthorized\r\nContent-Type: application/json\r\nContent-Length: 500\r\nConnection: close\r\n\r\n{\"err";
                let _ = sock.write_all(resp.as_bytes());
                let _ = sock.flush();
                drop(sock);
            } else if first.starts_with("GET ") && first.contains("/codex/models") {
                let n_hit = models_hits_srv.fetch_add(1, Ordering::SeqCst);
                if n_hit == 0 {
                    // First attempt drops abruptly; single retry must succeed!
                    drop(sock);
                } else {
                    let body = r#"{"models":[{"slug":"gpt-5"}]}"#;
                    let resp = format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                        body.len()
                    );
                    let _ = sock.write_all(resp.as_bytes());
                    let _ = sock.flush();
                }
            } else if first.starts_with("POST ") && first.contains("/responses") {
                post_hits_srv.fetch_add(1, Ordering::SeqCst);
                drop(sock);
            } else if first.starts_with("HEAD ") || first.contains("/ws-fail") {
                drop(sock);
            } else if first.contains("/stream-drop") {
                let resp = "HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nContent-Length: 500\r\nConnection: close\r\n\r\ndata: hi\n\n";
                let _ = sock.write_all(resp.as_bytes());
                let _ = sock.flush();
                drop(sock);
            }
        }
    });

    let mut env = BTreeMap::new();
    env.insert(
        "PDD_STATE_DIR".to_string(),
        dir.path().join("state").to_string_lossy().into_owned(),
    );
    let mut stderr = Vec::new();
    let grant = "pddg_codex_secret_grant_abc123";
    let lease_id = "lse_codex_diag_secret_99";
    let proxy = CodexCatalogProxy::start(
        CodexCatalogProxyConfig {
            upstream_backend_api_url: format!("http://127.0.0.1:{up_port}/backend-api"),
            lease_id: Some(lease_id.to_string()),
            account_id: Some("acc_codex_diag".to_string()),
            plan_type: Some("team".to_string()),
            owner_solo_mode: false,
            grant_token: grant.to_string(),
            runtime_dir: None,
            env,
        },
        &mut stderr,
    )
    .unwrap();

    let base = proxy.local_backend_api_url().to_string();
    let nonce = proxy.state.nonce.clone();
    assert!(!nonce.is_empty());
    let client = reqwest::blocking::Client::builder()
        .no_proxy()
        .no_gzip()
        .build()
        .unwrap();

    // Capture actual stderr emitted by codex proxy
    {
        let mut guard = server::TEST_CODEX_PROXY_STDERR.lock().unwrap();
        *guard = Some(Vec::new());
    }

    // 1. Passthrough POST /responses failure -> structured JSON 502, post_hits == 1, stderr has ZERO nonce/grant/lease_id!
    let post_resp = client
        .post(format!("{base}/responses"))
        .header("authorization", format!("Bearer {grant}"))
        .send()
        .unwrap();
    assert_eq!(post_resp.status(), 502);
    assert_eq!(
        post_resp
            .headers()
            .get("content-type")
            .and_then(|v| v.to_str().ok()),
        Some("application/json")
    );
    let post_json: Value = post_resp.json().unwrap();
    assert_eq!(post_json["error"]["code"], 502);
    assert_eq!(post_json["error"]["status"], "BAD_GATEWAY");
    assert_eq!(
        post_hits.load(Ordering::SeqCst),
        1,
        "bodyless POST /responses MUST NOT retry on upstream drop"
    );

    let stderr_lines = {
        let mut guard = server::TEST_CODEX_PROXY_STDERR.lock().unwrap();
        guard.take().unwrap_or_default()
    };
    assert!(
        !stderr_lines.is_empty(),
        "first codex proxy error must log to stderr"
    );
    for line in &stderr_lines {
        assert!(
            !line.contains(&nonce),
            "codex proxy stderr leaked nonce: {line}"
        );
        assert!(
            !line.contains(grant),
            "codex proxy stderr leaked grant: {line}"
        );
        assert!(
            !line.contains(lease_id),
            "codex proxy stderr leaked lease_id: {line}"
        );
        assert!(
            line.contains("/responses"),
            "stderr should log nonce-stripped rel_path: {line}"
        );
    }

    // 2. HEAD failure -> 502 with application/json, non-zero Content-Length, empty wire body.
    let head_resp = client
        .head(format!("{base}/responses"))
        .header("authorization", format!("Bearer {grant}"))
        .send()
        .unwrap();
    assert_eq!(head_resp.status(), 502);
    assert_eq!(
        head_resp
            .headers()
            .get("content-type")
            .and_then(|v| v.to_str().ok()),
        Some("application/json")
    );
    let cl: usize = head_resp
        .headers()
        .get("content-length")
        .unwrap()
        .to_str()
        .unwrap()
        .parse()
        .unwrap();
    assert!(cl > 10);
    assert!(head_resp.bytes().unwrap().is_empty());

    // 3. Stale GET /codex/models recovers transparently on 1 retry!
    let models_resp = client
        .get(format!("{base}/codex/models"))
        .header("authorization", format!("Bearer {grant}"))
        .send()
        .unwrap();
    assert_eq!(models_resp.status(), 200);
    assert_eq!(models_hits.load(Ordering::SeqCst), 2);

    // 4. Consecutive GET drops cap strictly at 2 total attempts (1 initial + 1 retry).
    let always_drop = client
        .get(format!("{base}/always-drop"))
        .header("authorization", format!("Bearer {grant}"))
        .send()
        .unwrap();
    assert_eq!(always_drop.status(), 502);
    assert_eq!(
        drop_get_hits.load(Ordering::SeqCst),
        2,
        "codex proxy GET retry must cap strictly at 2 total hits"
    );

    // 5. WebSocket upgrade pre-handshake failure returns structured JSON 502 (not empty 502).
    let ws_resp = client
        .get(format!("{base}/ws-fail"))
        .header("authorization", format!("Bearer {grant}"))
        .header("connection", "Upgrade")
        .header("upgrade", "websocket")
        .header("sec-websocket-version", "13")
        .header("sec-websocket-key", "dGhlIHNhbXBsZSBub25jZQ==")
        .send()
        .unwrap();
    assert_eq!(ws_resp.status(), 502);
    assert_eq!(
        ws_resp
            .headers()
            .get("content-type")
            .and_then(|v| v.to_str().ok()),
        Some("application/json")
    );
    let ws_json: Value = ws_resp.json().unwrap();
    assert_eq!(ws_json["error"]["code"], 502);

    // 6. Catalog buffered 401 with truncated body preserves invalidation AND returns structured 502 (not empty 401).
    let trunc_401 = client
        .get(format!("{base}/codex/models?client_version=0.99.9"))
        .header("authorization", format!("Bearer {grant}"))
        .send()
        .unwrap();
    assert_eq!(
        trunc_401.status(),
        502,
        "truncated 401 body read must return structured 502, not silent empty 401"
    );
    let trunc_json: Value = trunc_401.json().unwrap();
    assert_eq!(trunc_json["error"]["code"], 502);
    assert!(
        !proxy.state.lease_valid.load(Ordering::SeqCst),
        "401 invalidation must still be preserved when body read fails"
    );

    // 7. Unreachable closed port yields multi-level diagnostic cause (not just generic client error).
    let closed = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let closed_port = closed.local_addr().unwrap().port();
    drop(closed);
    let mut stderr2 = Vec::new();
    let proxy2 = CodexCatalogProxy::start(
        CodexCatalogProxyConfig {
            upstream_backend_api_url: format!("http://127.0.0.1:{closed_port}/backend-api"),
            lease_id: Some("lse_closed".to_string()),
            account_id: Some("acc_closed".to_string()),
            plan_type: Some("team".to_string()),
            owner_solo_mode: false,
            grant_token: grant.to_string(),
            runtime_dir: None,
            env: BTreeMap::new(),
        },
        &mut stderr2,
    )
    .unwrap();
    let conn_err = client
        .get(format!("{}/responses", proxy2.local_backend_api_url()))
        .header("authorization", format!("Bearer {grant}"))
        .send()
        .unwrap();
    assert_eq!(conn_err.status(), 502);
    let conn_json: Value = conn_err.json().unwrap();
    let msg = conn_json["error"]["message"]
        .as_str()
        .unwrap()
        .to_ascii_lowercase();
    assert!(
        msg.contains("refused") || msg.contains("connect"),
        "expected multi-level connect cause in diagnostic message, got: {msg}"
    );

    // 8. Post-header mid-stream truncation on /stream-drop preserves HTTP 200 status, errors
    // mid-stream, and emits a sanitized redacted diagnostic on a fresh rate-limiter window (MP-5).
    let mut stderr3 = Vec::new();
    let proxy3 = CodexCatalogProxy::start(
        CodexCatalogProxyConfig {
            upstream_backend_api_url: format!("http://127.0.0.1:{up_port}/backend-api"),
            lease_id: Some("lse_stream_drop_secret".to_string()),
            account_id: Some("acc_stream_drop".to_string()),
            plan_type: Some("team".to_string()),
            owner_solo_mode: false,
            grant_token: grant.to_string(),
            runtime_dir: None,
            env: BTreeMap::new(),
        },
        &mut stderr3,
    )
    .unwrap();
    let nonce3 = proxy3.state.nonce.clone();
    {
        let mut guard = server::TEST_CODEX_PROXY_STDERR.lock().unwrap();
        *guard = Some(Vec::new());
    }
    let stream_resp = client
        .get(format!("{}/stream-drop", proxy3.local_backend_api_url()))
        .header("authorization", format!("Bearer {grant}"))
        .send()
        .unwrap();
    assert_eq!(
        stream_resp.status(),
        200,
        "already-committed 200 status must be preserved before mid-stream truncation"
    );
    let body_res = stream_resp.bytes();
    assert!(
        body_res.is_err(),
        "truncated stream body must surface a read error"
    );
    thread::sleep(Duration::from_millis(50));
    let stream_stderr = {
        let mut guard = server::TEST_CODEX_PROXY_STDERR.lock().unwrap();
        guard.take().unwrap_or_default()
    };
    assert!(
        stream_stderr
            .iter()
            .any(|l| l.contains("stream error") && l.contains("/stream-drop")),
        "expected redacted mid-stream diagnostic in stderr, got: {stream_stderr:?}"
    );
    for line in &stream_stderr {
        assert!(
            !line.contains(&nonce3),
            "stream stderr leaked nonce: {line}"
        );
        assert!(!line.contains(grant), "stream stderr leaked grant: {line}");
        assert!(
            !line.contains("lse_stream_drop_secret"),
            "stream stderr leaked lease_id: {line}"
        );
    }

    drop(proxy3);
    drop(proxy2);
    drop(proxy);
    stop.store(true, Ordering::SeqCst);
    let _ = srv.join();
}

#[test]
fn non_websocket_or_bodied_upgrade_requests_never_drop_body_or_enter_ws_retry_path() {
    use std::io::{Read, Write};
    use std::net::TcpListener;

    let mut headers = HeaderMap::new();
    headers.insert(CONNECTION, HeaderValue::from_static("Upgrade"));
    assert!(
        !server::is_websocket_upgrade_handshake(&Method::GET, &headers, false),
        "Connection: Upgrade without Upgrade: websocket must not enter WS path"
    );
    headers.insert(UPGRADE, HeaderValue::from_static("websocket"));
    assert!(
        server::is_websocket_upgrade_handshake(&Method::GET, &headers, false),
        "bodyless GET with Connection: Upgrade + Upgrade: websocket enters WS path"
    );
    assert!(
        !server::is_websocket_upgrade_handshake(&Method::GET, &headers, true),
        "GET with request body must not enter WS path"
    );
    assert!(
        !server::is_websocket_upgrade_handshake(&Method::POST, &headers, false),
        "POST with Upgrade: websocket must not enter WS path"
    );

    // Live check 1: chunked GET with `Connection: Upgrade` MUST NOT enter the retryable
    // WS upgrade path — when upstream immediately drops the socket, it must hit upstream
    // once and return 502 (never retrying a streaming request body).
    let drop_listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let drop_addr = drop_listener.local_addr().unwrap();
    let drop_hits = Arc::new(AtomicUsize::new(0));
    let drop_hits_c = Arc::clone(&drop_hits);
    let drop_stop = Arc::new(AtomicBool::new(false));
    let drop_stop_c = Arc::clone(&drop_stop);
    drop_listener.set_nonblocking(true).unwrap();
    let drop_srv = thread::spawn(move || {
        while !drop_stop_c.load(Ordering::SeqCst) {
            match drop_listener.accept() {
                Ok((mut stream, _)) => {
                    drop_hits_c.fetch_add(1, Ordering::SeqCst);
                    let _ = stream.set_read_timeout(Some(Duration::from_millis(200)));
                    let mut buf = [0u8; 512];
                    let _ = stream.read(&mut buf);
                    drop(stream);
                }
                Err(ref e) if e.kind() == io::ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(10));
                }
                Err(_) => break,
            }
        }
    });

    let grant = "grant-upgrade-body-test";
    let mut stderr = Vec::new();
    let drop_proxy = CodexCatalogProxy::start(
        CodexCatalogProxyConfig {
            upstream_backend_api_url: format!("http://{drop_addr}/v1/codex-gateway/lse_up_drop"),
            lease_id: Some("lse_up_drop".to_string()),
            account_id: Some("acc_up_drop".to_string()),
            plan_type: Some("pro".to_string()),
            owner_solo_mode: true,
            grant_token: grant.to_string(),
            runtime_dir: None,
            env: BTreeMap::new(),
        },
        &mut stderr,
    )
    .unwrap();
    let drop_url =
        Url::parse(&format!("{}/responses", drop_proxy.local_backend_api_url())).unwrap();
    let mut drop_sock =
        std::net::TcpStream::connect((drop_url.host_str().unwrap(), drop_url.port().unwrap()))
            .unwrap();
    let payload = "keep-this-body";
    let chunked_get_raw = format!(
        "GET {} HTTP/1.1\r\nHost: 127.0.0.1:{}\r\nAuthorization: Bearer {grant}\r\nConnection: Upgrade\r\nTransfer-Encoding: chunked\r\n\r\n{:x}\r\n{payload}\r\n0\r\n\r\n",
        drop_url.path(),
        drop_url.port().unwrap(),
        payload.len()
    );
    drop_sock.write_all(chunked_get_raw.as_bytes()).unwrap();
    drop_sock.flush().unwrap();
    let _ = drop_sock.set_read_timeout(Some(Duration::from_secs(3)));
    let mut drop_resp = String::new();
    let _ = drop_sock.read_to_string(&mut drop_resp);
    assert!(
        drop_resp.starts_with("HTTP/1.1 502"),
        "chunked GET with Connection: Upgrade must surface 502 on upstream drop, got: {drop_resp:?}"
    );
    assert_eq!(
        drop_hits.load(Ordering::SeqCst),
        1,
        "chunked GET with Connection: Upgrade must never retry on upstream drop"
    );
    drop(drop_proxy);
    drop_stop.store(true, Ordering::SeqCst);
    let _ = drop_srv.join();

    // Live check 2: chunked GET, Content-Length GET, and chunked POST with `Connection: Upgrade`
    // ALL forward their full request bodies intact through passthrough on a single attempt.
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let up_addr = listener.local_addr().unwrap();
    let hits = Arc::new(AtomicUsize::new(0));
    let seen_bodies = Arc::new(std::sync::Mutex::new(Vec::<String>::new()));
    let hits_c = Arc::clone(&hits);
    let seen_bodies_c = Arc::clone(&seen_bodies);
    let srv = thread::spawn(move || {
        for _ in 0..3 {
            if let Ok((mut stream, _)) = listener.accept() {
                hits_c.fetch_add(1, Ordering::SeqCst);
                let _ = stream.set_read_timeout(Some(Duration::from_secs(2)));
                let mut buf = [0u8; 4096];
                let mut acc = String::new();
                while let Ok(n) = stream.read(&mut buf) {
                    if n == 0 {
                        break;
                    }
                    acc.push_str(&String::from_utf8_lossy(&buf[..n]));
                    if acc.contains("keep-this-body") {
                        break;
                    }
                }
                seen_bodies_c.lock().unwrap().push(acc);
                let _ = stream.write_all(
                    b"HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 2\r\nConnection: close\r\n\r\nok",
                );
                let _ = stream.flush();
            }
        }
    });

    let mut stderr2 = Vec::new();
    let proxy = CodexCatalogProxy::start(
        CodexCatalogProxyConfig {
            upstream_backend_api_url: format!("http://{up_addr}/v1/codex-gateway/lse_up_body"),
            lease_id: Some("lse_up_body".to_string()),
            account_id: Some("acc_up_body".to_string()),
            plan_type: Some("pro".to_string()),
            owner_solo_mode: true,
            grant_token: grant.to_string(),
            runtime_dir: None,
            env: BTreeMap::new(),
        },
        &mut stderr2,
    )
    .unwrap();
    let raw_url = Url::parse(&format!("{}/responses", proxy.local_backend_api_url())).unwrap();
    for req_raw in [
        format!(
            "GET {} HTTP/1.1\r\nHost: 127.0.0.1:{}\r\nAuthorization: Bearer {grant}\r\nConnection: Upgrade\r\nUpgrade: websocket\r\nTransfer-Encoding: chunked\r\n\r\n{:x}\r\n{payload}\r\n0\r\n\r\n",
            raw_url.path(),
            raw_url.port().unwrap(),
            payload.len()
        ),
        format!(
            "GET {} HTTP/1.1\r\nHost: 127.0.0.1:{}\r\nAuthorization: Bearer {grant}\r\nConnection: Upgrade\r\nUpgrade: websocket\r\nContent-Length: {}\r\n\r\n{payload}",
            raw_url.path(),
            raw_url.port().unwrap(),
            payload.len()
        ),
        format!(
            "POST {} HTTP/1.1\r\nHost: 127.0.0.1:{}\r\nAuthorization: Bearer {grant}\r\nConnection: Upgrade\r\nTransfer-Encoding: chunked\r\n\r\n{:x}\r\n{payload}\r\n0\r\n\r\n",
            raw_url.path(),
            raw_url.port().unwrap(),
            payload.len()
        ),
    ] {
        let mut sock =
            std::net::TcpStream::connect((raw_url.host_str().unwrap(), raw_url.port().unwrap()))
                .unwrap();
        sock.write_all(req_raw.as_bytes()).unwrap();
        sock.flush().unwrap();
        let _ = sock.set_read_timeout(Some(Duration::from_secs(3)));
        let mut resp_buf = String::new();
        let _ = sock.read_to_string(&mut resp_buf);
        assert!(
            resp_buf.starts_with("HTTP/1.1 200"),
            "expected 200 passthrough response, got: {resp_buf:?}"
        );
    }
    assert_eq!(hits.load(Ordering::SeqCst), 3);
    let captured = seen_bodies.lock().unwrap();
    assert_eq!(captured.len(), 3);
    for (idx, body) in captured.iter().enumerate() {
        assert!(
            body.contains("keep-this-body"),
            "request {idx} must preserve full request body, got: {body:?}"
        );
    }
    drop(proxy);
    let _ = srv.join();

    // P2-1 regression: TrackLocalIo suppresses UnexpectedEof after clean local EOF or local
    // error, while preserving genuine upstream UnexpectedEof drops while local is still open.
    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();
    rt.block_on(async {
        use tokio::io::AsyncReadExt;
        let (local_open, state_open) =
            crate::wrappers::agy_proxy::TrackLocalIo::new(tokio::io::duplex(64).0);
        let up_eof = io::Error::new(
            io::ErrorKind::UnexpectedEof,
            "tls close without close_notify",
        );
        assert!(
            !state_open.should_suppress_tunnel_error(&up_eof),
            "upstream WSS UnexpectedEof while local is still open must be logged"
        );
        drop(local_open);

        let (mut local_closing, state_eof) =
            crate::wrappers::agy_proxy::TrackLocalIo::new(tokio::io::empty());
        let mut buf = [0u8; 8];
        let n = local_closing.read(&mut buf).await.unwrap();
        assert_eq!(n, 0);
        assert!(
            state_eof.should_suppress_tunnel_error(&up_eof),
            "UnexpectedEof after clean local EOF must be suppressed"
        );
        let up_reset = io::Error::new(io::ErrorKind::ConnectionReset, "upstream reset");
        assert!(
            !state_eof.should_suppress_tunnel_error(&up_reset),
            "upstream ConnectionReset after clean local half-close must still be logged"
        );
    });
}

#[test]
fn invalidate_lease_hook_never_self_deadlocks_under_runtime_lock_and_401_is_non_blocking() {
    use crate::core::lock::{with_directory_lock, DirectoryLockOptions};
    use std::io::{Read, Write};
    use std::time::Instant;

    let tmp = tempdir().unwrap();
    let rt_dir = tmp.path().join("rt");
    fs::create_dir_all(&rt_dir).unwrap();
    let mut env = BTreeMap::new();
    env.insert(
        "PDD_STATE_DIR".to_string(),
        tmp.path().join("state").to_string_lossy().into_owned(),
    );

    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let up_addr = listener.local_addr().unwrap();
    let up_thread = std::thread::spawn(move || {
        if let Ok((mut stream, _)) = listener.accept() {
            let mut buf = [0u8; 4096];
            let _ = stream.read(&mut buf);
            let _ = stream.write_all(
                b"HTTP/1.1 401 Unauthorized\r\nContent-Type: application/json\r\nContent-Length: 19\r\nConnection: close\r\n\r\n{\"error\":\"expired\"}",
            );
            let _ = stream.flush();
        }
    });

    let grant = "pddg_codex_lock_test";
    let mut stderr = Vec::new();
    let proxy = CodexCatalogProxy::start(
        CodexCatalogProxyConfig {
            upstream_backend_api_url: format!("http://{up_addr}/v1/codex-gateway/backend-api"),
            grant_token: grant.to_string(),
            lease_id: Some("lse_lock_test".to_string()),
            account_id: Some("acc_lock_test".to_string()),
            plan_type: Some("pro".to_string()),
            owner_solo_mode: false,
            runtime_dir: Some(rt_dir.clone()),
            env: env.clone(),
        },
        &mut stderr,
    )
    .unwrap();
    let hook = proxy.invalidate_lease_hook();

    // Hold the EXACT same runtime directory lock that heartbeat invalidation holds!
    let lock_opts = DirectoryLockOptions::standard("lock", "lock_timeout", "PDD Codex runtime");
    let elapsed_hook = with_directory_lock(&rt_dir, &lock_opts, || {
        let start = Instant::now();
        hook();
        Ok(start.elapsed())
    })
    .unwrap();
    assert!(
        elapsed_hook < std::time::Duration::from_secs(2),
        "invalidate_lease_hook must not recursively re-acquire runtime lock, took {elapsed_hook:?}"
    );
    assert!(!proxy.state.lease_valid.load(Ordering::SeqCst));

    // Also verify an upstream 401 response is delivered immediately while runtime lock is held!
    let client = reqwest::blocking::Client::builder()
        .no_proxy()
        .timeout(std::time::Duration::from_secs(2))
        .build()
        .unwrap();
    let elapsed_401 = with_directory_lock(&rt_dir, &lock_opts, || {
        let start = Instant::now();
        let resp = client
            .get(format!("{}/models", proxy.local_backend_api_url()))
            .bearer_auth(grant)
            .send()
            .expect("401 must return immediately without blocking on runtime directory lock");
        assert_eq!(resp.status(), 401);
        Ok(start.elapsed())
    })
    .unwrap();
    assert!(
        elapsed_401 < std::time::Duration::from_secs(2),
        "401 response path must detach lock acquisition, took {elapsed_401:?}"
    );

    drop(proxy);
    let _ = up_thread.join();
}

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
    let remaining_entries: Vec<_> = fs::read_dir(codex_cache_dir_path(&env))
        .unwrap()
        .flatten()
        .filter(|e| {
            let n = e.file_name().to_string_lossy().into_owned();
            n.ends_with(".json") && n != CACHE_EPOCHS_FILE
        })
        .collect();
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

use serde_json::{json, Value};
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;
use tempfile::tempdir;

const AGY_TOKEN_REL: &str = ".gemini/antigravity-cli/antigravity-oauth-token";

#[derive(Default)]
struct LiveCloudState {
    enrollments: Vec<Value>,
}

fn respond_json(mut socket: TcpStream, status: u16, body: Value) {
    let payload = serde_json::to_vec(&body).unwrap();
    let reason = if status == 200 { "OK" } else { "Error" };
    let header = format!(
        "HTTP/1.1 {status} {reason}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        payload.len()
    );
    let _ = socket.write_all(header.as_bytes());
    let _ = socket.write_all(&payload);
}

fn start_live_mock_cloud() -> (String, Arc<Mutex<LiveCloudState>>) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let origin = format!("http://{}", listener.local_addr().unwrap());
    let state = Arc::new(Mutex::new(LiveCloudState::default()));
    let thread_origin = origin.clone();
    let thread_state = state.clone();
    thread::spawn(move || {
        for stream in listener.incoming().flatten() {
            let orig = thread_origin.clone();
            let st = thread_state.clone();
            thread::spawn(move || {
                let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
                let mut reader = BufReader::new(stream.try_clone().unwrap());
                let mut line = String::new();
                if reader.read_line(&mut line).unwrap_or(0) == 0 {
                    return;
                }
                let mut parts = line.split_whitespace();
                let method = parts.next().unwrap_or("").to_string();
                let path = parts.next().unwrap_or("").to_string();
                let mut content_len = 0usize;
                loop {
                    line.clear();
                    let n = reader.read_line(&mut line).unwrap_or(0);
                    if n == 0 || line == "\r\n" {
                        break;
                    }
                    if let Some((k, v)) = line.split_once(':') {
                        if k.eq_ignore_ascii_case("content-length") {
                            content_len = v.trim().parse().unwrap_or(0);
                        }
                    }
                }
                let mut body = vec![0u8; content_len];
                if content_len > 0 && reader.read_exact(&mut body).is_err() {
                    return;
                }

                let accounts = vec![
                    json!({
                        "account_id": "acc_agy_live",
                        "provider": "agy",
                        "label": "agy-live-pool",
                        "email": "agy-pool@example.test",
                        "state": "ready",
                        "is_owner": true,
                    }),
                    json!({
                        "account_id": "acc_codex_live",
                        "provider": "codex",
                        "label": "codex-alpha",
                        "state": "ready",
                        "is_owner": true,
                        "five_hour_used_percent": 5,
                        "weekly_used_percent": 10,
                    }),
                ];

                if method == "GET" && path == "/v1/accounts/upload-public-key" {
                    respond_json(stream, 200, json!({ "enabled": false }));
                } else if method == "GET"
                    && (path == "/v1/accounts" || path.starts_with("/v1/accounts?"))
                {
                    respond_json(stream, 200, json!({ "accounts": accounts }));
                } else if method == "POST" && path == "/v1/accounts/lease" {
                    let req: Value = serde_json::from_slice(&body).unwrap_or_else(|_| json!({}));
                    if req["provider"] == "agy" {
                        respond_json(
                            stream,
                            200,
                            json!({
                                "state": "leased",
                                "account": accounts[0],
                                "lease": {
                                    "lease_id": "lse_live_agy",
                                    "gateway_bearer_token": "pddg_live_agy_grant",
                                    "delivery_mode": "gateway_grant",
                                    "agy_gateway_url": format!("{orig}/v1/agy-gateway/lse_live_agy"),
                                    "expires_at": "2099-01-01T00:00:00Z",
                                }
                            }),
                        );
                    } else {
                        respond_json(
                            stream,
                            200,
                            json!({
                                "state": "leased",
                                "account": accounts[1],
                                "lease": {
                                    "lease_id": "lse_live_codex",
                                    "codex_gateway_token": "pddg_lse_livecodex_secret",
                                    "gateway_bearer_token": "pddg_lse_livecodex_secret",
                                    "delivery_mode": "gateway_grant",
                                    "codex_gateway_url": format!("{orig}/v1/codex-gateway/lse_live_codex"),
                                    "codex_backend_api_url": format!("{orig}/v1/codex-gateway/backend-api"),
                                    "expires_at": "2099-01-01T00:00:00Z",
                                }
                            }),
                        );
                    }
                } else if method == "POST" && path == "/v1/accounts" {
                    let req: Value = serde_json::from_slice(&body).unwrap_or_else(|_| json!({}));
                    st.lock().unwrap().enrollments.push(req);
                    respond_json(
                        stream,
                        200,
                        json!({
                            "account": {
                                "account_id": "acc_imported_live",
                                "provider": "agy",
                                "label": "agy-imported-live",
                                "state": "ready",
                            }
                        }),
                    );
                } else if method == "POST" && path.ends_with("/release") {
                    respond_json(stream, 200, json!({ "revoked": true }));
                } else if method == "POST" && path.ends_with("/heartbeat") {
                    respond_json(stream, 200, json!({ "expires_at": "2099-01-01T00:00:00Z" }));
                } else {
                    respond_json(stream, 404, json!({ "error": "not_found" }));
                }
            });
        }
    });
    (origin, state)
}

fn write_script(dir: &Path, name: &str, body: &str) -> PathBuf {
    let path = dir.join(name);
    fs::write(&path, format!("#!/bin/sh\nset -eu\n{body}\n")).unwrap();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o700)).unwrap();
    path
}

#[test]
fn compiled_pdd_binary_runs_accounts_and_nested_agy_inside_staged_agy_session() {
    let tmp = tempdir().unwrap();
    let real_home = fs::canonicalize(tmp.path()).unwrap().join("personal");
    fs::create_dir_all(real_home.join(".codex")).unwrap();
    fs::write(real_home.join(".codex/config.toml"), "model = \"gpt-5\"\n").unwrap();
    fs::create_dir_all(real_home.join(".gemini/antigravity-cli")).unwrap();
    fs::write(
        real_home.join(AGY_TOKEN_REL),
        serde_json::to_string(&json!({
            "auth_method": "consumer",
            "id_token_email": "live-real@example.test",
            "token": {
                "access_token": "ya29.live_access",
                "refresh_token": "1//live_real_refresh",
                "token_type": "Bearer",
                "expiry": "2099-01-01T00:00:00Z",
            }
        }))
        .unwrap(),
    )
    .unwrap();

    let (origin, cloud_state) = start_live_mock_cloud();
    let pdd_bin = env!("CARGO_BIN_EXE_pdd");
    let nested_link_file = tmp.path().join("nested-codex-link.txt");
    let inner_script = write_script(
        tmp.path(),
        "inner-agy.sh",
        &format!(
            r#"readlink "$HOME/.codex" > "{link_file}""#,
            link_file = nested_link_file.display()
        ),
    );
    let outer_script = write_script(
        tmp.path(),
        "outer-agy.sh",
        &format!(
            r#"test -L "$HOME/.codex"
PDD_ACCOUNTS_URL="{origin}" PDD_TOKEN="fake-live-token" "{pdd}" accounts use codex-alpha --provider codex
PDD_ACCOUNTS_URL="{origin}" PDD_TOKEN="fake-live-token" "{pdd}" accounts import --provider agy --label agy-imported-live
PDD_ACCOUNTS_URL="{origin}" PDD_TOKEN="fake-live-token" PDD_AGY_BIN="{inner}" "{pdd}" agy"#,
            origin = origin,
            pdd = pdd_bin,
            inner = inner_script.display(),
        ),
    );

    let status = Command::new(pdd_bin)
        .arg("agy")
        .env_clear()
        .env("HOME", &real_home)
        .env("PDD_ACCOUNTS_URL", &origin)
        .env("PDD_TOKEN", "fake-live-token")
        .env("PDD_AGY_BIN", &outer_script)
        .env("PATH", "/usr/bin:/bin")
        .status()
        .unwrap();
    assert!(status.success());

    // 1. Codex seat was materialized under <real_home>/.local/state/pdd/codex-home
    assert!(real_home
        .join(".local/state/pdd/codex-home/auth.json")
        .is_file());

    // 2. agy import uploaded the real personal token, NOT the synthetic placeholder
    let enrollments = cloud_state.lock().unwrap().enrollments.clone();
    assert_eq!(enrollments.len(), 1);
    assert_eq!(
        enrollments[0]["bundle"]["token"]["refresh_token"],
        "1//live_real_refresh"
    );

    // 3. Nested `pdd agy` linked .codex directly to <real_home>/.codex
    let nested_target = fs::read_to_string(&nested_link_file)
        .unwrap()
        .trim()
        .to_string();
    assert_eq!(PathBuf::from(nested_target), real_home.join(".codex"));
}

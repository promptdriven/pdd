//! Cloud Accounts retry rule: the shared case table (also read by
//! `test/cloud-retry.test.mjs`) and the request loop against a scripted local server.

use pdd_accounts::cli::{run_accounts_cli, AccountsCliInput, AccountsOptionValue, STALE_LIST_NOTE};
use pdd_accounts::cloud::client::{
    cloud_accounts_request, cloud_retry_delay_ms, list_cloud_accounts, should_retry_cloud_failure,
    CloudRequestOptions,
};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpListener;
use std::path::Path;
use std::sync::{Arc, Mutex};
use std::thread;
use tempfile::tempdir;

#[test]
fn shared_retry_table_decision_and_wait_before_jitter() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../test/fixtures/cloud-retry-cases.json");
    let doc: Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
    let cases = doc["cases"].as_array().unwrap();
    assert!(cases.len() >= 20);
    for c in cases {
        let name = c["name"].as_str().unwrap();
        let status = c["status"].as_u64().map(|s| s as u16);
        let body = c.get("body").filter(|b| !b.is_null());
        let failure = c["failure"].as_str();
        let retry = should_retry_cloud_failure(
            c["method"].as_str().unwrap(),
            c["path"].as_str().unwrap(),
            status,
            body,
            failure,
        );
        assert_eq!(retry, c["retry"].as_bool().unwrap(), "{name}");
        if retry {
            let wait = cloud_retry_delay_ms(c["retry_after"].as_str(), failure, 0);
            assert_eq!(wait, c["delay_ms"].as_u64().unwrap(), "{name}");
        }
    }
}

type Script = Box<dyn Fn(&str, usize) -> (u16, Option<&'static str>, Value) + Send>;

/// Serves each request with `script(path, nth_request)`, returning (status, Retry-After, body).
fn scripted_server(script: Script) -> (String, Arc<Mutex<Vec<String>>>) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let origin = format!("http://{}", listener.local_addr().unwrap());
    let seen = Arc::new(Mutex::new(Vec::new()));
    let seen_clone = Arc::clone(&seen);
    thread::spawn(move || {
        for stream in listener.incoming() {
            let Ok(mut stream) = stream else { break };
            let mut reader = BufReader::new(stream.try_clone().unwrap());
            let mut line = String::new();
            if reader.read_line(&mut line).unwrap_or(0) == 0 {
                continue;
            }
            let path = line.split_whitespace().nth(1).unwrap_or("").to_string();
            let mut content_len = 0usize;
            loop {
                let mut h = String::new();
                if reader.read_line(&mut h).unwrap_or(0) == 0 || h.trim().is_empty() {
                    break;
                }
                if let Some((k, v)) = h.trim().split_once(':') {
                    if k.eq_ignore_ascii_case("content-length") {
                        content_len = v.trim().parse().unwrap_or(0);
                    }
                }
            }
            let mut buf = vec![0u8; content_len];
            let _ = reader.read_exact(&mut buf);
            let nth = {
                let mut seen = seen_clone.lock().unwrap();
                seen.push(path.clone());
                seen.len()
            };
            let (status, retry_after, body) = script(&path, nth);
            let body = body.to_string();
            let extra = retry_after.map_or(String::new(), |r| format!("Retry-After: {r}\r\n"));
            let resp = format!(
                "HTTP/1.1 {status} X\r\nContent-Type: application/json\r\n{extra}Content-Length: {}\r\nConnection: close\r\n\r\n{body}",
                body.len()
            );
            let _ = stream.write_all(resp.as_bytes());
        }
    });
    (origin, seen)
}

fn env_for(origin: &str, home: &Path) -> BTreeMap<String, String> {
    crate::warm_shared_cloud_client();
    BTreeMap::from([
        ("HOME".to_string(), home.display().to_string()),
        ("PDD_STATE_DIR".to_string(), home.display().to_string()),
        ("PDD_ACCOUNTS_URL".to_string(), origin.to_string()),
        (
            "PDD_TOKEN".to_string(),
            "synthetic-test-credential".to_string(),
        ),
    ])
}

fn busy() -> Value {
    json!({ "error": "store_busy", "retryable": true })
}

fn listed() -> Value {
    json!({ "accounts": [{ "account_id": "acc_1", "label": "cx-1", "provider": "codex", "state": "ready" }], "pending_invites": [] })
}

#[test]
fn get_retries_503_once_then_succeeds_and_cousins_follow_the_rule() {
    let temp = tempdir().unwrap();

    let (origin, seen) = scripted_server(Box::new(|_, nth| {
        if nth == 1 {
            (503, Some("0"), busy())
        } else {
            (200, None, listed())
        }
    }));
    let env = env_for(&origin, temp.path());
    let res = list_cloud_accounts(true, temp.path(), &env, 10_000, None).unwrap();
    assert_eq!(res["accounts"][0]["label"], "cx-1");
    assert_eq!(seen.lock().unwrap().len(), 2);

    let (origin, seen) = scripted_server(Box::new(|_, nth| {
        if nth == 1 {
            (502, None, json!({}))
        } else {
            (200, None, listed())
        }
    }));
    let env = env_for(&origin, temp.path());
    assert!(list_cloud_accounts(false, temp.path(), &env, 10_000, None).is_ok());
    assert_eq!(seen.lock().unwrap().len(), 2);

    let (origin, seen) = scripted_server(Box::new(|_, _| {
        (
            500,
            None,
            json!({ "error": "cloud_account_error", "message": "Cloud account operation failed." }),
        )
    }));
    let env = env_for(&origin, temp.path());
    let err = list_cloud_accounts(false, temp.path(), &env, 10_000, None).unwrap_err();
    assert_eq!(err.status(), 500);
    assert_eq!(
        seen.lock().unwrap().len(),
        1,
        "an unknown 500 is not retried"
    );

    let (origin, seen) = scripted_server(Box::new(|_, _| (503, Some("0"), busy())));
    let env = env_for(&origin, temp.path());
    let err = list_cloud_accounts(false, temp.path(), &env, 10_000, None).unwrap_err();
    assert_eq!(err.status(), 503);
    assert_eq!(seen.lock().unwrap().len(), 2, "at most one retry");

    let (origin, seen) = scripted_server(Box::new(|_, _| (503, Some("0"), busy())));
    let env = env_for(&origin, temp.path());
    let body = json!({ "provider": "codex" });
    let err = cloud_accounts_request(
        "POST",
        "/v1/accounts",
        &CloudRequestOptions {
            body: Some(&body),
            cwd: temp.path(),
            env: &env,
            timeout_ms: 10_000,
            max_retries: None,
            deadline_ms: None,
        },
    )
    .unwrap_err();
    assert_eq!(err.status(), 503);
    assert_eq!(seen.lock().unwrap().len(), 1, "enroll is not idempotent");

    let post = |origin: &str, path: &str| {
        let env = env_for(origin, temp.path());
        let body = json!({ "provider": "codex" });
        cloud_accounts_request(
            "POST",
            path,
            &CloudRequestOptions {
                body: Some(&body),
                cwd: temp.path(),
                env: &env,
                timeout_ms: 10_000,
                max_retries: None,
                deadline_ms: None,
            },
        )
    };
    let (origin, seen) = scripted_server(Box::new(|_, nth| {
        if nth == 1 {
            (503, Some("0"), busy())
        } else {
            (
                200,
                None,
                json!({ "state": "all_cooling", "wake_at": null, "lease": null }),
            )
        }
    }));
    assert_eq!(
        post(&origin, "/v1/accounts/lease").unwrap()["state"],
        "all_cooling"
    );
    assert_eq!(
        seen.lock().unwrap().len(),
        2,
        "a busy lease issued nothing, so it retries"
    );

    let (origin, seen) = scripted_server(Box::new(|_, _| (502, None, json!({}))));
    assert_eq!(
        post(&origin, "/v1/accounts/lease").unwrap_err().status(),
        502
    );
    assert_eq!(
        seen.lock().unwrap().len(),
        1,
        "a 502 may come after the server issued a lease"
    );

    let (origin, seen) = scripted_server(Box::new(|_, _| (503, Some("1"), busy())));
    let env = env_for(&origin, temp.path());
    assert!(list_cloud_accounts(false, temp.path(), &env, 500, None).is_err());
    assert_eq!(
        seen.lock().unwrap().len(),
        1,
        "a 1 s wait does not fit in a 500 ms budget"
    );
}

fn run_list(env: &BTreeMap<String, String>, cwd: &Path, json_out: bool) -> (i32, String) {
    let mut options = BTreeMap::new();
    if json_out {
        options.insert("--json".to_string(), AccountsOptionValue::Flag(true));
    }
    let res = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.list",
        operands: &[],
        options: &options,
        cwd,
        env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    (res.exit_code(), res.message().to_string())
}

#[test]
fn accounts_list_falls_back_to_saved_list_when_refresh_keeps_failing() {
    let temp = tempdir().unwrap();
    let (origin, seen) = scripted_server(Box::new(|path, _| {
        if path.contains("refresh=true") {
            (503, Some("0"), busy())
        } else {
            (200, None, listed())
        }
    }));
    let env = env_for(&origin, temp.path());
    let (exit, out) = run_list(&env, temp.path(), false);
    assert_eq!(exit, 0);
    assert!(out.contains("cx-1"));
    assert!(out.ends_with(STALE_LIST_NOTE));
    assert_eq!(
        *seen.lock().unwrap(),
        vec![
            "/v1/accounts?refresh=true",
            "/v1/accounts?refresh=true",
            "/v1/accounts"
        ]
    );

    let (origin, _) = scripted_server(Box::new(|path, _| {
        if path.contains("refresh=true") {
            (500, None, busy())
        } else {
            (200, None, listed())
        }
    }));
    let env = env_for(&origin, temp.path());
    let (exit, out) = run_list(&env, temp.path(), true);
    assert_eq!(exit, 0);
    assert!(!out.contains(STALE_LIST_NOTE), "the note goes to stderr");
    let parsed: Value = serde_json::from_str(&out).expect("stdout stays plain JSON");
    assert_eq!(parsed["accounts"][0]["label"], "cx-1");
    // JSON readers see the fallback without reading stderr.
    assert_eq!(parsed["list_source"], "saved");

    let (origin, seen) = scripted_server(Box::new(|_, _| {
        (401, None, json!({ "error": "unauthorized" }))
    }));
    let env = env_for(&origin, temp.path());
    let (exit, _) = run_list(&env, temp.path(), false);
    assert_ne!(exit, 0);
    assert_eq!(
        seen.lock().unwrap().len(),
        1,
        "a 401 is not a short server problem"
    );

    // An HTTP reply whose body code is "timeout" is not a transport timeout.
    let (origin, seen) =
        scripted_server(Box::new(|_, _| (400, None, json!({ "error": "timeout" }))));
    let env = env_for(&origin, temp.path());
    let (exit, _) = run_list(&env, temp.path(), false);
    assert_ne!(exit, 0);
    assert_eq!(
        seen.lock().unwrap().len(),
        1,
        "a 400 is not retried and does not fall back"
    );
}

#[test]
fn authenticated_cloud_requests_stop_at_a_redirect() {
    let home = tempdir().unwrap();
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let origin = format!("http://{}", listener.local_addr().unwrap());
    let server = thread::spawn(move || {
        let (mut connection, _) = listener.accept().unwrap();
        let mut request = BufReader::new(connection.try_clone().unwrap());
        let mut headers = String::new();
        loop {
            let mut line = String::new();
            request.read_line(&mut line).unwrap();
            if line == "\r\n" || line.is_empty() {
                break;
            }
            headers.push_str(&line);
        }
        assert!(headers.starts_with("GET /v1/accounts "));
        assert!(headers
            .to_ascii_lowercase()
            .contains("authorization: bearer "));
        let body = r#"{"code":"reauth_required","account_id":"fixture-unrelated"}"#;
        write!(connection,
            "HTTP/1.1 302 Found\r\nLocation: /other\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
            body.len(),
        ).unwrap();
        listener
    });

    let error = cloud_accounts_request(
        "GET",
        "/v1/accounts",
        &CloudRequestOptions {
            cwd: home.path(),
            env: &env_for(&origin, home.path()),
            body: None,
            timeout_ms: 5_000,
            max_retries: Some(1),
            deadline_ms: None,
        },
    )
    .unwrap_err();
    assert_eq!(error.status(), 302);
    assert_eq!(error.code(), "http_error");
    let listener = server.join().unwrap();
    listener.set_nonblocking(true).unwrap();
    assert_eq!(
        listener.accept().unwrap_err().kind(),
        std::io::ErrorKind::WouldBlock
    );
}

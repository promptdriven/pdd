//! Integration tests for Cloud Accounts HTTP gzip compression, transparent
//! `gzip`/`x-gzip`/plain decoding, and strict 4 MiB decoded response cap
//! (`prompts/cli/login-pool.prompt.md`, `user_stories/cloud-accounts-gzip.md`).

use flate2::write::GzEncoder;
use flate2::Compression;
use pdd_accounts::cloud::client::{
    cloud_accounts_request, get_cloud_account, heartbeat_cloud_lease, list_cloud_accounts,
    release_cloud_lease, CloudRequestOptions, MAX_CLOUD_RESPONSE_BYTES,
};
use pdd_infra::redact::redact_secrets;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpListener;
use std::path::Path;
use std::sync::{Arc, Mutex};
use std::thread;
use tempfile::tempdir;

#[derive(Debug, Clone)]
struct RecordedRequest {
    method: String,
    path: String,
    headers: BTreeMap<String, String>,
}

struct RawReply {
    status: u16,
    content_encoding: Option<&'static str>,
    extra_headers: Vec<(&'static str, &'static str)>,
    body: Vec<u8>,
}

fn gzip_bytes(raw: &[u8]) -> Vec<u8> {
    let mut encoder = GzEncoder::new(Vec::new(), Compression::default());
    encoder.write_all(raw).unwrap();
    encoder.finish().unwrap()
}

type RawHandler = Box<dyn Fn(&RecordedRequest, usize) -> RawReply + Send>;

fn raw_http_server(handler: RawHandler) -> (String, Arc<Mutex<Vec<RecordedRequest>>>) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let origin = format!("http://{}", listener.local_addr().unwrap());
    let seen = Arc::new(Mutex::new(Vec::new()));
    let seen_clone = Arc::clone(&seen);
    thread::spawn(move || {
        for stream in listener.incoming() {
            let Ok(mut stream) = stream else { break };
            let mut reader = BufReader::new(stream.try_clone().unwrap());
            let mut request_line = String::new();
            if reader.read_line(&mut request_line).unwrap_or(0) == 0 {
                continue;
            }
            let mut parts = request_line.split_whitespace();
            let method = parts.next().unwrap_or("").to_string();
            let path = parts.next().unwrap_or("").to_string();
            let mut headers = BTreeMap::new();
            let mut content_len = 0usize;
            loop {
                let mut line = String::new();
                if reader.read_line(&mut line).unwrap_or(0) == 0 || line.trim().is_empty() {
                    break;
                }
                if let Some((k, v)) = line.trim().split_once(':') {
                    let key = k.trim().to_ascii_lowercase();
                    let val = v.trim().to_string();
                    if key == "content-length" {
                        content_len = val.parse().unwrap_or(0);
                    }
                    headers.insert(key, val);
                }
            }
            let mut body_buf = vec![0u8; content_len];
            let _ = reader.read_exact(&mut body_buf);
            let rec = RecordedRequest {
                method,
                path,
                headers,
            };
            let nth = {
                let mut lock = seen_clone.lock().unwrap();
                lock.push(rec.clone());
                lock.len()
            };
            let reply = handler(&rec, nth);
            let mut head = format!(
                "HTTP/1.1 {} OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n",
                reply.status,
                reply.body.len()
            );
            if let Some(enc) = reply.content_encoding {
                head.push_str(&format!("Content-Encoding: {enc}\r\n"));
            }
            for (k, v) in reply.extra_headers {
                head.push_str(&format!("{k}: {v}\r\n"));
            }
            head.push_str("\r\n");
            let _ = stream.write_all(head.as_bytes());
            let _ = stream.write_all(&reply.body);
            let _ = stream.flush();
        }
    });
    (origin, seen)
}

fn env_for(origin: &str, home: &Path) -> BTreeMap<String, String> {
    BTreeMap::from([
        ("HOME".to_string(), home.display().to_string()),
        ("PDD_STATE_DIR".to_string(), home.display().to_string()),
        ("PDD_ACCOUNTS_URL".to_string(), origin.to_string()),
        ("PDD_MACHINE_ID".to_string(), "test-box".to_string()),
        (
            "PDD_TOKEN".to_string(),
            "synthetic-gzip-test-credential".to_string(),
        ),
    ])
}

fn assert_advertises_gzip(req: &RecordedRequest) {
    let ae = req
        .headers
        .get("accept-encoding")
        .map(String::as_str)
        .unwrap_or("");
    assert!(
        ae.to_ascii_lowercase().contains("gzip"),
        "expected Accept-Encoding containing gzip on {} {}, got {:?}",
        req.method,
        req.path,
        req.headers
    );
    assert_eq!(
        req.headers.get("x-pdd-machine-id").map(String::as_str),
        Some("test-box")
    );
    assert!(req
        .headers
        .get("authorization")
        .is_some_and(|v| v.starts_with("Bearer ")));
}

#[test]
fn list_advertises_and_decodes_gzip_and_plain_identity_fallback() {
    let temp = tempdir().unwrap();
    let payload = json!({
        "accounts": (0..120).map(|i| json!({
            "account_id": format!("acc_{i}"),
            "label": format!("seat-{i}"),
            "provider": "codex",
            "state": "ready",
            "note": "padding-text-to-verify-substantial-gzip-shrinkage-across-accounts"
        })).collect::<Vec<_>>(),
        "pending_invites": []
    });
    let raw = serde_json::to_vec(&payload).unwrap();
    let gz = gzip_bytes(&raw);
    assert!(
        gz.len() * 4 < raw.len(),
        "expected test payload to compress well"
    );

    let gz_clone = gz.clone();
    let (origin, seen) = raw_http_server(Box::new(move |_, _| RawReply {
        status: 200,
        content_encoding: Some("gzip"),
        extra_headers: vec![],
        body: gz_clone.clone(),
    }));
    let env = env_for(&origin, temp.path());
    let res = list_cloud_accounts(false, temp.path(), &env, 10_000, None).unwrap();
    assert_eq!(res["accounts"].as_array().unwrap().len(), 120);
    assert_eq!(res["accounts"][0]["label"], "seat-0");
    {
        let reqs = seen.lock().unwrap();
        assert_eq!(reqs.len(), 1);
        assert_advertises_gzip(&reqs[0]);
    }

    // Plain identity fallback still advertises Accept-Encoding: gzip and decodes JSON.
    let plain = serde_json::to_vec(&json!({
        "accounts": [{"account_id": "acc_plain", "label": "plain-seat", "provider": "claude", "state": "ready"}],
        "pending_invites": []
    }))
    .unwrap();
    let (origin_id, seen_id) = raw_http_server(Box::new(move |_, nth| RawReply {
        status: 200,
        content_encoding: if nth == 1 { Some("identity") } else { None },
        extra_headers: vec![],
        body: plain.clone(),
    }));
    let env_id = env_for(&origin_id, temp.path());
    for _ in 0..2 {
        let res = list_cloud_accounts(false, temp.path(), &env_id, 10_000, None).unwrap();
        assert_eq!(res["accounts"][0]["label"], "plain-seat");
    }
    let reqs = seen_id.lock().unwrap();
    assert_eq!(reqs.len(), 2);
    for req in reqs.iter() {
        assert_advertises_gzip(req);
    }
}

#[test]
fn lease_lifecycle_and_status_advertise_gzip_decode_gzip_and_x_gzip_and_register_secrets() {
    let temp = tempdir().unwrap();
    let secret_grant = "synthetic-gzip-registered-lease-token-99887766";
    let lease_json = serde_json::to_vec(&json!({
        "state": "leased",
        "account": { "account_id": "acc-1", "label": "cl-1", "provider": "claude" },
        "lease": {
            "lease_id": "ls-9",
            "claude_oauth_token": secret_grant,
            "gateway_bearer_token": secret_grant
        }
    }))
    .unwrap();
    let hb_json = serde_json::to_vec(&json!({ "ok": true, "lease_id": "ls-9" })).unwrap();
    let rel_json = serde_json::to_vec(&json!({ "released": true })).unwrap();
    let acc_json = serde_json::to_vec(&json!({
        "account": { "account_id": "acc-1", "label": "cl-1", "provider": "claude", "state": "ready" }
    }))
    .unwrap();

    let (origin, seen) = raw_http_server(Box::new(move |req, _| match req.path.as_str() {
        "/v1/accounts/lease" => RawReply {
            status: 200,
            content_encoding: Some("gzip"),
            extra_headers: vec![],
            body: gzip_bytes(&lease_json),
        },
        "/v1/accounts/leases/ls-9/heartbeat" => RawReply {
            status: 200,
            content_encoding: Some("x-gzip"),
            extra_headers: vec![],
            body: gzip_bytes(&hb_json),
        },
        "/v1/accounts/leases/ls-9/release" => RawReply {
            status: 200,
            content_encoding: Some("GZIP"),
            extra_headers: vec![],
            body: gzip_bytes(&rel_json),
        },
        "/v1/accounts/acc-1" => RawReply {
            status: 200,
            content_encoding: Some("x-gzip"),
            extra_headers: vec![],
            body: gzip_bytes(&acc_json),
        },
        other => panic!("unexpected path: {other}"),
    }));
    let env = env_for(&origin, temp.path());

    let lease_body = json!({ "provider": "claude" });
    let leased = cloud_accounts_request(
        "POST",
        "/v1/accounts/lease",
        &CloudRequestOptions {
            body: Some(&lease_body),
            cwd: temp.path(),
            env: &env,
            timeout_ms: 10_000,
            max_retries: None,
            deadline_ms: None,
        },
    )
    .unwrap();
    assert_eq!(leased["lease"]["lease_id"], "ls-9");
    assert!(
        !redact_secrets(&format!("leaked {secret_grant}"), &[]).contains(secret_grant),
        "leased token must be registered with secret redaction after gzip decode"
    );

    let hb = heartbeat_cloud_lease("ls-9", temp.path(), &env, 10_000)
        .unwrap()
        .unwrap();
    assert_eq!(hb["ok"], Value::Bool(true));

    let rel = release_cloud_lease("ls-9", temp.path(), &env, 10_000)
        .unwrap()
        .unwrap();
    assert_eq!(rel["released"], Value::Bool(true));

    let acc = get_cloud_account("acc-1", temp.path(), &env).unwrap();
    assert_eq!(acc["account"]["label"], "cl-1");

    let reqs = seen.lock().unwrap();
    assert_eq!(reqs.len(), 4);
    for req in reqs.iter() {
        assert_advertises_gzip(req);
    }
}

fn exact_size_json(target_bytes: usize, secret_marker: Option<&str>) -> Vec<u8> {
    let prefix = match secret_marker {
        Some(secret) => {
            format!(r#"{{"accounts":[],"lease":{{"gateway_bearer_token":"{secret}"}},"pad":""#)
        }
        None => r#"{"accounts":[],"pad":""#.to_string(),
    };
    let suffix = r#""}"#;
    assert!(target_bytes >= prefix.len() + suffix.len());
    let pad_len = target_bytes - prefix.len() - suffix.len();
    let mut out = Vec::with_capacity(target_bytes);
    out.extend_from_slice(prefix.as_bytes());
    out.resize(prefix.len() + pad_len, b'a');
    out.extend_from_slice(suffix.as_bytes());
    assert_eq!(out.len(), target_bytes);
    out
}

#[test]
fn decoded_cap_allows_exact_4_mib_and_rejects_4_mib_plus_1_and_gzip_bomb_without_retry() {
    assert_eq!(MAX_CLOUD_RESPONSE_BYTES, 4_194_304);
    let temp = tempdir().unwrap();

    // 1. Exact 4 MiB decoded gzip succeeds.
    let exact_raw = exact_size_json(MAX_CLOUD_RESPONSE_BYTES, None);
    let exact_gz = gzip_bytes(&exact_raw);
    let (origin_ok, seen_ok) = raw_http_server(Box::new(move |_, _| RawReply {
        status: 200,
        content_encoding: Some("gzip"),
        extra_headers: vec![],
        body: exact_gz.clone(),
    }));
    let env_ok = env_for(&origin_ok, temp.path());
    let res = list_cloud_accounts(false, temp.path(), &env_ok, 10_000, Some(1)).unwrap();
    assert_eq!(res["accounts"], json!([]));
    assert_eq!(seen_ok.lock().unwrap().len(), 1);

    // 2. 4 MiB + 1 decoded gzip fails immediately with response_too_large, 1 call, no secret registered.
    let rejected_secret = "synthetic-oversized-never-register-4194305";
    let over_raw = exact_size_json(MAX_CLOUD_RESPONSE_BYTES + 1, Some(rejected_secret));
    let over_gz = gzip_bytes(&over_raw);
    let (origin_over, seen_over) = raw_http_server(Box::new(move |_, _| RawReply {
        status: 200,
        content_encoding: Some("gzip"),
        extra_headers: vec![],
        body: over_gz.clone(),
    }));
    let env_over = env_for(&origin_over, temp.path());
    let err = list_cloud_accounts(false, temp.path(), &env_over, 10_000, Some(1)).unwrap_err();
    assert_eq!(err.code(), "response_too_large");
    assert_eq!(seen_over.lock().unwrap().len(), 1, "must never retry");
    assert!(
        redact_secrets(rejected_secret, &[]).contains(rejected_secret),
        "secrets from rejected oversized payload must not be registered"
    );

    // 3. Large 20 MiB gzip bomb (tiny on wire) stops immediately at 4 MiB + 1 without retry.
    let bomb_raw = vec![b'0'; 20 * 1024 * 1024];
    let bomb_gz = gzip_bytes(&bomb_raw);
    assert!(bomb_gz.len() < 64 * 1024);
    let (origin_bomb, seen_bomb) = raw_http_server(Box::new(move |_, _| RawReply {
        status: 200,
        content_encoding: Some("gzip"),
        extra_headers: vec![],
        body: bomb_gz.clone(),
    }));
    let env_bomb = env_for(&origin_bomb, temp.path());
    let err = list_cloud_accounts(false, temp.path(), &env_bomb, 10_000, Some(1)).unwrap_err();
    assert_eq!(err.code(), "response_too_large");
    assert_eq!(seen_bomb.lock().unwrap().len(), 1);

    // 4. Plain uncompressed 4 MiB + 1 is also rejected without retry.
    let plain_over = exact_size_json(MAX_CLOUD_RESPONSE_BYTES + 1, None);
    let (origin_plain, seen_plain) = raw_http_server(Box::new(move |_, _| RawReply {
        status: 200,
        content_encoding: None,
        extra_headers: vec![],
        body: plain_over.clone(),
    }));
    let env_plain = env_for(&origin_plain, temp.path());
    let err = list_cloud_accounts(false, temp.path(), &env_plain, 10_000, Some(1)).unwrap_err();
    assert_eq!(err.code(), "response_too_large");
    assert_eq!(seen_plain.lock().unwrap().len(), 1);
}

#[test]
fn corrupt_and_truncated_gzip_fail_immediately_with_decode_error_without_retry() {
    let temp = tempdir().unwrap();

    // 1. Garbage bytes with Content-Encoding: gzip.
    let (origin_bad, seen_bad) = raw_http_server(Box::new(|_, _| RawReply {
        status: 200,
        content_encoding: Some("gzip"),
        extra_headers: vec![],
        body: b"definitely-not-a-valid-gzip-stream".to_vec(),
    }));
    let env_bad = env_for(&origin_bad, temp.path());
    let err = list_cloud_accounts(false, temp.path(), &env_bad, 10_000, Some(1)).unwrap_err();
    assert_eq!(err.code(), "decode_error");
    assert_eq!(seen_bad.lock().unwrap().len(), 1, "must never retry");

    // 2. Truncated valid gzip stream with Content-Encoding: gzip.
    let full_gz = gzip_bytes(br#"{"accounts":[{"account_id":"a1","label":"l1"}]}"#);
    let truncated = full_gz[..full_gz.len() - 6].to_vec();
    let (origin_trunc, seen_trunc) = raw_http_server(Box::new(move |_, _| RawReply {
        status: 200,
        content_encoding: Some("gzip"),
        extra_headers: vec![],
        body: truncated.clone(),
    }));
    let env_trunc = env_for(&origin_trunc, temp.path());
    let err = list_cloud_accounts(false, temp.path(), &env_trunc, 10_000, Some(1)).unwrap_err();
    assert_eq!(err.code(), "decode_error");
    assert_eq!(seen_trunc.lock().unwrap().len(), 1);

    // 3. Corrupt x-gzip stream.
    let (origin_xgz, seen_xgz) = raw_http_server(Box::new(|_, _| RawReply {
        status: 200,
        content_encoding: Some("x-gzip"),
        extra_headers: vec![],
        body: b"corrupt-x-gzip-bytes".to_vec(),
    }));
    let env_xgz = env_for(&origin_xgz, temp.path());
    let err = list_cloud_accounts(false, temp.path(), &env_xgz, 10_000, Some(1)).unwrap_err();
    assert_eq!(err.code(), "decode_error");
    assert_eq!(seen_xgz.lock().unwrap().len(), 1);
}

use rustls::pki_types::pem::PemObject;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;
use tempfile::tempdir;

const LEASE_ID: &str = "lse_4113_passthrough";
const GATEWAY_GRANT: &str = "pddg_fake_4113_gateway_grant";
const PLACEHOLDER: &str = "pdd-agy-placeholder";

#[derive(Clone, Debug)]
struct RecordedRequest {
    method: String,
    path: String,
    headers: BTreeMap<String, String>,
    body: String,
}

#[derive(Default)]
struct GatewayState {
    leases: usize,
    releases: usize,
    gateway_requests: Vec<RecordedRequest>,
    gateway_url_override: Option<String>,
}

struct FakeCloudGateway {
    origin: String,
    state: Arc<Mutex<GatewayState>>,
}

impl FakeCloudGateway {
    fn start() -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let origin = format!("http://{}", listener.local_addr().unwrap());
        let state = Arc::new(Mutex::new(GatewayState::default()));
        let thread_origin = origin.clone();
        let thread_state = state.clone();
        thread::spawn(move || {
            for stream in listener.incoming().flatten() {
                let origin = thread_origin.clone();
                let state = thread_state.clone();
                thread::spawn(move || handle_gateway(stream, &origin, &state));
            }
        });
        Self { origin, state }
    }
}

struct FakeDirectUpstream {
    origin: String,
    requests: Arc<Mutex<Vec<RecordedRequest>>>,
}

impl FakeDirectUpstream {
    fn start() -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let origin = format!("http://{}", listener.local_addr().unwrap());
        let requests = Arc::new(Mutex::new(Vec::new()));
        let thread_requests = requests.clone();
        thread::spawn(move || {
            for stream in listener.incoming().flatten() {
                let requests = thread_requests.clone();
                thread::spawn(move || handle_direct_upstream(stream, &requests));
            }
        });
        Self { origin, requests }
    }
}

fn read_http_request(socket: &TcpStream) -> Option<RecordedRequest> {
    socket
        .set_read_timeout(Some(Duration::from_secs(5)))
        .unwrap();
    let mut reader = BufReader::new(socket.try_clone().unwrap());
    let mut line = String::new();
    if reader.read_line(&mut line).unwrap_or(0) == 0 {
        return None;
    }
    let mut parts = line.split_whitespace();
    let method = parts.next()?.to_string();
    let path = parts.next()?.to_string();
    let mut headers = BTreeMap::new();
    loop {
        line.clear();
        let count = reader.read_line(&mut line).unwrap_or(0);
        if count == 0 || line == "\r\n" {
            break;
        }
        if let Some((name, value)) = line.split_once(':') {
            headers.insert(name.to_ascii_lowercase(), value.trim().to_string());
        }
    }
    let body = if headers
        .get("transfer-encoding")
        .is_some_and(|value| value.to_ascii_lowercase().contains("chunked"))
    {
        let mut decoded = Vec::new();
        loop {
            line.clear();
            if reader.read_line(&mut line).unwrap_or(0) == 0 {
                break;
            }
            let size_hex = line.trim().split(';').next().unwrap_or("0");
            let size = usize::from_str_radix(size_hex, 16).unwrap_or(0);
            if size == 0 {
                let mut trailing = String::new();
                let _ = reader.read_line(&mut trailing);
                break;
            }
            let mut chunk = vec![0u8; size];
            reader.read_exact(&mut chunk).ok()?;
            decoded.extend_from_slice(&chunk);
            let mut crlf = [0u8; 2];
            reader.read_exact(&mut crlf).ok()?;
        }
        decoded
    } else {
        let len = headers
            .get("content-length")
            .and_then(|value| value.parse::<usize>().ok())
            .unwrap_or(0);
        let mut buf = vec![0u8; len];
        if len > 0 {
            reader.read_exact(&mut buf).ok()?;
        }
        buf
    };
    Some(RecordedRequest {
        method,
        path,
        headers,
        body: String::from_utf8_lossy(&body).into_owned(),
    })
}

fn write_json_response(mut socket: TcpStream, status: u16, body: Value) {
    let payload = body.to_string();
    let _ = write!(
        socket,
        "HTTP/1.1 {status} fixture\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
        payload.len(),
        payload
    );
}

fn handle_gateway(socket: TcpStream, origin: &str, state: &Mutex<GatewayState>) {
    let Some(req) = read_http_request(&socket) else {
        return;
    };
    if req.path == "/v1/accounts/lease" {
        let gateway_url = {
            let mut gw = state.lock().unwrap();
            gw.leases += 1;
            gw.gateway_url_override
                .clone()
                .unwrap_or_else(|| format!("{origin}/v1/agy-gateway/{LEASE_ID}"))
        };
        write_json_response(
            socket,
            200,
            json!({
                "state": "leased",
                "account": {
                    "account_id": "acc_4113",
                    "provider": "agy",
                    "label": "pool-4113",
                    "state": "ready",
                },
                "lease": {
                    "lease_id": LEASE_ID,
                    "gateway_bearer_token": GATEWAY_GRANT,
                    "delivery_mode": "gateway_grant",
                    "agy_gateway_url": gateway_url,
                    "expires_at": "2099-01-01T00:00:00Z",
                }
            }),
        );
    } else if req.path.ends_with("/release") {
        state.lock().unwrap().releases += 1;
        write_json_response(socket, 200, json!({"revoked": true}));
    } else if req.path.ends_with("/heartbeat") {
        write_json_response(
            socket,
            200,
            json!({"lease_id": LEASE_ID, "expires_at": "2099-01-01T00:00:00Z"}),
        );
    } else if req.path.starts_with("/v1/agy-gateway/") {
        let path = req.path.clone();
        state.lock().unwrap().gateway_requests.push(req);
        write_json_response(
            socket,
            200,
            json!({
                "source": "pdd-cloud-gateway",
                "forwarded_path": path,
            }),
        );
    } else {
        write_json_response(
            socket,
            200,
            json!({
                "accounts": [{
                    "account_id": "acc_4113",
                    "provider": "agy",
                    "label": "pool-4113",
                    "state": "ready",
                    "is_owner": true,
                }]
            }),
        );
    }
}

fn handle_direct_upstream(socket: TcpStream, requests: &Mutex<Vec<RecordedRequest>>) {
    let Some(req) = read_http_request(&socket) else {
        return;
    };
    let path = req.path.clone();
    requests.lock().unwrap().push(req);
    if path == "/oauth2.googleapis.com/token" {
        write_json_response(
            socket,
            200,
            json!({
                "source": "direct-oauth-upstream",
                "access_token": "real-upstream-access-token",
                "token_type": "Bearer",
                "expires_in": 3599,
            }),
        );
    } else if path.starts_with("/oauth2.googleapis.com/tokeninfo") {
        write_json_response(
            socket,
            200,
            json!({
                "source": "direct-oauth-upstream",
                "endpoint": "tokeninfo",
                "path": path,
            }),
        );
    } else if path == "/oauth2.googleapis.com/revoke" {
        write_json_response(
            socket,
            200,
            json!({
                "source": "direct-oauth-upstream",
                "revoked": true,
            }),
        );
    } else if path == "/www.googleapis.com/status/401" {
        write_json_response(
            socket,
            401,
            json!({
                "source": "direct-www-upstream",
                "error": "third_party_unauthorized",
            }),
        );
    } else if path.starts_with("/www.googleapis.com/") {
        write_json_response(
            socket,
            200,
            json!({
                "source": "direct-www-upstream",
                "path": path,
            }),
        );
    } else {
        write_json_response(socket, 404, json!({"error": "unexpected_path"}));
    }
}

fn write_fake_agy(dir: &Path, name: &str, script: &str) -> PathBuf {
    let path = dir.join(name);
    fs::write(&path, format!("#!/bin/sh\nset -eu\n{script}\n")).unwrap();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o700)).unwrap();
    path
}

fn base_env(dir: &Path, cloud: &FakeCloudGateway) -> BTreeMap<String, String> {
    let home = dir.join("home");
    fs::create_dir_all(&home).unwrap();
    BTreeMap::from([
        ("HOME".into(), home.to_string_lossy().into_owned()),
        (
            "PDD_STATE_DIR".into(),
            dir.join("state").to_string_lossy().into_owned(),
        ),
        ("PDD_ACCOUNTS_URL".into(), cloud.origin.clone()),
        ("PDD_TOKEN".into(), "fake-pdd-session".into()),
        ("PATH".into(), "/usr/bin:/bin".into()),
    ])
}

fn proxy_client() -> reqwest::blocking::Client {
    let proxy = std::env::var("HTTPS_PROXY").unwrap();
    let ca = fs::read(std::env::var_os("AGY_CA_CERT").unwrap()).unwrap();
    reqwest::blocking::Client::builder()
        .proxy(reqwest::Proxy::https(proxy).unwrap())
        .add_root_certificate(reqwest::Certificate::from_pem(&ca).unwrap())
        .timeout(Duration::from_secs(8))
        .build()
        .unwrap()
}

#[test]
fn oauth2_and_www_passthrough_preserves_third_party_traffic_and_isolates_gateway_grant() {
    let tmp = tempdir().unwrap();
    let cloud = FakeCloudGateway::start();
    let upstream = FakeDirectUpstream::start();
    let env = base_env(tmp.path(), &cloud);
    let fixture = write_fake_agy(
        tmp.path(),
        "agy-passthrough-fixture",
        r#"exec "$AGY_TEST_EXE" --exact agy_proxy_oauth_passthrough_4113::oauth2_and_www_passthrough_child --nocapture"#,
    );

    let output = Command::new(env!("CARGO_BIN_EXE_pdd-agy"))
        .env_clear()
        .envs(&env)
        .env("PDD_AGY_BIN", &fixture)
        .env("PDD_AGY_DIRECT_UPSTREAM_URL", &upstream.origin)
        .env("AGY_TEST_EXE", std::env::current_exe().unwrap())
        .env("AGY_4113_CHILD", "1")
        .env("AGY_4113_STATE_DIR", &env["PDD_STATE_DIR"])
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "child probe failed with status {:?}: {}",
        output.status.code(),
        String::from_utf8_lossy(&output.stderr)
    );

    // Verify gateway received ONLY Antigravity requests (cloudcode-pa, daily-cloudcode-pa,
    // and www.googleapis.com with exact placeholder bearer auth).
    let gw = cloud.state.lock().unwrap();
    assert_eq!(gw.leases, 1);
    assert_eq!(gw.releases, 1);
    let gw_paths: Vec<&str> = gw
        .gateway_requests
        .iter()
        .map(|r| r.path.as_str())
        .collect();
    assert_eq!(
        gw_paths,
        vec![
            format!("/v1/agy-gateway/{LEASE_ID}/www.googleapis.com/oauth2/v2/userinfo"),
            format!("/v1/agy-gateway/{LEASE_ID}/www.googleapis.com/oauth2/v2/userinfo?alt=json"),
            format!("/v1/agy-gateway/{LEASE_ID}/cloudcode-pa.googleapis.com/v1internal:loadCodeAssist"),
            format!("/v1/agy-gateway/{LEASE_ID}/daily-cloudcode-pa.googleapis.com/v1internal:generateContent"),
        ]
    );
    for req in &gw.gateway_requests {
        assert_eq!(
            req.headers.get("authorization").map(String::as_str),
            Some(format!("Bearer {GATEWAY_GRANT}").as_str())
        );
        assert!(!req.headers.contains_key("proxy-authorization"));
    }

    // Verify direct upstream received all non-placeholder oauth2.googleapis.com and www.googleapis.com
    // requests with caller credentials intact and ZERO gateway grant leakage.
    let direct = upstream.requests.lock().unwrap();
    let direct_paths: Vec<(&str, &str)> = direct
        .iter()
        .map(|r| (r.method.as_str(), r.path.as_str()))
        .collect();
    assert_eq!(
        direct_paths,
        vec![
            ("POST", "/oauth2.googleapis.com/token"),
            ("POST", "/oauth2.googleapis.com/token"),
            ("POST", "/oauth2.googleapis.com/token"),
            ("POST", "/oauth2.googleapis.com/token"),
            ("POST", "/oauth2.googleapis.com/token"),
            (
                "GET",
                "/oauth2.googleapis.com/tokeninfo?access_token=third-party-check"
            ),
            ("POST", "/oauth2.googleapis.com/revoke"),
            ("GET", "/www.googleapis.com/drive/v3/about?fields=user"),
            ("GET", "/www.googleapis.com/discovery/v1/apis"),
            ("GET", "/www.googleapis.com/status/401"),
        ]
    );
    for req in direct.iter() {
        assert!(
            !req.headers.values().any(|v| v.contains(GATEWAY_GRANT)),
            "gateway grant leaked to direct upstream headers"
        );
        assert!(
            !req.body.contains(GATEWAY_GRANT),
            "gateway grant leaked to direct upstream body"
        );
        assert!(
            !req.headers.contains_key("proxy-authorization"),
            "proxy credentials leaked to direct upstream"
        );
    }
    assert!(direct[0]
        .body
        .contains("refresh_token=1%2F%2Freal-gcloud-refresh"));
    assert!(direct[1].body.contains("scope=pdd-agy-placeholder"));
    assert!(direct[2]
        .body
        .contains("\"refresh_token\":\"1//real-json-refresh\""));
    assert_eq!(
        direct[3].body,
        r#"{"refresh_token":"real-tok","refresh_token":"pdd-agy-placeholder"}"#
    );
    assert_eq!(
        direct[4].body,
        r#"{"refresh_token":"pdd-agy-placeholder","refresh_token":"pdd-agy-placeholder"}"#
    );
    assert_eq!(
        direct[7].headers.get("authorization").map(String::as_str),
        Some("Bearer real-third-party-oauth-cred")
    );
    assert!(!direct[8].headers.contains_key("authorization"));
}

#[test]
fn oauth2_and_www_passthrough_child() {
    if std::env::var_os("AGY_4113_CHILD").is_none() {
        return;
    }
    // PDD_AGY_DIRECT_UPSTREAM_URL must be stripped from the child environment.
    assert!(std::env::var_os("PDD_AGY_DIRECT_UPSTREAM_URL").is_none());

    // Ephemeral session CA must carry distinct CA identity so OpenSSL/curl/gcloud clients
    // explicitly trusting AGY_CA_CERT do not mistake the leaf cert for self-signed.
    let ca_pem = fs::read(std::env::var_os("AGY_CA_CERT").unwrap()).unwrap();
    let ca_der = rustls::pki_types::CertificateDer::from_pem_slice(&ca_pem).unwrap();
    assert!(
        ca_der
            .as_ref()
            .windows(b"pdd-agy session CA".len())
            .any(|w| w == b"pdd-agy session CA"),
        "ephemeral CA cert must carry distinct CA common name"
    );

    let client = proxy_client();

    // 1. Antigravity placeholder POST /token (form-encoded) -> local stub, never hits upstream.
    let form_stub: Value = client
        .post("https://oauth2.googleapis.com/token")
        .header("content-type", "application/x-www-form-urlencoded")
        .body(format!(
            "grant_type=refresh_token&refresh_token={PLACEHOLDER}"
        ))
        .send()
        .unwrap()
        .json()
        .unwrap();
    assert_eq!(form_stub["access_token"], PLACEHOLDER);
    assert_eq!(form_stub["token_type"], "Bearer");
    assert!(form_stub.get("source").is_none());

    // 2. Antigravity placeholder POST /token (JSON) -> local stub, never hits upstream.
    let json_stub: Value = client
        .post("https://oauth2.googleapis.com/token")
        .header("content-type", "application/json")
        .body(json!({"grant_type": "refresh_token", "refresh_token": PLACEHOLDER}).to_string())
        .send()
        .unwrap()
        .json()
        .unwrap();
    assert_eq!(json_stub["access_token"], PLACEHOLDER);
    assert!(json_stub.get("source").is_none());

    // 3. Third-party gcloud/SDK POST /token (form-encoded real refresh_token) -> direct upstream.
    let real_form: Value = client
        .post("https://oauth2.googleapis.com/token")
        .header("content-type", "application/x-www-form-urlencoded")
        .body("grant_type=refresh_token&refresh_token=1%2F%2Freal-gcloud-refresh&client_id=gcloud")
        .send()
        .unwrap()
        .json()
        .unwrap();
    assert_eq!(real_form["source"], "direct-oauth-upstream");
    assert_eq!(real_form["access_token"], "real-upstream-access-token");

    // 4. Third-party POST /token where scope happens to contain placeholder text -> still upstream!
    let scope_collision: Value = client
        .post("https://oauth2.googleapis.com/token")
        .header("content-type", "application/x-www-form-urlencoded")
        .body(format!(
            "grant_type=refresh_token&refresh_token=1%2F%2Freal-other&scope={PLACEHOLDER}"
        ))
        .send()
        .unwrap()
        .json()
        .unwrap();
    assert_eq!(scope_collision["source"], "direct-oauth-upstream");

    // 5. Third-party JSON POST /token -> direct upstream.
    let real_json: Value = client
        .post("https://oauth2.googleapis.com/token")
        .header("content-type", "application/json")
        .body(
            json!({"grant_type": "refresh_token", "refresh_token": "1//real-json-refresh"})
                .to_string(),
        )
        .send()
        .unwrap()
        .json()
        .unwrap();
    assert_eq!(real_json["source"], "direct-oauth-upstream");

    // 5b. Duplicate JSON refresh_token keys (real + placeholder, and duplicate placeholder)
    // must fail closed and forward directly upstream rather than returning the local stub.
    let dup_mixed_json: Value = client
        .post("https://oauth2.googleapis.com/token")
        .header("content-type", "application/json")
        .body(r#"{"refresh_token":"real-tok","refresh_token":"pdd-agy-placeholder"}"#)
        .send()
        .unwrap()
        .json()
        .unwrap();
    assert_eq!(dup_mixed_json["source"], "direct-oauth-upstream");

    let dup_placeholder_json: Value = client
        .post("https://oauth2.googleapis.com/token")
        .header("content-type", "application/json")
        .body(r#"{"refresh_token":"pdd-agy-placeholder","refresh_token":"pdd-agy-placeholder"}"#)
        .send()
        .unwrap()
        .json()
        .unwrap();
    assert_eq!(dup_placeholder_json["source"], "direct-oauth-upstream");

    // 6. Oversized POST /token (> 64 KiB) -> 413 Payload Too Large locally.
    let oversized = client
        .post("https://oauth2.googleapis.com/token")
        .header("content-type", "application/x-www-form-urlencoded")
        .body("x".repeat(70 * 1024))
        .send()
        .unwrap();
    assert_eq!(oversized.status().as_u16(), 413);

    // 7. Third-party GET /tokeninfo -> direct upstream (NOT 403!).
    let tokeninfo_resp = client
        .get("https://oauth2.googleapis.com/tokeninfo?access_token=third-party-check")
        .send()
        .unwrap();
    assert_eq!(tokeninfo_resp.status().as_u16(), 200);
    let tokeninfo: Value = tokeninfo_resp.json().unwrap();
    assert_eq!(tokeninfo["source"], "direct-oauth-upstream");
    assert_eq!(tokeninfo["endpoint"], "tokeninfo");

    // 8. Third-party POST /revoke -> direct upstream (NOT 403!).
    let revoke_resp = client
        .post("https://oauth2.googleapis.com/revoke")
        .header("content-type", "application/x-www-form-urlencoded")
        .body("token=third-party-token")
        .send()
        .unwrap();
    assert_eq!(revoke_resp.status().as_u16(), 200);
    let revoke: Value = revoke_resp.json().unwrap();
    assert_eq!(revoke["source"], "direct-oauth-upstream");
    assert_eq!(revoke["revoked"], true);

    // 9. www.googleapis.com WITH Antigravity placeholder bearer -> PDD Cloud gateway.
    let agy_www: Value = client
        .get("https://www.googleapis.com/oauth2/v2/userinfo")
        .header("authorization", format!("Bearer {PLACEHOLDER}"))
        .send()
        .unwrap()
        .json()
        .unwrap();
    assert_eq!(agy_www["source"], "pdd-cloud-gateway");

    // 10. www.googleapis.com WITH lowercase `bearer` + placeholder -> PDD Cloud gateway.
    let agy_www_lower: Value = client
        .get("https://www.googleapis.com/oauth2/v2/userinfo?alt=json")
        .header("authorization", format!("bearer {PLACEHOLDER}"))
        .send()
        .unwrap()
        .json()
        .unwrap();
    assert_eq!(agy_www_lower["source"], "pdd-cloud-gateway");

    // 11. www.googleapis.com WITH third-party bearer token -> direct upstream, NOT gateway.
    let third_party_www: Value = client
        .get("https://www.googleapis.com/drive/v3/about?fields=user")
        .header("authorization", "Bearer real-third-party-oauth-cred")
        .send()
        .unwrap()
        .json()
        .unwrap();
    assert_eq!(third_party_www["source"], "direct-www-upstream");

    // 12. www.googleapis.com WITHOUT Authorization header -> direct upstream, NOT gateway.
    let unauth_www: Value = client
        .get("https://www.googleapis.com/discovery/v1/apis")
        .send()
        .unwrap()
        .json()
        .unwrap();
    assert_eq!(unauth_www["source"], "direct-www-upstream");

    // 13. Direct upstream 401 on third-party www.googleapis.com must NOT invalidate shared lease.
    let shared_path = PathBuf::from(std::env::var_os("AGY_4113_STATE_DIR").unwrap())
        .join("agy-runtime/shared.json");
    assert!(shared_path.is_file());
    let third_party_401 = client
        .get("https://www.googleapis.com/status/401")
        .header("authorization", "Bearer expired-third-party-cred")
        .send()
        .unwrap();
    assert_eq!(third_party_401.status().as_u16(), 401);
    assert!(
        shared_path.is_file(),
        "third-party direct upstream 401 must not invalidate Antigravity shared lease"
    );

    // 14. cloudcode-pa.googleapis.com and daily-cloudcode-pa.googleapis.com still route via gateway.
    let cloudcode: Value = client
        .post("https://cloudcode-pa.googleapis.com/v1internal:loadCodeAssist")
        .header("authorization", format!("Bearer {PLACEHOLDER}"))
        .send()
        .unwrap()
        .json()
        .unwrap();
    assert_eq!(cloudcode["source"], "pdd-cloud-gateway");

    let daily: Value = client
        .post("https://daily-cloudcode-pa.googleapis.com/v1internal:generateContent")
        .header("authorization", format!("Bearer {PLACEHOLDER}"))
        .send()
        .unwrap()
        .json()
        .unwrap();
    assert_eq!(daily["source"], "pdd-cloud-gateway");
}

#[test]
fn preserves_user_no_proxy_entries_while_stripping_managed_host_bypasses_and_wildcards() {
    let tmp = tempdir().unwrap();
    let cloud = FakeCloudGateway::start();
    let env = base_env(tmp.path(), &cloud);
    let report = tmp.path().join("no-proxy-report.txt");
    let fixture = write_fake_agy(
        tmp.path(),
        "agy-no-proxy-fixture",
        &format!(
            r#"printf 'NO_PROXY=%s\nno_proxy=%s\nNO_PROXY_SET=%s\nno_proxy_set=%s\n' \
  "${{NO_PROXY:-}}" "${{no_proxy:-}}" "${{NO_PROXY+yes}}" "${{no_proxy+yes}}" > "{}" "#,
            report.display()
        ),
    );

    // Case 1: Mix of preserved user bypasses + stripped managed hosts & wildcards.
    let out1 = Command::new(env!("CARGO_BIN_EXE_pdd-agy"))
        .env_clear()
        .envs(&env)
        .env("PDD_AGY_BIN", &fixture)
        .env(
            "NO_PROXY",
            "localhost, 127.0.0.1, .corp.internal, .googleapis.com, storage.googleapis.com, *, daily-cloudcode-pa.googleapis.com:443, oauth2.googleapis.com, .com, 10.0.0.0/8",
        )
        .env(
            "no_proxy",
            "[::1], *.googleapis.com, play.googleapis.com, my-app.us-central1.run.app, .run.app, antigravity-cli-auto-updater-974169037036.us-central1.run.app",
        )
        .output()
        .unwrap();
    assert!(out1.status.success(), "{out1:?}");
    let text1 = fs::read_to_string(&report).unwrap();
    assert!(
        text1.contains(
            "NO_PROXY=localhost,127.0.0.1,.corp.internal,storage.googleapis.com,10.0.0.0/8\n"
        ),
        "unexpected NO_PROXY output: {text1}"
    );
    assert!(
        text1.contains("no_proxy=[::1],my-app.us-central1.run.app\n"),
        "unexpected no_proxy output: {text1}"
    );

    // Case 2: Wildcard-only NO_PROXY is omitted while valid lowercase no_proxy is preserved.
    let out2 = Command::new(env!("CARGO_BIN_EXE_pdd-agy"))
        .env_clear()
        .envs(&env)
        .env("PDD_AGY_BIN", &fixture)
        .env("NO_PROXY", "*")
        .env("no_proxy", "localhost,.internal.local")
        .output()
        .unwrap();
    assert!(out2.status.success(), "{out2:?}");
    let text2 = fs::read_to_string(&report).unwrap();
    assert!(
        text2.contains("NO_PROXY_SET=\n"),
        "wildcard-only NO_PROXY should be removed, got: {text2}"
    );
    assert!(
        text2.contains("no_proxy=localhost,.internal.local\n"),
        "valid no_proxy should be preserved, got: {text2}"
    );

    // Case 3: Neither NO_PROXY nor no_proxy set -> neither injected into child env.
    let out3 = Command::new(env!("CARGO_BIN_EXE_pdd-agy"))
        .env_clear()
        .envs(&env)
        .env("PDD_AGY_BIN", &fixture)
        .output()
        .unwrap();
    assert!(out3.status.success(), "{out3:?}");
    let text3 = fs::read_to_string(&report).unwrap();
    assert!(text3.contains("NO_PROXY_SET=\n"), "{text3}");
    assert!(text3.contains("no_proxy_set=\n"), "{text3}");
}

#[test]
fn rejects_non_loopback_direct_upstream_override_before_acquiring_lease() {
    let tmp = tempdir().unwrap();
    let cloud = FakeCloudGateway::start();
    let env = base_env(tmp.path(), &cloud);
    let marker = tmp.path().join("agy-should-not-run");
    let fixture = write_fake_agy(
        tmp.path(),
        "agy-unused",
        &format!("touch \"{}\"", marker.display()),
    );

    // 1. Non-loopback PDD_AGY_DIRECT_UPSTREAM_URL -> fails before acquiring a lease.
    let output = Command::new(env!("CARGO_BIN_EXE_pdd-agy"))
        .env_clear()
        .envs(&env)
        .env("PDD_AGY_BIN", &fixture)
        .env("PDD_AGY_DIRECT_UPSTREAM_URL", "https://example.invalid")
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(!marker.exists());
    assert_eq!(cloud.state.lock().unwrap().leases, 0);

    // 2. Loopback PDD_AGY_DIRECT_UPSTREAM_URL against default (production) Cloud Accounts URL -> rejected.
    let mut prod_default_env = env.clone();
    prod_default_env.remove("PDD_ACCOUNTS_URL");
    let out_default = Command::new(env!("CARGO_BIN_EXE_pdd-agy"))
        .env_clear()
        .envs(&prod_default_env)
        .env("PDD_AGY_BIN", &fixture)
        .env("PDD_AGY_DIRECT_UPSTREAM_URL", "http://127.0.0.1:9999")
        .output()
        .unwrap();
    assert!(!out_default.status.success());
    assert!(!marker.exists());

    // 3. Loopback PDD_AGY_DIRECT_UPSTREAM_URL against explicit production Cloud Accounts URL -> rejected.
    let out_prod = Command::new(env!("CARGO_BIN_EXE_pdd-agy"))
        .env_clear()
        .envs(&env)
        .env("PDD_ACCOUNTS_URL", "https://accounts.promptdriven.ai")
        .env("PDD_AGY_BIN", &fixture)
        .env("PDD_AGY_DIRECT_UPSTREAM_URL", "http://127.0.0.1:9999")
        .output()
        .unwrap();
    assert!(!out_prod.status.success());
    assert!(!marker.exists());

    // 4. Loopback PDD_ACCOUNTS_URL returning a non-loopback production gateway route -> fails before
    // spawning agy and releases the unused lease cleanly.
    cloud.state.lock().unwrap().gateway_url_override = Some(format!(
        "https://accounts.promptdriven.ai/v1/agy-gateway/{LEASE_ID}"
    ));
    let out_prod_route = Command::new(env!("CARGO_BIN_EXE_pdd-agy"))
        .env_clear()
        .envs(&env)
        .env("PDD_AGY_BIN", &fixture)
        .env("PDD_AGY_DIRECT_UPSTREAM_URL", "http://127.0.0.1:9999")
        .output()
        .unwrap();
    assert!(!out_prod_route.status.success());
    assert!(!marker.exists());
    let gw = cloud.state.lock().unwrap();
    assert_eq!(gw.leases, 1);
    assert_eq!(gw.releases, 1);
}

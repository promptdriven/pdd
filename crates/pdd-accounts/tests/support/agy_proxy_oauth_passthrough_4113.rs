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
    } else if path.starts_with("/www.googleapis.com/")
        || path.starts_with("/daily-cloudcode-pa.googleapis.com/")
    {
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

    // Verify gateway received ONLY Antigravity requests (USER_INFO_OVERRIDE_URL ->
    // www.googleapis.com/oauth2/v2/userinfo, cloudcode-pa, daily-cloudcode-pa, aicode
    // with exact placeholder bearer auth).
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
            format!("/v1/agy-gateway/{LEASE_ID}/aicode.googleapis.com/v1internal:generateContent"),
        ]
    );
    for req in &gw.gateway_requests {
        assert_eq!(
            req.headers.get("authorization").map(String::as_str),
            Some(format!("Bearer {GATEWAY_GRANT}").as_str())
        );
        assert!(!req.headers.contains_key("proxy-authorization"));
    }

    // Verify direct upstream received all non-placeholder cloudcode requests with caller
    // credentials intact and ZERO gateway grant leakage (oauth2.googleapis.com and
    // www.googleapis.com are no longer MITM-intercepted).
    let direct = upstream.requests.lock().unwrap();
    let direct_paths: Vec<(&str, &str)> = direct
        .iter()
        .map(|r| (r.method.as_str(), r.path.as_str()))
        .collect();
    assert_eq!(
        direct_paths,
        vec![(
            "GET",
            "/daily-cloudcode-pa.googleapis.com/v1internal:direct"
        ),]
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
    assert_eq!(
        direct[0].headers.get("authorization").map(String::as_str),
        Some("Bearer third-party-gcp-token")
    );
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

    // 1. oauth2.googleapis.com is NOT in the MITM host list: the ephemeral session CA
    // must NOT include oauth2.googleapis.com so curl/gcloud/python verify real OS TLS chains.
    assert!(
        !ca_der
            .as_ref()
            .windows(b"oauth2.googleapis.com".len())
            .any(|w| w == b"oauth2.googleapis.com"),
        "ephemeral CA must not mention oauth2.googleapis.com"
    );

    // 2. USER_INFO_OVERRIDE_URL points to loopback HTTP /__pdd_agy_userinfo/<32-hex-token> (no www.googleapis.com MITM).
    let userinfo_url = std::env::var("USER_INFO_OVERRIDE_URL")
        .expect("SessionProxy must set USER_INFO_OVERRIDE_URL");
    let (userinfo_origin, userinfo_token) = userinfo_url
        .split_once("/__pdd_agy_userinfo/")
        .unwrap_or_else(|| panic!("unexpected USER_INFO_OVERRIDE_URL: {userinfo_url}"));
    assert!(
        userinfo_origin.starts_with("http://127.0.0.1:")
            && userinfo_token.len() == 32
            && userinfo_token.bytes().all(|b| b.is_ascii_hexdigit()),
        "unexpected USER_INFO_OVERRIDE_URL: {userinfo_url}"
    );
    let direct_http = reqwest::blocking::Client::builder()
        .no_proxy()
        .build()
        .unwrap();

    // 3. GET USER_INFO_OVERRIDE_URL WITH Antigravity placeholder bearer -> PDD Cloud gateway userinfo.
    let agy_www: Value = direct_http
        .get(&userinfo_url)
        .header("authorization", format!("Bearer {PLACEHOLDER}"))
        .send()
        .unwrap()
        .json()
        .unwrap();
    assert_eq!(agy_www["source"], "pdd-cloud-gateway");

    // 4. GET USER_INFO_OVERRIDE_URL?alt=json WITH lowercase `bearer` + placeholder -> PDD Cloud gateway.
    let agy_www_lower: Value = direct_http
        .get(format!("{userinfo_url}?alt=json"))
        .header("authorization", format!("bearer {PLACEHOLDER}"))
        .send()
        .unwrap()
        .json()
        .unwrap();
    assert_eq!(agy_www_lower["source"], "pdd-cloud-gateway");

    // 5. Missing or wrong auth on USER_INFO_OVERRIDE_URL fails closed with 403; non-GET returns 405.
    let unauth_userinfo = direct_http.get(&userinfo_url).send().unwrap();
    assert_eq!(unauth_userinfo.status().as_u16(), 403);
    let wrong_auth_userinfo = direct_http
        .get(&userinfo_url)
        .header("authorization", "Bearer wrong-token")
        .send()
        .unwrap();
    assert_eq!(wrong_auth_userinfo.status().as_u16(), 403);
    let post_userinfo = direct_http
        .post(&userinfo_url)
        .header("authorization", format!("Bearer {PLACEHOLDER}"))
        .send()
        .unwrap();
    assert_eq!(post_userinfo.status().as_u16(), 405);
    let bare_userinfo = direct_http
        .get(format!("{userinfo_origin}/__pdd_agy_userinfo"))
        .header("authorization", format!("Bearer {PLACEHOLDER}"))
        .send()
        .unwrap();
    assert_eq!(bare_userinfo.status().as_u16(), 403);
    let wrong_token_userinfo = direct_http
        .get(format!(
            "{userinfo_origin}/__pdd_agy_userinfo/00000000000000000000000000000000"
        ))
        .header("authorization", format!("Bearer {PLACEHOLDER}"))
        .send()
        .unwrap();
    assert_eq!(wrong_token_userinfo.status().as_u16(), 403);

    // 6. Shared lease stays intact after rejected local userinfo probes.
    let shared_path = PathBuf::from(std::env::var_os("AGY_4113_STATE_DIR").unwrap())
        .join("agy-runtime/shared.json");
    assert!(shared_path.is_file());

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

    // 15. aicode.googleapis.com WITH placeholder bearer -> PDD Cloud gateway.
    let aicode: Value = client
        .post("https://aicode.googleapis.com/v1internal:generateContent")
        .header("authorization", format!("Bearer {PLACEHOLDER}"))
        .send()
        .unwrap()
        .json()
        .unwrap();
    assert_eq!(aicode["source"], "pdd-cloud-gateway");

    // 16. daily-cloudcode-pa.googleapis.com WITHOUT placeholder bearer -> direct upstream, NOT gateway.
    let direct_cloudcode: Value = client
        .get("https://daily-cloudcode-pa.googleapis.com/v1internal:direct")
        .header("authorization", "Bearer third-party-gcp-token")
        .send()
        .unwrap()
        .json()
        .unwrap();
    assert_eq!(direct_cloudcode["source"], "direct-www-upstream");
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
            "NO_PROXY=::1,localhost,127.0.0.1,.corp.internal,storage.googleapis.com,oauth2.googleapis.com,10.0.0.0/8\n"
        ),
        "unexpected NO_PROXY output: {text1}"
    );
    assert!(
        text1.contains("no_proxy=localhost,127.0.0.1,[::1],my-app.us-central1.run.app\n"),
        "unexpected no_proxy output: {text1}"
    );

    // Case 2: Wildcard-only NO_PROXY falls back to loopback defaults while valid no_proxy is preserved.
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
        text2.contains("NO_PROXY=localhost,127.0.0.1,::1\n"),
        "wildcard-only NO_PROXY should fall back to loopback defaults, got: {text2}"
    );
    assert!(
        text2.contains("no_proxy=127.0.0.1,::1,localhost,.internal.local\n"),
        "valid no_proxy should be preserved with loopback entries, got: {text2}"
    );

    // Case 3: Neither NO_PROXY nor no_proxy set -> loopback defaults injected into both.
    let out3 = Command::new(env!("CARGO_BIN_EXE_pdd-agy"))
        .env_clear()
        .envs(&env)
        .env("PDD_AGY_BIN", &fixture)
        .output()
        .unwrap();
    assert!(out3.status.success(), "{out3:?}");
    let text3 = fs::read_to_string(&report).unwrap();
    assert!(
        text3.contains("NO_PROXY=localhost,127.0.0.1,::1\n"),
        "{text3}"
    );
    assert!(
        text3.contains("no_proxy=localhost,127.0.0.1,::1\n"),
        "{text3}"
    );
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

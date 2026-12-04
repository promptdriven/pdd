#![cfg(unix)]

use base64::{engine::general_purpose::STANDARD, Engine};
use pdd_accounts::cli::agy_auth::decode_agy_bundle;
use pdd_accounts::cli::{run_accounts_cli, AccountsCliInput, AccountsOptionValue};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::os::unix::fs::{symlink, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};
use tempfile::tempdir;

const GRANT: &str = "pddg_fake_lease_grant";
const LEASE: &str = "lse_abcdef1234";
const TOKEN_PATH: &str = ".gemini/antigravity-cli/antigravity-oauth-token";

#[derive(Default)]
struct Captured {
    leases: Vec<Value>,
    requests: Vec<(String, BTreeMap<String, String>, String)>,
    releases: usize,
    enrollments: Vec<Value>,
}

struct FakeCloud {
    origin: String,
    captured: Arc<Mutex<Captured>>,
}

impl FakeCloud {
    fn start(stream_ack: Option<PathBuf>) -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let origin = format!("http://{}", listener.local_addr().unwrap());
        let captured = Arc::new(Mutex::new(Captured::default()));
        let thread_origin = origin.clone();
        let thread_captured = captured.clone();
        thread::spawn(move || {
            for stream in listener.incoming().flatten() {
                let state = thread_captured.clone();
                let origin = thread_origin.clone();
                let ack = stream_ack.clone();
                thread::spawn(move || handle_http(stream, &origin, &state, ack.as_deref()));
            }
        });
        Self { origin, captured }
    }

    fn env(&self, dir: &Path) -> BTreeMap<String, String> {
        let home = dir.join("home");
        fs::create_dir_all(&home).unwrap();
        BTreeMap::from([
            ("HOME".into(), home.to_string_lossy().into_owned()),
            (
                "PDD_STATE_DIR".into(),
                dir.join("state").to_string_lossy().into_owned(),
            ),
            ("PDD_ACCOUNTS_URL".into(), self.origin.clone()),
            ("PDD_TOKEN".into(), "fake-pdd-auth".into()),
            ("PATH".into(), "/usr/bin:/bin".into()),
        ])
    }
}

fn handle_http(
    mut socket: TcpStream,
    origin: &str,
    captured: &Mutex<Captured>,
    ack: Option<&Path>,
) {
    socket
        .set_read_timeout(Some(Duration::from_secs(5)))
        .unwrap();
    let mut reader = BufReader::new(socket.try_clone().unwrap());
    let mut line = String::new();
    if reader.read_line(&mut line).unwrap_or(0) == 0 {
        return;
    }
    let Some(path) = line.split_whitespace().nth(1).map(str::to_owned) else {
        return;
    };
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
    let mut body = vec![
        0;
        headers
            .get("content-length")
            .and_then(|s| s.parse().ok())
            .unwrap_or(0)
    ];
    reader.read_exact(&mut body).unwrap();
    if path.contains("/v1/agy-gateway/") {
        captured
            .lock()
            .unwrap()
            .requests
            .push((path, headers, String::from_utf8(body).unwrap()));
        if let Some(ack) = ack {
            socket.write_all(b"HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n7\r\nfirst\n\n\r\n").unwrap();
            socket.flush().unwrap();
            let deadline = Instant::now() + Duration::from_secs(5);
            while !ack.exists() && Instant::now() < deadline {
                thread::sleep(Duration::from_millis(10));
            }
            if ack.exists() {
                let _ = socket.write_all(b"8\r\nsecond\n\n\r\n0\r\n\r\n");
            }
            return;
        }
        respond_json(socket, json!({}));
    } else if path == "/v1/accounts/lease" {
        captured
            .lock()
            .unwrap()
            .leases
            .push(serde_json::from_slice(&body).unwrap());
        respond_json(
            socket,
            json!({
                "state": "leased",
                "account": {"provider":"agy", "label":"pool", "email":"fake@example.invalid"},
                "lease": {"lease_id":LEASE, "gateway_bearer_token":GRANT, "delivery_mode":"gateway_grant",
                    "agy_gateway_url":format!("{origin}/v1/agy-gateway/{LEASE}"), "expires_at":"2099-01-01T00:00:00Z"},
            }),
        );
    } else if path.ends_with("/release") {
        captured.lock().unwrap().releases += 1;
        respond_json(socket, json!({"revoked":true}));
    } else if path == "/v1/accounts" && !body.is_empty() {
        captured
            .lock()
            .unwrap()
            .enrollments
            .push(serde_json::from_slice(&body).unwrap());
        respond_json(
            socket,
            json!({"account":{"account_id":"test-agy","provider":"agy","label":"fake@example.invalid"}}),
        );
    } else {
        respond_json(
            socket,
            json!({"accounts":[{"account_id":"test-agy","provider":"agy","label":"fake@example.invalid","is_owner":true,"state":"ready"}]}),
        );
    }
}

fn respond_json(mut socket: TcpStream, value: Value) {
    let data = value.to_string();
    let _ = write!(socket, "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}", data.len(), data);
}

fn wait_for(predicate: impl Fn() -> bool) {
    let deadline = Instant::now() + Duration::from_secs(10);
    while !predicate() {
        assert!(Instant::now() < deadline, "timed out waiting for fake agy");
        thread::sleep(Duration::from_millis(15));
    }
}

fn fake_script(dir: &Path, script: &str) -> PathBuf {
    let path = dir.join("agy-fixture");
    fs::write(&path, format!("#!/bin/sh\nset -eu\n{script}\n")).unwrap();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o700)).unwrap();
    path
}

fn run_wrapper(env: &BTreeMap<String, String>, fixture: &Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_pdd-agy"));
    command
        .env_clear()
        .envs(env)
        .env("PDD_AGY_BIN", fixture)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    command
}

#[test]
fn proxy_preserves_profile_and_streams_sse() {
    let tmp = tempdir().unwrap();
    let ack = tmp.path().join("read-first");
    let cloud = FakeCloud::start(Some(ack.clone()));
    let env = cloud.env(tmp.path());
    let personal = Path::new(&env["HOME"]);
    let profile = personal.join(".gemini/antigravity-cli");
    fs::create_dir_all(&profile).unwrap();
    fs::write(personal.join(TOKEN_PATH), "untouched-personal-token").unwrap();
    fs::write(profile.join("settings.json"), "{}").unwrap();
    symlink(personal.join(TOKEN_PATH), profile.join("mcp_config.json")).unwrap();
    let fixture = fake_script(
        tmp.path(),
        r#"test "$1" = '-p'
test "$2" = 'Say hello'
exec "$AGY_TEST_EXE" --exact proxy_child --nocapture"#,
    );
    let output = run_wrapper(&env, &fixture)
        .env("AGY_TEST_EXE", std::env::current_exe().unwrap())
        .env("AGY_TEST_ACK", &ack)
        .env("AGY_ADC_AUTH", "true")
        .env("GITHUB_TOKEN", "personal-github-token")
        .env("HTTP_PROXY", "http://localhost:31337")
        .env("GEMINI_API_KEY", "personal-api-key")
        .env("AGY_LLM_GATEWAY_API_KEY", "personal-gateway-key")
        .args(["--account", "pool", "-p", "Say hello"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&[output.stdout, output.stderr].concat())
    );
    assert_eq!(
        fs::read_to_string(personal.join(TOKEN_PATH)).unwrap(),
        "untouched-personal-token"
    );
    assert!(profile.join("mcp_config.json").is_symlink());
    assert_eq!(
        fs::read_to_string(profile.join("settings.json")).unwrap(),
        r#"{"changed":true}"#
    );
    assert!(session_paths(&env).is_empty());
    let calls = cloud.captured.lock().unwrap();
    assert_eq!(calls.leases.len(), 1);
    assert_eq!(calls.leases[0]["provider"], "agy");
    assert_eq!(calls.leases[0]["preferred_label"], "pool");
    assert_eq!(calls.leases[0]["auto_rotate"], false);
    assert_eq!(calls.releases, 1);
    let [(path, headers, body)] = calls.requests.as_slice() else {
        panic!("expected only the Google chat call")
    };
    assert_eq!(path, &format!("/v1/agy-gateway/{LEASE}/daily-cloudcode-pa.googleapis.com/v1internal:streamGenerateContent?alt=sse"));
    assert_eq!(headers["authorization"], format!("Bearer {GRANT}"));
    assert!(!headers.contains_key("proxy-authorization"));
    assert_eq!(body, "synthetic prompt");
}

#[test]
fn proxy_child() {
    let Some(ack) = std::env::var_os("AGY_TEST_ACK") else {
        return;
    };
    let home = PathBuf::from(std::env::var_os("HOME").unwrap());
    let ca = PathBuf::from(std::env::var_os("AGY_CA_CERT").unwrap());
    let mode = |path: &Path| fs::metadata(path).unwrap().permissions().mode() & 0o777;
    assert_eq!(mode(home.parent().unwrap()), 0o700);
    assert_eq!(mode(&home), 0o700);
    assert_eq!(mode(&home.join(TOKEN_PATH)), 0o600);
    assert_eq!(mode(&ca.with_file_name("ca-key.pem")), 0o600);
    let token: Value = serde_json::from_slice(&fs::read(home.join(TOKEN_PATH)).unwrap()).unwrap();
    assert_eq!(token["token"]["access_token"], "pdd-agy-placeholder");
    assert_eq!(token["token"]["refresh_token"], "");
    assert_eq!(token["id_token_email"], "fake@example.invalid");
    assert!(!home
        .join(".gemini/antigravity-cli/mcp_config.json")
        .exists());
    for key in [
        "PDD_TOKEN",
        "GITHUB_TOKEN",
        "AGY_ADC_AUTH",
        "GEMINI_API_KEY",
        "AGY_LLM_GATEWAY_API_KEY",
    ] {
        assert!(std::env::var_os(key).is_none(), "{key}");
    }

    assert_eq!(
        std::env::var("HTTP_PROXY").unwrap(),
        "http://localhost:31337"
    );
    let proxy = url::Url::parse(&std::env::var("HTTPS_PROXY").unwrap()).unwrap();
    let raw = |target: &str, authenticated: bool| {
        let mut socket =
            TcpStream::connect((proxy.host_str().unwrap(), proxy.port().unwrap())).unwrap();
        socket
            .set_read_timeout(Some(Duration::from_secs(4)))
            .unwrap();
        write!(socket, "CONNECT {target} HTTP/1.1\r\nHost: {target}\r\n").unwrap();
        if authenticated {
            let auth = STANDARD.encode(format!(
                "{}:{}",
                proxy.username(),
                proxy.password().unwrap()
            ));
            write!(socket, "Proxy-Authorization: Basic {auth}\r\n").unwrap();
        }
        socket.write_all(b"\r\n").unwrap();
        let mut reader = BufReader::new(socket);
        let mut status = String::new();
        reader.read_line(&mut status).unwrap();
        loop {
            let mut line = String::new();
            if reader.read_line(&mut line).unwrap() == 0 || line == "\r\n" {
                break;
            }
        }
        (status, reader)
    };
    assert!(raw("daily-cloudcode-pa.googleapis.com:443", false)
        .0
        .contains("407"));
    assert!(raw("play.googleapis.com:443", true).0.contains("403"));
    assert!(raw(
        "antigravity-cli-auto-updater-974169037036.us-central1.run.app:443",
        true
    )
    .0
    .contains("403"));
    let echo = TcpListener::bind("127.0.0.1:0").unwrap();
    let destination = echo.local_addr().unwrap().to_string();
    let echo_thread = thread::spawn(move || {
        let (mut socket, _) = echo.accept().unwrap();
        let mut data = [0; 4];
        socket.read_exact(&mut data).unwrap();
        socket.write_all(&data).unwrap();
    });
    let (status, mut tunnel) = raw(&destination, true);
    assert!(status.contains("200"));
    tunnel.get_mut().write_all(b"echo").unwrap();
    let mut reply = [0; 4];
    tunnel.read_exact(&mut reply).unwrap();
    assert_eq!(&reply, b"echo");
    echo_thread.join().unwrap();

    let client = reqwest::blocking::Client::builder()
        .proxy(reqwest::Proxy::https(proxy).unwrap())
        .add_root_certificate(reqwest::Certificate::from_pem(&fs::read(ca).unwrap()).unwrap())
        .timeout(Duration::from_secs(8))
        .build()
        .unwrap();
    let refresh: Value = client
        .post("https://oauth2.googleapis.com/token")
        .send()
        .unwrap()
        .json()
        .unwrap();
    assert_eq!(refresh["access_token"], "pdd-agy-placeholder");
    let mut stream = client
        .post("https://daily-cloudcode-pa.googleapis.com/v1internal:streamGenerateContent?alt=sse")
        .bearer_auth("unsent-placeholder")
        .body("synthetic prompt")
        .send()
        .unwrap();
    let mut first = [0; 7];
    stream.read_exact(&mut first).unwrap();
    assert_eq!(&first, b"first\n\n");
    fs::write(ack, "").unwrap();
    let mut second = String::new();
    stream.read_to_string(&mut second).unwrap();
    assert_eq!(second, "second\n\n");
    fs::write(
        home.join(".gemini/antigravity-cli/settings.json"),
        r#"{"changed":true}"#,
    )
    .unwrap();
}

fn session_paths(env: &BTreeMap<String, String>) -> Vec<PathBuf> {
    fs::read_dir(Path::new(&env["PDD_STATE_DIR"]).join("agy-runtime"))
        .into_iter()
        .flatten()
        .flatten()
        .filter(|entry| entry.file_name().to_string_lossy().starts_with("session-"))
        .map(|entry| entry.path())
        .collect()
}

fn signal(child: &mut Child, signal: i32) {
    assert_eq!(unsafe { libc::kill(child.id() as libc::pid_t, signal) }, 0);
}

#[test]
fn shared_sessions_release_after_last_signal_and_clean_up_wrapper_crash() {
    let tmp = tempdir().unwrap();
    let cloud = FakeCloud::start(None);
    let env = cloud.env(tmp.path());
    let fixture = fake_script(tmp.path(), "echo \"$HOME\" > \"$1\"\nexec sleep 30");
    let ready1 = tmp.path().join("one");
    let ready2 = tmp.path().join("two");
    let mut first = run_wrapper(&env, &fixture).arg(&ready1).spawn().unwrap();
    wait_for(|| ready1.exists());
    let mut second = run_wrapper(&env, &fixture).arg(&ready2).spawn().unwrap();
    wait_for(|| ready2.exists());
    assert_ne!(
        fs::read_to_string(ready1).unwrap(),
        fs::read_to_string(ready2).unwrap()
    );
    assert_eq!(session_paths(&env).len(), 2);
    assert_eq!(cloud.captured.lock().unwrap().leases.len(), 1);
    signal(&mut first, libc::SIGINT);
    assert_eq!(first.wait().unwrap().code(), Some(130));
    assert_eq!(cloud.captured.lock().unwrap().releases, 0);
    assert_eq!(session_paths(&env).len(), 1);
    signal(&mut second, libc::SIGTERM);
    assert_eq!(second.wait().unwrap().code(), Some(143));
    assert_eq!(cloud.captured.lock().unwrap().releases, 1);
    assert!(session_paths(&env).is_empty());

    let ready3 = tmp.path().join("three");
    let mut third = run_wrapper(&env, &fixture).arg(&ready3).spawn().unwrap();
    wait_for(|| ready3.exists());
    third.kill().unwrap();
    third.wait().unwrap();
    wait_for(|| session_paths(&env).is_empty() && cloud.captured.lock().unwrap().releases == 2);
}

#[test]
fn account_enrollment_and_import_keep_source_and_hide_credentials() {
    let tmp = tempdir().unwrap();
    let cloud = FakeCloud::start(None);
    let mut env = cloud.env(tmp.path());
    let source = Path::new(&env["HOME"]).join(TOKEN_PATH);
    fs::create_dir_all(source.parent().unwrap()).unwrap();
    let token = json!({"auth_method":"consumer","id_token_email":"fake@example.invalid",
        "token":{"access_token":"fake-actual-access","refresh_token":"fake-actual-refresh","token_type":"Bearer","expiry":"2099-01-01T00:00:00Z"}});
    let plaintext = token.to_string();
    let keychain = format!("go-keyring-base64:{}", STANDARD.encode(&plaintext));
    assert_eq!(decode_agy_bundle(keychain.as_bytes()).unwrap(), token);
    assert!(
        decode_agy_bundle(br#"{"auth_method":"consumer","token":{"refresh_token":""}}"#).is_err()
    );
    assert!(decode_agy_bundle(
        br#"{"auth_method":"business","token":{"refresh_token":"invalid-business-refresh"}}"#
    )
    .is_err());
    fs::write(&source, &plaintext).unwrap();

    let fake = fake_script(
        tmp.path(),
        &format!(
            r#"test "$1" = acp; test "$2" = --login
test "$AGY_CLI_FORCE_FILE_TOKEN_STORAGE" = true
mkdir -p "$HOME/.gemini/antigravity-cli"
cp "$AGY_TEST_SOURCE" "$HOME/{TOKEN_PATH}"
echo "$HOME" > "$AGY_TEST_LOGIN_HOME""#
        ),
    );
    let seen_home = tmp.path().join("login-home");
    env.insert("PDD_AGY_BIN".into(), fake.to_string_lossy().into_owned());
    env.insert(
        "AGY_TEST_SOURCE".into(),
        source.to_string_lossy().into_owned(),
    );
    env.insert(
        "AGY_TEST_LOGIN_HOME".into(),
        seen_home.to_string_lossy().into_owned(),
    );
    let options = BTreeMap::from([(
        "--provider".to_string(),
        AccountsOptionValue::Text("agy".into()),
    )]);
    for subcommand in ["accounts.import", "accounts.add", "accounts.status"] {
        let outcome = run_accounts_cli(&AccountsCliInput {
            command_id: subcommand,
            operands: &[],
            options: &options,
            cwd: tmp.path(),
            env: &env,
            stdin_is_tty: true,
            stdout_is_tty: true,
            stdin_text: None,
        });
        assert_eq!(outcome.exit_code(), 0, "{}", outcome.message());
        assert!(
            outcome.message().contains("fake@example.invalid"),
            "{subcommand}: {}",
            outcome.message()
        );
        assert!(!outcome.message().contains("fake-actual-refresh"));
    }
    assert!(!Path::new(fs::read_to_string(seen_home).unwrap().trim()).exists());
    assert_eq!(fs::read_to_string(source).unwrap(), plaintext);
    let calls = cloud.captured.lock().unwrap();
    assert!(calls.leases.is_empty());
    assert_eq!(calls.enrollments.len(), 2);
    for request in &calls.enrollments {
        assert_eq!(request["provider"], "agy");
        assert_eq!(request["bundle"], token);
    }
}

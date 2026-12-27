#![cfg(unix)]

use base64::{engine::general_purpose::STANDARD, Engine};
use pdd_accounts::cli::agy_auth::decode_agy_bundle;
use pdd_accounts::cli::{AccountsCliInput, AccountsOptionValue};
use rustls::pki_types::{pem::PemObject, CertificateDer, ServerName};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::os::unix::fs::{symlink, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::{Child, Stdio};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};
use tempfile::tempdir;

#[path = "support/agy_exec_guard.rs"]
mod agy_exec_guard;
#[path = "../../test-support/executable.rs"]
mod test_executable;
use agy_exec_guard::*;

const GRANT: &str = "pddg_fake_lease_grant";
const LEASE: &str = "lse_abcdef1234";
const LEASE_A: &str = "lse_a";
const LEASE_B: &str = "lse_b";
const TOKEN_PATH: &str = ".gemini/antigravity-cli/antigravity-oauth-token";

#[derive(Default)]
struct Captured {
    leases: Vec<Value>,
    requests: Vec<CapturedRequest>,
    releases: Vec<String>,
    pool: Option<Vec<Value>>,
    gateway_status: Option<u16>,
    gateway_lease_invalid: bool,
    gateway_no_retry: bool,
    gateway_error_code: Option<String>,
    gateway_policy_and_transient_mode: bool,
    gateway_stream_body: Option<String>,
    direct_requests: Vec<String>,
    heartbeat_account_id: Option<String>,
    heartbeat_status: Option<u16>,
    heartbeats: Vec<String>,
    heartbeat_instants: Vec<(String, Instant)>,
    first_gateway_403_at: Option<Instant>,
    list_calls: usize,
    list_status: Option<u16>,
    accepts: usize,
    enrollments: Vec<Value>,
}

struct CapturedRequest {
    path: String,
    headers: BTreeMap<String, String>,
    body: String,
    authorization_count: usize,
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
    let mut authorization_count = 0;
    loop {
        line.clear();
        let count = reader.read_line(&mut line).unwrap_or(0);
        if count == 0 || line == "\r\n" {
            break;
        }
        if let Some((name, value)) = line.split_once(':') {
            if name.eq_ignore_ascii_case("authorization") {
                authorization_count += 1;
            }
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
    if path.starts_with("/direct/") {
        captured.lock().unwrap().direct_requests.push(path);
        respond_json(socket, json!({"direct_ok": true}));
        return;
    }
    if path.contains("/v1/agy-gateway/") {
        let req_path = path.clone();
        let (status, lease_invalid, no_retry, error_code, policy_mode, stream_body) = {
            let mut cloud = captured.lock().unwrap();
            cloud.requests.push(CapturedRequest {
                path,
                headers,
                body: String::from_utf8(body).unwrap(),
                authorization_count,
            });
            (
                cloud.gateway_status,
                cloud.gateway_lease_invalid,
                cloud.gateway_no_retry,
                cloud.gateway_error_code.clone(),
                cloud.gateway_policy_and_transient_mode,
                cloud.gateway_stream_body.clone(),
            )
        };
        if policy_mode {
            if req_path.contains("policyDenied") {
                let payload = json!({"code":"gateway_request_rejected","message":"Policy denied"})
                    .to_string();
                let response = format!(
                    "HTTP/1.1 403 Forbidden
Content-Type: application/json
X-PDD-No-Retry: 1
Content-Length: {}
Connection: close

{}",
                    payload.len(),
                    payload
                );
                let _ = socket.write_all(response.as_bytes());
                return;
            }
            if req_path.contains("bare403") {
                respond_status(
                    socket,
                    403,
                    json!({"code":"permission_denied","message":"Transient permission denied"}),
                );
                return;
            }
            respond_json(socket, json!({"healthy": true}));
            return;
        }
        if let Some(status) = status {
            let payload = if let Some(code) = error_code {
                json!({
                    "code": code,
                    "message": "Gateway grant was revoked",
                    "error": {"code": code, "message": "Gateway grant was revoked"},
                    "detail": {"error": code, "message": "Gateway grant was revoked"},
                })
            } else {
                json!({"error":"synthetic gateway rejection"})
            }
            .to_string();
            let mut extra = String::new();
            if lease_invalid {
                extra.push_str(
                    "X-PDD-Lease-Invalid: 1
",
                );
            }
            if no_retry {
                extra.push_str(
                    "X-PDD-No-Retry: 1
",
                );
            }
            let response = format!(
                "HTTP/1.1 {status} Rejected
Content-Type: application/json
{extra}Content-Length: {}
Connection: close

{}",
                payload.len(),
                payload
            );
            let _ = socket.write_all(response.as_bytes());
            let _ = socket.flush();
            if status == 403 {
                captured
                    .lock()
                    .unwrap()
                    .first_gateway_403_at
                    .get_or_insert_with(Instant::now);
            }
            return;
        }
        if let Some(payload) = stream_body {
            let response = format!(
                "HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                payload.len(),
                payload
            );
            let _ = socket.write_all(response.as_bytes());
            return;
        }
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
        const ALLOWED_LEASE_FIELDS: &[&str] = &[
            "provider",
            "current_account_id",
            "preferred_label",
            "skip_account_ids",
            "machine_label",
            "holder_id",
            "auto_rotate",
            "allow_cooling",
            "allow_provider_fallback",
            "requested_pool",
            "previous_lease_id",
        ];
        let request: Value = serde_json::from_slice(&body).unwrap();
        if let Some(obj) = request.as_object() {
            let extra: Vec<&str> = obj
                .keys()
                .map(String::as_str)
                .filter(|k| !ALLOWED_LEASE_FIELDS.contains(k))
                .collect();
            if !extra.is_empty() {
                respond_status(
                    socket,
                    422,
                    json!({
                        "detail": [{
                            "type": "extra_forbidden",
                            "loc": ["body", extra[0]],
                            "msg": "Extra inputs are not permitted"
                        }]
                    }),
                );
                return;
            }
        }
        let account = {
            let mut cloud = captured.lock().unwrap();
            let skip_ids: Vec<&str> = request["skip_account_ids"]
                .as_array()
                .map(|arr| arr.iter().filter_map(Value::as_str).collect())
                .unwrap_or_default();
            let current_id = request["current_account_id"].as_str();
            let account = match &cloud.pool {
                Some(pool) => if let Some(label) = request["preferred_label"].as_str() {
                    pool.iter().rev().find(|account| account["label"] == label)
                } else {
                    let eligible = |account: &&Value| {
                        account["state"] == "ready"
                            && account["limit_reached"] != true
                            && !account["account_id"]
                                .as_str()
                                .is_some_and(|id| skip_ids.contains(&id))
                    };
                    current_id
                        .and_then(|cid| {
                            pool.iter().find(|account| {
                                account["account_id"].as_str() == Some(cid) && eligible(account)
                            })
                        })
                        .or_else(|| pool.iter().rev().find(eligible))
                }
                .cloned(),
                None => Some(json!({"account_id":"test-agy", "provider":"agy", "label":"pool"})),
            };
            cloud.leases.push(request);
            account
        };
        let Some(account) = account else {
            respond_json(socket, json!({"state":"all_cooling"}));
            return;
        };
        let id = match account["account_id"].as_str() {
            Some("acc_a") => LEASE_A,
            Some("acc_b") => LEASE_B,
            _ => LEASE,
        };
        respond_json(
            socket,
            json!({
                "state": "leased",
                "account": account,
                "lease": {"lease_id":id, "gateway_bearer_token":GRANT, "delivery_mode":"gateway_grant",
                    "agy_gateway_url":format!("{origin}/v1/agy-gateway/{id}"), "expires_at":"2099-01-01T00:00:00Z"},
            }),
        );
    } else if let Some(id) = lease_operation(&path, "/release") {
        captured.lock().unwrap().releases.push(id.to_owned());
        respond_json(socket, json!({"revoked":true}));
    } else if let Some(id) = lease_operation(&path, "/heartbeat") {
        let mut cloud = captured.lock().unwrap();
        cloud.heartbeats.push(id.to_owned());
        cloud
            .heartbeat_instants
            .push((id.to_owned(), Instant::now()));
        if let Some(status) = cloud.heartbeat_status {
            respond_status(
                socket,
                status,
                json!({"error":"synthetic heartbeat rejection"}),
            );
        } else {
            let mut beat =
                json!({"lease_id":id,"expires_at":"2098-01-01T00:00:00Z","group_verified":false});
            if let Some(account_id) = &cloud.heartbeat_account_id {
                beat["account_id"] = json!(account_id);
            }
            respond_json(socket, beat);
        }
    } else if path == "/v1/accounts/invites/inv_pool_b/accept" {
        let mut cloud = captured.lock().unwrap();
        cloud.accepts += 1;
        let mut account = pool_account("acc_b", "pool-b");
        account["last_refresh_at"] = json!("2026-12-12T11:45:00Z");
        cloud.pool.as_mut().unwrap().push(account.clone());
        respond_json(socket, json!({"account":account}));
    } else if path == "/v1/accounts" && !body.is_empty() {
        let request: Value = serde_json::from_slice(&body).unwrap();
        let replace = request["label"] == "test-agy";
        captured.lock().unwrap().enrollments.push(request);
        respond_json(
            socket,
            json!({"already_enrolled": replace, "account":{
                "account_id":"test-agy","provider":"agy","label":"fake@example.invalid",
                "state": if replace { "cooling" } else { "ready" }
            }}),
        );
    } else {
        let mut cloud = captured.lock().unwrap();
        cloud.list_calls += 1;
        if let Some(status) = cloud.list_status {
            respond_status(socket, status, json!({"error":"synthetic list rejection"}));
        } else {
            let default_accounts = [
                json!({"account_id":"test-agy","provider":"agy","label":"fake@example.invalid","is_owner":true,"state":"ready"}),
            ];
            let accounts = cloud.pool.as_deref().unwrap_or(&default_accounts);
            respond_json(socket, json!({"accounts": accounts}));
        }
    }
}

fn lease_operation<'a>(path: &'a str, operation: &str) -> Option<&'a str> {
    path.strip_prefix("/v1/accounts/leases/")?
        .strip_suffix(operation)
}

fn pool_account(id: &str, label: &str) -> Value {
    json!({"account_id":id,"provider":"agy","label":label,"state":"ready"})
}

fn respond_json(socket: TcpStream, value: Value) {
    respond_status(socket, 200, value);
}

fn respond_status(mut socket: TcpStream, status: u16, value: Value) {
    let data = value.to_string();
    let _ = write!(socket, "HTTP/1.1 {status} fixture\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}", data.len(), data);
}

fn wait_for(mut predicate: impl FnMut() -> bool) {
    let deadline = Instant::now() + Duration::from_secs(10);
    while !predicate() {
        assert!(Instant::now() < deadline, "timed out waiting for fake agy");
        thread::sleep(Duration::from_millis(15));
    }
}

fn fake_script(dir: &Path, script: &str) -> PathBuf {
    write_executable_script(dir, "agy-fixture", script)
}

fn run_wrapper(env: &BTreeMap<String, String>, fixture: &Path) -> GuardedCommand {
    let mut command = guarded_command(env!("CARGO_BIN_EXE_pdd-agy"));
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
    fs::create_dir_all(profile.join("cache")).unwrap();
    fs::write(
        profile.join("cache/onboarding.json"),
        r#"{"onboardingComplete":false,"consumerOnboardingComplete":true}"#,
    )
    .unwrap();
    fs::write(
        profile.join("cache/acp-auth-state.json"),
        "personal sign-in cache",
    )
    .unwrap();
    symlink(personal.join(TOKEN_PATH), profile.join("mcp_config.json")).unwrap();
    let xdg = tmp.path().join("custom-xdg");
    fs::create_dir_all(xdg.join("git")).unwrap();
    fs::create_dir_all(xdg.join("gh")).unwrap();
    fs::write(xdg.join("git/config"), "synthetic git config").unwrap();
    fs::write(xdg.join("gh/hosts.yml"), "synthetic gh login").unwrap();
    for entry in [".gitconfig", ".npmrc", ".ssh", ".cargo", ".rustup", ".npm"] {
        fs::write(personal.join(entry), entry).unwrap();
    }
    let shared_mcp = personal.join(".gemini/config/mcp_config.json");
    fs::create_dir_all(shared_mcp.parent().unwrap()).unwrap();
    fs::write(&shared_mcp, r#"{"owner":"opening"}"#).unwrap();
    let fixture = fake_script(
        tmp.path(),
        r#"test "$1" = '-p'
test "$2" = 'Say hello'
exec "$AGY_TEST_EXE" --exact proxy_child --nocapture"#,
    );
    let output = run_wrapper(&env, &fixture)
        .env("AGY_TEST_EXE", std::env::current_exe().unwrap())
        .env("AGY_TEST_ACK", &ack)
        .env("AGY_TEST_PERSONAL_MCP", &shared_mcp)
        .env("XDG_CONFIG_HOME", &xdg)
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
    assert_eq!(
        fs::read_to_string(shared_mcp).unwrap(),
        r#"{"owner":"outside edit"}"#
    );
    let onboarding: Value =
        serde_json::from_slice(&fs::read(profile.join("cache/onboarding.json")).unwrap()).unwrap();
    assert_eq!(
        onboarding,
        json!({"onboardingComplete":true,"consumerOnboardingComplete":true})
    );
    assert!(session_paths(&env).is_empty());
    let calls = cloud.captured.lock().unwrap();
    assert_eq!(calls.leases.len(), 1);
    assert_eq!(calls.leases[0]["provider"], "agy");
    assert_eq!(calls.leases[0]["preferred_label"], "pool");
    assert_eq!(calls.leases[0]["auto_rotate"], false);
    assert_eq!(calls.releases, [LEASE]);
    let [request] = calls.requests.as_slice() else {
        panic!("expected only the Google chat call")
    };
    assert_eq!(request.path, format!("/v1/agy-gateway/{LEASE}/daily-cloudcode-pa.googleapis.com/v1internal:streamGenerateContent?alt=sse"));
    assert_eq!(request.authorization_count, 1);
    assert_eq!(request.headers["authorization"], format!("Bearer {GRANT}"));
    assert!(!request.headers.contains_key("proxy-authorization"));
    assert_eq!(request.body, "synthetic prompt");
}

#[test]
fn tools_see_personal_home_entries_and_caller_xdg_paths() {
    let tmp = tempdir().unwrap();
    let cloud = FakeCloud::start(None);
    let env = cloud.env(tmp.path());
    let personal = Path::new(&env["HOME"]);
    for entry in [".aws", ".docker", ".gnupg", ".pdd", ".local/state/pdd"] {
        let dir = personal.join(entry);
        fs::create_dir_all(&dir).unwrap();
        fs::write(dir.join("fixture"), entry).unwrap();
    }
    fs::write(personal.join("other file"), "personal").unwrap();
    fs::write(
        personal.join(".gitconfig"),
        "[include]\npath = ../git-external\n",
    )
    .unwrap();
    fs::write(
        tmp.path().join("git-external"),
        "[core]\neditor = external-editor\n",
    )
    .unwrap();
    symlink("missing-target", personal.join("broken link")).unwrap();
    let private = personal.join(".gemini");
    fs::create_dir(&private).unwrap();
    fs::write(private.join("fixture"), "private").unwrap();

    let fixture = fake_script(
        tmp.path(),
        r#"for entry in .aws .docker .gnupg .pdd .local; do
    test -L "$HOME/$entry"
done
for entry in .aws .docker .gnupg .pdd .local/state/pdd; do
    test "$(cat "$HOME/$entry/fixture")" = "$entry"
done
test -L "$HOME/broken link"
test -L "$HOME/other file"
test "$(cat "$HOME/other file")" = personal
test "$(git config --global --includes --get core.editor)" = external-editor
test ! -L "$HOME/.gemini"
test -L "$HOME/.gemini/fixture"
test "$XDG_CONFIG_HOME" = "$AGY_TEST_DIR/config"
test "$XDG_DATA_HOME" = "$AGY_TEST_DIR/data"
test "$XDG_CACHE_HOME" = "$AGY_TEST_DIR/cache"
test "$XDG_STATE_HOME" = "$AGY_TEST_DIR/state"
printf 'updated dir file' > "$HOME/.aws/fixture"
printf 'session replacement' > "$HOME/replacement"
mv -f "$HOME/replacement" "$HOME/other file"
test "$(cat "$HOME/other file")" = 'session replacement'"#,
    );
    let output = run_wrapper(&env, &fixture)
        .env("AGY_TEST_DIR", tmp.path())
        .env("XDG_CONFIG_HOME", tmp.path().join("config"))
        .env("XDG_DATA_HOME", tmp.path().join("data"))
        .env("XDG_CACHE_HOME", tmp.path().join("cache"))
        .env("XDG_STATE_HOME", tmp.path().join("state"))
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(
        fs::read(personal.join(".aws/fixture")).unwrap(),
        b"updated dir file"
    );
    assert_eq!(
        fs::read(personal.join("other file")).unwrap(),
        b"session replacement"
    );
    assert!(session_paths(&env).is_empty());
}

#[test]
fn relative_xdg_config_keeps_both_git_global_files_visible() {
    let tmp = tempdir().unwrap();
    let cloud = FakeCloud::start(None);
    let env = cloud.env(tmp.path());
    let home_git = Path::new(&env["HOME"]).join(".gitconfig");
    fs::write(home_git, "[user]\nname = Personal Git\n").unwrap();
    let config = tmp.path().join("relative-xdg/git");
    fs::create_dir_all(&config).unwrap();
    fs::write(config.join("config"), "[core]\neditor = xdg-editor\n").unwrap();

    let fixture = fake_script(
        tmp.path(),
        r#"test "$XDG_CONFIG_HOME" = relative-xdg
test "$(git config --get user.name)" = 'Personal Git'
test "$(git config --get core.editor)" = xdg-editor"#,
    );
    let output = run_wrapper(&env, &fixture)
        .current_dir(tmp.path())
        .env("XDG_CONFIG_HOME", "relative-xdg")
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert!(session_paths(&env).is_empty());
}

#[test]
fn default_xdg_data_survives_session_cleanup() {
    let tmp = tempdir().unwrap();
    let cloud = FakeCloud::start(None);
    let env = cloud.env(tmp.path());
    let personal = Path::new(&env["HOME"]).canonicalize().unwrap();
    let git_xdg = personal.join(".config/git");
    fs::create_dir_all(&git_xdg).unwrap();
    fs::write(git_xdg.join("config"), "[core]\neditor = xdg-editor\n").unwrap();
    fs::write(
        personal.join(".gitconfig"),
        "[core]\neditor = home-editor\n",
    )
    .unwrap();

    let fixture = fake_script(
        tmp.path(),
        r#"test "$HOME" != "$AGY_TEST_HOME"
test -z "${GIT_CONFIG_GLOBAL+x}"
test "$(git config --get-all core.editor)" = "$(printf 'xdg-editor\nhome-editor')"
test "$(git config --get core.editor)" = home-editor
test ! -L "$HOME/.gemini"
data="${XDG_DATA_HOME:-$HOME/.local/share}"
mkdir -p "$data/fixture"
printf '#!/bin/sh\nprintf persistent' > "$data/fixture/interpreter"
chmod +x "$data/fixture/interpreter"
ln -s "$data/fixture/interpreter" "$AGY_TEST_LINK""#,
    );
    let executable = tmp.path().join("interpreter");
    let output = run_wrapper(&env, &fixture)
        .current_dir(tmp.path())
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env("AGY_TEST_HOME", &personal)
        .env("AGY_TEST_LINK", &executable)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert!(session_paths(&env).is_empty());
    assert_eq!(
        fs::read_link(&executable).unwrap(),
        personal.join(".local/share/fixture/interpreter")
    );
    let output = guarded_command(executable).output().unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"persistent");
}

#[test]
fn shares_summary_database_and_publishes_recency_while_the_child_is_running() {
    let tmp = tempdir().unwrap();
    let cloud = FakeCloud::start(None);
    let env = cloud.env(tmp.path());
    let home = Path::new(&env["HOME"]);
    let cli = home.join(".gemini/antigravity-cli");
    fs::create_dir_all(cli.join("cache")).unwrap();
    fs::write(cli.join("conversation_summaries.db"), b"shared index").unwrap();
    fs::write(cli.join("jetbox_summaries_proto.pb"), b"original proto").unwrap();
    fs::write(
        cli.join("cache/last_conversations.json"),
        r#"{"workspace":"old","conflict":"old"}"#,
    )
    .unwrap();
    for denied in ["daemon", "persistent_terminals"] {
        fs::create_dir(cli.join(denied)).unwrap();
        fs::write(cli.join(denied).join("fixture"), denied).unwrap();
    }
    fs::create_dir(cli.join("knowledge")).unwrap();
    fs::write(cli.join("knowledge/fixture"), b"shared knowledge").unwrap();
    fs::write(home.join(".gemini/GEMINI.md"), b"shared rules").unwrap();
    symlink(".gemini", home.join("gemini-alias")).unwrap();

    let fixture = fake_script(
        tmp.path(),
        r#"cli="$HOME/.gemini/antigravity-cli"
test ! -e "$HOME/gemini-alias"
test -L "$cli/conversation_summaries.db"
test "$(cat "$cli/conversation_summaries.db")" = 'shared index'
test -L "$cli/presence"
test ! -e "$cli/daemon/fixture"
test ! -e "$cli/persistent_terminals/fixture"
test "$(cat "$cli/knowledge/fixture")" = 'shared knowledge'
test "$(cat "$HOME/.gemini/GEMINI.md")" = 'shared rules'
test -L "$cli/jetbox_summaries_proto.pb"
printf 'new proto' > "$cli/proto.tmp"
mv -f "$cli/proto.tmp" "$cli/jetbox_summaries_proto.pb"
printf '%s' '{"workspace":"old","conflict":"external","unrelated":"external"}' > "$AGY_TEST_CLI/cache/last_conversations.json"
printf '%s' '{"workspace":"new","conflict":"other"}' > "$cli/cache/last.tmp"
mv -f "$cli/cache/last.tmp" "$cli/cache/last_conversations.json"
attempts=0
until grep -q '"workspace":"new"' "$AGY_TEST_CLI/cache/last_conversations.json"; do
    attempts=$((attempts + 1))
    test "$attempts" -lt 30
    sleep 0.1
done
grep -q '"conflict":"external"' "$AGY_TEST_CLI/cache/last_conversations.json"
grep -q '"unrelated":"external"' "$AGY_TEST_CLI/cache/last_conversations.json"
printf new > "$cli/history.jsonl"
printf secret > "$cli/antigravity-oauth-token.synthetic.tmp"
mkdir "$cli/new-mixed" "$cli/new-data"
printf private > "$cli/new-mixed/antigravity-oauth-token"
printf '{"k":"v"}' > "$cli/plugin-secrets.json"
printf data > "$cli/new-data/fixture""#,
    );
    let output = run_wrapper(&env, &fixture)
        .env("AGY_TEST_CLI", &cli)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(
        fs::read(cli.join("jetbox_summaries_proto.pb")).unwrap(),
        b"new proto"
    );
    assert_eq!(fs::read(cli.join("history.jsonl")).unwrap(), b"new");
    assert_eq!(fs::read(cli.join("new-data/fixture")).unwrap(), b"data");
    assert!(!cli.join("new-mixed").exists());
    assert_eq!(
        fs::read(cli.join("plugin-secrets.json")).unwrap(),
        b"{\"k\":\"v\"}"
    );
    assert_eq!(
        fs::metadata(cli.join("plugin-secrets.json"))
            .unwrap()
            .permissions()
            .mode()
            & 0o777,
        0o600
    );
    assert!(!cli.join("antigravity-oauth-token.synthetic.tmp").exists());
    assert!(session_paths(&env).is_empty());
}

#[test]
fn large_conversation_directories_are_shared_without_copying() {
    let tmp = tempdir().unwrap();
    let cloud = FakeCloud::start(None);
    let env = cloud.env(tmp.path());
    let home = Path::new(&env["HOME"]);
    let cli_chats = home.join(".gemini/antigravity-cli/conversations");
    let desktop_chats = home.join(".gemini/antigravity/conversations");
    fs::create_dir_all(&cli_chats).unwrap();
    fs::create_dir_all(&desktop_chats).unwrap();
    let old = fs::File::create(cli_chats.join("old.db")).unwrap();
    old.set_len(8 * 1024 * 1024).unwrap();
    let cli_legacy = home.join(".gemini/antigravity-cli/cascade");
    fs::create_dir(&cli_legacy).unwrap();
    fs::write(cli_legacy.join("legacy.db"), b"leave legacy intact").unwrap();
    fs::write(home.join(".gitconfig"), "[include]\npath = .git-extra\n").unwrap();
    fs::write(
        home.join(".git-extra"),
        "[core]\neditor = synthetic-editor\n",
    )
    .unwrap();
    let outside = tmp.path().join("outside");
    fs::create_dir(&outside).unwrap();
    symlink(&outside, home.join(".gemini/antigravity/brain")).unwrap();

    let fixture = fake_script(
        tmp.path(),
        r#"cli="$HOME/.gemini/antigravity-cli/conversations"
desktop="$HOME/.gemini/antigravity/conversations"
test -L "$cli"
test "$XDG_CONFIG_HOME" = "$AGY_TEST_HOME/.config"
test ! -e "$HOME/.gemini/antigravity-cli/cascade"
test -L "$desktop"
test -L "$HOME/.gemini/antigravity/brain"
test "$(git config --get core.editor)" = synthetic-editor
test "$(wc -c < "$cli/old.db" | tr -d ' ')" = 8388608
printf new > "$cli/new.db"
test -f "$AGY_TEST_HOME/.gemini/antigravity-cli/conversations/new.db"
printf desktop > "$desktop/new.db"
printf skill > "$HOME/.gemini/antigravity-cli/skills/new.md"
printf brain > "$HOME/.gemini/antigravity-cli/brain/new.md""#,
    );
    let mut command = run_wrapper(&env, &fixture);
    command.env("AGY_TEST_HOME", home.canonicalize().unwrap());
    // The child can write small state files, but staging the sparse database must fail.
    unsafe {
        command.pre_exec(|| {
            let mut limit = libc::rlimit {
                rlim_cur: 0,
                rlim_max: 0,
            };
            if libc::getrlimit(libc::RLIMIT_FSIZE, &mut limit) != 0 {
                return Err(std::io::Error::last_os_error());
            }
            limit.rlim_cur = limit.rlim_cur.min(128 * 1024);
            if libc::setrlimit(libc::RLIMIT_FSIZE, &limit) != 0 {
                return Err(std::io::Error::last_os_error());
            }
            Ok(())
        });
    }
    let output = command.output().unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(fs::read(cli_chats.join("new.db")).unwrap(), b"new");
    assert_eq!(fs::read(desktop_chats.join("new.db")).unwrap(), b"desktop");
    assert_eq!(
        fs::read(cli_legacy.join("legacy.db")).unwrap(),
        b"leave legacy intact"
    );
    assert_eq!(
        fs::read(home.join(".gemini/antigravity-cli/skills/new.md")).unwrap(),
        b"skill"
    );
    assert_eq!(
        fs::read(home.join(".gemini/antigravity-cli/brain/new.md")).unwrap(),
        b"brain"
    );
    assert!(session_paths(&env).is_empty());
}

#[test]
fn legacy_cascade_moves_to_the_same_conversations_directory_plain_agy_uses() {
    use std::os::unix::fs::MetadataExt;

    let tmp = tempdir().unwrap();
    let cloud = FakeCloud::start(None);
    let env = cloud.env(tmp.path());
    let cli = Path::new(&env["HOME"]).join(".gemini/antigravity-cli");
    let legacy = cli.join("cascade");
    fs::create_dir_all(&legacy).unwrap();
    fs::write(legacy.join("old.db"), b"existing chat").unwrap();
    let original_inode = fs::metadata(&legacy).unwrap().ino();

    let fixture = fake_script(
        tmp.path(),
        r#"cli="$HOME/.gemini/antigravity-cli"
test ! -e "$cli/cascade"
test -L "$cli/conversations"
test "$(cat "$cli/conversations/old.db")" = 'existing chat'
printf new > "$cli/conversations/new.db""#,
    );
    let output = run_wrapper(&env, &fixture).output().unwrap();
    assert!(output.status.success(), "{output:?}");
    assert!(!legacy.exists());
    let current = cli.join("conversations");
    assert_eq!(fs::metadata(&current).unwrap().ino(), original_inode);
    assert_eq!(fs::read(current.join("new.db")).unwrap(), b"new");
    assert!(session_paths(&env).is_empty());
}

#[test]
fn proxy_child() {
    let Some(ack) = std::env::var_os("AGY_TEST_ACK") else {
        return;
    };
    let home = PathBuf::from(std::env::var_os("HOME").unwrap());
    let ca = PathBuf::from(std::env::var_os("AGY_CA_CERT").unwrap());
    let onboarding = home.join(".gemini/antigravity-cli/cache/onboarding.json");
    assert_eq!(
        fs::read_to_string(&onboarding).unwrap(),
        r#"{"onboardingComplete":false,"consumerOnboardingComplete":true}"#
    );
    assert_eq!(
        fs::read_to_string(onboarding.with_file_name("acp-auth-state.json")).unwrap(),
        "personal sign-in cache"
    );
    let config = PathBuf::from(std::env::var_os("XDG_CONFIG_HOME").unwrap());
    assert_eq!(
        fs::read_to_string(config.join("git/config")).unwrap(),
        "synthetic git config"
    );
    assert_eq!(
        fs::read_to_string(config.join("gh/hosts.yml")).unwrap(),
        "synthetic gh login"
    );
    for entry in [".gitconfig", ".npmrc", ".ssh", ".cargo", ".rustup", ".npm"] {
        assert!(home.join(entry).is_symlink());
    }
    let mode = |path: &Path| fs::metadata(path).unwrap().permissions().mode() & 0o777;
    assert_eq!(mode(home.parent().unwrap()), 0o700);
    assert_eq!(mode(&home), 0o700);
    assert_eq!(mode(&home.join(TOKEN_PATH)), 0o600);
    assert_eq!(mode(&ca), 0o600);
    assert!(!ca.with_file_name("ca-key.pem").exists());
    let token: Value = serde_json::from_slice(&fs::read(home.join(TOKEN_PATH)).unwrap()).unwrap();
    assert_eq!(token["token"]["access_token"], "pdd-agy-placeholder");
    assert_eq!(token["token"]["refresh_token"], "");
    assert_eq!(token["id_token_email"], "agy@pdd.invalid");
    assert!(!home
        .join(".gemini/antigravity-cli/mcp_config.json")
        .exists());
    for key in [
        "PDD_TOKEN",
        "AGY_ADC_AUTH",
        "GEMINI_API_KEY",
        "AGY_LLM_GATEWAY_API_KEY",
    ] {
        assert!(std::env::var_os(key).is_none(), "{key}");
    }
    assert_eq!(
        std::env::var("GITHUB_TOKEN").unwrap(),
        "personal-github-token"
    );
    assert_eq!(
        std::env::var("AGY_CLI_DISABLE_AUTO_UPDATE").unwrap(),
        "true"
    );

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
    assert!(raw("play.googleapis.com:8443", true).0.contains("403"));
    assert!(raw(
        "antigravity-cli-auto-updater-974169037036.us-central1.run.app:443",
        true
    )
    .0
    .contains("403"));
    assert!(raw("daily-cloudcode-pa.googleapis.com:8443", true)
        .0
        .contains("403"));

    let ca_pem = fs::read(&ca).unwrap();
    let mut roots = rustls::RootCertStore::empty();
    roots
        .add(CertificateDer::from_pem_slice(&ca_pem).unwrap())
        .unwrap();
    let tls = Arc::new(
        rustls::ClientConfig::builder_with_provider(Arc::new(
            rustls::crypto::ring::default_provider(),
        ))
        .with_safe_default_protocol_versions()
        .unwrap()
        .with_root_certificates(roots)
        .with_no_client_auth(),
    );
    for (connect_host, host_header, path, expected) in [
        (
            "daily-cloudcode-pa.googleapis.com",
            "www.googleapis.com",
            "/v1internal:loadCodeAssist",
            "400",
        ),
        (
            "daily-cloudcode-pa.googleapis.com",
            "daily-cloudcode-pa.googleapis.com",
            "/%2e%2e/%2e%2e/accounts",
            "400",
        ),
    ] {
        let (status, tunnel) = raw(&format!("{connect_host}:443"), true);
        assert!(status.contains("200"));
        let connection =
            rustls::ClientConnection::new(tls.clone(), ServerName::try_from(connect_host).unwrap())
                .unwrap();
        let mut stream = rustls::StreamOwned::new(connection, tunnel.into_inner());
        write!(stream, "POST {path} HTTP/1.1\r\nHost: {host_header}\r\nContent-Length: 0\r\nConnection: close\r\n\r\n").unwrap();
        let mut response = String::new();
        BufReader::new(stream).read_line(&mut response).unwrap();
        assert!(response.contains(expected), "{path}: {response}");
    }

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

    let client = proxy_client();
    let telemetry = client
        .post("https://play.googleapis.com/log")
        .body("synthetic telemetry")
        .send()
        .unwrap();
    assert_eq!(telemetry.status().as_u16(), 200);
    assert_eq!(telemetry.text().unwrap(), "");
    let telemetry_json = client
        .post("https://play.googleapis.com/log?format=json")
        .header("content-type", "application/json")
        .body("{}")
        .send()
        .unwrap();
    assert_eq!(telemetry_json.status().as_u16(), 200);
    assert_eq!(telemetry_json.text().unwrap(), "{}");
    let mut stream = client
        .post("https://daily-cloudcode-pa.googleapis.com/v1internal:streamGenerateContent?alt=sse")
        .bearer_auth("pdd-agy-placeholder")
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
    let settings = home.join(".gemini/antigravity-cli/settings.json");
    assert!(settings.is_symlink());
    let replacement = settings.with_extension("tmp");
    fs::write(&replacement, r#"{"changed":true}"#).unwrap();
    fs::rename(replacement, settings).unwrap();
    let mcp = home.join(".gemini/config/mcp_config.json");
    assert_eq!(fs::read_to_string(&mcp).unwrap(), r#"{"owner":"opening"}"#);
    let replacement = mcp.with_extension("tmp");
    fs::write(&replacement, r#"{"owner":"session edit"}"#).unwrap();
    fs::rename(replacement, &mcp).unwrap();
    fs::write(
        std::env::var_os("AGY_TEST_PERSONAL_MCP").unwrap(),
        r#"{"owner":"outside edit"}"#,
    )
    .unwrap();
    fs::write(
        onboarding,
        r#"{"onboardingComplete":true,"consumerOnboardingComplete":false}"#,
    )
    .unwrap();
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
fn gateway_rejection_child() {
    let Ok(expected) = std::env::var("AGY_TEST_GATEWAY_STATUS") else {
        return;
    };
    let response = proxy_client()
        .get("https://daily-cloudcode-pa.googleapis.com/v1internal:loadCodeAssist")
        .bearer_auth("pdd-agy-placeholder")
        .send()
        .unwrap();
    assert_eq!(response.status().as_u16().to_string(), expected);
    if expected == "200" {
        assert!(response
            .text()
            .unwrap()
            .contains("Your AI credits balance is too low to continue"));
    } else {
        assert_eq!(response.headers()["content-type"], "application/json");
        assert_eq!(
            response.json::<Value>().unwrap(),
            json!({"error":"synthetic gateway rejection"})
        );
    }
}

fn session_paths(env: &BTreeMap<String, String>) -> Vec<PathBuf> {
    let state = Path::new(&env["PDD_STATE_DIR"]);
    let mut out: Vec<PathBuf> = fs::read_dir(state.join("agy-rt"))
        .into_iter()
        .flatten()
        .flatten()
        .filter(|entry| entry.file_name().to_string_lossy().starts_with("s-"))
        .map(|entry| entry.path())
        .collect();
    out.extend(
        fs::read_dir(state.join("agy-runtime"))
            .into_iter()
            .flatten()
            .flatten()
            .filter(|entry| entry.file_name().to_string_lossy().starts_with("session-"))
            .map(|entry| entry.path()),
    );
    out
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
    assert_eq!(cloud.captured.lock().unwrap().releases.len(), 0);
    assert_eq!(session_paths(&env).len(), 1);
    signal(&mut second, libc::SIGTERM);
    assert_eq!(second.wait().unwrap().code(), Some(143));
    assert_eq!(cloud.captured.lock().unwrap().releases, [LEASE]);
    assert!(session_paths(&env).is_empty());

    let ready3 = tmp.path().join("three");
    let mut third = run_wrapper(&env, &fixture).arg(&ready3).spawn().unwrap();
    wait_for(|| ready3.exists());
    third.kill().unwrap();
    third.wait().unwrap();
    wait_for(|| {
        session_paths(&env).is_empty() && cloud.captured.lock().unwrap().releases.len() == 2
    });
}

struct RunningAgy {
    child: Option<Child>,
    lease_path: PathBuf,
}

impl RunningAgy {
    fn start(
        dir: &Path,
        env: &BTreeMap<String, String>,
        name: &str,
        preferred: Option<&str>,
        gateway_status: Option<u16>,
    ) -> Self {
        let ready = dir.join(name);
        let fixture_dir = dir.join(format!("{name}-fixture"));
        fs::create_dir(&fixture_dir).unwrap();
        let fixture = fake_script(
            &fixture_dir,
            r#"if [ -n "${AGY_TEST_GATEWAY_STATUS:-}" ]; then
    "$AGY_TEST_EXE" --exact gateway_rejection_child --nocapture
fi
printf '%s' "$HOME" > "$1.tmp"
mv "$1.tmp" "$1"
exec sleep 30"#,
        );
        let mut command = run_wrapper(env, &fixture);
        command.env("AGY_TEST_EXE", std::env::current_exe().unwrap());
        if let Some(label) = preferred {
            command.args(["--account", label]);
        }
        if let Some(status) = gateway_status {
            command.env("AGY_TEST_GATEWAY_STATUS", status.to_string());
        }
        let mut session = Self {
            child: Some(command.arg(&ready).spawn().unwrap()),
            lease_path: PathBuf::new(),
        };
        wait_for(|| {
            let child = session.child.as_mut().unwrap();
            if child.try_wait().unwrap().is_some() {
                panic!(
                    "pdd-agy exited before readiness: {:?}",
                    session.child.take().unwrap().wait_with_output().unwrap()
                );
            }
            ready.exists()
        });
        let home = PathBuf::from(fs::read_to_string(ready).unwrap());
        let session_path = home.parent().unwrap();
        let group = read_record(&session_path.join("membership.json"))["group"]
            .as_str()
            .unwrap()
            .to_owned();
        session.lease_path = Path::new(&env["PDD_STATE_DIR"])
            .join("agy-runtime")
            .join(format!("lease-{group}"))
            .join("lease.json");
        session
    }

    fn lease(&self) -> Value {
        read_record(&self.lease_path)
    }

    fn stop(mut self) {
        let mut child = self.child.take().unwrap();
        signal(&mut child, libc::SIGTERM);
        let output = child.wait_with_output().unwrap();
        assert_eq!(output.status.code(), Some(143), "{output:?}");
    }
}

impl Drop for RunningAgy {
    fn drop(&mut self) {
        if let Some(mut child) = self.child.take() {
            let _ = child.kill();
            let _ = child.wait();
        }
    }
}

fn read_record(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

fn shared_path(env: &BTreeMap<String, String>) -> PathBuf {
    Path::new(&env["PDD_STATE_DIR"]).join("agy-runtime/shared.json")
}

fn assert_split_and_released(cloud: &FakeCloud, first: RunningAgy, second: RunningAgy) {
    assert_eq!(first.lease()["lease_id"], LEASE_A);
    assert_eq!(first.lease()["account_id"], "acc_a");
    assert_eq!(second.lease()["lease_id"], LEASE_B);
    assert_eq!(second.lease()["account_id"], "acc_b");
    let shared = second
        .lease_path
        .parent()
        .unwrap()
        .with_file_name("shared.json");
    let pointer = read_record(&shared);
    assert_eq!(cloud.captured.lock().unwrap().leases.len(), 2);
    assert!(cloud.captured.lock().unwrap().releases.is_empty());
    first.stop();
    assert_eq!(cloud.captured.lock().unwrap().releases, [LEASE_A]);
    assert_eq!(second.lease()["lease_id"], LEASE_B);
    assert_eq!(read_record(&shared), pointer);
    second.stop();
    assert_eq!(cloud.captured.lock().unwrap().releases, [LEASE_A, LEASE_B]);
    assert!(!shared.exists());
}

fn age_lease_heartbeat(lease_path: &Path) {
    let mut lease = read_record(lease_path);
    lease["last_heartbeat_at"] = json!("2020-01-01T00:00:00Z");
    fs::write(lease_path, serde_json::to_vec(&lease).unwrap()).unwrap();
}

#[test]
fn shared_launch_leaves_a_cooling_seat_even_when_its_heartbeat_succeeds() {
    let tmp = tempdir().unwrap();
    let cloud = FakeCloud::start(None);
    let env = cloud.env(tmp.path());
    let mut seat_a = pool_account("acc_a", "pool-a");
    cloud.captured.lock().unwrap().pool = Some(vec![seat_a.clone()]);
    let first = RunningAgy::start(tmp.path(), &env, "first", None, None);
    age_lease_heartbeat(&first.lease_path);
    seat_a["state"] = json!("cooling");
    {
        let mut state = cloud.captured.lock().unwrap();
        state.pool = Some(vec![seat_a, pool_account("acc_b", "pool-b")]);
        state.heartbeat_account_id = Some("acc_a".into());
    }
    let second = RunningAgy::start(tmp.path(), &env, "second", None, None);
    assert_eq!(cloud.captured.lock().unwrap().heartbeats, [LEASE_A]);
    assert_eq!(first.lease()["invalidated"], true);
    assert_split_and_released(&cloud, first, second);
}

#[test]
fn shared_launch_fails_open_for_a_transient_list_error_only_with_a_good_heartbeat() {
    for (heartbeat_status, list_status, reuse) in [
        (None, 503, true),
        (Some(503), 503, false),
        (None, 401, false),
        (None, 403, false),
        (None, 404, false),
    ] {
        let tmp = tempdir().unwrap();
        let cloud = FakeCloud::start(None);
        let env = cloud.env(tmp.path());
        cloud.captured.lock().unwrap().pool = Some(vec![pool_account("acc_a", "pool-a")]);
        let first = RunningAgy::start(tmp.path(), &env, "first", None, None);
        age_lease_heartbeat(&first.lease_path);
        {
            let mut state = cloud.captured.lock().unwrap();
            state.heartbeat_status = heartbeat_status;
            state.list_status = Some(list_status);
            state
                .pool
                .as_mut()
                .unwrap()
                .push(pool_account("acc_b", "pool-b"));
        }
        let second = RunningAgy::start(tmp.path(), &env, "second", None, None);
        if reuse {
            assert_eq!(first.lease_path, second.lease_path);
            assert_eq!(cloud.captured.lock().unwrap().leases.len(), 1);
            first.stop();
            second.stop();
            assert_eq!(cloud.captured.lock().unwrap().releases, [LEASE_A]);
        } else {
            assert_eq!(first.lease()["invalidated"], true);
            assert_split_and_released(&cloud, first, second);
        }
    }
}

#[test]
fn terminal_heartbeat_errors_override_a_healthy_account_list() {
    for status in [401, 403, 404, 409, 429] {
        let tmp = tempdir().unwrap();
        let cloud = FakeCloud::start(None);
        let env = cloud.env(tmp.path());
        cloud.captured.lock().unwrap().pool = Some(vec![pool_account("acc_a", "pool-a")]);
        let first = RunningAgy::start(tmp.path(), &env, "first", None, None);
        age_lease_heartbeat(&first.lease_path);
        {
            let mut state = cloud.captured.lock().unwrap();
            state.heartbeat_status = Some(status);
            state
                .pool
                .as_mut()
                .unwrap()
                .push(pool_account("acc_b", "pool-b"));
        }
        let second = RunningAgy::start(tmp.path(), &env, "second", None, None);
        assert_eq!(
            first.lease()["invalidated"],
            true,
            "heartbeat HTTP {status}"
        );
        assert_split_and_released(&cloud, first, second);
    }
}

#[test]
fn gateway_rejection_invalidates_unpinned_group_before_forwarding_response() {
    for (status, lease_invalid_header, expect_invalidated) in
        [(429, false, true), (401, false, true), (403, false, false)]
    {
        let tmp = tempdir().unwrap();
        let cloud = FakeCloud::start(None);
        let env = cloud.env(tmp.path());
        {
            let mut state = cloud.captured.lock().unwrap();
            state.pool = Some(vec![pool_account("acc_a", "pool-a")]);
            state.gateway_status = Some(status);
            state.gateway_lease_invalid = lease_invalid_header;
        }
        let first = RunningAgy::start(tmp.path(), &env, "first", None, Some(status));
        if expect_invalidated {
            assert!(
                !shared_path(&env).exists(),
                "gateway HTTP {status} (lease_invalid={lease_invalid_header})"
            );
            assert_eq!(first.lease()["invalidated"], true);
            cloud
                .captured
                .lock()
                .unwrap()
                .pool
                .as_mut()
                .unwrap()
                .push(pool_account("acc_b", "pool-b"));
            let second = RunningAgy::start(tmp.path(), &env, "second", None, None);
            assert_split_and_released(&cloud, first, second);
        } else {
            assert!(
                shared_path(&env).is_file(),
                "gateway HTTP {status} without X-PDD-Lease-Invalid: 1 must keep shared.json intact"
            );
            assert_eq!(first.lease()["invalidated"], false);
            first.stop();
        }
    }

    // 403 WITH X-PDD-Lease-Invalid: 1 invalidates the old lease AND re-acquires a fresh
    // shared lease mid-session in SessionProxy when another seat is available!
    let tmp = tempdir().unwrap();
    let cloud = FakeCloud::start(None);
    let env = cloud.env(tmp.path());
    {
        let mut state = cloud.captured.lock().unwrap();
        state.pool = Some(vec![
            pool_account("acc_b", "pool-b"),
            pool_account("acc_a", "pool-a"),
        ]);
        state.gateway_status = Some(403);
        state.gateway_lease_invalid = true;
    }
    let first = RunningAgy::start(tmp.path(), &env, "first", None, Some(403));
    wait_for(|| cloud.captured.lock().unwrap().leases.len() >= 2);
    assert!(
        shared_path(&env).is_file(),
        "mid-session re-acquire should publish the new shared lease"
    );
    let new_group = read_record(&shared_path(&env))["group"]
        .as_str()
        .unwrap()
        .to_string();
    let new_lease = read_record(
        &Path::new(&env["PDD_STATE_DIR"])
            .join("agy-runtime")
            .join(format!("lease-{new_group}"))
            .join("lease.json"),
    );
    assert_eq!(new_lease["lease_id"], LEASE_B);
    assert_eq!(new_lease["account_id"], "acc_b");
    first.stop();
}

#[test]
fn accepting_an_agy_invite_releases_only_the_local_shared_pointer() {
    let tmp = tempdir().unwrap();
    let cloud = FakeCloud::start(None);
    let env = cloud.env(tmp.path());
    cloud.captured.lock().unwrap().pool = Some(vec![pool_account("acc_a", "pool-a")]);
    let first = RunningAgy::start(tmp.path(), &env, "first", None, None);
    assert!(shared_path(&env).is_file());
    let state_path = Path::new(&env["PDD_STATE_DIR"]).join("accounts-state.json");
    fs::write(
        &state_path,
        json!({
            "enrolled": true, "providers": ["agy"],
            "reauth": { "acc_b": { "marked_at": "2026-12-12T11:30:00Z" } }
        })
        .to_string(),
    )
    .unwrap();
    let outcome = run_accounts_cli_guarded(&AccountsCliInput {
        command_id: "accounts.accept",
        operands: &["inv_pool_b".into()],
        options: &BTreeMap::new(),
        cwd: tmp.path(),
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(outcome.exit_code(), 0);
    assert!(read_record(&state_path)["reauth"].get("acc_b").is_none());
    assert_eq!(cloud.captured.lock().unwrap().accepts, 1);
    assert!(!shared_path(&env).exists());
    assert_eq!(first.lease()["invalidated"], false);
    assert_eq!(session_paths(&env).len(), 1);
    let second = RunningAgy::start(tmp.path(), &env, "second", None, None);
    assert_split_and_released(&cloud, first, second);
}

#[test]
fn pinned_gateway_rejection_preserves_unrelated_shared_group() {
    let tmp = tempdir().unwrap();
    let cloud = FakeCloud::start(None);
    let env = cloud.env(tmp.path());
    {
        let mut state = cloud.captured.lock().unwrap();
        state.pool = Some(vec![
            pool_account("acc_a", "pool-a"),
            pool_account("acc_b", "pool-b"),
        ]);
        state.gateway_status = Some(429);
    }
    let shared = RunningAgy::start(tmp.path(), &env, "shared", None, None);
    let pointer = read_record(&shared_path(&env));
    let pinned = RunningAgy::start(tmp.path(), &env, "pinned", Some("pool-a"), Some(429));
    assert_eq!(read_record(&shared_path(&env)), pointer);
    assert_eq!(pinned.lease()["invalidated"], false);
    assert_split_and_released(&cloud, pinned, shared);
}

#[test]
fn join_uses_the_rebound_account_id_and_persists_the_heartbeat() {
    let tmp = tempdir().unwrap();
    let cloud = FakeCloud::start(None);
    let env = cloud.env(tmp.path());
    cloud.captured.lock().unwrap().pool = Some(vec![pool_account("acc_a", "pool-a")]);
    let first = RunningAgy::start(tmp.path(), &env, "first", None, None);
    age_lease_heartbeat(&first.lease_path);
    {
        let mut state = cloud.captured.lock().unwrap();
        state.pool = Some(vec![pool_account("acc_b", "pool-b")]);
        state.heartbeat_account_id = Some("acc_b".into());
    }
    let second = RunningAgy::start(tmp.path(), &env, "second", None, None);
    assert_eq!(first.lease_path, second.lease_path);
    assert_eq!(second.lease()["lease_id"], LEASE_A);
    assert_eq!(second.lease()["account_id"], "acc_b");
    assert_eq!(second.lease()["expires_at"], "2098-01-01T00:00:00Z");
    assert_eq!(cloud.captured.lock().unwrap().leases.len(), 1);
    first.stop();
    assert!(cloud.captured.lock().unwrap().releases.is_empty());
    second.stop();
    assert_eq!(cloud.captured.lock().unwrap().releases, [LEASE_A]);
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
    let enrollment = Path::new(&env["PDD_STATE_DIR"]).join("agy-enrollment");
    let abandoned = enrollment.join("login-2147483647-0011223344556677");
    let live = enrollment.join(format!("login-{}-0011223344556677", std::process::id()));
    fs::create_dir_all(abandoned.join(TOKEN_PATH).parent().unwrap()).unwrap();
    fs::write(abandoned.join(TOKEN_PATH), &plaintext).unwrap();
    fs::create_dir(&live).unwrap();
    fs::set_permissions(&enrollment, fs::Permissions::from_mode(0o700)).unwrap();
    let options = BTreeMap::from([
        ("--provider".into(), AccountsOptionValue::Text("agy".into())),
        (
            "--label".into(),
            AccountsOptionValue::Text("test-agy".into()),
        ),
        ("--replace".into(), AccountsOptionValue::Flag(true)),
    ]);
    let state_path = Path::new(&env["PDD_STATE_DIR"]).join("accounts-state.json");
    let mut enrollment_states = BTreeMap::new();
    for subcommand in ["accounts.import", "accounts.add", "accounts.status"] {
        if subcommand != "accounts.status" {
            fs::write(
                &state_path,
                json!({
                    "enrolled": true, "providers": ["agy"],
                    "active": { "agy": {
                        "account_id": "test-agy", "state": "reauth_required",
                        "auto_rotate": false, "pinned_while_cooling": true
                    }},
                    "reauth": {
                        "test-agy": { "marked_at": "2026-12-12T11:30:00Z" },
                        "other-seat": { "marked_at": "2026-12-12T11:30:00Z" }
                    }
                })
                .to_string(),
            )
            .unwrap();
        }
        let outcome = run_accounts_cli_guarded(&AccountsCliInput {
            command_id: subcommand,
            operands: &[],
            options: &options,
            cwd: tmp.path(),
            env: &env,
            stdin_is_tty: true,
            stdout_is_tty: true,
            stdin_text: None,
        });
        assert_eq!(
            outcome.exit_code(),
            0,
            "{subcommand} failed: message={:?}",
            outcome.message()
        );
        assert!(outcome.message().contains("fake@example.invalid"));
        assert!(!outcome.message().contains("fake-actual-refresh"));
        assert_eq!(abandoned.exists(), subcommand == "accounts.import");
        if subcommand != "accounts.status" {
            assert!(outcome.message().contains("refreshed credentials"));
            enrollment_states.insert(subcommand, read_record(&state_path));
        }
    }
    for subcommand in ["accounts.add", "accounts.import"] {
        let saved = &enrollment_states[subcommand];
        assert!(
            saved["reauth"].get("test-agy").is_none(),
            "{subcommand} kept the mark"
        );
        assert!(saved["reauth"].get("other-seat").is_some());
        assert_eq!(saved["active"]["agy"]["state"], "cooling");
        assert_eq!(saved["active"]["agy"]["pinned_while_cooling"], true);
    }
    assert!(!abandoned.exists());
    assert!(live.is_dir());
    assert_eq!(pdd_infra::redact::redact_secrets("Bearer", &[]), "Bearer");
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

#[test]
fn account_add_continues_if_an_abandoned_agy_home_cannot_be_removed() {
    if unsafe { libc::geteuid() } == 0 {
        return;
    }
    let tmp = tempdir().unwrap();
    let cloud = FakeCloud::start(None);
    let mut env = cloud.env(tmp.path());
    let root = Path::new(&env["PDD_STATE_DIR"]).join("agy-enrollment");
    let blocked = root.join("login-2147483647-0011223344556677");
    let removable = root.join("login-2147483647-1122334455667788");
    fs::create_dir_all(&blocked).unwrap();
    fs::create_dir(&removable).unwrap();
    fs::set_permissions(&root, fs::Permissions::from_mode(0o700)).unwrap();
    fs::set_permissions(&blocked, fs::Permissions::from_mode(0o000)).unwrap();

    let fake = fake_script(
        tmp.path(),
        &format!(
            r#"mkdir -p "$HOME/.gemini/antigravity-cli"
echo '{{"auth_method":"consumer","token":{{"refresh_token":"fake-sweep-test"}}}}' > "$HOME/{TOKEN_PATH}""#,
        ),
    );
    env.insert("PDD_AGY_BIN".into(), fake.to_string_lossy().into_owned());
    let outcome = run_accounts_cli_guarded(&AccountsCliInput {
        command_id: "accounts.add",
        operands: &[],
        options: &BTreeMap::from([("--provider".into(), AccountsOptionValue::Text("agy".into()))]),
        cwd: tmp.path(),
        env: &env,
        stdin_is_tty: true,
        stdout_is_tty: true,
        stdin_text: None,
    });
    fs::set_permissions(&blocked, fs::Permissions::from_mode(0o700)).unwrap();
    assert_eq!(
        outcome.exit_code(),
        0,
        "accounts.add failed: message={:?}, removable_exists={}, blocked_exists={}",
        outcome.message(),
        removable.exists(),
        blocked.exists(),
    );
    assert!(!removable.exists());
    assert_eq!(cloud.captured.lock().unwrap().enrollments.len(), 1);
}

#[cfg(target_os = "linux")]
#[test]
fn parent_cleans_up_if_the_cleanup_process_dies_first() {
    let tmp = tempdir().unwrap();
    let cloud = FakeCloud::start(None);
    let env = cloud.env(tmp.path());
    let fixture = fake_script(tmp.path(), "touch \"$1\"\nexec sleep 30");
    let ready = tmp.path().join("ready");
    let mut wrapper = run_wrapper(&env, &fixture).arg(&ready).spawn().unwrap();
    wait_for(|| ready.exists());
    let pid = wrapper.id();
    let children = fs::read_to_string(format!("/proc/{pid}/task/{pid}/children")).unwrap();
    let cleanup = children
        .split_whitespace()
        .find(|child| {
            fs::read(format!("/proc/{child}/cmdline")).is_ok_and(|cmd| {
                cmd.split(|b| *b == 0)
                    .any(|arg| arg == b"--pdd-internal-agy-cleanup")
            })
        })
        .unwrap()
        .parse::<libc::pid_t>()
        .unwrap();
    assert_eq!(unsafe { libc::kill(cleanup, libc::SIGKILL) }, 0);
    signal(&mut wrapper, libc::SIGTERM);
    assert_eq!(wrapper.wait().unwrap().code(), Some(143));
    assert!(session_paths(&env).is_empty());
    assert_eq!(cloud.captured.lock().unwrap().releases, [LEASE]);
}

fn grouped_pool_account(
    id: &str,
    label: &str,
    gem: (f64, f64, &str),
    claude: (f64, f64, &str),
) -> Value {
    json!({
        "account_id": id,
        "provider": "agy",
        "label": label,
        "state": "ready",
        "is_owner": true,
        "agy_quota_groups": [
            {
                "name": "Gemini Models",
                "buckets": [
                    { "window": "5h", "remaining_percent": gem.0 },
                    { "window": "weekly", "remaining_percent": gem.1, "reset_time": gem.2 }
                ]
            },
            {
                "name": "Claude and GPT models",
                "buckets": [
                    { "window": "5h", "remaining_percent": claude.0 },
                    { "window": "weekly", "remaining_percent": claude.1, "reset_time": claude.2 }
                ]
            }
        ]
    })
}

#[test]
fn model_group_selection_prefers_gemini_first_saves_gemini_for_claude_and_warns_on_fallback() {
    let tmp = tempdir().unwrap();
    let cloud = FakeCloud::start(None);
    let env = cloud.env(tmp.path());
    let fixture = fake_script(tmp.path(), "exit 0");

    // Scenario 1: seat-a (27% Gemini / 63% Claude) vs seat-b (0% Gemini / 45% Claude).
    cloud.captured.lock().unwrap().pool = Some(vec![
        grouped_pool_account(
            "acc_a",
            "seat-a",
            (80.0, 27.0, "2026-12-15T18:00:00Z"),
            (90.0, 63.0, "2026-12-15T18:00:00Z"),
        ),
        grouped_pool_account(
            "acc_b",
            "seat-b",
            (0.0, 0.0, "2026-12-12T18:00:00Z"),
            (100.0, 45.0, "2026-12-12T18:00:00Z"),
        ),
    ]);
    let plain = run_wrapper(&env, &fixture).output().unwrap();
    assert_eq!(plain.status.code(), Some(0));
    let claude = run_wrapper(&env, &fixture)
        .args(["--model", "claude-opus-5-5-high"])
        .output()
        .unwrap();
    assert_eq!(claude.status.code(), Some(0));
    {
        let leases = &cloud.captured.lock().unwrap().leases;
        assert_eq!(leases.len(), 2);
        assert_eq!(leases[0]["current_account_id"], "acc_a");
        assert!(leases[0].get("model_group").is_none());
        assert_eq!(leases[0]["skip_account_ids"], json!(["acc_b"]));
        assert_eq!(leases[1]["current_account_id"], "acc_b");
        assert!(leases[1].get("model_group").is_none());
        assert_eq!(leases[1]["skip_account_ids"], json!(["acc_a"]));
    }

    // Scenario 2: seat-a (34% Gemini / 0% Claude) vs seat-b (0% Gemini / 45% Claude).
    cloud.captured.lock().unwrap().pool = Some(vec![
        grouped_pool_account(
            "acc_a",
            "seat-a",
            (80.0, 34.0, "2026-12-15T18:00:00Z"),
            (0.0, 0.0, "2026-12-15T18:00:00Z"),
        ),
        grouped_pool_account(
            "acc_b",
            "seat-b",
            (0.0, 0.0, "2026-12-12T18:00:00Z"),
            (100.0, 45.0, "2026-12-12T18:00:00Z"),
        ),
    ]);
    let plain2 = run_wrapper(&env, &fixture).output().unwrap();
    assert_eq!(plain2.status.code(), Some(0));
    let claude2 = run_wrapper(&env, &fixture)
        .args(["--model", "claude-sonnet"])
        .output()
        .unwrap();
    assert_eq!(claude2.status.code(), Some(0));
    {
        let leases = &cloud.captured.lock().unwrap().leases;
        assert_eq!(leases.len(), 4);
        assert_eq!(leases[2]["current_account_id"], "acc_a");
        assert!(leases[2].get("model_group").is_none());
        assert_eq!(leases[3]["current_account_id"], "acc_b");
        assert!(leases[3].get("model_group").is_none());
    }

    // Scenario 3: Both seats at 0% Gemini, seat-b has 45% Claude -> fallback + stderr heads-up.
    cloud.captured.lock().unwrap().pool = Some(vec![
        grouped_pool_account(
            "acc_a",
            "seat-a",
            (0.0, 0.0, "2026-12-15T18:00:00Z"),
            (0.0, 0.0, "2026-12-15T18:00:00Z"),
        ),
        grouped_pool_account(
            "acc_b",
            "seat-b",
            (0.0, 0.0, "2026-12-12T18:00:00Z"),
            (100.0, 45.0, "2026-12-12T18:00:00Z"),
        ),
    ]);
    let fallback = run_wrapper(&env, &fixture).output().unwrap();
    assert_eq!(fallback.status.code(), Some(0));
    let fb_err = String::from_utf8_lossy(&fallback.stderr);
    assert!(fb_err
        .contains("All Antigravity seats are at 0% Gemini. Using seat-b (Claude/GPT 45% left)."));

    // Explicit --account seat-b honors the seat and warns when its target bucket is at 0%.
    let pinned_zero = run_wrapper(&env, &fixture)
        .args(["--account", "seat-b"])
        .output()
        .unwrap();
    assert_eq!(pinned_zero.status.code(), Some(0));
    let pin_err = String::from_utf8_lossy(&pinned_zero.stderr);
    assert!(pin_err.contains("Warning: Antigravity seat \"seat-b\" is at 0% Gemini quota."));
}

#[test]
fn labelless_legacy_lease_forces_refresh_and_http_200_low_credit_invalidates_shared() {
    let tmp = tempdir().unwrap();
    let cloud = FakeCloud::start(None);
    let env = cloud.env(tmp.path());
    cloud.captured.lock().unwrap().pool = Some(vec![grouped_pool_account(
        "acc_b",
        "seat-b",
        (90.0, 64.0, "2026-12-14T00:00:00Z"),
        (90.0, 70.0, "2026-12-14T00:00:00Z"),
    )]);

    // Seed a labelless legacy shared lease (empty account_id/label) with a live PID.
    let agy_root = Path::new(&env["PDD_STATE_DIR"]).join("agy-runtime");
    let legacy_group = "11111111-1111-4111-8111-111111111111";
    let legacy_dir = agy_root.join(format!("lease-{legacy_group}"));
    fs::create_dir_all(legacy_dir.join("pids")).unwrap();
    fs::set_permissions(&agy_root, fs::Permissions::from_mode(0o700)).unwrap();
    fs::set_permissions(&legacy_dir, fs::Permissions::from_mode(0o700)).unwrap();
    fs::write(
        legacy_dir.join("lease.json"),
        json!({
            "lease_id": LEASE_A,
            "route": format!("{}/v1/agy-gateway/{LEASE_A}", cloud.origin),
            "grant": GRANT,
            "email": "",
            "account_id": "",
            "label": "",
            "invalidated": false,
            "expires_at": "2099-01-01T00:00:00Z",
            "last_heartbeat_at": "2026-12-09T00:00:00Z"
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        legacy_dir.join("pids").join(std::process::id().to_string()),
        json!({ "pid": std::process::id() }).to_string(),
    )
    .unwrap();
    fs::write(
        agy_root.join("shared.json"),
        json!({ "group": legacy_group }).to_string(),
    )
    .unwrap();

    // Launch must NOT reuse the labelless lease; it must invalidate it and lease acc_b fresh.
    let fresh = RunningAgy::start(tmp.path(), &env, "fresh", None, None);
    assert_eq!(
        read_record(&legacy_dir.join("lease.json"))["invalidated"],
        true
    );
    assert_eq!(fresh.lease()["account_id"], "acc_b");
    assert_eq!(cloud.captured.lock().unwrap().leases.len(), 1);
    fresh.stop();

    // HTTP 200 stream carrying low-credit error must invalidate shared.json and lease.json.
    cloud.captured.lock().unwrap().gateway_stream_body = Some(
        "data: {\"error\":\"Your AI credits balance is too low to continue\"}\n\n".to_string(),
    );
    let stream_session = RunningAgy::start(tmp.path(), &env, "stream", None, Some(200));
    wait_for(|| {
        !shared_path(&env).exists() && stream_session.lease()["invalidated"] == json!(true)
    });
    stream_session.stop();
}

#[path = "support/agy_real_home_and_gc.rs"]
mod agy_real_home_and_gc;

#[path = "support/agy_proxy_oauth_passthrough_4113.rs"]
mod agy_proxy_oauth_passthrough_4113;

#[test]
fn herdr_only_reports_changes_for_this_workspace_from_the_isolated_home() {
    use std::os::unix::net::UnixListener;
    let tmp = tempdir().unwrap();
    let cloud = FakeCloud::start(None);
    let env = cloud.env(tmp.path());
    let home = Path::new(&env["HOME"]);
    let cache = home.join(".gemini/antigravity-cli/cache");
    fs::create_dir_all(&cache).unwrap();
    let cwd = tmp.path().canonicalize().unwrap();
    let workspace = cwd.to_str().unwrap();
    fs::write(
        cache.join("last_conversations.json"),
        json!({workspace:"old"}).to_string(),
    )
    .unwrap();
    let socket = tmp.path().join("pane.sock");
    let listener = UnixListener::bind(&socket).unwrap();
    listener.set_nonblocking(true).unwrap();
    let fixture = fake_script(
        tmp.path(),
        r#"
test "$HOME" != "$PERSONAL_HOME"
test "$HERDR_PANE_ID" = pane-3
test -S "$HERDR_SOCKET_PATH"
test ! -e "$HOME/.gemini/config/hooks"
index="$HOME/.gemini/antigravity-cli/cache/last_conversations.json"
printf '{"%s":"old","elsewhere":"ignored"}' "$PWD" > "$index"
sleep 0.3
printf '{"%s":"agy-42","elsewhere":"ignored"}' "$PWD" > "$index"
sleep 0.3
"#,
    );
    let output = run_wrapper(&env, &fixture)
        .current_dir(&cwd)
        .env("PERSONAL_HOME", home)
        .env("HERDR_ENV", "1")
        .env("HERDR_PANE_ID", "pane-3")
        .env("HERDR_SOCKET_PATH", &socket)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let (stream, _) = listener.accept().unwrap();
    let mut line = String::new();
    BufReader::new(stream).read_line(&mut line).unwrap();
    let message: Value = serde_json::from_str(&line).unwrap();
    assert_eq!(
        message["params"]["resume_argv"],
        json!(["pdd", "agy", "--conversation", "agy-42"])
    );
    assert!(listener.accept().is_err());
    assert!(!home.join(".gemini/config/hooks").exists());
}

#[test]
fn herdr_explicit_agy_conversation_preserves_existing_hooks_and_exit_code() {
    use std::os::unix::net::UnixListener;
    let dir = tempdir().unwrap();
    let cloud = FakeCloud::start(None);
    let env = cloud.env(dir.path());
    let hooks = Path::new(&env["HOME"]).join(".gemini/config/hooks");
    fs::create_dir_all(&hooks).unwrap();
    fs::write(hooks.join("fixture"), "untouched").unwrap();
    let socket = dir.path().join("pane.sock");
    let listener = UnixListener::bind(&socket).unwrap();
    listener.set_nonblocking(true).unwrap();
    let fixture = fake_script(
        dir.path(),
        r#"
test "$(cat "$HOME/.gemini/config/hooks/fixture")" = untouched
test "$1" = "--conversation=explicit-42"
sleep 0.2
exit 19
"#,
    );
    let output = run_wrapper(&env, &fixture)
        .arg("--conversation=explicit-42")
        .env("HERDR_ENV", "1")
        .env("HERDR_PANE_ID", "pane-3")
        .env("HERDR_SOCKET_PATH", &socket)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(19));
    let (stream, _) = listener.accept().unwrap();
    let mut line = String::new();
    BufReader::new(stream).read_line(&mut line).unwrap();
    let message: Value = serde_json::from_str(&line).unwrap();
    assert_eq!(
        message["params"]["resume_argv"],
        json!(["pdd", "agy", "--conversation", "explicit-42"])
    );
    assert_eq!(
        fs::read_to_string(hooks.join("fixture")).unwrap(),
        "untouched"
    );
}

#[test]
fn session_ended_e2e_child() {
    let Ok(mode) = std::env::var("AGY_TEST_SESSION_END_MODE") else {
        return;
    };
    let client = proxy_client();
    let plain_client = reqwest::blocking::Client::builder()
        .no_proxy()
        .timeout(Duration::from_secs(8))
        .build()
        .unwrap();

    match mode.as_str() {
        "revoked_burst" => {
            // Optional home export so the parent test can inspect lease.json & shared.json while alive.
            if let Ok(home_out) = std::env::var("AGY_TEST_HOME_OUT") {
                let home = std::env::var("HOME").unwrap();
                let tmp_out = format!("{home_out}.tmp");
                fs::write(&tmp_out, &home).unwrap();
                fs::rename(&tmp_out, &home_out).unwrap();
            }
            // Optional barrier so the test harness can observe >= 1 live heartbeat BEFORE latch.
            if let Ok(ready_file) = std::env::var("AGY_TEST_ALLOW_REVOKE_FILE") {
                let path = PathBuf::from(ready_file);
                let deadline = Instant::now() + Duration::from_secs(5);
                while !path.exists() && Instant::now() < deadline {
                    thread::sleep(Duration::from_millis(10));
                }
            }
            // 1. Trigger definitive revocation on the first gateway poll.
            let first = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:listExperiments")
                .bearer_auth("pdd-agy-placeholder")
                .body("{}")
                .send()
                .unwrap();
            assert_eq!(first.status().as_u16(), 403);
            if let Ok(marker) = std::env::var("AGY_TEST_LATCHED_MARKER") {
                fs::write(marker, "latched").unwrap();
            }

            // 2. Fire 20 rapid background polls (4 endpoints x 5 rounds) + USER_INFO_OVERRIDE_URL.
            let endpoints = [
                "/v1internal:listExperiments?key=secret_q_777",
                "/v1internal:loadCodeAssist",
                "/v1internal:fetchAvailableModels",
                "/v1internal:fetchUserInfo",
            ];
            for _ in 0..5 {
                for ep in endpoints {
                    let resp = client
                        .post(format!("https://daily-cloudcode-pa.googleapis.com{ep}"))
                        .bearer_auth("pdd-agy-placeholder")
                        .body("{}")
                        .send()
                        .unwrap();
                    assert_eq!(resp.status().as_u16(), 403);
                    assert_eq!(
                        resp.headers()
                            .get("x-pdd-lease-invalid")
                            .and_then(|v| v.to_str().ok()),
                        Some("1")
                    );
                    assert_eq!(
                        resp.headers()
                            .get("x-pdd-no-retry")
                            .and_then(|v| v.to_str().ok()),
                        Some("1")
                    );
                    assert_eq!(
                        resp.headers()
                            .get("cache-control")
                            .and_then(|v| v.to_str().ok()),
                        Some("no-store")
                    );
                    assert_eq!(
                        resp.headers()
                            .get("content-type")
                            .and_then(|v| v.to_str().ok()),
                        Some("application/json")
                    );
                    let raw = resp.text().unwrap();
                    let parsed: Value = serde_json::from_str(&raw).unwrap();
                    assert_eq!(parsed["code"], "gateway_grant_revoked");
                    assert_eq!(parsed["error"]["code"], "gateway_grant_revoked");
                    assert_eq!(parsed["detail"]["error"], "gateway_grant_revoked");
                    assert_eq!(
                        parsed["message"],
                        "Your PDD Antigravity session has ended. Start a new pdd agy session."
                    );
                    assert!(!raw.contains(LEASE));
                    assert!(!raw.contains(LEASE_A));
                    assert!(!raw.contains(GRANT));
                    assert!(!raw.contains("secret_q_777"));
                }
            }
            let uinfo_url = std::env::var("USER_INFO_OVERRIDE_URL").unwrap();
            let uinfo = plain_client
                .get(uinfo_url)
                .bearer_auth("pdd-agy-placeholder")
                .send()
                .unwrap();
            assert_eq!(uinfo.status().as_u16(), 403);

            // 3. Direct passthrough remains unblocked even after gateway latch.
            let direct = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:directAfterLatch")
                .bearer_auth("user-personal-token")
                .body("{}")
                .send()
                .unwrap();
            assert_eq!(direct.status().as_u16(), 200);
            assert_eq!(direct.json::<Value>().unwrap()["direct_ok"], true);

            // 4. Wait across multiple fast loopback heartbeat intervals to prove zero heartbeats fire after latch.
            thread::sleep(Duration::from_millis(350));
            if let Ok(done_marker) = std::env::var("AGY_TEST_DONE_BURST_MARKER") {
                let tmp_done = format!("{done_marker}.tmp");
                fs::write(&tmp_done, "done").unwrap();
                fs::rename(&tmp_done, &done_marker).unwrap();
            }
            if let Ok(exit_file) = std::env::var("AGY_TEST_ALLOW_EXIT_FILE") {
                let path = PathBuf::from(exit_file);
                let deadline = Instant::now() + Duration::from_secs(10);
                while !path.exists() && Instant::now() < deadline {
                    thread::sleep(Duration::from_millis(10));
                }
            }
        }
        "transient_and_policy" => {
            let r1 = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:policyDenied")
                .bearer_auth("pdd-agy-placeholder")
                .body("{}")
                .send()
                .unwrap();
            assert_eq!(r1.status().as_u16(), 403);
            let r2 = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:bare403")
                .bearer_auth("pdd-agy-placeholder")
                .body("{}")
                .send()
                .unwrap();
            assert_eq!(r2.status().as_u16(), 403);
            let r3 = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:loadCodeAssist")
                .bearer_auth("pdd-agy-placeholder")
                .body("{}")
                .send()
                .unwrap();
            assert_eq!(r3.status().as_u16(), 200);
            assert_eq!(r3.json::<Value>().unwrap()["healthy"], true);
        }
        "fresh_recovery" => {
            let resp = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:loadCodeAssist")
                .bearer_auth("pdd-agy-placeholder")
                .body("{}")
                .send()
                .unwrap();
            assert_eq!(resp.status().as_u16(), 200);
        }
        other => panic!("unknown AGY_TEST_SESSION_END_MODE: {other}"),
    }
}

#[test]
fn session_ended_latch_stops_background_polls_and_heartbeats_while_preserving_healthy_and_passthrough_flows(
) {
    const NOTICE: &str =
        "pdd agy: this session has ended on the server. Start a new pdd agy session.";

    // Case 1 + Case 3 + Fresh Session Recovery:
    // Revoked gateway 403 latches once, emits 1 redacted stderr line, stops heartbeats,
    // answers 20 background polls + userinfo locally (total upstream hits == 1),
    // keeps direct passthrough unblocked, and recovers cleanly in a fresh session.
    let tmp = tempdir().unwrap();
    let cloud = FakeCloud::start(None);
    let env = cloud.env(tmp.path());
    {
        let mut state = cloud.captured.lock().unwrap();
        state.pool = Some(vec![pool_account("acc_a", "pool-a")]);
        state.gateway_status = Some(403);
        state.gateway_lease_invalid = true;
        state.gateway_no_retry = true;
        state.gateway_error_code = Some("gateway_grant_revoked".into());
    }
    let fixture = fake_script(
        tmp.path(),
        r#"exec "$AGY_TEST_EXE" --exact session_ended_e2e_child --nocapture"#,
    );
    let home_out = tmp.path().join("unpinned-home");
    let marker = tmp.path().join("latched-marker");
    let done_burst = tmp.path().join("done-burst");
    let allow_revoke = tmp.path().join("allow-revoke");
    let allow_exit = tmp.path().join("allow-exit");
    let mut child = run_wrapper(&env, &fixture)
        .env("AGY_TEST_EXE", std::env::current_exe().unwrap())
        .env("AGY_TEST_SESSION_END_MODE", "revoked_burst")
        .env("AGY_TEST_HOME_OUT", &home_out)
        .env("AGY_TEST_LATCHED_MARKER", &marker)
        .env("AGY_TEST_DONE_BURST_MARKER", &done_burst)
        .env("AGY_TEST_ALLOW_REVOKE_FILE", &allow_revoke)
        .env("AGY_TEST_ALLOW_EXIT_FILE", &allow_exit)
        .env("PDD_AGY_HEARTBEAT_INTERVAL_MS", "50")
        .env(
            "PDD_AGY_DIRECT_UPSTREAM_URL",
            format!("{}/direct", cloud.origin),
        )
        .spawn()
        .unwrap();
    // Prove the background heartbeat loop is genuinely firing and lease/shared.json are active BEFORE revocation!
    wait_for(|| {
        home_out.exists()
            && cloud
                .captured
                .lock()
                .unwrap()
                .heartbeat_instants
                .iter()
                .any(|(id, _)| id == LEASE_A)
    });
    let session_home = PathBuf::from(fs::read_to_string(&home_out).unwrap());
    let group = read_record(&session_home.parent().unwrap().join("membership.json"))["group"]
        .as_str()
        .unwrap()
        .to_owned();
    let lease_path = Path::new(&env["PDD_STATE_DIR"])
        .join("agy-runtime")
        .join(format!("lease-{group}"))
        .join("lease.json");
    assert!(
        shared_path(&env).exists(),
        "shared.json must exist before revocation"
    );
    assert_eq!(
        read_record(&lease_path)["invalidated"],
        false,
        "lease.json must start un-invalidated before revocation"
    );

    fs::write(&allow_revoke, "go").unwrap();
    wait_for(|| marker.exists());
    let marker_observed_at = Instant::now();
    wait_for(|| done_burst.exists());

    // Assert live invalidation, shared.json removal, and heartbeat shutdown WHILE CHILD IS STILL ALIVE!
    assert!(
        child.try_wait().unwrap().is_none(),
        "child must still be alive when verifying latch-time invalidation"
    );
    assert!(
        !shared_path(&env).exists(),
        "shared.json must be cleared immediately on session end while child is still alive"
    );
    assert_eq!(
        read_record(&lease_path)["invalidated"],
        true,
        "lease.json must be marked invalidated immediately on session end while child is still alive"
    );
    let hb_count_after_burst = {
        let state = cloud.captured.lock().unwrap();
        assert_eq!(
            state.requests.len(),
            1,
            "only the initial 403 may reach upstream; all 20 follow-up polls + userinfo must stay local"
        );
        assert_eq!(
            state.direct_requests.len(),
            1,
            "direct passthrough must stay unblocked even after gateway latch"
        );
        let first_403_at = state
            .first_gateway_403_at
            .expect("server must record exact first 403 timestamp");
        assert!(
            state
                .heartbeat_instants
                .iter()
                .any(|(id, t)| id == LEASE_A && *t <= first_403_at),
            "at least one heartbeat must have run before the 403 revocation"
        );
        let after_403 = state
            .heartbeat_instants
            .iter()
            .filter(|(id, t)| id == LEASE_A && *t > first_403_at)
            .count();
        assert!(
            after_403 <= 1,
            "at most 1 already-in-flight heartbeat may land right after server sent 403; got {after_403}"
        );
        let after_marker_settle = state
            .heartbeat_instants
            .iter()
            .filter(|(id, t)| id == LEASE_A && *t > marker_observed_at + Duration::from_millis(100))
            .count();
        assert_eq!(
            after_marker_settle, 0,
            "heartbeat loop must stop completely after observed latch completion"
        );
        state
            .heartbeat_instants
            .iter()
            .filter(|(id, _)| id == LEASE_A)
            .count()
    };
    // Confirm stability across >2 additional 50ms heartbeat intervals while child stays alive.
    thread::sleep(Duration::from_millis(150));
    assert!(child.try_wait().unwrap().is_none());
    assert_eq!(
        cloud
            .captured
            .lock()
            .unwrap()
            .heartbeat_instants
            .iter()
            .filter(|(id, _)| id == LEASE_A)
            .count(),
        hb_count_after_burst,
        "heartbeat count must remain flat across two full extra intervals while child stays alive"
    );

    fs::write(&allow_exit, "exit").unwrap();
    let output = child.wait_with_output().unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "revoked_burst failed: stdout={} stderr={stderr}",
        String::from_utf8_lossy(&output.stdout)
    );
    assert_eq!(
        stderr.matches(NOTICE).count(),
        1,
        "stderr must print the session-ended notice exactly once, got: {stderr:?}"
    );
    assert!(!stderr.contains(LEASE_A));
    assert!(!stderr.contains(GRANT));

    // Fresh session recovers cleanly on a healthy gateway!
    {
        let mut state = cloud.captured.lock().unwrap();
        state.gateway_status = None;
        state.gateway_lease_invalid = false;
        state.gateway_no_retry = false;
        state.gateway_error_code = None;
        state.requests.clear();
    }
    let recovery = run_wrapper(&env, &fixture)
        .env("AGY_TEST_EXE", std::env::current_exe().unwrap())
        .env("AGY_TEST_SESSION_END_MODE", "fresh_recovery")
        .output()
        .unwrap();
    assert!(
        recovery.status.success(),
        "fresh_recovery failed: {}",
        String::from_utf8_lossy(&recovery.stderr)
    );
    assert_eq!(cloud.captured.lock().unwrap().requests.len(), 1);
    assert_eq!(
        String::from_utf8_lossy(&recovery.stderr)
            .matches(NOTICE)
            .count(),
        0
    );

    // Case 2: Policy denial 403 (gateway_request_rejected + X-PDD-No-Retry: 1) and
    // transient bare 403 (permission_denied) preserve a healthy session.
    let tmp2 = tempdir().unwrap();
    let cloud2 = FakeCloud::start(None);
    let env2 = cloud2.env(tmp2.path());
    {
        let mut state = cloud2.captured.lock().unwrap();
        state.pool = Some(vec![pool_account("acc_a", "pool-a")]);
        state.gateway_policy_and_transient_mode = true;
    }
    let fixture2 = fake_script(
        tmp2.path(),
        r#"exec "$AGY_TEST_EXE" --exact session_ended_e2e_child --nocapture"#,
    );
    let transient = run_wrapper(&env2, &fixture2)
        .env("AGY_TEST_EXE", std::env::current_exe().unwrap())
        .env("AGY_TEST_SESSION_END_MODE", "transient_and_policy")
        .output()
        .unwrap();
    let transient_stderr = String::from_utf8_lossy(&transient.stderr);
    assert!(
        transient.status.success(),
        "transient_and_policy failed: {transient_stderr}"
    );
    assert_eq!(
        cloud2.captured.lock().unwrap().requests.len(),
        3,
        "policy denial + bare 403 + healthy 200 must all reach upstream"
    );
    assert_eq!(transient_stderr.matches(NOTICE).count(), 0);

    // Case 4 (Pinned session isolation): with an unrelated active shared session in shared.json,
    // a pinned --account session ending on 403 gateway_grant_revoked latches itself, stops its own
    // heartbeats, emits 1 stderr notice, blocks all 20 follow-up polls locally, and leaves the
    // unrelated shared.json completely untouched!
    let tmp3 = tempdir().unwrap();
    let cloud3 = FakeCloud::start(None);
    let env3 = cloud3.env(tmp3.path());
    cloud3.captured.lock().unwrap().pool = Some(vec![
        pool_account("acc_a", "pool-a"),
        pool_account("acc_b", "pool-b"),
    ]);
    let shared_holder = RunningAgy::start(tmp3.path(), &env3, "shared-holder", None, None);
    let shared_pointer = read_record(&shared_path(&env3));
    {
        let mut state = cloud3.captured.lock().unwrap();
        state.requests.clear();
        state.direct_requests.clear();
        state.gateway_status = Some(403);
        state.gateway_lease_invalid = true;
        state.gateway_no_retry = true;
        state.gateway_error_code = Some("gateway_grant_revoked".into());
    }
    let fixture3 = fake_script(
        tmp3.path(),
        r#"exec "$AGY_TEST_EXE" --exact session_ended_e2e_child --nocapture"#,
    );
    let pinned_home_out = tmp3.path().join("pinned-home");
    let pinned_marker = tmp3.path().join("pinned-latched");
    let pinned_done_burst = tmp3.path().join("pinned-done-burst");
    let pinned_allow_revoke = tmp3.path().join("pinned-allow-revoke");
    let pinned_allow_exit = tmp3.path().join("pinned-allow-exit");
    // Pin pool-b (LEASE_B) while shared_holder owns pool-a (LEASE_A) so heartbeats are strictly
    // separated by lease_id and we prove pinned heartbeat shutdown + private lease invalidation live!
    let mut pinned_child = run_wrapper(&env3, &fixture3)
        .args(["--account", "pool-b"])
        .env("AGY_TEST_EXE", std::env::current_exe().unwrap())
        .env("AGY_TEST_SESSION_END_MODE", "revoked_burst")
        .env("AGY_TEST_HOME_OUT", &pinned_home_out)
        .env("AGY_TEST_LATCHED_MARKER", &pinned_marker)
        .env("AGY_TEST_DONE_BURST_MARKER", &pinned_done_burst)
        .env("AGY_TEST_ALLOW_REVOKE_FILE", &pinned_allow_revoke)
        .env("AGY_TEST_ALLOW_EXIT_FILE", &pinned_allow_exit)
        .env("PDD_AGY_HEARTBEAT_INTERVAL_MS", "50")
        .env(
            "PDD_AGY_DIRECT_UPSTREAM_URL",
            format!("{}/direct", cloud3.origin),
        )
        .spawn()
        .unwrap();
    wait_for(|| {
        pinned_home_out.exists()
            && cloud3
                .captured
                .lock()
                .unwrap()
                .heartbeat_instants
                .iter()
                .any(|(id, _)| id == LEASE_B)
    });
    let pinned_home = PathBuf::from(fs::read_to_string(&pinned_home_out).unwrap());
    let pinned_group = read_record(&pinned_home.parent().unwrap().join("membership.json"))["group"]
        .as_str()
        .unwrap()
        .to_owned();
    let pinned_lease_path = Path::new(&env3["PDD_STATE_DIR"])
        .join("agy-runtime")
        .join(format!("lease-{pinned_group}"))
        .join("lease.json");
    assert_eq!(read_record(&pinned_lease_path)["lease_id"], LEASE_B);
    assert_eq!(read_record(&pinned_lease_path)["invalidated"], false);

    fs::write(&pinned_allow_revoke, "go").unwrap();
    wait_for(|| pinned_marker.exists());
    let pinned_marker_observed_at = Instant::now();
    wait_for(|| pinned_done_burst.exists());

    // Verify private lease.json invalidation, pinned heartbeat shutdown, and shared.json isolation
    // WHILE THE PINNED CHILD IS STILL ALIVE!
    assert!(
        pinned_child.try_wait().unwrap().is_none(),
        "pinned child must still be alive during live latch assertions"
    );
    assert_eq!(
        read_record(&pinned_lease_path)["invalidated"],
        true,
        "pinned private lease.json must be invalidated on session end while child is still alive"
    );
    assert_eq!(
        read_record(&shared_path(&env3)),
        shared_pointer,
        "pinned session ending must NEVER modify or delete unrelated shared.json while alive"
    );
    let pinned_hb_after_burst = {
        let state = cloud3.captured.lock().unwrap();
        let first_403_at = state
            .first_gateway_403_at
            .expect("server must record exact pinned 403 timestamp");
        assert!(
            state
                .heartbeat_instants
                .iter()
                .any(|(id, t)| id == LEASE_B && *t <= first_403_at),
            "pinned heartbeat must have run before 403 revocation"
        );
        let after_403 = state
            .heartbeat_instants
            .iter()
            .filter(|(id, t)| id == LEASE_B && *t > first_403_at)
            .count();
        assert!(
            after_403 <= 1,
            "at most 1 already-in-flight pinned heartbeat may land right after server sent 403; got {after_403}"
        );
        let pinned_hb_after = state
            .heartbeat_instants
            .iter()
            .filter(|(id, t)| {
                id == LEASE_B && *t > pinned_marker_observed_at + Duration::from_millis(100)
            })
            .count();
        assert_eq!(
            pinned_hb_after, 0,
            "pinned session heartbeat loop must stop completely after observed latch completion"
        );
        state
            .heartbeat_instants
            .iter()
            .filter(|(id, _)| id == LEASE_B)
            .count()
    };
    thread::sleep(Duration::from_millis(150));
    assert!(pinned_child.try_wait().unwrap().is_none());
    assert_eq!(
        cloud3
            .captured
            .lock()
            .unwrap()
            .heartbeat_instants
            .iter()
            .filter(|(id, _)| id == LEASE_B)
            .count(),
        pinned_hb_after_burst,
        "pinned heartbeat count must remain flat across two extra intervals while child stays alive"
    );

    fs::write(&pinned_allow_exit, "exit").unwrap();
    let pinned_out = pinned_child.wait_with_output().unwrap();
    let pinned_stderr = String::from_utf8_lossy(&pinned_out.stderr);
    assert!(
        pinned_out.status.success(),
        "pinned revoked_burst failed: {pinned_stderr}"
    );
    assert_eq!(cloud3.captured.lock().unwrap().requests.len(), 1);
    assert_eq!(cloud3.captured.lock().unwrap().direct_requests.len(), 1);
    assert_eq!(pinned_stderr.matches(NOTICE).count(), 1);
    assert!(!pinned_stderr.contains(LEASE_B));
    assert!(!pinned_stderr.contains(GRANT));
    assert_eq!(
        read_record(&shared_path(&env3)),
        shared_pointer,
        "pinned session ending must NEVER modify or delete unrelated shared.json"
    );
    shared_holder.stop();
}

#[path = "support/agy_native_parity_tests.rs"]
mod agy_native_parity_tests;

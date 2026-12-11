//! ENG-015 / #3998: bounded account-rotation corrections.
//! - Plain `pdd codex` must not stay trapped on a cooling seat that was
//!   selected while it was ready (inherited `auto_rotate: false`).
//! - Explicit `pdd codex --account LABEL` and an explicit cooling pin from
//!   `pdd accounts use <cooling seat>` keep their deliberate selection.
//! - `save_active_lease_metadata` must not inherit a stale rotation flag when
//!   it leases a different account without an explicit `auto_rotate` field.
//! - `pdd accounts` shows a cooling selection and how to clear it.

use pdd_accounts::cli::status_sync::{reconcile_listed_state, sync_state_after_account_removal};
use pdd_accounts::cli::{run_accounts_cli, AccountsCliInput};
use pdd_accounts::cloud::state::read_cloud_accounts_state;
use pdd_accounts::wrappers::codex::run_pdd_codex_cli;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Write};
use std::net::TcpListener;
use std::path::Path;
use std::sync::{Arc, Mutex};
use std::thread;
use tempfile::tempdir;

struct RecordedReq {
    method: String,
    path: String,
    body: Value,
}

fn spawn_mock_cloud_server(
    handler: impl Fn(&str, &str, &Value) -> (u16, Value) + Send + Sync + 'static,
) -> (String, Arc<Mutex<Vec<RecordedReq>>>) {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind loopback");
    let addr = listener.local_addr().unwrap();
    let recorded = Arc::new(Mutex::new(Vec::<RecordedReq>::new()));
    let rec_clone = Arc::clone(&recorded);
    let handler = Arc::new(handler);

    thread::spawn(move || {
        for stream in listener.incoming().flatten() {
            let mut stream = stream;
            let _ = stream.set_read_timeout(Some(std::time::Duration::from_secs(3)));
            let mut buf = Vec::new();
            let mut chunk = [0u8; 4096];
            let mut header_end = None;
            let mut content_len = 0usize;
            while let Ok(n) = stream.read(&mut chunk) {
                if n == 0 {
                    break;
                }
                buf.extend_from_slice(&chunk[..n]);
                if header_end.is_none() {
                    if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
                        header_end = Some(pos + 4);
                        let headers = String::from_utf8_lossy(&buf[..pos]);
                        for line in headers.lines() {
                            if let Some(v) = line
                                .to_ascii_lowercase()
                                .strip_prefix("content-length:")
                                .map(str::trim)
                            {
                                content_len = v.parse::<usize>().unwrap_or(0);
                            }
                        }
                    }
                }
                if let Some(hend) = header_end {
                    if buf.len() >= hend + content_len {
                        break;
                    }
                }
            }
            let Some(hend) = header_end else {
                continue;
            };
            let head_str = String::from_utf8_lossy(&buf[..hend]);
            let first = head_str.lines().next().unwrap_or("");
            let mut parts = first.split_whitespace();
            let method = parts.next().unwrap_or("GET").to_string();
            let path = parts.next().unwrap_or("/").to_string();
            let body_bytes = &buf[hend..(hend + content_len).min(buf.len())];
            let body_val: Value = serde_json::from_slice(body_bytes).unwrap_or(Value::Null);
            rec_clone.lock().unwrap().push(RecordedReq {
                method: method.clone(),
                path: path.clone(),
                body: body_val.clone(),
            });
            let (status, resp_val) = handler(&method, &path, &body_val);
            let resp_body = serde_json::to_string(&resp_val).unwrap();
            let status_text = if status == 200 { "OK" } else { "ERR" };
            let resp = format!(
                "HTTP/1.1 {status} {status_text}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{resp_body}",
                resp_body.len()
            );
            let _ = stream.write_all(resp.as_bytes());
        }
    });

    (format!("http://127.0.0.1:{}", addr.port()), recorded)
}

fn base_env(home: &Path, url: &str) -> BTreeMap<String, String> {
    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "PDD_STATE_DIR".to_string(),
        home.join(".state").to_string_lossy().into_owned(),
    );
    env.insert("PDD_ACCOUNTS_URL".to_string(), url.to_string());
    env.insert("PDD_TOKEN".to_string(), "test-token-local".to_string());
    env.insert(
        "PDD_CODEX_RUNTIME_ROOT".to_string(),
        home.join("codex-runtime").to_string_lossy().into_owned(),
    );
    for key in ["PATH", "SystemRoot", "USERPROFILE", "TEMP", "TMP"] {
        if let Ok(v) = std::env::var(key) {
            env.insert(key.to_string(), v);
        }
    }
    env
}

/// A real executable that ignores the composed Codex gateway flags.
fn fake_codex(env: &mut BTreeMap<String, String>) -> Vec<String> {
    #[cfg(windows)]
    {
        let cmd = std::env::var("COMSPEC")
            .unwrap_or_else(|_| "C:\\Windows\\System32\\cmd.exe".to_string());
        env.insert("PDD_CODEX_BIN".to_string(), cmd);
        vec!["/c".to_string(), "exit".to_string(), "0".to_string()]
    }
    #[cfg(not(windows))]
    {
        let true_bin = ["/usr/bin/true", "/bin/true"]
            .into_iter()
            .find(|p| Path::new(p).exists())
            .unwrap_or("true");
        env.insert("PDD_CODEX_BIN".to_string(), true_bin.to_string());
        Vec::new()
    }
}

fn account(id: &str, state: &str) -> Value {
    json!({
        "account_id": id,
        "label": id,
        "provider": "codex",
        "state": state,
        "is_owner": true,
    })
}

fn leased_reply(account_id: &str, state: &str) -> Value {
    json!({
        "state": "leased",
        "account": {
            "account_id": account_id,
            "label": account_id,
            "provider": "codex",
            "state": state,
            "is_owner": true,
        },
        "lease": {
            "lease_id": format!("lease-{account_id}"),
            "delivery_mode": "gateway_grant",
            "codex_gateway_token": "pddg_local_mock_token_12345",
            "codex_gateway_url": "http://127.0.0.1:9/v1",
            "codex_backend_api_url": "http://127.0.0.1:9/backend-api",
            "expires_at": "2099-01-01T00:00:00Z",
        }
    })
}

fn seed_active_codex(env: &BTreeMap<String, String>, entry: Value) {
    let state_dir = Path::new(env.get("PDD_STATE_DIR").unwrap());
    fs::create_dir_all(state_dir).unwrap();
    fs::write(
        state_dir.join("accounts-state.json"),
        json!({
            "enrolled": true,
            "providers": ["codex"],
            "active": { "codex": entry },
        })
        .to_string(),
    )
    .unwrap();
}

fn run_codex(env: &BTreeMap<String, String>, cwd: &Path, leading: &[&str]) -> (i32, String) {
    let mut env = env.clone();
    let fake = fake_codex(&mut env);
    let mut argv: Vec<String> = leading.iter().map(|s| s.to_string()).collect();
    argv.extend(["exec".to_string(), "hello".to_string()]);
    argv.extend(fake);
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_pdd_codex_cli(&argv, cwd, &env, &mut out, &mut err);
    (code, String::from_utf8_lossy(&err).into_owned())
}

fn lease_requests(recorded: &Arc<Mutex<Vec<RecordedReq>>>) -> Vec<Value> {
    recorded
        .lock()
        .unwrap()
        .iter()
        .filter(|r| r.method == "POST" && r.path == "/v1/accounts/lease")
        .map(|r| r.body.clone())
        .collect()
}

#[cfg_attr(
    windows,
    ignore = "codex runtime config symlinks need a Windows symlink privilege this host lacks"
)]
#[test]
fn plain_launch_ignores_inherited_cooling_pin_and_leases_ready_seat() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    let cwd = dir.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    let (url, recorded) = spawn_mock_cloud_server(|method, path, body| {
        if method == "GET" && path.starts_with("/v1/accounts") {
            return (
                200,
                json!({ "accounts": [account("cool-1", "cooling"), account("ready-2", "ready")] }),
            );
        }
        if method == "POST" && path == "/v1/accounts/lease" {
            if body.get("holder_id").and_then(Value::as_str) == Some("pdd-codex-pin") {
                return (200, leased_reply("cool-1", "cooling"));
            }
            return (200, leased_reply("ready-2", "ready"));
        }
        (404, json!({ "error": "not_found" }))
    });

    let env = base_env(&home, &url);
    // A seat selected while ready later cooled down: auto_rotate stayed false.
    seed_active_codex(
        &env,
        json!({
            "account_id": "cool-1", "label": "cool-1", "provider": "codex",
            "state": "cooling", "auto_rotate": false,
        }),
    );

    let (code, stderr) = run_codex(&env, &cwd, &[]);
    assert_eq!(code, 0, "stderr={stderr}");

    let leases = lease_requests(&recorded);
    assert_eq!(leases.len(), 1, "one lease: {leases:?}");
    assert_eq!(
        leases[0].get("holder_id").and_then(Value::as_str),
        Some("pdd-codex"),
        "plain launch must use shared ready-account selection: {leases:?}"
    );
    assert_eq!(
        leases[0].get("auto_rotate").and_then(Value::as_bool),
        Some(true)
    );
    assert!(leases[0].get("allow_cooling").is_none());
}

#[cfg_attr(
    windows,
    ignore = "codex runtime config symlinks need a Windows symlink privilege this host lacks"
)]
#[test]
fn explicit_account_flag_keeps_pinned_selection() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    let cwd = dir.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    let (url, recorded) = spawn_mock_cloud_server(|method, path, body| {
        if method == "GET" && path.starts_with("/v1/accounts") {
            return (
                200,
                json!({ "accounts": [account("cool-1", "cooling"), account("ready-2", "ready")] }),
            );
        }
        if method == "POST" && path == "/v1/accounts/lease" {
            let allow = body
                .get("allow_cooling")
                .and_then(Value::as_bool)
                .unwrap_or(false);
            if allow {
                return (200, leased_reply("cool-1", "cooling"));
            }
            return (200, leased_reply("ready-2", "ready"));
        }
        (404, json!({ "error": "not_found" }))
    });

    let env = base_env(&home, &url);
    seed_active_codex(
        &env,
        json!({
            "account_id": "ready-2", "label": "ready-2", "provider": "codex",
            "state": "ready", "auto_rotate": true,
        }),
    );

    let (code, stderr) = run_codex(&env, &cwd, &["--account", "cool-1"]);
    assert_eq!(code, 0, "stderr={stderr}");

    let leases = lease_requests(&recorded);
    assert_eq!(leases.len(), 1, "one lease: {leases:?}");
    assert_eq!(
        leases[0].get("holder_id").and_then(Value::as_str),
        Some("pdd-codex-pin")
    );
    assert_eq!(
        leases[0].get("preferred_label").and_then(Value::as_str),
        Some("cool-1")
    );
    assert_eq!(
        leases[0].get("allow_cooling").and_then(Value::as_bool),
        Some(true)
    );
    assert_eq!(
        leases[0].get("auto_rotate").and_then(Value::as_bool),
        Some(false)
    );
}

#[test]
fn plain_launch_with_no_ready_seat_reports_all_cooling() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    let cwd = dir.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    let (url, recorded) = spawn_mock_cloud_server(|method, path, _body| {
        if method == "GET" && path.starts_with("/v1/accounts") {
            return (200, json!({ "accounts": [account("cool-1", "cooling")] }));
        }
        if method == "POST" && path == "/v1/accounts/lease" {
            return (
                200,
                json!({ "state": "all_cooling", "wake_at": "2099-01-01T01:00:00Z" }),
            );
        }
        (404, json!({ "error": "not_found" }))
    });

    let env = base_env(&home, &url);
    seed_active_codex(
        &env,
        json!({
            "account_id": "cool-1", "label": "cool-1", "provider": "codex",
            "state": "cooling", "auto_rotate": false,
        }),
    );

    let (code, stderr) = run_codex(&env, &cwd, &[]);
    assert_eq!(code, 1);
    assert!(
        stderr.contains("All shared Codex accounts are cooling"),
        "stderr={stderr}"
    );
    let leases = lease_requests(&recorded);
    assert!(
        leases
            .iter()
            .all(|l| l.get("holder_id").and_then(Value::as_str) != Some("pdd-codex-pin")),
        "no cooling pin when ready selection has nothing: {leases:?}"
    );
}

#[test]
fn explicit_cooling_use_records_the_pin_marker() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    let cwd = dir.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    let (url, _recorded) = spawn_mock_cloud_server(|method, path, _body| {
        if method == "GET" && path.starts_with("/v1/accounts") {
            return (200, json!({ "accounts": [account("cool-1", "cooling")] }));
        }
        if method == "POST" && path == "/v1/accounts/lease" {
            return (200, leased_reply("cool-1", "cooling"));
        }
        (404, json!({ "error": "not_found" }))
    });

    let env = base_env(&home, &url);
    let use_res = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.use",
        operands: &["cool-1".to_string()],
        options: &BTreeMap::new(),
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(use_res.exit_code(), 0, "msg={}", use_res.message());
    assert!(use_res.message().contains("(pinned while cooling)"));

    let saved = read_cloud_accounts_state(&env);
    let active = saved.active_for("codex").expect("active codex");
    assert_eq!(
        active.get("auto_rotate").and_then(Value::as_bool),
        Some(false)
    );
    assert_eq!(
        active.get("pinned_while_cooling").and_then(Value::as_bool),
        Some(true)
    );
}

#[cfg_attr(
    windows,
    ignore = "codex runtime config symlinks need a Windows symlink privilege this host lacks"
)]
#[test]
fn explicit_cooling_pin_keeps_plain_launch_on_seat() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    let cwd = dir.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    let (url, recorded) = spawn_mock_cloud_server(|method, path, _body| {
        if method == "GET" && path.starts_with("/v1/accounts") {
            return (200, json!({ "accounts": [account("cool-1", "cooling")] }));
        }
        if method == "POST" && path == "/v1/accounts/lease" {
            return (200, leased_reply("cool-1", "cooling"));
        }
        (404, json!({ "error": "not_found" }))
    });

    let env = base_env(&home, &url);
    // State written by `pdd accounts use cool-1` while it was cooling.
    seed_active_codex(
        &env,
        json!({
            "account_id": "cool-1", "label": "cool-1", "provider": "codex",
            "state": "cooling", "auto_rotate": false, "pinned_while_cooling": true,
        }),
    );

    let (code, stderr) = run_codex(&env, &cwd, &[]);
    assert_eq!(code, 0, "stderr={stderr}");
    let leases = lease_requests(&recorded);
    let pin = leases
        .iter()
        .find(|l| l.get("holder_id").and_then(Value::as_str) == Some("pdd-codex-pin"))
        .unwrap_or_else(|| panic!("explicit pin preserved: {leases:?}"));
    assert_eq!(
        pin.get("preferred_label").and_then(Value::as_str),
        Some("cool-1")
    );
    assert_eq!(
        pin.get("allow_cooling").and_then(Value::as_bool),
        Some(true)
    );
}

#[test]
fn ready_use_does_not_record_a_cooling_pin() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    let cwd = dir.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    let (url, _recorded) = spawn_mock_cloud_server(|method, path, _body| {
        if method == "GET" && path.starts_with("/v1/accounts") {
            return (
                200,
                json!({ "accounts": [account("cool-1", "cooling"), account("ready-2", "ready")] }),
            );
        }
        if method == "POST" && path == "/v1/accounts/lease" {
            return (200, leased_reply("ready-2", "ready"));
        }
        (404, json!({ "error": "not_found" }))
    });

    let env = base_env(&home, &url);
    let use_res = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.use",
        operands: &["ready-2".to_string()],
        options: &BTreeMap::new(),
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(use_res.exit_code(), 0, "msg={}", use_res.message());

    let saved = read_cloud_accounts_state(&env);
    let active = saved.active_for("codex").expect("active codex");
    assert_eq!(
        active.get("pinned_while_cooling").and_then(Value::as_bool),
        Some(false),
        "a ready selection must not record a cooling pin"
    );
}

#[cfg_attr(
    windows,
    ignore = "codex runtime config symlinks need a Windows symlink privilege this host lacks"
)]
#[test]
fn cooled_ready_selection_does_not_pin_plain_launch() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    let cwd = dir.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    let (url, recorded) = spawn_mock_cloud_server(|method, path, body| {
        if method == "GET" && path.starts_with("/v1/accounts") {
            return (
                200,
                json!({ "accounts": [account("cool-1", "cooling"), account("ready-2", "ready")] }),
            );
        }
        if method == "POST" && path == "/v1/accounts/lease" {
            if body.get("holder_id").and_then(Value::as_str) == Some("pdd-codex-pin") {
                return (200, leased_reply("cool-1", "cooling"));
            }
            return (200, leased_reply("ready-2", "ready"));
        }
        (404, json!({ "error": "not_found" }))
    });

    let env = base_env(&home, &url);
    // `pdd accounts use ready-2` recorded no cooling pin; the seat later cooled.
    seed_active_codex(
        &env,
        json!({
            "account_id": "ready-2", "label": "ready-2", "provider": "codex",
            "state": "cooling", "auto_rotate": false, "pinned_while_cooling": false,
        }),
    );
    let (code, stderr) = run_codex(&env, &cwd, &[]);
    assert_eq!(code, 0, "stderr={stderr}");
    let leases = lease_requests(&recorded);
    assert!(
        leases
            .iter()
            .all(|l| l.get("holder_id").and_then(Value::as_str) != Some("pdd-codex-pin")),
        "inherited false must not pin: {leases:?}"
    );
}

#[test]
fn reconcile_clears_cooling_pin_once_seat_is_ready_again() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    fs::create_dir_all(&home).unwrap();
    let env = base_env(&home, "http://127.0.0.1:9");
    seed_active_codex(
        &env,
        json!({
            "account_id": "cool-1", "label": "cool-1", "provider": "codex",
            "state": "cooling", "auto_rotate": false, "pinned_while_cooling": true,
        }),
    );

    let current = read_cloud_accounts_state(&env);
    let (_, updated) = reconcile_listed_state(
        &[account("cool-1", "ready")],
        &current,
        &env,
        Some(1_800_000_000_000),
    );
    let active = updated.active_for("codex").expect("active codex");
    assert_eq!(active.get("state").and_then(Value::as_str), Some("ready"));
    assert_eq!(
        active.get("pinned_while_cooling"),
        Some(&Value::Null),
        "a recovered seat must drop the cooling pin marker: {active:?}"
    );
}

fn run_use(env: &BTreeMap<String, String>, cwd: &Path, label: &str) -> (i32, String) {
    let res = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.use",
        operands: &[label.to_string()],
        options: &BTreeMap::new(),
        cwd,
        env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    (res.exit_code(), res.message().to_string())
}

fn leased_reply_without_state(account_id: &str) -> Value {
    let mut reply = leased_reply(account_id, "cooling");
    reply["account"].as_object_mut().unwrap().remove("state");
    reply
}

#[test]
fn use_records_pin_from_resolved_state_when_lease_reply_omits_state() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    let cwd = dir.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    let (url, _recorded) = spawn_mock_cloud_server(|method, path, _body| {
        if method == "GET" && path.starts_with("/v1/accounts") {
            return (200, json!({ "accounts": [account("cool-1", "cooling")] }));
        }
        if method == "POST" && path == "/v1/accounts/lease" {
            return (200, leased_reply_without_state("cool-1"));
        }
        (404, json!({ "error": "not_found" }))
    });

    let env = base_env(&home, &url);
    let (code, message) = run_use(&env, &cwd, "cool-1");
    assert_eq!(code, 0, "message={message}");
    assert!(message.contains("(pinned while cooling)"), "{message}");

    let saved = read_cloud_accounts_state(&env);
    let active = saved.active_for("codex").expect("active codex");
    assert_eq!(active.get("state").and_then(Value::as_str), Some("cooling"));
    assert_eq!(
        active.get("auto_rotate").and_then(Value::as_bool),
        Some(false)
    );
    assert_eq!(
        active.get("pinned_while_cooling").and_then(Value::as_bool),
        Some(true),
        "the resolved cooling selection must record the pin: {active:?}"
    );
}

#[test]
fn use_ready_seat_with_reply_state_omitted_does_not_pin() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    let cwd = dir.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    let (url, _recorded) = spawn_mock_cloud_server(|method, path, _body| {
        if method == "GET" && path.starts_with("/v1/accounts") {
            return (200, json!({ "accounts": [account("ready-2", "ready")] }));
        }
        if method == "POST" && path == "/v1/accounts/lease" {
            let mut reply = leased_reply("ready-2", "ready");
            reply["account"].as_object_mut().unwrap().remove("state");
            reply["lease"]
                .as_object_mut()
                .unwrap()
                .remove("auto_rotate");
            return (200, reply);
        }
        (404, json!({ "error": "not_found" }))
    });

    let env = base_env(&home, &url);
    let (code, message) = run_use(&env, &cwd, "ready-2");
    assert_eq!(code, 0, "message={message}");
    assert!(!message.contains("pinned while cooling"), "{message}");

    let saved = read_cloud_accounts_state(&env);
    let active = saved.active_for("codex").expect("active codex");
    assert_eq!(active.get("state").and_then(Value::as_str), Some("ready"));
    assert_eq!(
        active.get("pinned_while_cooling").and_then(Value::as_bool),
        Some(false)
    );
}

#[test]
fn use_switching_to_ready_seat_clears_previous_cooling_pin() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    let cwd = dir.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    let (url, _recorded) = spawn_mock_cloud_server(|method, path, _body| {
        if method == "GET" && path.starts_with("/v1/accounts") {
            return (
                200,
                json!({ "accounts": [account("cool-1", "cooling"), account("ready-2", "ready")] }),
            );
        }
        if method == "POST" && path == "/v1/accounts/lease" {
            return (200, leased_reply("ready-2", "ready"));
        }
        (404, json!({ "error": "not_found" }))
    });

    let env = base_env(&home, &url);
    seed_active_codex(
        &env,
        json!({
            "account_id": "cool-1", "label": "cool-1", "provider": "codex",
            "state": "cooling", "auto_rotate": false, "pinned_while_cooling": true,
        }),
    );
    let (code, message) = run_use(&env, &cwd, "ready-2");
    assert_eq!(code, 0, "message={message}");

    let saved = read_cloud_accounts_state(&env);
    let active = saved.active_for("codex").expect("active codex");
    assert_eq!(
        active.get("account_id").and_then(Value::as_str),
        Some("ready-2")
    );
    assert_eq!(
        active.get("pinned_while_cooling").and_then(Value::as_bool),
        Some(false),
        "switching accounts must not inherit the old pin: {active:?}"
    );
}

#[test]
fn reconcile_keeps_cooling_pin_while_seat_still_cools() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    fs::create_dir_all(&home).unwrap();
    let env = base_env(&home, "http://127.0.0.1:9");
    seed_active_codex(
        &env,
        json!({
            "account_id": "cool-1", "label": "cool-1", "provider": "codex",
            "state": "cooling", "auto_rotate": false, "pinned_while_cooling": true,
        }),
    );
    let current = read_cloud_accounts_state(&env);
    let (_, updated) = reconcile_listed_state(
        &[account("cool-1", "cooling")],
        &current,
        &env,
        Some(1_800_000_000_000),
    );
    let active = updated.active_for("codex").expect("active codex");
    assert_eq!(
        active.get("pinned_while_cooling").and_then(Value::as_bool),
        Some(true)
    );
}

#[test]
fn reconcile_ready_to_cooling_does_not_create_a_pin() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    fs::create_dir_all(&home).unwrap();
    let env = base_env(&home, "http://127.0.0.1:9");
    seed_active_codex(
        &env,
        json!({
            "account_id": "ready-2", "label": "ready-2", "provider": "codex",
            "state": "ready", "auto_rotate": false,
        }),
    );
    let current = read_cloud_accounts_state(&env);
    let (_, updated) = reconcile_listed_state(
        &[account("ready-2", "cooling")],
        &current,
        &env,
        Some(1_800_000_000_000),
    );
    let active = updated.active_for("codex").expect("active codex");
    assert_eq!(active.get("state").and_then(Value::as_str), Some("cooling"));
    assert_eq!(
        active.get("pinned_while_cooling"),
        Some(&Value::Null),
        "cooling after a ready selection must not become a pin: {active:?}"
    );
}

#[test]
fn reconcile_drops_entry_when_account_is_removed() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    fs::create_dir_all(&home).unwrap();
    let env = base_env(&home, "http://127.0.0.1:9");
    seed_active_codex(
        &env,
        json!({
            "account_id": "cool-1", "label": "cool-1", "provider": "codex",
            "state": "cooling", "auto_rotate": false, "pinned_while_cooling": true,
        }),
    );
    let current = read_cloud_accounts_state(&env);
    let (_, updated) = reconcile_listed_state(&[], &current, &env, Some(1_800_000_000_000));
    assert!(updated.active_for("codex").is_none());
}

#[test]
fn account_removal_drops_the_cooling_pin_entry() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    fs::create_dir_all(&home).unwrap();
    let env = base_env(&home, "http://127.0.0.1:9");
    seed_active_codex(
        &env,
        json!({
            "account_id": "cool-1", "label": "cool-1", "provider": "codex",
            "state": "cooling", "auto_rotate": false, "pinned_while_cooling": true,
        }),
    );
    sync_state_after_account_removal(&account("cool-1", "cooling"), &[], &env);
    let saved = read_cloud_accounts_state(&env);
    assert!(saved.active_for("codex").is_none());
}

#[test]
fn malformed_marker_is_not_a_pin_in_state() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    fs::create_dir_all(&home).unwrap();
    let env = base_env(&home, "http://127.0.0.1:9");
    seed_active_codex(
        &env,
        json!({
            "account_id": "cool-1", "label": "cool-1", "provider": "codex",
            "state": "cooling", "auto_rotate": false, "pinned_while_cooling": "true",
        }),
    );
    let saved = read_cloud_accounts_state(&env);
    let active = saved.active_for("codex").expect("active codex");
    assert_eq!(active.get("pinned_while_cooling"), Some(&Value::Null));
}

#[test]
fn use_ready_seat_defaults_to_soft_preference_and_pin_flag_hard_pins() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    let cwd = dir.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    let (url, recorded) = spawn_mock_cloud_server(|method, path, body| {
        if method == "GET" && path.starts_with("/v1/accounts") {
            return (200, json!({ "accounts": [account("ready-2", "ready")] }));
        }
        if method == "POST" && path == "/v1/accounts/lease" {
            let mut reply = leased_reply("ready-2", "ready");
            if let Some(ar) = body.get("auto_rotate").and_then(Value::as_bool) {
                reply["lease"]["auto_rotate"] = json!(ar);
            }
            return (200, reply);
        }
        (404, json!({ "error": "not_found" }))
    });

    let env = base_env(&home, &url);
    // Default soft preference: auto_rotate=true, pinned_while_cooling=false
    let (code, msg) = run_use(&env, &cwd, "ready-2");
    assert_eq!(code, 0, "msg={msg}");
    assert!(!msg.contains("(pinned"), "unexpected pin note: {msg}");
    let saved = read_cloud_accounts_state(&env);
    let active = saved.active_for("codex").expect("active codex");
    assert_eq!(
        active.get("auto_rotate").and_then(Value::as_bool),
        Some(true)
    );
    assert_eq!(
        active.get("pinned_while_cooling").and_then(Value::as_bool),
        Some(false)
    );

    // Explicit `--pin`: auto_rotate=false, pinned_while_cooling=true
    let mut pin_opts = BTreeMap::new();
    pin_opts.insert(
        "--pin".to_string(),
        pdd_accounts::cli::AccountsOptionValue::Flag(true),
    );
    let res = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.use",
        operands: &["ready-2".to_string()],
        options: &pin_opts,
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(res.exit_code(), 0, "msg={}", res.message());
    assert!(res.message().contains("(pinned)"), "msg={}", res.message());
    let saved_pinned = read_cloud_accounts_state(&env);
    let active_pinned = saved_pinned.active_for("codex").expect("active codex");
    assert_eq!(
        active_pinned.get("auto_rotate").and_then(Value::as_bool),
        Some(false)
    );
    assert_eq!(
        active_pinned
            .get("pinned_while_cooling")
            .and_then(Value::as_bool),
        Some(true)
    );

    let leases = lease_requests(&recorded);
    assert_eq!(leases.len(), 2);
    assert_eq!(leases[0]["auto_rotate"], json!(true));
    assert!(leases[0].get("allow_cooling").is_none());
    assert_eq!(leases[1]["auto_rotate"], json!(false));
    assert_eq!(leases[1]["allow_cooling"], json!(true));
}

#[cfg_attr(
    windows,
    ignore = "codex runtime config symlinks need a Windows symlink privilege this host lacks"
)]
#[test]
fn codex_launch_prints_preferred_unavailable_fallback_notice_on_stderr() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    let cwd = dir.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    let (url, _recorded) = spawn_mock_cloud_server(|method, path, _body| {
        if method == "POST" && path == "/v1/accounts/lease" {
            let mut reply = leased_reply("cx6", "ready");
            reply["preferred_unavailable_fallback"] = json!({
                "label": "glt-oai8",
                "reason": "cooling"
            });
            return (200, reply);
        }
        (404, json!({ "error": "not_found" }))
    });

    let env = base_env(&home, &url);
    let (code, stderr) = run_codex(&env, &cwd, &[]);
    assert_eq!(code, 0, "stderr={stderr}");
    assert!(
        stderr.contains("Account \"glt-oai8\" is cooling; auto-rotated to \"cx6\"."),
        "expected fallback notice on stderr, got: {stderr}"
    );
}

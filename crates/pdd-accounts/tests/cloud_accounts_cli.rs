//! Comprehensive end-to-end tests for `pdd accounts` CLI subcommands,
//! Cloud lease/pool exhaustion logic, Claude/Codex import guards, auto-switch
//! Stow symlink/mode preservation, and secret redaction against a pure-Rust mock Cloud server.

use pdd_accounts::cli::auto_switch::{AUTO_BEGIN, AUTO_END};
use pdd_accounts::cli::import_auth::extract_claude_token;
use pdd_accounts::cli::share::resolve_account;
use pdd_accounts::cli::{run_accounts_cli, AccountsCliInput, AccountsOptionValue};
use pdd_accounts::cloud::state::{
    managed_codex_auth_path, managed_codex_config_path, read_cloud_accounts_state,
};
use pdd_accounts::core::types::base64url_encode;
use pdd_accounts::leases::{exhaust_cloud_pool_login, ExhaustCloudPoolOptions};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpListener;
use std::os::unix::fs::{symlink, PermissionsExt};
use std::path::Path;
use std::sync::{
    atomic::{AtomicBool, Ordering},
    Arc, Mutex,
};
use std::thread;
use std::time::Duration;

#[path = "../../test-support/executable.rs"]
mod test_executable;

/// A table row without its trailing `CHECKED` cell.
fn before_checked(line: &str) -> &str {
    line.rsplit_once("  quota ")
        .map_or(line, |(head, _)| head)
        .trim_end()
}
use tempfile::tempdir;

#[derive(Debug, Clone)]
struct RecordedRequest {
    method: String,
    path: String,
    body: Option<Value>,
}

struct MockCloudState {
    accounts: Vec<Value>,
    pending_invites: Vec<Value>,
    requests: Vec<RecordedRequest>,
    next_id: usize,
    fail_lease_status: Option<u16>,
    fail_lease_body: Option<Value>,
    all_cooling_wake_at: Option<String>,
    audit_log: Vec<Value>,
    allow_reenrollment: bool,
}

impl MockCloudState {
    fn new() -> Self {
        Self {
            accounts: Vec::new(),
            pending_invites: Vec::new(),
            requests: Vec::new(),
            next_id: 1,
            fail_lease_status: None,
            fail_lease_body: None,
            all_cooling_wake_at: None,
            audit_log: Vec::new(),
            allow_reenrollment: false,
        }
    }
}

struct MockCloudServer {
    origin: String,
    state: Arc<Mutex<MockCloudState>>,
    stop: Arc<AtomicBool>,
    handle: Option<thread::JoinHandle<()>>,
}

impl MockCloudServer {
    fn start() -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        listener.set_nonblocking(true).unwrap();
        let origin = format!("http://127.0.0.1:{port}");
        let state = Arc::new(Mutex::new(MockCloudState::new()));
        let stop = Arc::new(AtomicBool::new(false));
        let st_clone = Arc::clone(&state);
        let stop_clone = Arc::clone(&stop);
        let origin_clone = origin.clone();

        let handle = thread::spawn(move || {
            while !stop_clone.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((mut stream, _)) => {
                        let _ = stream.set_nonblocking(false);
                        let _ = stream.set_read_timeout(Some(Duration::from_secs(3)));
                        handle_http_conn(&mut stream, &st_clone, &origin_clone);
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(5));
                    }
                    Err(_) => break,
                }
            }
        });

        Self {
            origin,
            state,
            stop,
            handle: Some(handle),
        }
    }
}

impl Drop for MockCloudServer {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

fn handle_http_conn(
    stream: &mut std::net::TcpStream,
    state_lock: &Arc<Mutex<MockCloudState>>,
    origin: &str,
) {
    let mut reader = BufReader::new(stream.try_clone().unwrap());
    let mut req_line = String::new();
    if reader.read_line(&mut req_line).unwrap_or(0) == 0 {
        return;
    }
    let parts: Vec<&str> = req_line.split_whitespace().collect();
    if parts.len() < 2 {
        return;
    }
    let method = parts[0].to_string();
    let path = parts[1].to_string();
    let mut content_len = 0usize;
    loop {
        let mut h = String::new();
        if reader.read_line(&mut h).unwrap_or(0) == 0 {
            break;
        }
        let trimmed = h.trim();
        if trimmed.is_empty() {
            break;
        }
        if let Some((k, v)) = trimmed.split_once(':') {
            if k.eq_ignore_ascii_case("content-length") {
                content_len = v.trim().parse().unwrap_or(0);
            }
        }
    }
    let body_val = if content_len > 0 {
        let mut buf = vec![0u8; content_len];
        let _ = reader.read_exact(&mut buf);
        serde_json::from_slice::<Value>(&buf).ok()
    } else {
        None
    };

    let (status, resp_body) = {
        let mut st = state_lock.lock().unwrap();
        st.requests.push(RecordedRequest {
            method: method.clone(),
            path: path.clone(),
            body: body_val.clone(),
        });
        route_mock_cloud(&mut st, &method, &path, body_val.as_ref(), origin)
    };

    let body_str = serde_json::to_string(&resp_body).unwrap();
    let reason = match status {
        200 => "OK",
        201 => "Created",
        401 => "Unauthorized",
        404 => "Not Found",
        409 => "Conflict",
        503 => "Service Unavailable",
        _ => "Error",
    };
    let resp = format!(
        "HTTP/1.1 {status} {reason}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body_str}",
        body_str.len()
    );
    let _ = stream.write_all(resp.as_bytes());
    let _ = stream.flush();
}

fn route_mock_cloud(
    st: &mut MockCloudState,
    method: &str,
    path: &str,
    body: Option<&Value>,
    origin: &str,
) -> (u16, Value) {
    let base_path = path.split('?').next().unwrap_or(path);
    match (method, base_path) {
        ("GET", "/v1/accounts") => (
            200,
            json!({
                "accounts": st.accounts,
                "pending_invites": st.pending_invites,
            }),
        ),
        ("POST", "/v1/accounts") => {
            let b = body.cloned().unwrap_or_else(|| json!({}));
            let label = b.get("label").and_then(Value::as_str).unwrap_or("acc");
            let provider = b.get("provider").and_then(Value::as_str).unwrap_or("codex");
            let plan = b.get("plan").and_then(Value::as_str).unwrap_or("pro");
            let interpreter_enabled = b
                .get("interpreter_enabled")
                .and_then(Value::as_bool)
                .unwrap_or(false);
            if let Some(existing) = st.accounts.iter_mut().find(|a| {
                a.get("provider").and_then(Value::as_str) == Some(provider)
                    && a.get("label")
                        .and_then(Value::as_str)
                        .is_some_and(|l| l.eq_ignore_ascii_case(label))
            }) {
                if st.allow_reenrollment {
                    existing["provider_email"] = b["bundle"]["provider_email"].clone();
                    if existing["state"] != "cooling" {
                        existing["state"] = json!("ready");
                    }
                    if let Some(enabled) = b.get("interpreter_enabled").and_then(Value::as_bool) {
                        existing["interpreter_enabled"] = json!(enabled);
                    }
                    return (201, json!({"account": existing, "already_enrolled": true}));
                }
                return (
                    409,
                    json!({ "detail": { "code": "duplicate_label", "message": format!("Label \"{label}\" already exists.") } }),
                );
            }
            let id = format!("acc_{}", st.next_id);
            st.next_id += 1;
            let acc = json!({
                "account_id": id,
                "label": label,
                "provider": provider,
                "plan": plan,
                "state": "ready",
                "is_owner": true,
                "owner_login": "alice",
                "interpreter_enabled": interpreter_enabled,
                "five_hour_used_percent": 12,
                "weekly_used_percent": 20,
                "five_hour_reset_at": "2030-01-01T05:00:00.000Z",
                "weekly_reset_at": "2030-01-07T00:00:00.000Z",
                "last_refresh_at": "2026-11-25T10:00:00.000Z",
            });
            st.accounts.push(acc.clone());
            (201, json!({ "account": acc }))
        }
        ("POST", path) if st.allow_reenrollment && path.ends_with("/credentials") => {
            let id = path
                .strip_prefix("/v1/accounts/")
                .and_then(|path| path.strip_suffix("/credentials"));
            if let Some(existing) = st.accounts.iter().find(|account| {
                account["account_id"]
                    .as_str()
                    .is_some_and(|account_id| Some(account_id) == id)
            }) {
                return (200, json!({"account": existing, "replaced": true}));
            }
            (404, json!({"detail": {"code": "account_not_found"}}))
        }
        ("POST", "/v1/accounts/lease") => {
            if let Some(code) = st.fail_lease_status {
                let err_body = st
                    .fail_lease_body
                    .clone()
                    .unwrap_or_else(|| json!({ "detail": "forced failure" }));
                return (code, err_body);
            }
            if let Some(ref wake) = st.all_cooling_wake_at {
                return (200, json!({ "state": "all_cooling", "wake_at": wake }));
            }
            let b = body.cloned().unwrap_or_else(|| json!({}));
            let provider = b.get("provider").and_then(Value::as_str).unwrap_or("codex");
            let preferred = b.get("preferred_label").and_then(Value::as_str);
            let current_id = b.get("current_account_id").and_then(Value::as_str);
            let skip: Vec<&str> = b
                .get("skip_account_ids")
                .and_then(Value::as_array)
                .map(|arr| arr.iter().filter_map(Value::as_str).collect())
                .unwrap_or_default();

            let picked = if let Some(pref) = preferred {
                st.accounts.iter().find(|a| {
                    a.get("provider").and_then(Value::as_str) == Some(provider)
                        && a.get("label").and_then(Value::as_str) == Some(pref)
                })
            } else if let Some(cid) = current_id {
                st.accounts
                    .iter()
                    .find(|a| {
                        a.get("account_id").and_then(Value::as_str) == Some(cid)
                            && !skip.contains(&cid)
                            && a.get("state").and_then(Value::as_str) != Some("paused")
                    })
                    .or_else(|| {
                        st.accounts.iter().find(|a| {
                            a.get("provider").and_then(Value::as_str) == Some(provider)
                                && a.get("state").and_then(Value::as_str) != Some("paused")
                                && a.get("account_id")
                                    .and_then(Value::as_str)
                                    .is_some_and(|id| !skip.contains(&id))
                        })
                    })
            } else {
                st.accounts.iter().find(|a| {
                    a.get("provider").and_then(Value::as_str) == Some(provider)
                        && a.get("state").and_then(Value::as_str) != Some("paused")
                        && a.get("account_id")
                            .and_then(Value::as_str)
                            .is_some_and(|id| !skip.contains(&id))
                })
            };

            let Some(acc) = picked.cloned() else {
                return (
                    200,
                    json!({ "state": "all_cooling", "wake_at": "2030-01-01T12:00:00.000Z" }),
                );
            };
            let lease_id = format!("lse_{}", st.next_id);
            st.next_id += 1;
            let lease = if provider == "claude" {
                json!({
                    "lease_id": lease_id,
                    "delivery_mode": "gateway_grant",
                    "claude_oauth_token": format!("pddg_{lease_id}_cltok"),
                    "anthropic_base_url": format!("{origin}/v1/accounts/claude-gateway"),
                    "expires_at": "2030-01-01T23:59:59.000Z",
                    "auto_rotate": b.get("auto_rotate").and_then(Value::as_bool).unwrap_or(true),
                })
            } else if provider == "agy" {
                json!({
                    "lease_id": lease_id,
                    "delivery_mode": "gateway_grant",
                    "agy_gateway_url": format!("{origin}/v1/accounts/agy-gateway/{lease_id}"),
                    "expires_at": "2030-01-01T23:59:59.000Z",
                    "auto_rotate": b.get("auto_rotate").and_then(Value::as_bool).unwrap_or(true),
                })
            } else {
                json!({
                    "lease_id": lease_id,
                    "delivery_mode": "gateway_grant",
                    "codex_gateway_token": format!("pddg_{lease_id}_cxtok"),
                    "codex_gateway_url": format!("{origin}/v1/accounts/codex-gateway/{lease_id}"),
                    "codex_backend_api_url": format!("{origin}/v1/accounts/codex-gateway/backend-api"),
                    "expires_at": "2030-01-01T23:59:59.000Z",
                    "auto_rotate": b.get("auto_rotate").and_then(Value::as_bool).unwrap_or(true),
                })
            };
            (
                200,
                json!({
                    "state": "leased",
                    "account": acc,
                    "lease": lease,
                    "pool_size": st.accounts.len(),
                }),
            )
        }
        ("POST", p) if p.starts_with("/v1/accounts/invites/") && p.ends_with("/accept") => {
            let inv_id = p
                .trim_start_matches("/v1/accounts/invites/")
                .trim_end_matches("/accept");
            let found = st
                .pending_invites
                .iter()
                .position(|i| i.get("invite_id").and_then(Value::as_str) == Some(inv_id))
                .map(|idx| st.pending_invites.remove(idx));
            let label = found
                .as_ref()
                .and_then(|i| i.get("label").and_then(Value::as_str))
                .unwrap_or("shared-codex")
                .to_string();
            let acc_id = found
                .as_ref()
                .and_then(|i| i.get("account_id").and_then(Value::as_str))
                .unwrap_or("acc_shared_1")
                .to_string();
            let acc = json!({
                "account_id": acc_id,
                "label": label,
                "provider": "codex",
                "state": "ready",
                "is_owner": false,
                "owner_login": "bob",
                "five_hour_used_percent": 5,
                "weekly_used_percent": 10,
            });
            st.accounts.push(acc.clone());
            (200, json!({ "account": acc }))
        }
        ("POST", p) if p.starts_with("/v1/accounts/") && p.ends_with("/pause") => {
            let id = p
                .trim_start_matches("/v1/accounts/")
                .trim_end_matches("/pause");
            for a in &mut st.accounts {
                if a.get("account_id").and_then(Value::as_str) == Some(id) {
                    if let Some(o) = a.as_object_mut() {
                        o.insert("state".to_string(), Value::String("paused".to_string()));
                    }
                }
            }
            (200, json!({ "ok": true }))
        }
        ("POST", p) if p.starts_with("/v1/accounts/") && p.ends_with("/unpause") => {
            let id = p
                .trim_start_matches("/v1/accounts/")
                .trim_end_matches("/unpause");
            for a in &mut st.accounts {
                if a.get("account_id").and_then(Value::as_str) == Some(id) {
                    if let Some(o) = a.as_object_mut() {
                        o.insert("state".to_string(), Value::String("ready".to_string()));
                    }
                }
            }
            (200, json!({ "ok": true }))
        }
        ("POST", p) if p.starts_with("/v1/accounts/") && p.ends_with("/share") => {
            let inv_id = format!("inv_{}", st.next_id);
            st.next_id += 1;
            let b = body.cloned().unwrap_or_else(|| json!({}));
            if b.get("org").is_some() {
                (200, json!({ "ok": true, "already_shared": false }))
            } else {
                (200, json!({ "invite": { "invite_id": inv_id } }))
            }
        }
        ("POST", p) if p.starts_with("/v1/accounts/") && p.ends_with("/unshare") => {
            (200, json!({ "ok": true }))
        }
        ("POST", p) if p.starts_with("/v1/accounts/") && p.ends_with("/leave") => {
            let id = p
                .trim_start_matches("/v1/accounts/")
                .trim_end_matches("/leave");
            st.accounts
                .retain(|a| a.get("account_id").and_then(Value::as_str) != Some(id));
            (200, json!({ "ok": true }))
        }
        ("POST", p) if p.starts_with("/v1/accounts/") && p.ends_with("/usage-report") => {
            (200, json!({ "ok": true }))
        }
        ("DELETE", p) if p.starts_with("/v1/accounts/") => {
            let id = p.trim_start_matches("/v1/accounts/");
            st.accounts
                .retain(|a| a.get("account_id").and_then(Value::as_str) != Some(id));
            (200, json!({ "deleted": true }))
        }
        ("GET", p) if p.starts_with("/v1/accounts/") && p.ends_with("/log") => {
            (200, json!({ "entries": st.audit_log }))
        }
        ("GET", p) if p.starts_with("/v1/accounts/") => {
            let id = p.trim_start_matches("/v1/accounts/");
            match st
                .accounts
                .iter()
                .find(|account| account["account_id"] == id)
            {
                Some(account) => (200, json!({"account": account})),
                None => (404, json!({"detail": "Account not found"})),
            }
        }
        _ => (
            404,
            json!({ "detail": format!("unhandled {method} {path}") }),
        ),
    }
}

fn fake_codex_jwt(email: &str, plan: &str) -> String {
    let hdr = base64url_encode(br#"{"alg":"none","typ":"JWT"}"#);
    let pay = base64url_encode(
        json!({
            "email": email,
            "https://api.openai.com/auth": { "chatgpt_plan_type": plan },
            "exp": 4_102_444_800i64
        })
        .to_string()
        .as_bytes(),
    );
    format!("{hdr}.{pay}.sig")
}

fn write_fake_codex_auth(path: &Path, email: &str, account_id: &str, refresh: &str) {
    if let Some(p) = path.parent() {
        fs::create_dir_all(p).unwrap();
    }
    fs::write(
        path,
        serde_json::to_string_pretty(&json!({
            "OPENAI_API_KEY": null,
            "tokens": {
                "access_token": fake_codex_jwt(email, "pro"),
                "refresh_token": refresh,
                "id_token": fake_codex_jwt(email, "pro"),
                "account_id": account_id,
            }
        }))
        .unwrap(),
    )
    .unwrap();
}

fn run_cmd(
    command_id: &str,
    operands: &[&str],
    options: Vec<(&str, AccountsOptionValue)>,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    stdin_text: Option<&str>,
) -> (i32, String) {
    let ops: Vec<String> = operands.iter().map(|s| (*s).to_string()).collect();
    let mut opt_map = BTreeMap::new();
    for (k, v) in options {
        opt_map.insert(k.to_string(), v);
    }
    let res = run_accounts_cli(&AccountsCliInput {
        command_id,
        operands: &ops,
        options: &opt_map,
        cwd,
        env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text,
    });
    (res.exit_code(), res.message().to_string())
}

fn example_seats() -> Vec<Value> {
    vec![
        json!({"account_id": "acc_owned", "label": "example-seat", "provider": "codex", "is_owner": true}),
        json!({"account_id": "acc_shared", "label": "example-seat", "provider": "codex", "is_owner": false, "owner_login": "  owner-b  "}),
    ]
}

fn account_lookup_env(server: &MockCloudServer, home: &Path) -> BTreeMap<String, String> {
    BTreeMap::from([
        ("HOME".into(), home.display().to_string()),
        ("PDD_ACCOUNTS_URL".into(), server.origin.clone()),
        ("PDD_TOKEN".into(), "fixture-bearer".into()),
    ])
}

fn assert_account_requests(server: &MockCloudServer, expected: &[(&str, &str)]) {
    let state = server.state.lock().unwrap();
    let actual: Vec<_> = state
        .requests
        .iter()
        .map(|req| (req.method.as_str(), req.path.as_str()))
        .collect();
    assert_eq!(actual, expected, "unexpected account request sequence");
}

#[test]
fn ambiguous_seat_label_blocks_leave_in_both_orders() {
    assert_ambiguous_mutation_blocked("accounts.leave");
}

#[test]
fn ambiguous_seat_label_blocks_remove_in_both_orders() {
    assert_ambiguous_mutation_blocked("accounts.remove");
}

fn assert_ambiguous_mutation_blocked(command: &str) {
    let home = tempdir().unwrap();
    for reverse in [false, true] {
        let server = MockCloudServer::start();
        let mut accounts = example_seats();
        if reverse {
            accounts.reverse();
        }
        server.state.lock().unwrap().accounts = accounts;
        let env = account_lookup_env(&server, home.path());
        let (code, message) = run_cmd(
            command,
            &["example-seat"],
            vec![("--provider", AccountsOptionValue::Text("codex".into()))],
            home.path(),
            &env,
            None,
        );

        assert_account_requests(&server, &[("GET", "/v1/accounts")]);
        assert_eq!(code, 2, "{command} with reverse={reverse}: {message}");
        assert!(
            message.starts_with(
                "Account label \"example-seat\" matches multiple seats for provider \"codex\": "
            ),
            "{message}"
        );
        assert!(message.contains("you (acc_owned)"), "{message}");
        assert!(message.contains("owner-b (acc_shared)"), "{message}");
        assert!(
            message.ends_with(". Re-run with the intended account_id."),
            "{message}"
        );
    }
}

#[test]
fn seat_lookup_accepts_ids_and_a_unique_label_beside_a_revoked_seat() {
    let home = tempdir().unwrap();
    for (command, target, method, path, message) in [
        (
            "accounts.leave",
            "acc_shared",
            "POST",
            "/v1/accounts/acc_shared/leave",
            "Left shared account \"example-seat\".",
        ),
        (
            "accounts.remove",
            "acc_owned",
            "DELETE",
            "/v1/accounts/acc_owned",
            "Removed account \"example-seat\".",
        ),
        (
            "accounts.leave",
            "SOLO-SEAT",
            "POST",
            "/v1/accounts/acc_shared/leave",
            "Left shared account \"solo-seat\".",
        ),
    ] {
        let server = MockCloudServer::start();
        let mut accounts = example_seats();
        if target == "SOLO-SEAT" {
            accounts[0]["label"] = json!("solo-seat");
            accounts[0]["revoked"] = json!(true);
            accounts[1]["label"] = json!("solo-seat");
        }
        server.state.lock().unwrap().accounts = accounts;
        let env = account_lookup_env(&server, home.path());
        assert_eq!(
            run_cmd(
                command,
                &[target],
                vec![("--provider", AccountsOptionValue::Text("codex".into()))],
                home.path(),
                &env,
                None
            ),
            (0, message.to_string())
        );
        assert_account_requests(&server, &[("GET", "/v1/accounts"), (method, path)]);
    }
}

#[test]
fn seat_lookup_distinguishes_provider_and_case_insensitive_collisions() {
    let home = tempdir().unwrap();
    let server = MockCloudServer::start();
    let env = account_lookup_env(&server, home.path());
    let mut accounts = example_seats();
    accounts[1]["provider"] = json!("claude");
    server.state.lock().unwrap().accounts = accounts;
    let err = resolve_account(Some("example-seat"), home.path(), &env, None)
        .err()
        .expect("cross-provider label should be ambiguous");
    assert_eq!(err.exit_code(), 2);
    assert_eq!(err.code(), "ambiguous_provider");
    assert_eq!(err.message(), "Account label \"example-seat\" exists for multiple providers (codex, claude). Pass --provider codex or --provider claude.");

    let mut accounts = example_seats();
    accounts[0]["label"] = json!("Example-Seat");
    accounts[1].as_object_mut().unwrap().remove("owner_login");
    server.state.lock().unwrap().accounts = accounts;
    let err = resolve_account(Some("EXAMPLE-SEAT"), home.path(), &env, None)
        .err()
        .expect("case-insensitive label should be ambiguous");
    assert_eq!(err.exit_code(), 2);
    assert_eq!(err.code(), "ambiguous_account");
    assert_eq!(err.message(), "Account label \"EXAMPLE-SEAT\" matches multiple seats for provider \"codex\": you (acc_owned), unknown owner (acc_shared). Re-run with the intended account_id.");
    assert_account_requests(&server, &[("GET", "/v1/accounts"), ("GET", "/v1/accounts")]);
}

#[test]
fn seat_lookup_preserves_id_provider_and_exact_label_precedence() {
    let home = tempdir().unwrap();
    for (target, provider, seat, field, value) in [
        ("acc_shared", None, 0, "label", "acc_shared"),
        ("example-seat", Some("claude"), 1, "provider", "claude"),
        ("example-seat", None, 0, "label", "Example-Seat"),
    ] {
        let server = MockCloudServer::start();
        let env = account_lookup_env(&server, home.path());
        let mut accounts = example_seats();
        accounts[seat][field] = json!(value);
        server.state.lock().unwrap().accounts = accounts;

        let resolved = resolve_account(Some(target), home.path(), &env, provider).unwrap();
        assert_eq!(
            resolved.account()["account_id"],
            "acc_shared",
            "{field}={value}"
        );
        assert_account_requests(&server, &[("GET", "/v1/accounts")]);
    }
}

#[test]
fn seat_lookup_displays_ambiguous_values_on_one_line() {
    let home = tempdir().unwrap();
    let server = MockCloudServer::start();
    let env = account_lookup_env(&server, home.path());
    let mut accounts = example_seats();
    accounts[0]["provider"] = json!("codex\npool");
    accounts[1]["provider"] = json!("codex\npool");
    accounts[1]["owner_login"] = json!("\x1b[31mowner-b\r\nteam\x1b[0m");
    accounts[1]["account_id"] = json!("acc\nshared");
    server.state.lock().unwrap().accounts = accounts;

    let err = resolve_account(
        Some("example\nseat"),
        home.path(),
        &env,
        Some("codex\npool"),
    )
    .err()
    .expect("both raw provider values should match and the label should match after sanitizing");
    assert_eq!(err.code(), "ambiguous_account");
    assert_eq!(err.exit_code(), 2);
    assert_eq!(err.message(), "Account label \"example seat\" matches multiple seats for provider \"codex pool\": you (acc_owned), owner-b team (acc shared). Re-run with the intended account_id.");
    assert_account_requests(&server, &[("GET", "/v1/accounts")]);
}

#[test]
fn accounts_cli_full_lifecycle_import_list_status_use_next_sync_share_accept_pause_remove_log() {
    let server = MockCloudServer::start();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "PDD_STATE_DIR".to_string(),
        state.to_string_lossy().into_owned(),
    );
    env.insert("PDD_ACCOUNTS_URL".to_string(), server.origin.clone());
    env.insert(
        "PDD_TOKEN".to_string(),
        "ghp_secret_cloud_token_9999".to_string(),
    );
    env.insert(
        "PATH".to_string(),
        std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_string()),
    );

    // 1. Import Codex account from ~/.codex/auth.json -> enrolls, materializes isolated home, scrubs source refresh_token!
    let user_auth = home.join(".codex/auth.json");
    write_fake_codex_auth(
        &user_auth,
        "alice@example.com",
        "acct_alice",
        "rt_single_use_secret_123",
    );
    let (code, msg) = run_cmd("accounts.import", &[], vec![], tmp.path(), &env, None);
    assert_eq!(code, 0, "import failed: {msg}");
    assert!(msg.contains("Enrolled Codex account \"alice\""));
    assert!(msg.contains("scrubbed single-use refresh_token"));
    assert!(managed_codex_auth_path(&env).is_file());
    assert!(managed_codex_config_path(&env).is_file());

    // Confirm refresh_token was scrubbed from ~/.codex/auth.json
    let scrubbed_src: Value =
        serde_json::from_str(&fs::read_to_string(&user_auth).unwrap()).unwrap();
    assert_eq!(
        scrubbed_src
            .pointer("/tokens/refresh_token")
            .and_then(Value::as_str),
        Some("")
    );

    // Re-importing the already-stripped file fails with helpful message
    let (code_strip, msg_strip) = run_cmd("accounts.import", &[], vec![], tmp.path(), &env, None);
    assert_eq!(code_strip, 1);
    assert!(msg_strip.contains("stripped refresh token"));

    // Symlink guard refuses --from symlink
    let real_src = tmp.path().join("real-auth.json");
    write_fake_codex_auth(
        &real_src,
        "bob@example.com",
        "acct_bob",
        "rt_bob_secret_456",
    );
    let link_src = tmp.path().join("link-auth.json");
    symlink(&real_src, &link_src).unwrap();
    let (code_sym, msg_sym) = run_cmd(
        "accounts.import",
        &[],
        vec![(
            "--from",
            AccountsOptionValue::Text(link_src.to_string_lossy().into_owned()),
        )],
        tmp.path(),
        &env,
        None,
    );
    assert_eq!(code_sym, 1);
    assert!(msg_sym.to_ascii_lowercase().contains("symlink"));

    // Import second Codex account with explicit --from and --label
    let (code2, msg2) = run_cmd(
        "accounts.import",
        &[],
        vec![
            ("--provider", AccountsOptionValue::Text("codex".to_string())),
            (
                "--from",
                AccountsOptionValue::Text(real_src.to_string_lossy().into_owned()),
            ),
            ("--label", AccountsOptionValue::Text("bob-pro".to_string())),
        ],
        tmp.path(),
        &env,
        None,
    );
    assert_eq!(code2, 0, "import #2 failed: {msg2}");
    assert!(msg2.contains("\"bob-pro\""));

    // 2. Claude import: ANSI line-wrapped token extraction + expired .credentials.json rejection + valid stdin add
    let wrapped = "\x1b[32msk-ant-oat01-ABCDEFGH1234567890abcdefgh1234567890abcdefgh\r\n1234567890_wrapped_tail\x1b[0m\n";
    let extracted = extract_claude_token(wrapped).expect("extract wrapped token");
    assert_eq!(
        extracted,
        "sk-ant-oat01-ABCDEFGH1234567890abcdefgh1234567890abcdefgh1234567890_wrapped_tail"
    );

    let claude_dir = tmp.path().join("claude-exp");
    fs::create_dir_all(&claude_dir).unwrap();
    fs::write(
        claude_dir.join(".credentials.json"),
        json!({ "claudeAiOauth": { "accessToken": "sk-ant-oat01-expiredtok12345", "expiresAt": 1000 } }).to_string(),
    )
    .unwrap();
    let (code_exp, msg_exp) = run_cmd(
        "accounts.import",
        &[],
        vec![
            (
                "--provider",
                AccountsOptionValue::Text("claude".to_string()),
            ),
            (
                "--from",
                AccountsOptionValue::Text(claude_dir.to_string_lossy().into_owned()),
            ),
        ],
        tmp.path(),
        &env,
        None,
    );
    assert_eq!(code_exp, 1);
    assert!(msg_exp.contains("expired"));

    // Claude `add` via piped stdin token succeeds
    let (code_cl, msg_cl) = run_cmd(
        "accounts.add",
        &[],
        vec![
            (
                "--provider",
                AccountsOptionValue::Text("claude".to_string()),
            ),
            ("--label", AccountsOptionValue::Text("cl-work".to_string())),
        ],
        tmp.path(),
        &env,
        Some("Your token: sk-ant-oat01-VALID_PIPED_CLAUDE_TOKEN_98765\n"),
    );
    assert_eq!(code_cl, 0, "claude piped add failed: {msg_cl}");
    assert!(msg_cl.contains("Enrolled Claude account \"cl-work\""));

    // 3. List & status (table + --json)
    let (code_list, msg_list) = run_cmd("accounts.list", &[], vec![], tmp.path(), &env, None);
    assert_eq!(code_list, 0);
    assert!(msg_list.contains("Pool Summary") && msg_list.contains("CODEX"));
    assert!(msg_list.contains("alice"));
    assert!(msg_list.contains("bob-pro"));
    assert!(msg_list.contains("cl-work"));
    assert!(msg_list.split_whitespace().any(|field| field == "88%"));

    let (code_lj, msg_lj) = run_cmd(
        "accounts.list",
        &[],
        vec![("--json", AccountsOptionValue::Flag(true))],
        tmp.path(),
        &env,
        None,
    );
    assert_eq!(code_lj, 0);
    let lj: Value = serde_json::from_str(&msg_lj).unwrap();
    assert_eq!(lj["accounts"].as_array().unwrap().len(), 3);
    assert_eq!(lj["accounts"][0]["five_hour_left_percent"], 88);

    let (code_st, msg_st) = run_cmd(
        "accounts.status",
        &[],
        vec![("--json", AccountsOptionValue::Flag(true))],
        tmp.path(),
        &env,
        None,
    );
    assert_eq!(code_st, 0);
    let st_json: Value = serde_json::from_str(&msg_st).unwrap();
    assert_eq!(st_json["enrolled"], true);
    assert_eq!(st_json["cloud_reachable"], true);
    assert_eq!(st_json["codex_home"]["materialized"], true);

    // 4. `use` & `next`
    let (code_use, msg_use) = run_cmd("accounts.use", &["alice"], vec![], tmp.path(), &env, None);
    assert_eq!(code_use, 0, "use failed: {msg_use}");
    assert!(msg_use.contains("Active codex account set to \"alice\""));

    let (code_next, msg_next) = run_cmd(
        "accounts.next",
        &[],
        vec![("--provider", AccountsOptionValue::Text("codex".to_string()))],
        tmp.path(),
        &env,
        None,
    );
    assert_eq!(code_next, 0, "next failed: {msg_next}");
    assert!(msg_next.contains("Switched codex account to \"bob-pro\""));

    // 5. `sync`, `auto`, and `codex` subcommands are removed (exit 2, zero new HTTP requests).
    let before_reqs = server.state.lock().unwrap().requests.len();
    for (cmd_id, needle) in [
        ("accounts.sync", "pdd accounts sync was removed"),
        ("accounts.auto", "pdd accounts auto was removed"),
        ("accounts.codex", "pdd accounts codex was removed"),
    ] {
        let (code_rem, msg_rem) = run_cmd(cmd_id, &[], vec![], tmp.path(), &env, None);
        assert_eq!(code_rem, 2, "{cmd_id}: {msg_rem}");
        assert!(msg_rem.contains(needle), "{cmd_id}: {msg_rem}");
    }
    assert_eq!(
        server.state.lock().unwrap().requests.len(),
        before_reqs,
        "removed commands must make 0 HTTP calls"
    );

    // 6. `share`, `accept`, `unshare`, `leave`
    let (code_sh, msg_sh) = run_cmd(
        "accounts.share",
        &["alice"],
        vec![(
            "--with",
            AccountsOptionValue::Text("acme/eng,@betaorg".to_string()),
        )],
        tmp.path(),
        &env,
        None,
    );
    assert_eq!(code_sh, 0, "share failed: {msg_sh}");
    assert!(msg_sh.contains("acme/eng") && msg_sh.contains("@betaorg"));

    server.state.lock().unwrap().pending_invites.push(json!({
        "invite_id": "inv_999",
        "account_id": "acc_shared_999",
        "label": "teammate-codex",
        "provider": "codex",
        "owner_login": "carol",
    }));
    let (code_acc, msg_acc) = run_cmd(
        "accounts.accept",
        &["teammate-codex"],
        vec![],
        tmp.path(),
        &env,
        None,
    );
    assert_eq!(code_acc, 0, "accept failed: {msg_acc}");
    assert!(msg_acc.contains("Accepted shared account \"teammate-codex\""));

    let (code_unsh, msg_unsh) = run_cmd(
        "accounts.unshare",
        &["alice"],
        vec![("--with", AccountsOptionValue::Text("acme/eng".to_string()))],
        tmp.path(),
        &env,
        None,
    );
    assert_eq!(code_unsh, 0, "unshare failed: {msg_unsh}");
    assert!(msg_unsh.contains("Revoked \"alice\" access for acme/eng"));

    let (code_leave, msg_leave) = run_cmd(
        "accounts.leave",
        &["teammate-codex"],
        vec![],
        tmp.path(),
        &env,
        None,
    );
    assert_eq!(code_leave, 0, "leave failed: {msg_leave}");
    assert!(msg_leave.contains("Left shared account \"teammate-codex\""));

    // 7. `pause`, `unpause`, `log`, `remove`
    let (code_p, msg_p) = run_cmd(
        "accounts.pause",
        &["bob-pro"],
        vec![],
        tmp.path(),
        &env,
        None,
    );
    assert_eq!(code_p, 0, "pause failed: {msg_p}");
    assert!(msg_p.contains("Paused account \"bob-pro\""));
    assert!(read_cloud_accounts_state(&env)
        .active_for("codex")
        .is_none());

    let (code_up, msg_up) = run_cmd(
        "accounts.unpause",
        &["bob-pro"],
        vec![],
        tmp.path(),
        &env,
        None,
    );
    assert_eq!(code_up, 0, "unpause failed: {msg_up}");
    assert!(msg_up.contains("Unpaused account \"bob-pro\""));

    server.state.lock().unwrap().audit_log.push(json!({
        "created_at": "2026-11-25T12:00:00Z",
        "event": "leased",
        "actor_login": "alice",
        "detail": "machine-1",
    }));
    let (code_log, msg_log) = run_cmd("accounts.log", &["alice"], vec![], tmp.path(), &env, None);
    assert_eq!(code_log, 0);
    assert!(msg_log.contains("leased") && msg_log.contains("alice"));

    let (code_rm, msg_rm) = run_cmd(
        "accounts.remove",
        &["bob-pro"],
        vec![],
        tmp.path(),
        &env,
        None,
    );
    assert_eq!(code_rm, 0, "remove failed: {msg_rm}");
    assert!(msg_rm.contains("Removed account \"bob-pro\""));

    // Confirm recorded HTTP requests include POST /v1/accounts with label and DELETE
    {
        let st = server.state.lock().unwrap();
        assert!(st.requests.iter().any(|r| {
            r.method == "POST"
                && r.path == "/v1/accounts"
                && r.body
                    .as_ref()
                    .and_then(|b| b.get("label"))
                    .and_then(Value::as_str)
                    == Some("alice")
        }));
        assert!(st
            .requests
            .iter()
            .any(|r| r.method == "DELETE" && r.path.starts_with("/v1/accounts/")));
    }

    // 8. Verify borrower 401 does NOT mark account locally as reauth_required, while owner 401 DOES
    let _ = exhaust_cloud_pool_login(&ExhaustCloudPoolOptions {
        cwd: tmp.path(),
        env: &env,
        fallback_agent: None,
        login_id: Some("acc_borrow_1"),
        account_windows: Some(&json!({ "is_owner": false })),
        reason: "HTTP 401 Unauthorized",
        allowed_kinds: Some(&["codex"]),
        skip_account_ids: &[],
        holder_id: "test",
        allow_credits: false,
        now_ms: Some(1_750_000_000_000),
    });
    assert!(!read_cloud_accounts_state(&env)
        .reauth()
        .contains_key("acc_borrow_1"));

    let _ = exhaust_cloud_pool_login(&ExhaustCloudPoolOptions {
        cwd: tmp.path(),
        env: &env,
        fallback_agent: None,
        login_id: Some("acc_owner_1"),
        account_windows: Some(&json!({ "is_owner": true })),
        reason: "HTTP 401 Unauthorized",
        allowed_kinds: Some(&["codex"]),
        skip_account_ids: &[],
        holder_id: "test",
        allow_credits: false,
        now_ms: Some(1_750_000_000_000),
    });
    assert!(read_cloud_accounts_state(&env)
        .reauth()
        .contains_key("acc_owner_1"));
}

#[test]
fn auto_switch_preserves_stow_symlinks_permissions_and_cleans_legacy_blocks() {
    let server = MockCloudServer::start();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let dotfiles = tmp.path().join("dotfiles");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    fs::create_dir_all(&dotfiles).unwrap();

    // Create Stow-style symlink ~/.zshrc -> dotfiles/zshrc with custom mode 0600
    let target_zshrc = dotfiles.join("zshrc");
    fs::write(
        &target_zshrc,
        "export USER_ZSH=1\nalias claude='echo my-claude'\n",
    )
    .unwrap();
    fs::set_permissions(&target_zshrc, fs::Permissions::from_mode(0o600)).unwrap();
    symlink(&target_zshrc, home.join(".zshrc")).unwrap();

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "PDD_STATE_DIR".to_string(),
        state.to_string_lossy().into_owned(),
    );
    env.insert("PDD_ACCOUNTS_URL".to_string(), server.origin.clone());
    env.insert("PDD_TOKEN".to_string(), "ghp_tok".to_string());

    // `pdd accounts auto` is removed and makes zero profile mutations.
    for arg in ["status", "on", "off"] {
        let (c1, m1) = run_cmd("accounts.auto", &[arg], vec![], tmp.path(), &env, None);
        assert_eq!(c1, 2, "auto {arg}: {m1}");
        assert!(
            m1.contains("pdd accounts auto was removed"),
            "auto {arg}: {m1}"
        );
    }
    assert!(fs::symlink_metadata(home.join(".zshrc"))
        .unwrap()
        .file_type()
        .is_symlink());
    let zsh_after_on = fs::read_to_string(&target_zshrc).unwrap();
    assert_eq!(
        zsh_after_on,
        "export USER_ZSH=1\nalias claude='echo my-claude'\n"
    );
    assert!(!home.join(".bashrc").exists());
    assert!(!home.join(".config/fish/config.fish").exists());

    // Pre-existing legacy marked blocks are removed automatically on `accounts.list`,
    // preserving Stow symlinks, custom permissions, and unrelated user lines.
    fs::write(
        &target_zshrc,
        format!(
            "export USER_ZSH=1\nalias claude='echo my-claude'\n\n{AUTO_BEGIN}\nunalias codex claude\n{AUTO_END}\n"
        ),
    )
    .unwrap();
    fs::write(
        home.join(".bashrc"),
        format!("export KEEP=1\n{AUTO_BEGIN}\n# stale old block\n{AUTO_END}\nexport AFTER=2\n"),
    )
    .unwrap();
    let (cl, _) = run_cmd("accounts.list", &[], vec![], tmp.path(), &env, None);
    assert_eq!(cl, 0);
    assert!(fs::symlink_metadata(home.join(".zshrc"))
        .unwrap()
        .file_type()
        .is_symlink());
    let mode = fs::metadata(&target_zshrc).unwrap().permissions().mode() & 0o777;
    assert_eq!(mode, 0o600, "custom permissions must be preserved");
    let cleaned_zsh = fs::read_to_string(&target_zshrc).unwrap();
    assert_eq!(
        cleaned_zsh,
        "export USER_ZSH=1\nalias claude='echo my-claude'\n\n"
    );
    let cleaned_bash = fs::read_to_string(home.join(".bashrc")).unwrap();
    assert_eq!(cleaned_bash, "export KEEP=1\nexport AFTER=2\n");

    // Pre-seed again and verify direct cleanup helper removes legacy block while preserving Stow symlink and 0600 mode.
    fs::write(
        &target_zshrc,
        format!("export USER_ZSH=1\n\n{AUTO_BEGIN}\ncodex() {{ :; }}\n{AUTO_END}\n"),
    )
    .unwrap();
    let removed = pdd_accounts::cli::auto_switch::cleanup_installed_auto_switch_blocks(&env);
    assert_eq!(removed.len(), 1);
    let after_off = fs::read_to_string(&target_zshrc).unwrap();
    assert!(after_off.contains("export USER_ZSH=1"));
    assert!(!after_off.contains(AUTO_BEGIN));
    assert!(fs::symlink_metadata(home.join(".zshrc"))
        .unwrap()
        .file_type()
        .is_symlink());
    let mode_after_off = fs::metadata(&target_zshrc).unwrap().permissions().mode() & 0o777;
    assert_eq!(mode_after_off, 0o600);
}

#[test]
fn accounts_list_active_json_uses_current_quota_observation() {
    let server = MockCloudServer::start();
    let account = json!({
        "account_id": "acc_measured",
        "provider": "codex",
        "label": "measured",
        "state": "ready",
        "is_supported_by_plan": true,
        "access_token_expires_at": "2030-01-09T00:00:00Z",
        "access_token": "synthetic-opaque-list-token",
        "five_hour_used_percent": null,
        "five_hour_reset_at": null,
        "weekly_used_percent": 10,
        "weekly_reset_at": "2030-01-07T00:00:00Z",
        "quota_as_of": "2030-01-01T00:00:00Z",
        "quota_unknown_reasons": { "five_hour": "window_not_reported" },
    });
    server.state.lock().unwrap().accounts.push(account.clone());
    let temp = tempdir().unwrap();
    let env = BTreeMap::from([
        ("HOME".to_string(), temp.path().display().to_string()),
        (
            "PDD_STATE_DIR".to_string(),
            temp.path().display().to_string(),
        ),
        ("PDD_ACCOUNTS_URL".to_string(), server.origin.clone()),
        (
            "PDD_TOKEN".to_string(),
            "synthetic-test-credential".to_string(),
        ),
        (
            "AGY_CLI_FORCE_FILE_TOKEN_STORAGE".to_string(),
            "true".to_string(),
        ),
    ]);
    fs::write(
        temp.path().join("accounts-state.json"),
        json!({ "active": { "codex": {
            "account_id": "acc_measured",
            "five_hour_used_percent": 0,
            "five_hour_reset_at": "2030-01-01T05:00:00Z",
        }}})
        .to_string(),
    )
    .unwrap();

    let (exit, output) = run_cmd(
        "accounts.list",
        &[],
        vec![("--json", AccountsOptionValue::Flag(true))],
        temp.path(),
        &env,
        None,
    );
    assert_eq!(exit, 0);
    let json: Value = serde_json::from_str(&output).unwrap();
    let active = &json["active"]["codex"];
    assert_eq!(json["accounts"][0]["is_supported_by_plan"], true);
    assert_eq!(json["accounts"][0]["access_token_expires_at"], "[redacted]");
    assert_eq!(json["accounts"][0]["access_token"], "[redacted]");
    assert!(!output.contains("synthetic-opaque-list-token"));
    assert_eq!(json["accounts"][0]["five_hour_left_percent"], Value::Null);
    assert_eq!(active["five_hour_left_percent"], Value::Null);
    assert_eq!(active["five_hour_reset_at"], Value::Null);
    assert_eq!(active["weekly_left_percent"], 90);
    assert_eq!(active["quota_as_of"], account["quota_as_of"]);
    assert_eq!(
        active["quota_unknown_reasons"],
        account["quota_unknown_reasons"]
    );
}

#[test]
fn accounts_use_and_next_for_agy_emit_quoted_pdd_agy_command_without_leasing_or_mutating_state() {
    let server = MockCloudServer::start();
    server.state.lock().unwrap().accounts.extend([
        json!({
            "account_id": "acc_agy_simple",
            "label": "test-agy2",
            "provider": "agy",
            "state": "ready",
            "is_owner": true,
        }),
        json!({
            "account_id": "acc_agy_legacy",
            "label": r"legacy\seat's 1",
            "provider": "agy",
            "state": "ready",
            "is_owner": true,
        }),
    ]);

    let temp = tempdir().unwrap();
    let state_path = temp.path().join("accounts-state.json");
    let initial_state = json!({
        "version": 1,
        "enrolled": true,
        "providers": ["codex", "agy"],
        "active": {
            "codex": {
                "account_id": "acc_codex_1",
                "label": "codex-main",
                "provider": "codex"
            }
        }
    })
    .to_string();
    fs::write(&state_path, &initial_state).unwrap();

    let env = BTreeMap::from([
        ("HOME".to_string(), temp.path().display().to_string()),
        (
            "PDD_STATE_DIR".to_string(),
            temp.path().display().to_string(),
        ),
        ("PDD_ACCOUNTS_URL".to_string(), server.origin.clone()),
        (
            "PDD_TOKEN".to_string(),
            "synthetic-test-credential".to_string(),
        ),
    ]);

    // Case-insensitive lookup persists the default `active.agy` seat with zero lease POSTs.
    let (exit_simple, msg_simple) = run_cmd(
        "accounts.use",
        &["TEST-AGY2"],
        vec![("--provider", AccountsOptionValue::Text("agy".to_string()))],
        temp.path(),
        &env,
        None,
    );
    assert_eq!(exit_simple, 0);
    assert!(msg_simple.contains("Default agy account set to \"test-agy2\""));
    assert!(msg_simple.contains("pdd agy --account test-agy2"));
    assert!(!msg_simple.contains("pdd-agy"));
    let state_after_simple: Value =
        serde_json::from_str(&fs::read_to_string(&state_path).unwrap()).unwrap();
    assert_eq!(
        state_after_simple["active"]["agy"]["account_id"],
        "acc_agy_simple"
    );
    assert_eq!(state_after_simple["active"]["agy"]["label"], "test-agy2");
    assert_eq!(
        state_after_simple["active"]["codex"]["account_id"],
        "acc_codex_1"
    );

    // Legacy label containing backslash, apostrophe, and spaces is shell-quoted safely.
    let (exit_legacy, msg_legacy) = run_cmd(
        "accounts.use",
        &[r"legacy\seat's 1"],
        vec![],
        temp.path(),
        &env,
        None,
    );
    assert_eq!(exit_legacy, 0);
    assert!(msg_legacy.contains(r"pdd agy --account 'legacy'\\'seat'\''s 1'"));
    let state_after_legacy: Value =
        serde_json::from_str(&fs::read_to_string(&state_path).unwrap()).unwrap();
    assert_eq!(
        state_after_legacy["active"]["agy"]["account_id"],
        "acc_agy_legacy"
    );

    // Zero lease POSTs were sent for `accounts use` — only read-only GET /v1/accounts lookups.
    let reqs = server.state.lock().unwrap().requests.clone();
    assert_eq!(reqs.len(), 2);
    for req in &reqs {
        assert_eq!(req.method, "GET");
        assert_eq!(req.path, "/v1/accounts");
    }

    // Criterion 1 (next-agy-rotates): `accounts next --provider agy` skips the saved active
    // agy seat (`acc_agy_legacy`), leases `acc_agy_simple` (`test-agy2`), updates active.agy
    // with `materialized_local: false`, and clears the shared agy lease cache.
    let shared_agy_dir = temp.path().join("agy-runtime");
    fs::create_dir_all(&shared_agy_dir).unwrap();
    let shared_agy_file = shared_agy_dir.join("shared.json");
    fs::write(&shared_agy_file, r#"{"account_id":"acc_agy_legacy"}"#).unwrap();

    let (exit_next, msg_next) = run_cmd(
        "accounts.next",
        &[],
        vec![("--provider", AccountsOptionValue::Text("agy".to_string()))],
        temp.path(),
        &env,
        None,
    );
    assert_eq!(exit_next, 0, "next --provider agy failed: {msg_next}");
    assert!(
        msg_next.contains("Switched agy account to \"test-agy2\""),
        "unexpected next output: {msg_next}"
    );
    assert!(
        !shared_agy_file.exists(),
        "shared agy lease cache should be cleared on next"
    );
    let state_after_next: Value =
        serde_json::from_str(&fs::read_to_string(&state_path).unwrap()).unwrap();
    assert_eq!(
        state_after_next["active"]["agy"]["account_id"],
        "acc_agy_simple"
    );
    assert_eq!(state_after_next["active"]["agy"]["label"], "test-agy2");
    assert_eq!(
        state_after_next["active"]["agy"]["materialized_local"],
        false
    );
    assert_eq!(
        state_after_next["active"]["codex"]["account_id"],
        "acc_codex_1"
    );
    let lease_req = server
        .state
        .lock()
        .unwrap()
        .requests
        .iter()
        .find(|r| r.method == "POST" && r.path == "/v1/accounts/lease")
        .cloned()
        .expect("expected POST /v1/accounts/lease for agy");
    let lease_body = lease_req.body.expect("lease body");
    assert_eq!(lease_body["provider"], "agy");
    assert_eq!(lease_body["skip_account_ids"], json!(["acc_agy_legacy"]));

    // Criterion 2 (pause-agy-clears-active): `accounts pause test-agy2 --provider agy`
    // pauses the seat in PDD Cloud, clears active.agy, and clears the shared agy lease cache.
    fs::write(&shared_agy_file, r#"{"account_id":"acc_agy_simple"}"#).unwrap();
    let (exit_pause, msg_pause) = run_cmd(
        "accounts.pause",
        &["test-agy2"],
        vec![("--provider", AccountsOptionValue::Text("agy".to_string()))],
        temp.path(),
        &env,
        None,
    );
    assert_eq!(exit_pause, 0, "pause --provider agy failed: {msg_pause}");
    assert_eq!(msg_pause, "Paused account \"test-agy2\".");
    assert!(
        !shared_agy_file.exists(),
        "shared agy lease cache should be cleared on pause"
    );
    let state_after_pause: Value =
        serde_json::from_str(&fs::read_to_string(&state_path).unwrap()).unwrap();
    assert!(
        state_after_pause["active"].get("agy").is_none(),
        "active.agy must be cleared when pausing the active agy seat"
    );
    assert_eq!(
        state_after_pause["active"]["codex"]["account_id"],
        "acc_codex_1"
    );

    // Criterion 3 (unpause-agy-resumes): `accounts unpause test-agy2 --provider agy`
    // resumes leasing in PDD Cloud and clears the shared agy lease cache.
    fs::write(&shared_agy_file, r#"{"account_id":"acc_agy_legacy"}"#).unwrap();
    let (exit_unpause, msg_unpause) = run_cmd(
        "accounts.unpause",
        &["test-agy2"],
        vec![("--provider", AccountsOptionValue::Text("agy".to_string()))],
        temp.path(),
        &env,
        None,
    );
    assert_eq!(
        exit_unpause, 0,
        "unpause --provider agy failed: {msg_unpause}"
    );
    assert_eq!(msg_unpause, "Unpaused account \"test-agy2\".");
    assert!(
        !shared_agy_file.exists(),
        "shared agy lease cache should be cleared on unpause"
    );

    // Criterion 4 (invalid-provider-refused): unknown provider exits 2 with zero Cloud calls.
    let req_count_before_bad = server.state.lock().unwrap().requests.len();
    for (route, operands) in [
        ("accounts.next", &[][..]),
        ("accounts.pause", &["test-agy2"][..]),
        ("accounts.unpause", &["test-agy2"][..]),
    ] {
        let (code, msg) = run_cmd(
            route,
            operands,
            vec![(
                "--provider",
                AccountsOptionValue::Text("gemini".to_string()),
            )],
            temp.path(),
            &env,
            None,
        );
        assert_eq!(code, 2, "{route} with unknown provider must exit 2: {msg}");
        assert!(
            msg.contains("codex, claude, agy"),
            "unexpected error: {msg}"
        );
    }
    assert_eq!(
        server.state.lock().unwrap().requests.len(),
        req_count_before_bad,
        "unknown provider must fail before any Cloud request"
    );
}

#[test]
fn codex_and_claude_add_replace_clear_the_mark_and_keep_the_cooling_pin() {
    let cloud = MockCloudServer::start();
    {
        let mut mock = cloud.state.lock().unwrap();
        mock.allow_reenrollment = true;
        mock.fail_lease_status = Some(403);
        for provider in ["codex", "claude"] {
            mock.accounts.push(json!({
                "account_id": provider, "provider": provider, "label": "demo",
                "is_owner": true, "state": "cooling",
                "last_refresh_at": "2026-12-12T10:00:00Z"
            }));
        }
    }
    let root = tempdir().unwrap();
    let fake_codex = root.path().join("codex");
    test_executable::write_executable(
        &fake_codex,
        r#"#!/bin/sh
[ "$1" = login ] || exit 0
cp "$FIXTURE_AUTH" "$CODEX_HOME/auth.json"
"#,
        0o700,
    );
    let auth = root.path().join("fixture-auth.json");
    write_fake_codex_auth(&auth, "", "fixture-subject", "fixture-refresh");
    let env = BTreeMap::from([
        ("HOME".into(), root.path().display().to_string()),
        ("PDD_STATE_DIR".into(), root.path().display().to_string()),
        ("PDD_ACCOUNTS_URL".into(), cloud.origin.clone()),
        ("PDD_TOKEN".into(), "fixture-cloud-bearer".into()),
        ("PDD_CODEX_BIN".into(), fake_codex.display().to_string()),
        ("FIXTURE_AUTH".into(), auth.display().to_string()),
        ("PATH".into(), "/usr/bin:/bin".into()),
    ]);
    let state = root.path().join("accounts-state.json");
    let mark = json!({ "marked_at": "2026-12-12T11:30:00Z" });
    fs::write(
        &state,
        json!({
            "enrolled": true, "providers": ["codex", "claude"],
            "active": {
                "codex": { "account_id": "codex", "state": "reauth_required",
                    "auto_rotate": false, "pinned_while_cooling": true },
                "claude": { "account_id": "claude", "state": "reauth_required",
                    "auto_rotate": false, "pinned_while_cooling": true }
            },
            "reauth": { "codex": mark, "claude": mark, "other": mark }
        })
        .to_string(),
    )
    .unwrap();

    for (provider, stdin) in [
        ("codex", None),
        (
            "claude",
            Some("sk-ant-oat01-syntheticFixtureTokenForReenrollment00000"),
        ),
    ] {
        let (code, message) = run_cmd(
            "accounts.add",
            &[],
            vec![
                ("--provider", AccountsOptionValue::Text(provider.into())),
                ("--label", AccountsOptionValue::Text("demo".into())),
                ("--replace", AccountsOptionValue::Flag(true)),
            ],
            root.path(),
            &env,
            stdin,
        );
        assert_eq!(code, 0, "{provider} add failed");
        assert!(message.contains("refreshed credentials"));
        let saved: Value = serde_json::from_slice(&fs::read(&state).unwrap()).unwrap();
        assert!(saved["reauth"].get(provider).is_none());
        assert_eq!(saved["reauth"]["other"], mark);
        assert_eq!(saved["active"][provider]["state"], "cooling");
        assert_eq!(saved["active"][provider]["auto_rotate"], false);
        assert_eq!(saved["active"][provider]["pinned_while_cooling"], true);
    }
}

#[test]
fn codex_reenrollment_caches_and_displays_email_while_redacting_tokens() {
    use pdd_infra::redact::redact_secrets;

    let cloud = MockCloudServer::start();
    {
        let mut mock = cloud.state.lock().unwrap();
        mock.allow_reenrollment = true;
        mock.accounts.push(json!({
            "account_id": "seat-legacy", "provider": "codex", "label": "custom-label",
            "is_owner": true, "state": "reauth_required", "provider_email": null,
            "five_hour_used_percent": 27, "weekly_used_percent": 38,
        }));
        mock.all_cooling_wake_at = Some("2030-01-01T12:00:00.000Z".into());
    }
    let root = tempdir().unwrap();
    let env = BTreeMap::from([
        ("HOME".into(), root.path().display().to_string()),
        ("PDD_STATE_DIR".into(), root.path().display().to_string()),
        ("PDD_ACCOUNTS_URL".into(), cloud.origin.clone()),
        ("PDD_TOKEN".into(), "fixture-cloud-bearer".into()),
    ]);
    fs::write(
        root.path().join("accounts-state.json"),
        json!({"enrolled": true, "providers": ["codex"], "active": {
            "codex": {"account_id": "seat-legacy", "provider": "codex", "is_owner": true, "state": "reauth_required"}
        }}).to_string(),
    ).unwrap();
    let show = || {
        run_cmd(
            "accounts.show",
            &["custom-label"],
            vec![],
            root.path(),
            &env,
            None,
        )
    };
    let (code, output) = show();
    assert_eq!(code, 0);
    assert!(output.contains("Sign-in email: unavailable"));

    let header = base64url_encode(br#"{"alg":"none"}"#);
    let profile = base64url_encode(
        br#"{"https://api.openai.com/profile":{"email":"  Alice@Example.COM  "}}"#,
    );
    let access = format!("{header}.{profile}.fixture");
    let id = format!("{header}.e30.fixture");
    let refresh = "fixture-refresh-opaque";
    let auth_path = root.path().join("auth.json");
    fs::write(&auth_path, json!({"tokens": {
        "id_token": id, "access_token": access, "refresh_token": refresh, "account_id": "fixture-subject"
    }}).to_string()).unwrap();
    let (code, _) = run_cmd(
        "accounts.import",
        &[],
        vec![
            ("--label", AccountsOptionValue::Text("custom-label".into())),
            (
                "--from",
                AccountsOptionValue::Text(auth_path.display().to_string()),
            ),
        ],
        root.path(),
        &env,
        None,
    );
    assert_eq!(code, 0);

    let state_path = root.path().join("accounts-state.json");
    let cached = fs::read_to_string(&state_path).unwrap();
    let state: Value = serde_json::from_str(&cached).unwrap();
    assert_eq!(
        state["active"]["codex"]["provider_email"],
        "alice@example.com"
    );
    assert!(!cached.contains("access_token\""));
    assert!(!cached.contains("refresh_token\""));
    assert!(!cached.contains("id_token\""));
    for token in [&access[..], &id[..], refresh] {
        assert!(!cached.contains(token));
        assert!(redact_secrets(token, &[]) == "[redacted]");
    }
    assert!(redact_secrets("alice@example.com", &[]) == "alice@example.com");

    let (code, output) = show();
    assert_eq!(code, 0);
    assert!(output.contains("Sign-in email: alice@example.com"));

    // A live null, such as a change from owner to borrower, replaces the cached email.
    {
        let mut mock = cloud.state.lock().unwrap();
        mock.accounts[0]["is_owner"] = json!(false);
        mock.accounts[0]["provider_email"] = Value::Null;
    }
    let (code, output) = run_cmd(
        "accounts.status",
        &[],
        vec![("--json", AccountsOptionValue::Flag(true))],
        root.path(),
        &env,
        None,
    );
    assert_eq!(code, 0);
    let status: Value = serde_json::from_str(&output).unwrap();
    assert_eq!(
        status["active"]["codex"].get("provider_email"),
        Some(&Value::Null)
    );
    assert!(!output.contains("alice@example.com"));
}

#[test]
fn codex_import_defaults_interpreter_on_and_respects_no_interpreter() {
    let server = MockCloudServer::start();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();

    let env = BTreeMap::from([
        ("HOME".into(), home.display().to_string()),
        ("PDD_STATE_DIR".into(), state.display().to_string()),
        ("PDD_ACCOUNTS_URL".into(), server.origin.clone()),
        ("PDD_TOKEN".into(), "fixture-cloud-token".into()),
        ("PDD_CODEX_BIN".into(), "/nonexistent/codex".into()),
    ]);

    // Non-Codex --no-interpreter fails fast with exit 2 and zero HTTP requests.
    for cmd in ["accounts.add", "accounts.import"] {
        let (code, msg) = run_cmd(
            cmd,
            &[],
            vec![
                ("--provider", AccountsOptionValue::Text("claude".into())),
                ("--no-interpreter", AccountsOptionValue::Flag(true)),
            ],
            tmp.path(),
            &env,
            None,
        );
        assert_eq!(code, 2);
        assert!(msg.contains("--no-interpreter is only supported for Codex accounts."));
    }
    assert!(server.state.lock().unwrap().requests.is_empty());

    // Default Codex import sends interpreter_enabled: true and prints the ON notice.
    let auth1 = tmp.path().join("auth1.json");
    write_fake_codex_auth(&auth1, "demo@example.com", "acct_demo1", "rt_demo1");
    let (code1, msg1) = run_cmd(
        "accounts.import",
        &[],
        vec![
            ("--provider", AccountsOptionValue::Text("codex".into())),
            ("--label", AccountsOptionValue::Text("demo".into())),
            (
                "--from",
                AccountsOptionValue::Text(auth1.display().to_string()),
            ),
        ],
        tmp.path(),
        &env,
        None,
    );
    assert_eq!(code1, 0);
    assert!(msg1.contains(
        "Prompt Interpreter: ON — PDD can use this subscription for Interpreter runs. Turn off anytime: pdd accounts interpreter off demo"
    ));

    // When Codex accounts are listed, INTERPRETER column shows on/off with no footer line.
    let (list_code1, list_msg1) = run_cmd("accounts.list", &[], vec![], tmp.path(), &env, None);
    assert_eq!(list_code1, 0);
    assert!(list_msg1
        .lines()
        .any(|h| h.starts_with("CODEX") && h.contains("RC EXPIRES") && h.contains("INTERPRETER")));
    assert!(list_msg1
        .lines()
        .any(|l| l.contains("demo") && before_checked(l).ends_with("  on")));
    assert!(!list_msg1.contains("Prompt Interpreter on:"));
    assert!(!list_msg1.contains("Prompt Interpreter:"));
    assert!(!list_msg1.contains("Private Prompt Interpreter"));

    // Codex import with --no-interpreter sends interpreter_enabled: false and prints OFF notice.
    let auth2 = tmp.path().join("auth2.json");
    write_fake_codex_auth(&auth2, "demo2@example.com", "acct_demo2", "rt_demo2");
    let (code2, msg2) = run_cmd(
        "accounts.import",
        &[],
        vec![
            ("--provider", AccountsOptionValue::Text("codex".into())),
            ("--label", AccountsOptionValue::Text("demo2".into())),
            (
                "--from",
                AccountsOptionValue::Text(auth2.display().to_string()),
            ),
            ("--no-interpreter", AccountsOptionValue::Flag(true)),
        ],
        tmp.path(),
        &env,
        None,
    );
    assert_eq!(code2, 0);
    assert!(msg2
        .contains("Prompt Interpreter: OFF. Turn on anytime: pdd accounts interpreter on demo2"));

    // With mixed ON/OFF Codex accounts, each row shows its INTERPRETER state (on / off).
    let (list_code2, list_msg2) = run_cmd("accounts.list", &[], vec![], tmp.path(), &env, None);
    assert_eq!(list_code2, 0);
    assert!(list_msg2.lines().any(|l| l.contains("demo")
        && !l.contains("demo2")
        && before_checked(l).ends_with("  on")));
    assert!(list_msg2
        .lines()
        .any(|l| l.contains("demo2") && before_checked(l).ends_with("  off")));
    assert!(!list_msg2.contains("Prompt Interpreter on:"));
    assert!(!list_msg2.contains("Prompt Interpreter:"));
    assert!(!list_msg2.contains("Private Prompt Interpreter"));

    // Confirm exact enrollment request payloads sent to POST /v1/accounts.
    {
        let state = server.state.lock().unwrap();
        let enroll_posts: Vec<&Value> = state
            .requests
            .iter()
            .filter(|r| r.method == "POST" && r.path == "/v1/accounts")
            .filter_map(|r| r.body.as_ref())
            .collect();
        assert_eq!(enroll_posts.len(), 2);
        assert_eq!(enroll_posts[0]["label"], "demo");
        assert_eq!(enroll_posts[0]["interpreter_enabled"], true);
        assert_eq!(enroll_posts[1]["label"], "demo2");
        assert_eq!(enroll_posts[1]["interpreter_enabled"], false);
    }

    // Codex re-enrollment (already_enrolled: true) also prints the effective Prompt Interpreter state.
    server.state.lock().unwrap().allow_reenrollment = true;
    let auth_re = tmp.path().join("auth-re.json");
    write_fake_codex_auth(&auth_re, "demo@example.com", "acct_demo1", "rt_demo1_fresh");
    let (code_re, msg_re) = run_cmd(
        "accounts.import",
        &[],
        vec![
            ("--provider", AccountsOptionValue::Text("codex".into())),
            ("--label", AccountsOptionValue::Text("demo".into())),
            (
                "--from",
                AccountsOptionValue::Text(auth_re.display().to_string()),
            ),
            ("--no-interpreter", AccountsOptionValue::Flag(true)),
        ],
        tmp.path(),
        &env,
        None,
    );
    assert_eq!(code_re, 0);
    assert!(msg_re.contains("Already enrolled as demo (demo@example.com) — refreshed credentials"));
    assert!(msg_re
        .contains("Prompt Interpreter: OFF. Turn on anytime: pdd accounts interpreter on demo"));
}

#[cfg(unix)]
#[path = "support/auto_switch_4092.rs"]
mod auto_switch_4092;

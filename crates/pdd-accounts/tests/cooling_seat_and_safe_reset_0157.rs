//! Tests for 0.1.57 pdd-accounts parity (#3791 / #3784):
//! - Explicit cooling seat pinning (`pdd accounts use <label>`) sends `allow_cooling: true`
//!   and `auto_rotate: false`, while automatic rotation skips cooling seats.
//! - `pdd-codex` respects an explicitly pinned cooling seat and sends `allow_cooling: true`.
//! - Safe `pdd accounts reset`: blocks automated runs by default, requires confirmation or
//!   `--yes` for non-dry-run, supports `--dry-run`, rejects non-codex/paused/reauth accounts,
//!   and updates cached local active codex state on mock reset (NEVER touches real cloud/credits).

use pdd_accounts::cli::{run_accounts_cli, AccountsCliInput, AccountsOptionValue};
use pdd_accounts::cloud::state::read_cloud_accounts_state;
use pdd_accounts::config::local_pool::load_login_pool;
use pdd_accounts::leases::{lease_cloud_account, LeaseRequest};
use pdd_accounts::wrappers::codex::run_pdd_codex_cli;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Write};
use std::net::TcpListener;
use std::os::unix::fs::PermissionsExt;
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

fn base_env(home: &std::path::Path, url: &str) -> BTreeMap<String, String> {
    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "PDD_STATE_DIR".to_string(),
        home.join(".state").to_string_lossy().into_owned(),
    );
    env.insert("PDD_ACCOUNTS_URL".to_string(), url.to_string());
    env.insert("PDD_TOKEN".to_string(), "test-token-local".to_string());
    env
}

#[test]
fn explicit_cooling_use_pins_with_allow_cooling_while_auto_rotate_omits_it() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    let cwd = dir.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    let (url, recorded) = spawn_mock_cloud_server(|method, path, body| {
        if method == "GET" && path.starts_with("/v1/accounts") {
            return (
                200,
                json!({
                    "accounts": [{
                        "account_id": "acc-cool-1",
                        "label": "cool-seat",
                        "provider": "codex",
                        "state": "cooling",
                        "is_owner": true,
                        "five_hour_used_percent": 100,
                        "weekly_used_percent": 60
                    }]
                }),
            );
        }
        if method == "POST" && path == "/v1/accounts/lease" {
            let allow_cooling = body
                .get("allow_cooling")
                .and_then(Value::as_bool)
                .unwrap_or(false);
            if allow_cooling {
                return (
                    200,
                    json!({
                        "state": "leased",
                        "account": {
                            "account_id": "acc-cool-1",
                            "label": "cool-seat",
                            "provider": "codex",
                            "state": "cooling",
                            "is_owner": true,
                            "five_hour_used_percent": 100,
                            "weekly_used_percent": 60
                        },
                        "lease": {
                            "lease_id": "lease-cool-1",
                            "delivery_mode": "gateway_grant",
                            "codex_gateway_token": "pddg_local_mock_token_12345",
                            "codex_gateway_url": "http://127.0.0.1:9/v1",
                            "codex_backend_api_url": "http://127.0.0.1:9/backend-api",
                            "expires_at": "2099-01-01T00:00:00Z"
                        }
                    }),
                );
            }
            return (
                200,
                json!({ "state": "all_cooling", "wake_at": "2099-01-01T01:00:00Z" }),
            );
        }
        (404, json!({ "error": "not_found" }))
    });

    let env = base_env(&home, &url);

    // 1. Automatic lease request NEVER sends allow_cooling
    let auto_req = LeaseRequest::for_provider("codex");
    let auto_reply = lease_cloud_account(&auto_req, &cwd, &env).unwrap();
    assert_eq!(
        auto_reply.get("state").and_then(Value::as_str),
        Some("all_cooling")
    );
    {
        let reqs = recorded.lock().unwrap();
        let lease_req = reqs
            .iter()
            .find(|r| r.method == "POST" && r.path == "/v1/accounts/lease")
            .unwrap();
        assert!(
            lease_req.body.get("allow_cooling").is_none(),
            "auto rotation must not send allow_cooling: {}",
            lease_req.body
        );
    }

    // 2. Explicit `pdd accounts use cool-seat` sends allow_cooling: true & auto_rotate: false
    let operands = vec!["cool-seat".to_string()];
    let options = BTreeMap::new();
    let res = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.use",
        operands: &operands,
        options: &options,
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(res.exit_code(), 0, "msg={}", res.message());
    assert!(
        res.message().contains("(pinned while cooling)"),
        "expected cooling pin note: {}",
        res.message()
    );

    let saved = read_cloud_accounts_state(&env);
    let active_codex = saved.active_for("codex").expect("active codex saved");
    assert_eq!(
        active_codex.get("state").and_then(Value::as_str),
        Some("cooling")
    );
    assert_eq!(
        active_codex.get("auto_rotate").and_then(Value::as_bool),
        Some(false)
    );

    // 3. `pdd-codex` detects the pinned cooling seat from state and acquires pinned session with allow_cooling: true
    let fake_codex = dir.path().join("fake-codex");
    fs::write(&fake_codex, "#!/bin/sh\nexit 0\n").unwrap();
    let mut perms = fs::metadata(&fake_codex).unwrap().permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&fake_codex, perms).unwrap();

    let mut codex_env = env.clone();
    codex_env.insert(
        "PDD_CODEX_BIN".to_string(),
        fake_codex.to_string_lossy().into_owned(),
    );
    codex_env.insert(
        "PDD_CODEX_RUNTIME_ROOT".to_string(),
        dir.path().join("codex-rt").to_string_lossy().into_owned(),
    );
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_pdd_codex_cli(
        &["exec".to_string(), "hello".to_string()],
        &cwd,
        &codex_env,
        &mut out,
        &mut err,
    );
    assert_eq!(code, 0, "stderr={}", String::from_utf8_lossy(&err));

    let reqs = recorded.lock().unwrap();
    let pin_req = reqs
        .iter()
        .find(|r| r.body.get("holder_id").and_then(Value::as_str) == Some("pdd-codex-pin"))
        .expect("pdd-codex should acquire pinned session for pinned cooling active seat");
    assert_eq!(
        pin_req.body.get("preferred_label").and_then(Value::as_str),
        Some("cool-seat")
    );
    assert_eq!(
        pin_req.body.get("allow_cooling").and_then(Value::as_bool),
        Some(true)
    );
    assert_eq!(
        pin_req.body.get("auto_rotate").and_then(Value::as_bool),
        Some(false)
    );
}

#[test]
fn safe_accounts_reset_guards_automated_runs_confirmation_dry_run_and_state_sync() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    let cwd = dir.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    let (url, recorded) = spawn_mock_cloud_server(|method, path, body| {
        if method == "GET" && path.starts_with("/v1/accounts") {
            return (
                200,
                json!({
                    "accounts": [
                        {
                            "account_id": "acc-codex-1",
                            "label": "work-codex",
                            "provider": "codex",
                            "state": "cooling",
                            "five_hour_used_percent": 100,
                            "weekly_used_percent": 40
                        },
                        {
                            "account_id": "acc-claude-1",
                            "label": "work-claude",
                            "provider": "claude",
                            "state": "ready"
                        },
                        {
                            "account_id": "acc-agy-1",
                            "label": "work-agy",
                            "provider": "agy",
                            "state": "ready"
                        }
                    ]
                }),
            );
        }
        if method == "POST" && path == "/v1/accounts/acc-codex-1/reset" {
            let dry = body
                .get("dry_run")
                .and_then(Value::as_bool)
                .unwrap_or(false);
            if dry {
                return (
                    200,
                    json!({
                        "available_count": 2,
                        "selected_credit": {
                            "id": "cred-1",
                            "title": "Monthly usage reset",
                            "expires_at": "2027-01-01T00:00:00Z"
                        }
                    }),
                );
            }
            return (
                200,
                json!({
                    "remaining_credits": 1,
                    "account": {
                        "account_id": "acc-codex-1",
                        "label": "work-codex",
                        "provider": "codex",
                        "state": "ready",
                        "five_hour_used_percent": 0,
                        "weekly_used_percent": 0
                    }
                }),
            );
        }
        (404, json!({ "error": "not_found" }))
    });

    let env = base_env(&home, &url);

    let state_base = std::path::Path::new(&env["PDD_STATE_DIR"]);
    let caches = [
        pdd_accounts::wrappers::session::shared_codex_runtime_dir_path(&env, None, None)
            .join("lease.json"),
        pdd_accounts::wrappers::claude::shared_claude_runtime_dir(&env, None).join("v2/lease.json"),
        state_base.join("agy-runtime/shared.json"),
    ];
    let lease_contents = r#"{"lease_id":"fixture-existing"}"#;
    for path in &caches {
        pdd_infra::fs_safe::create_private_dir_atomic(path.parent().unwrap(), true).unwrap();
        fs::write(path, lease_contents).unwrap();
    }

    // 1. Unsupported (agy) account rejected with exit 2
    let res = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.reset",
        operands: &["work-agy".to_string()],
        options: &BTreeMap::new(),
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(res.exit_code(), 2);
    assert!(res
        .message()
        .contains("only supported for Codex and Claude"));

    // 2. Automated run and AI agent sessions blocked by default (NEVER call /reset endpoint!)
    let mut yes_opts = BTreeMap::new();
    yes_opts.insert("--yes".to_string(), AccountsOptionValue::Flag(true));
    for (var, val) in [
        ("PDD_AUTOPILOT_RUN", "1"),
        ("CLAUDECODE", "1"),
        ("CODEX_CI", "1"),
        ("CODEX_THREAD_ID", "thread-abc"),
        ("CODEX_MANAGED_BY_NPM", "1"),
        ("PDD_AGENT_SESSION", "1"),
    ] {
        let mut agent_env = env.clone();
        agent_env.insert(var.to_string(), val.to_string());
        let blocked = run_accounts_cli(&AccountsCliInput {
            command_id: "accounts.reset",
            operands: &["work-codex".to_string()],
            options: &yes_opts,
            cwd: &cwd,
            env: &agent_env,
            stdin_is_tty: false,
            stdout_is_tty: false,
            stdin_text: None,
        });
        assert_eq!(blocked.exit_code(), 1, "env {var} should block reset");
        assert!(
            blocked
                .message()
                .contains("blocked by local Autopilot policy"),
            "env {var} should report blocked local Autopilot policy"
        );
    }
    let mut auto_env = env.clone();
    auto_env.insert("PDD_AUTOPILOT_RUN".to_string(), "1".to_string());
    assert!(
        !recorded
            .lock()
            .unwrap()
            .iter()
            .any(|r| r.path.ends_with("/reset")),
        "blocked reset must never hit /reset API"
    );

    // 3. Dry-run succeeds even inside automated run without --yes
    let mut dry_opts = BTreeMap::new();
    dry_opts.insert("--dry-run".to_string(), AccountsOptionValue::Flag(true));
    let dry = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.reset",
        operands: &["work-codex".to_string()],
        options: &dry_opts,
        cwd: &cwd,
        env: &auto_env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(dry.exit_code(), 0, "msg={}", dry.message());
    assert!(dry.message().contains("2 reset credits available"));
    assert!(dry.message().contains("cred-1"));

    // 4. Non-interactive without --yes requires confirmation (exit 2)
    let no_tty = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.reset",
        operands: &["work-codex".to_string()],
        options: &BTreeMap::new(),
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(no_tty.exit_code(), 2);
    assert!(no_tty.message().contains("Confirmation required"));

    // 5. Interactive "n" cancels cleanly (exit 0)
    let cancelled = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.reset",
        operands: &["work-codex".to_string()],
        options: &BTreeMap::new(),
        cwd: &cwd,
        env: &env,
        stdin_is_tty: true,
        stdout_is_tty: true,
        stdin_text: Some("n\n"),
    });
    assert_eq!(cancelled.exit_code(), 0);
    assert!(cancelled.message().contains("Cancelled usage limit reset"));

    assert!(caches.iter().all(|path| path.exists()));

    // 6. Real reset (mocked) with --yes succeeds and reports remaining credit
    let real_reset = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.reset",
        operands: &["work-codex".to_string()],
        options: &yes_opts,
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(real_reset.exit_code(), 0, "msg={}", real_reset.message());
    assert!(real_reset
        .message()
        .contains("Reset usage limits for \"work-codex\""));
    assert!(real_reset.message().contains("1 reset credit remaining"));

    let [codex_cache, claude_cache, agy_cache] = caches;
    assert!(!codex_cache.exists(), "retained Codex cache");
    for (provider, path) in [("Claude", claude_cache), ("Antigravity", agy_cache)] {
        assert_eq!(
            fs::read_to_string(&path).unwrap_or_else(|err| panic!("lost {provider} lease: {err}")),
            lease_contents,
            "changed {provider} lease"
        );
    }

    // 7. pool.json accepts reset: "never" | "manual" | "allow" and rejects invalid values
    let pool_dir = home.join(".pdd");
    fs::create_dir_all(&pool_dir).unwrap();
    for pol in ["never", "manual", "allow"] {
        fs::write(
            pool_dir.join("pool.json"),
            format!(r#"{{"reset":"{pol}","logins":[{{"kind":"codex","id":"c1"}}]}}"#),
        )
        .unwrap();
        let loaded = load_login_pool(&cwd, &env, None, None).unwrap();
        assert_eq!(loaded.reset(), pol);
    }
    fs::write(
        pool_dir.join("pool.json"),
        r#"{"reset":"auto","logins":[{"kind":"codex","id":"c1"}]}"#,
    )
    .unwrap();
    let bad = load_login_pool(&cwd, &env, None, None).unwrap_err();
    assert!(bad.contains("\"never\", \"manual\", or \"allow\""));
}

#[path = "support/account_rotation_3998.rs"]
mod account_rotation_3998;

#[path = "support/extra_credits_policy_why.rs"]
mod extra_credits_policy_why;

#[path = "support/claude_reset_cli.rs"]
mod claude_reset_cli;
#[path = "support/policy_switches.rs"]
mod policy_switches;

#[test]
fn explicit_and_saved_cooling_pins_reach_cloud_for_every_provider() {
    use pdd_accounts::core::types::CLOUD_PROVIDERS;
    use std::process::Command;

    let (url, requests) = spawn_mock_cloud_server(|method, path, _| match (method, path) {
        ("GET", "/v1/accounts") => (200, json!({"accounts": []})),
        ("POST", "/v1/accounts/lease") => (200, json!({"state": "all_cooling"})),
        _ => (404, json!({})),
    });
    for &provider in CLOUD_PROVIDERS {
        let binary = match provider {
            "codex" => env!("CARGO_BIN_EXE_pdd-codex"),
            "claude" => env!("CARGO_BIN_EXE_pdd-claude"),
            "agy" => env!("CARGO_BIN_EXE_pdd-agy"),
            _ => panic!("unhandled provider {provider}"),
        };
        let home = tempdir().unwrap();
        let env = base_env(home.path(), &url);
        let state = std::path::Path::new(&env["PDD_STATE_DIR"]);
        fs::create_dir(state).unwrap();
        let fake_agent = home.path().join("fixture-agent");
        fs::write(&fake_agent, "#!/bin/sh\nexit 99\n").unwrap();
        fs::set_permissions(&fake_agent, fs::Permissions::from_mode(0o700)).unwrap();

        for (args, label, marker, expected) in [
            (
                &["--account", "fixture-explicit"][..],
                json!("fixture-saved"),
                json!(true),
                Some("fixture-explicit"),
            ),
            (
                &[][..],
                json!("fixture-saved"),
                json!(true),
                Some("fixture-saved"),
            ),
            (&[][..], Value::Null, json!(true), None),
            (&[][..], json!("   "), json!(true), None),
            (&[][..], json!("fixture-saved"), json!("true"), None),
        ] {
            fs::write(
                state.join("accounts-state.json"),
                json!({
                    "version": 1, "enrolled": true, "providers": [provider],
                    "active": { (provider): {
                        "account_id": "fixture-saved-id", "label": label,
                        "state": "cooling", "auto_rotate": false, "pinned_while_cooling": marker
                    } }
                })
                .to_string(),
            )
            .unwrap();
            requests.lock().unwrap().clear();
            let output = Command::new(binary)
                .args(args)
                .current_dir(home.path())
                .env_clear()
                .envs(&env)
                .env(
                    format!("PDD_{}_BIN", provider.to_ascii_uppercase()),
                    &fake_agent,
                )
                .output()
                .unwrap();
            assert!(!output.status.success());
            assert_ne!(output.status.code(), Some(99));
            let recorded = requests.lock().unwrap();
            let leases: Vec<_> = recorded
                .iter()
                .filter(|request| request.method == "POST" && request.path == "/v1/accounts/lease")
                .map(|request| &request.body)
                .collect();
            assert_eq!(
                leases.len(),
                1,
                "{provider}: {}",
                String::from_utf8_lossy(&output.stderr)
            );
            assert_eq!(leases[0]["provider"], provider);
            assert_eq!(
                leases[0]["preferred_label"].as_str(),
                expected,
                "{provider}"
            );
            if expected.is_some() {
                assert!(leases[0]["current_account_id"].is_null(), "{provider}");
                assert_eq!(leases[0]["allow_cooling"], true, "{provider}");
                assert_eq!(leases[0]["auto_rotate"], false, "{provider}");
            } else {
                assert!(leases[0].get("allow_cooling").is_none(), "{provider}");
            }
        }
    }
}

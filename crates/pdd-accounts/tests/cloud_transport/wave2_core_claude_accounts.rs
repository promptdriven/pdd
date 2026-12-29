//! End-to-end and property integration tests for Wave 2 Core, Claude, and `pdd accounts` parity:
//! - In-process `gh auth token` caching + single 401 refresh + pooled HTTP client
//! - Claude settings overlay (`PDD_ACTIVE_SEAT`, `PDD_ACTIVE_ACCOUNT_OWNER`, no forced gateway model discovery)
//! - Legacy root `pdd-claude-<uid>/{pids,sessions,lease.json}` dead-file sweep (preserving live legacy holders)
//! - Bounded `120s` idle-lease grace window for unpinned `-p` sequential runs (always unlinking `0600` settings immediately)
//! - `pdd accounts` live-seat clarity (`● active (N)` vs `◆ default` vs `◆ pinned`), `list --json`, `status`, and offline `whoami`/`current`.

use pdd_accounts::cli::{run_accounts_cli, AccountsCliInput, AccountsOptionValue};
use pdd_accounts::cloud::client::{
    cloud_accounts_request, list_cloud_accounts, CloudRequestOptions,
};
use pdd_accounts::config::claude_gateway::build_claude_gateway_settings_overlay_with_options;
use pdd_accounts::config::wrapper_native_parity::{
    resolve_claude_launch_policy, resolve_codex_launch_policy, ClaudeLaunchPolicyInput,
    CodexLaunchPolicyInput,
};
use pdd_accounts::wrappers::claude::{
    acquire_shared_claude_session, release_shared_claude_session_with_options,
    shared_claude_runtime_dir,
};
use pdd_infra::redact::redact_secrets;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpListener;
use std::path::Path;
use std::process::Command;
use std::sync::{Arc, Mutex};
use std::thread;
use tempfile::tempdir;

#[cfg(unix)]
fn write_exec_script(path: &Path, body: &str) {
    crate::test_executable::write_executable(path, body, 0o755);
}

#[derive(Debug, Clone)]
struct HttpReq {
    path: String,
    auth: Option<String>,
}

fn spawn_mock_cloud_server<F>(handler: F) -> (String, Arc<Mutex<Vec<HttpReq>>>)
where
    F: Fn(&HttpReq, usize) -> (u16, Value) + Send + 'static,
{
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
            let mut parts = line.split_whitespace();
            let _method = parts.next().unwrap_or("");
            let path = parts.next().unwrap_or("").to_string();
            let mut auth = None;
            let mut content_len = 0usize;
            loop {
                let mut h = String::new();
                if reader.read_line(&mut h).unwrap_or(0) == 0 || h.trim().is_empty() {
                    break;
                }
                if let Some((k, v)) = h.trim().split_once(':') {
                    if k.eq_ignore_ascii_case("authorization") {
                        auth = Some(v.trim().to_string());
                    } else if k.eq_ignore_ascii_case("content-length") {
                        content_len = v.trim().parse().unwrap_or(0);
                    }
                }
            }
            let mut body_buf = vec![0u8; content_len];
            let _ = reader.read_exact(&mut body_buf);
            let req = HttpReq { path, auth };
            let nth = {
                let mut lock = seen_clone.lock().unwrap();
                lock.push(req.clone());
                lock.len()
            };
            let (status, payload) = handler(&req, nth);
            let body = payload.to_string();
            let resp = format!(
                "HTTP/1.1 {status} OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                body.len()
            );
            let _ = stream.write_all(resp.as_bytes());
        }
    });
    (origin, seen)
}

#[cfg(unix)]
#[test]
fn gh_auth_token_cache_reuses_token_and_refreshes_once_on_401() {
    let tmp = tempdir().unwrap();
    let bin_dir = tmp.path().join("bin");
    fs::create_dir_all(&bin_dir).unwrap();
    let count_file = tmp.path().join("gh-count");
    let gh_script = bin_dir.join("gh");
    // Call 1 -> tok-v1, Call 2 -> tok-v2, Call 3 -> tok-v2 (identical -> must stop without loop).
    write_exec_script(
        &gh_script,
        &format!(
            "#!/bin/sh\n\
             c=0\n\
             if [ -f \"{cf}\" ]; then c=$(cat \"{cf}\"); fi\n\
             c=$((c + 1))\n\
             printf '%s' \"$c\" > \"{cf}\"\n\
             if [ \"$c\" -eq 1 ]; then printf 'synthetic-gh-cache-tok-v1\\n'\n\
             else printf 'synthetic-gh-cache-tok-v2\\n'\n\
             fi\n",
            cf = count_file.display()
        ),
    );

    let (origin, seen) =
        spawn_mock_cloud_server(|req, _| match (req.path.as_str(), req.auth.as_deref()) {
            ("/v1/accounts", Some("Bearer synthetic-gh-cache-tok-v1")) => {
                (200, json!({"accounts": [], "pending_invites": []}))
            }
            ("/v1/accounts/refresh-me", Some("Bearer synthetic-gh-cache-tok-v1")) => {
                (401, json!({"error": "unauthorized"}))
            }
            ("/v1/accounts/refresh-me", Some("Bearer synthetic-gh-cache-tok-v2")) => {
                (200, json!({"account": {"account_id": "refresh-me"}}))
            }
            ("/v1/accounts/still-401", _) | ("/v1/accounts/env-401", _) => {
                (401, json!({"error": "unauthorized"}))
            }
            other => (500, json!({"unexpected": format!("{other:?}")})),
        });

    let env = BTreeMap::from([
        (
            "PATH".to_string(),
            format!("{}:/usr/bin:/bin", bin_dir.display()),
        ),
        ("HOME".to_string(), tmp.path().display().to_string()),
        (
            "PDD_STATE_DIR".to_string(),
            tmp.path().display().to_string(),
        ),
        ("PDD_ACCOUNTS_URL".to_string(), origin.clone()),
    ]);

    // 1. Two sequential calls share the cached gh token (gh spawned ONLY once!).
    assert!(list_cloud_accounts(false, tmp.path(), &env, 10_000, Some(0)).is_ok());
    assert!(list_cloud_accounts(false, tmp.path(), &env, 10_000, Some(0)).is_ok());
    assert_eq!(fs::read_to_string(&count_file).unwrap(), "1");
    assert_eq!(seen.lock().unwrap().len(), 2);

    // 2. HTTP 401 invalidates cache, refreshes gh token ONCE, registers for redaction, and retries once.
    let refreshed = cloud_accounts_request(
        "GET",
        "/v1/accounts/refresh-me",
        &CloudRequestOptions {
            body: None,
            cwd: tmp.path(),
            env: &env,
            timeout_ms: 10_000,
            max_retries: Some(0),
            deadline_ms: None,
        },
    )
    .unwrap();
    assert_eq!(refreshed["account"]["account_id"], "refresh-me");
    assert_eq!(fs::read_to_string(&count_file).unwrap(), "2");
    assert_eq!(seen.lock().unwrap().len(), 4);
    assert!(
        !redact_secrets("leaked synthetic-gh-cache-tok-v2", &[])
            .contains("synthetic-gh-cache-tok-v2"),
        "refreshed gh token must be registered with secret redaction"
    );

    // 3. Cached tok-v2 gets 401 and gh returns identical tok-v2 -> stops in 1 HTTP call without looping.
    let err = cloud_accounts_request(
        "GET",
        "/v1/accounts/still-401",
        &CloudRequestOptions {
            body: None,
            cwd: tmp.path(),
            env: &env,
            timeout_ms: 10_000,
            max_retries: Some(0),
            deadline_ms: None,
        },
    )
    .unwrap_err();
    assert_eq!(err.status(), 401);
    assert_eq!(fs::read_to_string(&count_file).unwrap(), "3");
    assert_eq!(seen.lock().unwrap().len(), 5);

    // 4. Explicit PDD_TOKEN bypasses gh cache completely and never retries 401.
    let mut env_explicit = env.clone();
    env_explicit.insert("PDD_TOKEN".to_string(), "explicit-env-tok".to_string());
    let err_env = cloud_accounts_request(
        "GET",
        "/v1/accounts/env-401",
        &CloudRequestOptions {
            body: None,
            cwd: tmp.path(),
            env: &env_explicit,
            timeout_ms: 10_000,
            max_retries: Some(0),
            deadline_ms: None,
        },
    )
    .unwrap_err();
    assert_eq!(err_env.status(), 401);
    assert_eq!(fs::read_to_string(&count_file).unwrap(), "3");
    assert_eq!(seen.lock().unwrap().len(), 6);
}

#[test]
fn claude_settings_overlay_exports_statusline_vars_and_omits_gateway_model_discovery() {
    let env = BTreeMap::new();
    let lease = json!({
        "delivery_mode": "gateway_grant",
        "claude_oauth_token": "pddg_lse_statusline_tok",
        "gateway_api_base_url": "https://claude-gw.example.invalid",
        "rate_limit_tier": "default_claude_max_20x",
        "label": "glt-claude2",
        "owner_login": "alice",
    });
    let oauth_built =
        build_claude_gateway_settings_overlay_with_options(&lease, &env, None, false).unwrap();
    let oauth_env = oauth_built.settings()["env"].as_object().unwrap();
    assert_eq!(
        oauth_env.get("PDD_ACTIVE_SEAT").and_then(Value::as_str),
        Some("glt-claude2")
    );
    assert_eq!(
        oauth_env
            .get("PDD_ACTIVE_ACCOUNT_OWNER")
            .and_then(Value::as_str),
        Some("alice")
    );
    assert_eq!(
        oauth_env
            .get("CLAUDE_CODE_RATE_LIMIT_TIER")
            .and_then(Value::as_str),
        Some("default_claude_max_20x")
    );
    assert!(
        !oauth_env.contains_key("CLAUDE_CODE_ENABLE_GATEWAY_MODEL_DISCOVERY"),
        "OAuth overlay must not force CLAUDE_CODE_ENABLE_GATEWAY_MODEL_DISCOVERY"
    );

    // Blank/missing owner_login removes any stale user value cleanly.
    let lease_no_owner = json!({
        "delivery_mode": "gateway_grant",
        "claude_oauth_token": "pddg_lse_no_owner",
        "gateway_api_base_url": "https://claude-gw.example.invalid",
        "label": "solo-seat",
        "owner_login": "   ",
    });
    let user_settings = json!({
        "env": {
            "PDD_ACTIVE_ACCOUNT_OWNER": "stale-owner",
            "CLAUDE_CODE_ENABLE_GATEWAY_MODEL_DISCOVERY": "1"
        }
    });
    let built2 = build_claude_gateway_settings_overlay_with_options(
        &lease_no_owner,
        &env,
        user_settings.as_object(),
        false,
    )
    .unwrap();
    let env2 = built2.settings()["env"].as_object().unwrap();
    assert_eq!(
        env2.get("PDD_ACTIVE_SEAT").and_then(Value::as_str),
        Some("solo-seat")
    );
    assert!(!env2.contains_key("PDD_ACTIVE_ACCOUNT_OWNER"));
    assert!(!env2.contains_key("CLAUDE_CODE_ENABLE_GATEWAY_MODEL_DISCOVERY"));
}

#[cfg(unix)]
#[test]
fn claude_acquire_sweeps_dead_legacy_root_files_and_preserves_live_legacy_holders() {
    use std::os::unix::fs::PermissionsExt;

    let tmp = tempdir().unwrap();
    let rt_root = tmp.path().join("claude-rt");
    fs::create_dir_all(&rt_root).unwrap();
    fs::set_permissions(&rt_root, fs::Permissions::from_mode(0o700)).unwrap();

    let lease_counter = Arc::new(Mutex::new(0usize));
    let lc = Arc::clone(&lease_counter);
    let (origin, _) = spawn_mock_cloud_server(move |req, _| {
        if req.path == "/v1/accounts/lease" {
            let mut n = lc.lock().unwrap();
            *n += 1;
            let lid = format!("lse_sweep_{n}");
            (
                200,
                json!({
                    "state": "leased",
                    "account": {"account_id": "acc_1", "label": "glt-claude2", "owner_login": "alice", "is_owner": true},
                    "lease": {
                        "lease_id": lid,
                        "delivery_mode": "gateway_grant",
                        "claude_oauth_token": format!("pddg_tok_{n}"),
                        "gateway_api_base_url": "https://gw.example.invalid",
                        "expires_at": "2099-01-01T00:00:00Z",
                        "auto_rotate": true
                    }
                }),
            )
        } else {
            (200, json!({"ok": true}))
        }
    });

    let env = BTreeMap::from([
        ("HOME".to_string(), tmp.path().display().to_string()),
        (
            "PDD_STATE_DIR".to_string(),
            tmp.path().display().to_string(),
        ),
        (
            "PDD_CLAUDE_RUNTIME_ROOT".to_string(),
            rt_root.display().to_string(),
        ),
        ("PDD_ACCOUNTS_URL".to_string(), origin),
        ("PDD_TOKEN".to_string(), "synthetic-tok".to_string()),
    ]);

    let shared = shared_claude_runtime_dir(&env, None);
    let legacy_pids = shared.join("pids");
    let legacy_sessions = shared.join("sessions");
    fs::create_dir_all(&legacy_pids).unwrap();
    fs::create_dir_all(&legacy_sessions).unwrap();
    for dir in [&shared, &legacy_pids, &legacy_sessions] {
        fs::set_permissions(dir, fs::Permissions::from_mode(0o700)).unwrap();
    }
    let dead_pid_file = legacy_pids.join("4000000");
    let dead_settings_file = legacy_sessions.join("settings-4000000-deaddead1234.json");
    let legacy_lease_file = shared.join("lease.json");
    fs::write(
        &dead_pid_file,
        r#"{"pid":4000000,"settings_file":"settings-4000000-deaddead1234.json"}"#,
    )
    .unwrap();
    fs::write(
        &dead_settings_file,
        r#"{"env":{"CLAUDE_CODE_OAUTH_TOKEN":"pddg_dead_secret"}}"#,
    )
    .unwrap();
    fs::write(&legacy_lease_file, r#"{"lease_id":"lse_legacy_dead"}"#).unwrap();

    // 1. Dead legacy files are swept on acquire.
    let session1 =
        acquire_shared_claude_session(tmp.path(), &env, std::process::id(), None).unwrap();
    assert!(
        !dead_pid_file.exists(),
        "dead legacy PID file must be swept"
    );
    assert!(
        !dead_settings_file.exists(),
        "dead legacy 0600 settings file must be swept"
    );
    assert!(
        !legacy_lease_file.exists(),
        "dead legacy lease.json must be swept"
    );
    let _ = release_shared_claude_session_with_options(&session1, tmp.path(), &env, false);

    // 2. A live legacy PID still running across an upgrade is preserved!
    let live_pid = std::process::id();
    let live_pid_file = legacy_pids.join(live_pid.to_string());
    let live_settings_file = legacy_sessions.join(format!("settings-{live_pid}-live12345678.json"));
    fs::write(
        &live_pid_file,
        format!(r#"{{"pid":{live_pid},"settings_file":"settings-{live_pid}-live12345678.json"}}"#),
    )
    .unwrap();
    fs::write(&live_settings_file, r#"{"env":{}}"#).unwrap();
    fs::write(&legacy_lease_file, r#"{"lease_id":"lse_legacy_live"}"#).unwrap();

    let session2 = acquire_shared_claude_session(tmp.path(), &env, live_pid, None).unwrap();
    assert!(
        live_pid_file.exists(),
        "live legacy PID file must be preserved"
    );
    assert!(
        live_settings_file.exists(),
        "live legacy settings file must be preserved"
    );
    assert!(
        legacy_lease_file.exists(),
        "live legacy lease.json must be preserved"
    );
    let _ = release_shared_claude_session_with_options(&session2, tmp.path(), &env, false);
}

#[cfg(unix)]
#[test]
fn claude_print_idle_grace_reuses_within_120s_unlinks_settings_and_expires_cleanly() {
    let tmp = tempdir().unwrap();
    let bin_dir = tmp.path().join("bin");
    fs::create_dir_all(&bin_dir).unwrap();
    let fake_claude = bin_dir.join("claude");
    write_exec_script(
        &fake_claude,
        "#!/bin/sh\n\
         if [ \"$1\" = \"--settings\" ]; then\n\
           echo \"SETTINGS_PATH=$2\"\n\
           cat \"$2\"\n\
         fi\n\
         exit 0\n",
    );

    let lease_calls = Arc::new(Mutex::new(0usize));
    let release_calls = Arc::new(Mutex::new(Vec::<String>::new()));
    let lc = Arc::clone(&lease_calls);
    let rc = Arc::clone(&release_calls);
    let (origin, _) = spawn_mock_cloud_server(move |req, _| {
        if req.path == "/v1/accounts/lease" {
            let mut n = lc.lock().unwrap();
            *n += 1;
            let lid = format!("lse_grace_{n}");
            (
                200,
                json!({
                    "state": "leased",
                    "account": {"account_id": "acc_cl", "label": "glt-claude2", "owner_login": "alice", "is_owner": true},
                    "lease": {
                        "lease_id": lid,
                        "delivery_mode": "gateway_grant",
                        "claude_oauth_token": format!("pddg_grace_tok_{n}"),
                        "gateway_api_base_url": "https://gw.example.invalid",
                        "rate_limit_tier": "default_claude_max_20x",
                        "expires_at": "2099-01-01T00:00:00Z",
                        "auto_rotate": true
                    }
                }),
            )
        } else if req.path.ends_with("/release") {
            let lid = req
                .path
                .trim_start_matches("/v1/accounts/leases/")
                .trim_end_matches("/release")
                .to_string();
            rc.lock().unwrap().push(lid);
            (200, json!({"released": true}))
        } else {
            (200, json!({"ok": true}))
        }
    });

    let env = BTreeMap::from([
        ("HOME".to_string(), tmp.path().display().to_string()),
        (
            "PDD_STATE_DIR".to_string(),
            tmp.path().display().to_string(),
        ),
        (
            "PDD_CLAUDE_BIN".to_string(),
            fake_claude.display().to_string(),
        ),
        ("PDD_ACCOUNTS_URL".to_string(), origin),
        ("PDD_TOKEN".to_string(), "synthetic-grace-tok".to_string()),
    ]);
    let pdd_claude = env!("CARGO_BIN_EXE_pdd-claude");

    // Run 1: unpinned -p acquires lse_grace_1, unlinks 0600 settings file immediately, keeps warm grace.
    let run1 = Command::new(pdd_claude)
        .args(["-p", "one"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(run1.status.code(), Some(0));
    let out1 = String::from_utf8_lossy(&run1.stdout);
    let sp1 = out1
        .lines()
        .find_map(|l| l.strip_prefix("SETTINGS_PATH="))
        .unwrap();
    assert!(
        !Path::new(sp1).exists(),
        "SEC-7: 0600 settings file must be unlinked immediately on -p exit"
    );
    assert!(out1.contains("\"PDD_ACTIVE_SEAT\": \"glt-claude2\""));
    assert!(out1.contains("\"PDD_ACTIVE_ACCOUNT_OWNER\": \"alice\""));
    assert!(!out1.contains("CLAUDE_CODE_ENABLE_GATEWAY_MODEL_DISCOVERY"));
    assert_eq!(*lease_calls.lock().unwrap(), 1);
    assert!(release_calls.lock().unwrap().is_empty());

    let lease_path = shared_claude_runtime_dir(&env, None)
        .join("v2")
        .join("lease.json");
    let lease1: Value = serde_json::from_str(&fs::read_to_string(&lease_path).unwrap()).unwrap();
    assert!(
        lease1["idle_grace_until"].is_string(),
        "clean -p exit must stamp idle_grace_until"
    );

    // Run 2: sequential -p reuses warm lse_grace_1 with 0 new Cloud lease calls!
    let run2 = Command::new(pdd_claude)
        .args(["-p", "two"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(run2.status.code(), Some(0));
    let out2 = String::from_utf8_lossy(&run2.stdout);
    let sp2 = out2
        .lines()
        .find_map(|l| l.strip_prefix("SETTINGS_PATH="))
        .unwrap();
    assert!(
        !Path::new(sp2).exists(),
        "SEC-7: run2 settings file must be unlinked immediately"
    );
    assert_eq!(
        *lease_calls.lock().unwrap(),
        1,
        "run2 must reuse warm lease within 120s grace"
    );

    // Backdate idle_grace_until to past -> Run 3 must acquire fresh lease!
    let mut expired_lease: Value =
        serde_json::from_str(&fs::read_to_string(&lease_path).unwrap()).unwrap();
    expired_lease["idle_grace_until"] = json!("2000-01-01T00:00:00Z");
    fs::write(
        &lease_path,
        serde_json::to_string_pretty(&expired_lease).unwrap(),
    )
    .unwrap();
    let run3 = Command::new(pdd_claude)
        .args(["-p", "three"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(run3.status.code(), Some(0));
    assert_eq!(
        *lease_calls.lock().unwrap(),
        2,
        "expired grace must acquire fresh lease"
    );

    // Remove idle_grace_until (crash orphan simulation) -> Run 4 must acquire fresh lease!
    let mut orphan_lease: Value =
        serde_json::from_str(&fs::read_to_string(&lease_path).unwrap()).unwrap();
    orphan_lease
        .as_object_mut()
        .unwrap()
        .remove("idle_grace_until");
    fs::write(
        &lease_path,
        serde_json::to_string_pretty(&orphan_lease).unwrap(),
    )
    .unwrap();
    let run4 = Command::new(pdd_claude)
        .args(["-p", "four"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(run4.status.code(), Some(0));
    assert_eq!(
        *lease_calls.lock().unwrap(),
        3,
        "crash orphan without idle_grace_until must acquire fresh lease"
    );
}

#[cfg(unix)]
#[test]
fn accounts_list_status_and_offline_whoami_distinguish_active_default_and_pinned() {
    use std::os::unix::fs::PermissionsExt;

    let tmp = tempdir().unwrap();
    let state_dir = tmp.path().join("state");
    fs::create_dir_all(&state_dir).unwrap();
    fs::set_permissions(&state_dir, fs::Permissions::from_mode(0o700)).unwrap();

    // Seed saved state: cx-default (default), cl-pin (cooling pinned).
    fs::write(
        state_dir.join("accounts-state.json"),
        serde_json::to_string_pretty(&json!({
            "version": 1,
            "enrolled": true,
            "providers": ["codex", "claude"],
            "active": {
                "codex": {"account_id": "acc_cx_def", "label": "cx-default", "state": "ready", "auto_rotate": true},
                "claude": {"account_id": "acc_cl_pin", "label": "cl-pin", "state": "cooling", "auto_rotate": false, "pinned_while_cooling": true}
            },
            "cooling": {},
            "reauth": {}
        }))
        .unwrap(),
    )
    .unwrap();

    // Seed one live Codex shared session (with current PID + Herdr pane).
    let uid = unsafe { libc::getuid() };
    let codex_shared = state_dir
        .join("codex-runtime")
        .join(format!("pdd-codex-{uid}"));
    let codex_pids = codex_shared.join("pids");
    fs::create_dir_all(&codex_pids).unwrap();
    for d in [
        state_dir.join("codex-runtime"),
        codex_shared.clone(),
        codex_pids.clone(),
    ] {
        fs::set_permissions(&d, fs::Permissions::from_mode(0o700)).unwrap();
    }
    let cur_pid = std::process::id();
    fs::write(
        codex_shared.join("lease.json"),
        json!({
            "lease_id": "lse_cx_live",
            "account_id": "acc_cx_live",
            "label": "cx-live",
            "owner_login": "alice",
            "is_owner": true,
            "expires_at": "2099-01-01T00:00:00Z",
            "auto_rotate": true
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        codex_pids.join(cur_pid.to_string()),
        json!({
            "pid": cur_pid,
            "lease_id": "lse_cx_live",
            "herdr_pane_id": "pane-9"
        })
        .to_string(),
    )
    .unwrap();

    let (origin, seen) = spawn_mock_cloud_server(|req, _| {
        if req.path.starts_with("/v1/accounts") {
            (
                200,
                json!({
                    "accounts": [
                        {"account_id": "acc_cx_live", "label": "cx-live", "provider": "codex", "state": "ready", "is_owner": true, "interpreter_enabled": true},
                        {"account_id": "acc_cx_def", "label": "cx-default", "provider": "codex", "state": "ready", "is_owner": true, "interpreter_enabled": false},
                        {"account_id": "acc_cl_pin", "label": "cl-pin", "provider": "claude", "state": "cooling", "is_owner": true}
                    ],
                    "pending_invites": []
                }),
            )
        } else {
            (404, json!({"error": "not_found"}))
        }
    });

    let env = BTreeMap::from([
        ("HOME".to_string(), tmp.path().display().to_string()),
        ("PDD_STATE_DIR".to_string(), state_dir.display().to_string()),
        ("PDD_ACCOUNTS_URL".to_string(), origin),
        (
            "PDD_TOKEN".to_string(),
            "synthetic-accounts-tok".to_string(),
        ),
        ("PDD_ACTIVE_SEAT".to_string(), "cx-live".to_string()),
        ("PDD_ACTIVE_ACCOUNT_OWNER".to_string(), "alice".to_string()),
        ("HERDR_PANE_ID".to_string(), "pane-9".to_string()),
    ]);

    // 1. Human table shows ● active (1), ◆ default, ◆ pinned distinctly.
    let list_txt = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.list",
        operands: &[],
        options: &BTreeMap::new(),
        cwd: tmp.path(),
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(list_txt.exit_code(), 0);
    assert!(
        list_txt.message().contains("LOCAL"),
        "{}",
        list_txt.message()
    );
    assert!(
        list_txt.message().contains("● active (1)"),
        "{}",
        list_txt.message()
    );
    assert!(
        list_txt.message().contains("◆ default"),
        "{}",
        list_txt.message()
    );
    assert!(
        list_txt.message().contains("◆ pinned"),
        "{}",
        list_txt.message()
    );

    // 2. list --json preserves existing keys and adds active_sessions / active_pids / selection_state / live_sessions.
    let list_json = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.list",
        operands: &[],
        options: &BTreeMap::from([("--json".to_string(), AccountsOptionValue::Flag(true))]),
        cwd: tmp.path(),
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(list_json.exit_code(), 0);
    let parsed: Value = serde_json::from_str(list_json.message()).unwrap();
    assert_eq!(parsed["list_source"], "live");
    assert_eq!(parsed["live_sessions"].as_array().unwrap().len(), 1);
    let by_id = |id: &str| {
        parsed["accounts"]
            .as_array()
            .unwrap()
            .iter()
            .find(|a| a["account_id"] == id)
            .unwrap()
    };
    assert_eq!(by_id("acc_cx_live")["active_sessions"], 1);
    assert_eq!(by_id("acc_cx_live")["active_pids"], json!([cur_pid]));
    assert_eq!(by_id("acc_cx_live")["selection_state"], "active");
    assert_eq!(by_id("acc_cx_def")["active_sessions"], 0);
    assert_eq!(by_id("acc_cx_def")["selection_state"], "default");
    assert_eq!(by_id("acc_cl_pin")["active_sessions"], 0);
    assert_eq!(by_id("acc_cl_pin")["selection_state"], "pinned");

    // 3. status includes Live Local Sessions in text and live_sessions in JSON.
    let status_txt = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.status",
        operands: &[],
        options: &BTreeMap::new(),
        cwd: tmp.path(),
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(status_txt.exit_code(), 0);
    assert!(
        status_txt.message().contains("Live Local Sessions"),
        "{}",
        status_txt.message()
    );
    assert!(
        status_txt.message().contains(&format!("pid {cur_pid}")),
        "{}",
        status_txt.message()
    );
    assert!(
        status_txt.message().contains("pane pane-9"),
        "{}",
        status_txt.message()
    );
    assert!(
        status_txt.message().contains("[shared]"),
        "{}",
        status_txt.message()
    );

    let status_json = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.status",
        operands: &[],
        options: &BTreeMap::from([("--json".to_string(), AccountsOptionValue::Flag(true))]),
        cwd: tmp.path(),
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(status_json.exit_code(), 0);
    let st_doc: Value = serde_json::from_str(status_json.message()).unwrap();
    assert_eq!(st_doc["live_sessions"][0]["pid"], cur_pid);
    assert_eq!(st_doc["live_sessions"][0]["herdr_pane"], "pane-9");
    assert_eq!(st_doc["live_sessions"][0]["mode"], "shared");

    // 4. whoami and current alias run strictly offline (0 additional Cloud calls!).
    let calls_before_whoami = seen.lock().unwrap().len();
    let whoami = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.whoami",
        operands: &[],
        options: &BTreeMap::new(),
        cwd: tmp.path(),
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(whoami.exit_code(), 0);
    assert!(whoami.message().contains("Current pane: cx-live"));
    assert!(whoami.message().contains("pane-9"));
    assert!(whoami.message().contains("● active"));
    assert!(whoami.message().contains("cl-pin"));

    let current_json = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.current",
        operands: &[],
        options: &BTreeMap::from([
            (
                "--provider".to_string(),
                AccountsOptionValue::Text("codex".to_string()),
            ),
            ("--json".to_string(), AccountsOptionValue::Flag(true)),
        ]),
        cwd: tmp.path(),
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(current_json.exit_code(), 0);
    let cur_doc: Value = serde_json::from_str(current_json.message()).unwrap();
    assert_eq!(cur_doc["provider_filter"], "codex");
    assert_eq!(cur_doc["current_pane"]["seat"], "cx-live");
    assert_eq!(cur_doc["live_sessions"].as_array().unwrap().len(), 1);
    assert_eq!(cur_doc["live_sessions"][0]["pid"], cur_pid);

    let bad_provider = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.whoami",
        operands: &[],
        options: &BTreeMap::from([(
            "--provider".to_string(),
            AccountsOptionValue::Text("bogus".to_string()),
        )]),
        cwd: tmp.path(),
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(bad_provider.exit_code(), 2);
    assert_eq!(
        seen.lock().unwrap().len(),
        calls_before_whoami,
        "whoami/current must make 0 Cloud HTTP calls"
    );
}

#[test]
fn formal_property_grid_zero_bucket_b_and_claude_statusline_invariants() {
    let codex_routes = [
        (&[][..], true),
        (&["--cloud", "--env", "prod"][..], true),
        (&["review"][..], true),
        (&["exec", "hi"][..], true),
        (&["update"][..], false),
        (&["--version"][..], false),
        (&["logout"][..], false),
        (&["plugin", "marketplace", "list"][..], false),
    ];
    let mut checked = 0usize;
    for (argv, expect_leased) in codex_routes {
        for is_owner in [true, false] {
            for auto_rotate in [true, false] {
                for is_tty in [true, false] {
                    let res = resolve_codex_launch_policy(&CodexLaunchPolicyInput {
                        argv: argv.iter().map(|s| (*s).to_string()).collect(),
                        is_owner,
                        auto_rotate,
                        lease_id: "lse_grid".into(),
                        gateway_base_url: "https://gw.example.invalid".into(),
                        is_tty,
                        has_user_color_flag: false,
                        is_json_output: false,
                    });
                    assert_eq!(
                        res.features_apps,
                        expect_leased && is_owner,
                        "argv={argv:?} is_owner={is_owner} auto_rotate={auto_rotate}"
                    );
                    let expected_apps_notice = (res.route == "leased_interactive"
                        && !is_owner
                        && !res.suppress_seat_notice)
                        .then_some(
                            pdd_accounts::config::wrapper_native_parity::CODEX_BORROWED_APPS_DISABLED_NOTICE,
                        );
                    assert_eq!(
                        res.apps_disabled_notice.as_deref(),
                        expected_apps_notice,
                        "argv={argv:?} is_owner={is_owner} auto_rotate={auto_rotate} is_tty={is_tty}"
                    );
                    checked += 1;
                }
            }
        }
    }
    for has_bare in [false, true] {
        for seat in [None, Some(""), Some("  glt-claude2  ")] {
            for owner in [None, Some("   "), Some("alice")] {
                for tier in [None, Some("default_claude_max_20x")] {
                    let res = resolve_claude_launch_policy(&ClaudeLaunchPolicyInput {
                        argv: if has_bare {
                            vec!["--bare".into(), "-p".into(), "hi".into()]
                        } else {
                            vec![]
                        },
                        env_keys: vec![],
                        is_owner: true,
                        auto_rotate: true,
                        lease_id: "lse_cl_grid".into(),
                        pddg_grant: "pddg_tok".into(),
                        gateway_origin: "https://claude-gw.example.invalid/".into(),
                        rate_limit_tier: tier.map(String::from),
                        seat_label: seat.map(String::from),
                        owner_login: owner.map(String::from),
                        has_bare_flag: has_bare,
                        has_print_flag: has_bare,
                        output_format: None,
                        inject_effort_opt_in: false,
                        is_window_1_with_replaced_cache: false,
                    });
                    assert!(
                        !res.gateway_env
                            .contains_key("CLAUDE_CODE_ENABLE_GATEWAY_MODEL_DISCOVERY"),
                        "must never force gateway model discovery"
                    );
                    assert_eq!(
                        res.gateway_env.get("PDD_ACTIVE_SEAT").map(String::as_str),
                        seat.map(str::trim).filter(|s| !s.is_empty())
                    );
                    assert_eq!(
                        res.gateway_env
                            .get("PDD_ACTIVE_ACCOUNT_OWNER")
                            .map(String::as_str),
                        owner.map(str::trim).filter(|s| !s.is_empty())
                    );
                    checked += 1;
                }
            }
        }
    }
    assert!(checked >= 100);
}

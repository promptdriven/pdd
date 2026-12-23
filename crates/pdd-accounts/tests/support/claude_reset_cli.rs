//! Claude reset-credit CLI parity tests (`pdd accounts reset`, `policy`, `why`,
//! `list`, and `reset_advisory`) including the exact live Anthropic `full-reset-2612`
//! payload shape and `pdd_cloud#4678` HTTP wire contract.

use pdd_accounts::cli::reset_advisory::{
    compute_recommended_next_reset, extract_account_reset_credits, summarize_accounts_reset_status,
};
use pdd_accounts::cli::why::render_accounts_why;
use pdd_accounts::cli::{run_accounts_cli, AccountsCliInput, AccountsOptionValue};
use pdd_accounts::cloud::state::{
    read_cloud_accounts_state, write_cloud_accounts_state, StateUpdate,
};
use pdd_accounts::core::types::{iso_from_epoch_ms, parse_iso_to_epoch_ms};
use pdd_accounts::wrappers::claude::shared_claude_runtime_dir;
use pdd_accounts::wrappers::session::shared_codex_runtime_dir_path;
use serde_json::{json, Map, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Write};
use std::net::TcpListener;
use std::path::Path;
use std::sync::{Arc, Mutex};
use std::thread;
use tempfile::tempdir;

#[derive(Clone, Debug)]
struct RecordedReq {
    method: String,
    path: String,
    body: Value,
}

fn spawn_mock_cloud_server<F>(handler: F) -> (String, Arc<Mutex<Vec<RecordedReq>>>)
where
    F: Fn(&str, &str, &Value) -> (u16, Value) + Send + Sync + 'static,
{
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind mock cloud");
    let addr = listener.local_addr().expect("local addr");
    let recorded = Arc::new(Mutex::new(Vec::new()));
    let recorded_clone = Arc::clone(&recorded);
    let handler = Arc::new(handler);

    thread::spawn(move || {
        for stream in listener.incoming().flatten() {
            let mut stream = stream;
            let mut buf = [0u8; 32768];
            let Ok(n) = stream.read(&mut buf) else {
                continue;
            };
            if n == 0 {
                continue;
            }
            let raw = String::from_utf8_lossy(&buf[..n]);
            let mut lines = raw.lines();
            let first = lines.next().unwrap_or("");
            let mut parts = first.split_whitespace();
            let method = parts.next().unwrap_or("GET").to_string();
            let path = parts.next().unwrap_or("/").to_string();
            let body_str = raw.split("\r\n\r\n").nth(1).unwrap_or("");
            let body_val = serde_json::from_str::<Value>(body_str).unwrap_or(Value::Null);
            recorded_clone.lock().unwrap().push(RecordedReq {
                method: method.clone(),
                path: path.clone(),
                body: body_val.clone(),
            });
            let (status, resp_json) = handler(&method, &path, &body_val);
            let payload = serde_json::to_string(&resp_json).unwrap();
            let reason = match status {
                200 => "OK",
                400 => "Bad Request",
                403 => "Forbidden",
                404 => "Not Found",
                409 => "Conflict",
                503 => "Service Unavailable",
                _ => "Error",
            };
            let response = format!(
                "HTTP/1.1 {status} {reason}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                payload.len(),
                payload
            );
            let _ = stream.write_all(response.as_bytes());
        }
    });

    (format!("http://{addr}"), recorded)
}

fn base_env(home: &Path, cloud_url: &str) -> BTreeMap<String, String> {
    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "PDD_STATE_DIR".to_string(),
        home.join("pdd-state").to_string_lossy().into_owned(),
    );
    env.insert("PDD_CLOUD_URL".to_string(), cloud_url.to_string());
    env.insert("PDD_TOKEN".to_string(), "gho_test_token".to_string());
    env.insert("NO_COLOR".to_string(), "1".to_string());
    env.insert("TZ".to_string(), "UTC".to_string());
    env
}

fn full_reset_2612_claude_account(state: &str) -> Value {
    json!({
        "account_id": "acc_claude_2612",
        "label": "claude-max",
        "provider": "claude",
        "plan": "max",
        "state": state,
        "is_owner": true,
        "owner_login": "serhan",
        "five_hour_used_percent": 100,
        "five_hour_reset_at": "2026-12-23T04:00:00Z",
        "weekly_used_percent": 100,
        "weekly_reset_at": "2026-12-28T00:00:00Z",
        "reset_credits_mode": "manual",
        "reset_credits_available": 1,
        "next_reset_credit_expires_at": "2026-12-31T23:59:59Z",
        "reset_credits": {
            "available_count": 1,
            "earliest_expires_at": "2026-12-31T23:59:59Z",
            "by_type": {
                "general": {
                    "available_count": 1,
                    "earliest_expires_at": "2026-12-31T23:59:59Z"
                },
                "fable_opus": {
                    "available_count": 0,
                    "earliest_expires_at": null
                }
            },
            "credits": [
                {
                    "id": "full-reset-2612",
                    "status": "available",
                    "reset_type": "general",
                    "title": "Full limit reset",
                    "granted_at": "2026-12-01T00:00:00Z",
                    "expires_at": "2026-12-31T23:59:59Z",
                    "resets_left": 1,
                    "paused": false,
                    "usable_now": true,
                    "gives_back_weekly": true,
                    "use_requires_limit": false,
                    "clears": ["five_hour", "seven_day"]
                }
            ]
        },
        "rotation_advisory": {
            "badge": "RESET_NOW",
            "safe_to_reset": true,
            "safe_to_reset_reason": "weekly_exhausted_long_wait",
            "safe_to_reset_type": "general",
            "expiring_rc_warning": false,
            "expiring_rc_by_type": {
                "general": {
                    "expiring_rc_warning": false,
                    "expiring_rc_count": 0,
                    "expiring_rc_earliest_expires_at": null,
                    "expiring_rc_reason": null
                },
                "fable_opus": {
                    "expiring_rc_warning": false,
                    "expiring_rc_count": 0,
                    "expiring_rc_earliest_expires_at": null,
                    "expiring_rc_reason": null
                }
            }
        }
    })
}

#[test]
fn claude_reset_advisory_handles_full_reset_2612_resets_left_paused_future_and_usable_now() {
    let now = parse_iso_to_epoch_ms("2026-12-23T00:00:00Z").unwrap();

    // 1. Exact full-reset-2612 payload preserves all Claude fields cleanly
    let acc = full_reset_2612_claude_account("cooling");
    let parsed = extract_account_reset_credits(&acc, now);
    assert!(parsed.known());
    assert_eq!(parsed.available_count(), Some(1));
    assert_eq!(
        parsed.earliest_expires_at(),
        Some("2026-12-31T23:59:59.000Z")
    );
    assert_eq!(parsed.credits().len(), 1);
    let c0 = &parsed.credits()[0];
    assert_eq!(c0["id"], "full-reset-2612");
    assert_eq!(c0["reset_type"], "general");
    assert_eq!(c0["title"], "Full limit reset");
    assert_eq!(c0["resets_left"], 1);
    assert_eq!(c0["usable_now"], true);
    assert_eq!(c0["gives_back_weekly"], true);
    assert_eq!(c0["use_requires_limit"], false);
    assert_eq!(c0["clears"], json!(["five_hour", "seven_day"]));

    // 2. Multi-reset `resets_left`, raw `ends_at`/`starts_at`/`label`, and filtering of
    //    `paused: true`, `resets_left: 0`, future `starts_at`, and expired `ends_at`.
    let mixed = extract_account_reset_credits(
        &json!({
            "account_id": "acc_claude_mixed",
            "provider": "claude",
            "reset_credits": {
                "credits": [
                    {
                        "id": "paused-grant",
                        "label": "Paused grant",
                        "ends_at": iso_from_epoch_ms(now + 3_600_000),
                        "resets_left": 5,
                        "paused": true
                    },
                    {
                        "id": "empty-grant",
                        "label": "Depleted grant",
                        "ends_at": iso_from_epoch_ms(now + 3_600_000),
                        "resets_left": 0,
                        "paused": false
                    },
                    {
                        "id": "future-grant",
                        "label": "Future grant",
                        "granted_at": iso_from_epoch_ms(now - 3_600_000),
                        "starts_at": iso_from_epoch_ms(now + 3_600_000),
                        "ends_at": iso_from_epoch_ms(now + 10 * 3_600_000),
                        "resets_left": 2,
                        "paused": false
                    },
                    {
                        "id": "expired-grant",
                        "label": "Expired grant",
                        "ends_at": iso_from_epoch_ms(now - 60_000),
                        "resets_left": 2,
                        "paused": false
                    },
                    {
                        "id": "multi-general",
                        "label": "Full limit reset",
                        "reset_type": "general",
                        "starts_at": iso_from_epoch_ms(now - 3_600_000),
                        "ends_at": iso_from_epoch_ms(now + 2 * 3_600_000),
                        "resets_left": 2,
                        "paused": false,
                        "usable_now": true,
                        "clears": "all"
                    },
                    {
                        "id": "fable-opus-1",
                        "title": "Fable reset",
                        "reset_type": "fable_opus",
                        "expires_at": iso_from_epoch_ms(now + 5 * 3_600_000),
                        "resets_left": 1,
                        "usable_now": false,
                        "clears": ["five_hour", "seven_day_opus"]
                    }
                ]
            }
        }),
        now,
    );
    assert!(mixed.known());
    assert_eq!(mixed.available_count(), Some(3));
    assert_eq!(mixed.credits().len(), 2);
    assert_eq!(mixed.credits()[0]["id"], "multi-general");
    assert_eq!(mixed.credits()[0]["title"], "Full limit reset");
    assert_eq!(mixed.credits()[0]["clears"], "all");
    assert_eq!(mixed.credits()[1]["id"], "fable-opus-1");
    assert_eq!(mixed.credits()[1]["usable_now"], false);

    // 3. Recommender includes eligible Claude seats, prefers usable credit IDs,
    //    skips Claude seats whose grants are all `usable_now: false`, and excludes `agy`.
    let gated_claude = json!({
        "account_id": "acc_claude_gated",
        "label": "claude-gated",
        "provider": "claude",
        "state": "cooling",
        "five_hour_used_percent": 100,
        "weekly_used_percent": 100,
        "reset_credits": {
            "credits": [
                {
                    "id": "gated-1",
                    "reset_type": "general",
                    "status": "available",
                    "expires_at": iso_from_epoch_ms(now + 20 * 60_000),
                    "resets_left": 1,
                    "usable_now": false
                }
            ]
        }
    });
    let agy_seat = json!({
        "account_id": "acc_agy",
        "label": "agy-seat",
        "provider": "agy",
        "state": "cooling",
        "weekly_used_percent": 100,
        "reset_credits_available": 4,
        "next_reset_credit_expires_at": iso_from_epoch_ms(now + 10 * 60_000)
    });
    let summary = summarize_accounts_reset_status(
        &[gated_claude.clone(), agy_seat.clone(), acc.clone()],
        now,
    );
    assert_eq!(summary.to_reset_credits_json()["total_available"], 6);
    let rec = summary.recommended_next_reset().expect("claude rec");
    assert_eq!(rec["label"], "claude-max");
    assert_eq!(rec["provider"], "claude");
    assert_eq!(rec["credit_id"], "full-reset-2612");
    assert_eq!(rec["command"], "pdd accounts reset claude-max");

    // When ONLY gated Claude and AGY exist, recommender returns None.
    assert!(compute_recommended_next_reset(&[gated_claude, agy_seat], now).is_none());
}

#[test]
fn claude_reset_cli_full_flow_dry_run_yes_reset_type_errors_state_sync_and_policy() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    let cwd = dir.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    let mode_flag = Arc::new(Mutex::new("ok".to_string()));
    let mode_bg = Arc::clone(&mode_flag);

    let (url, recorded) = spawn_mock_cloud_server(move |method, path, body| {
        if method == "GET" && path.starts_with("/v1/accounts") {
            return (
                200,
                json!({
                    "accounts": [
                        full_reset_2612_claude_account("cooling"),
                        {
                            "account_id": "acc_claude_reauth",
                            "label": "claude-reauth",
                            "provider": "claude",
                            "state": "reauth_required"
                        },
                        {
                            "account_id": "acc_claude_paused",
                            "label": "claude-paused",
                            "provider": "claude",
                            "state": "paused"
                        },
                        {
                            "account_id": "acc_codex_1",
                            "label": "work-codex",
                            "provider": "codex",
                            "state": "cooling"
                        },
                        {
                            "account_id": "acc_agy_1",
                            "label": "work-agy",
                            "provider": "agy",
                            "state": "ready"
                        }
                    ]
                }),
            );
        }
        if method == "POST" && path == "/v1/accounts/acc_claude_2612/reset" {
            let mode = mode_bg.lock().unwrap().clone();
            let dry = body
                .get("dry_run")
                .and_then(Value::as_bool)
                .unwrap_or(false);
            if dry {
                if mode == "dry_manual_unusable" {
                    return (
                        200,
                        json!({
                            "dry_run": true,
                            "provider": "claude",
                            "reset_type": body.get("reset_type").cloned().unwrap_or(Value::Null),
                            "programmatic_redemption_enabled": false,
                            "available_count": 1,
                            "selected_credit": {
                                "id": "full-reset-2612",
                                "reset_type": "general",
                                "title": "Full limit reset",
                                "expires_at": "2026-12-31T23:59:59Z",
                                "resets_left": 1,
                                "usable_now": false
                            }
                        }),
                    );
                }
                if mode == "dry_zero" {
                    return (
                        200,
                        json!({
                            "dry_run": true,
                            "provider": "claude",
                            "reset_type": body.get("reset_type").cloned().unwrap_or(Value::Null),
                            "available_count": 0,
                            "selected_credit": null,
                            "credits": []
                        }),
                    );
                }
                return (
                    200,
                    json!({
                        "dry_run": true,
                        "provider": "claude",
                        "reset_type": body.get("reset_type").cloned().unwrap_or(Value::Null),
                        "programmatic_redemption_enabled": true,
                        "available_count": 1,
                        "by_type": {
                            "general": { "available_count": 1, "earliest_expires_at": "2026-12-31T23:59:59Z" },
                            "fable_opus": { "available_count": 0, "earliest_expires_at": null }
                        },
                        "selected_credit": {
                            "id": "full-reset-2612",
                            "reset_type": "general",
                            "title": "Full limit reset",
                            "expires_at": "2026-12-31T23:59:59Z",
                            "resets_left": 1,
                            "usable_now": true,
                            "gives_back_weekly": true,
                            "clears": ["five_hour", "seven_day"]
                        }
                    }),
                );
            }
            return match mode.as_str() {
                "manual_only_409" => (
                    409,
                    json!({
                        "error": "claude_reset_manual_only",
                        "code": "claude_reset_manual_only",
                        "message": "Programmatic Claude reset redemption is disabled for 'claude-max'; redeem manually in Claude Settings > Usage -> Reset for free."
                    }),
                ),
                "forbidden_403" => (
                    403,
                    json!({
                        "error": "reset_forbidden",
                        "message": "Redemption is disabled by workspace policy."
                    }),
                ),
                "unavailable_503" => (
                    503,
                    json!({
                        "error": "service_unavailable",
                        "message": "Claude reset endpoint temporarily unavailable."
                    }),
                ),
                "fable_partial" => (
                    200,
                    json!({
                        "reset": true,
                        "outcome": "reset",
                        "provider": "claude",
                        "reset_type": "fable_opus",
                        "credit_id": "fable-reset-1",
                        "remaining_credits": 1,
                        "account": {
                            "account_id": "acc_claude_2612",
                            "label": "claude-max",
                            "provider": "claude",
                            "state": "cooling",
                            "five_hour_used_percent": 0,
                            "weekly_used_percent": 100,
                            "reset_credits_available": 1,
                            "next_reset_credit_expires_at": "2026-12-31T23:59:59Z"
                        }
                    }),
                ),
                _ => (
                    200,
                    json!({
                        "reset": true,
                        "outcome": "reset",
                        "provider": "claude",
                        "reset_type": body.get("reset_type").cloned().unwrap_or(json!("general")),
                        "credit_id": "full-reset-2612",
                        "remaining_credits": 0,
                        "account": {
                            "account_id": "acc_claude_2612",
                            "label": "claude-max",
                            "provider": "claude",
                            "state": "ready",
                            "five_hour_used_percent": 0,
                            "weekly_used_percent": 0,
                            "reset_credits_available": 0
                        }
                    }),
                ),
            };
        }
        if method == "PATCH" && path == "/v1/accounts/acc_claude_2612/policy" {
            let mode = body
                .get("reset_credits_mode")
                .cloned()
                .unwrap_or(json!("manual"));
            return (
                200,
                json!({
                    "account": {
                        "account_id": "acc_claude_2612",
                        "label": "claude-max",
                        "provider": "claude",
                        "reset_credits_mode": mode
                    }
                }),
            );
        }
        (404, json!({ "error": "not_found" }))
    });

    let env = base_env(&home, &url);
    let state_base = Path::new(&env["PDD_STATE_DIR"]);

    // Seed active Claude seat in cooling state + all 3 shared lease caches.
    let mut active = Map::new();
    active.insert(
        "claude".to_string(),
        json!({
            "account_id": "acc_claude_2612",
            "label": "claude-max",
            "provider": "claude",
            "state": "cooling",
            "five_hour_used_percent": 100,
            "weekly_used_percent": 100,
            "reset_credits_available": 1,
            "next_reset_credit_expires_at": "2026-12-31T23:59:59Z"
        }),
    );
    let mut cooling = Map::new();
    cooling.insert(
        "claude".to_string(),
        json!({ "wake_at": "2026-12-28T00:00:00Z" }),
    );
    write_cloud_accounts_state(
        &StateUpdate {
            enrolled: true,
            providers: vec!["codex".into(), "claude".into(), "agy".into()],
            active,
            cooling,
            reauth: None,
            managed_claude_token_hashes: None,
        },
        &env,
        None,
    )
    .unwrap();

    let codex_lease = shared_codex_runtime_dir_path(&env, None, None).join("lease.json");
    let claude_lease_v2 = shared_claude_runtime_dir(&env, None).join("v2/lease.json");
    let agy_lease = state_base.join("agy-runtime/shared.json");
    for path in [&codex_lease, &claude_lease_v2, &agy_lease] {
        pdd_infra::fs_safe::create_private_dir_atomic(path.parent().unwrap(), true).unwrap();
        fs::write(path, r#"{"lease_id":"fixture-existing"}"#).unwrap();
    }

    // 1. Antigravity seat rejected with exit 2 and ZERO /reset calls
    let agy_res = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.reset",
        operands: &["work-agy".to_string()],
        options: &BTreeMap::from([("--yes".to_string(), AccountsOptionValue::Flag(true))]),
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(agy_res.exit_code(), 2);
    assert!(
        agy_res
            .message()
            .contains("Usage limit resets are only supported for Codex and Claude accounts"),
        "msg={}",
        agy_res.message()
    );

    // 2. --reset-type on Codex seat rejected with exit 2 and ZERO /reset calls
    let codex_rt = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.reset",
        operands: &["work-codex".to_string()],
        options: &BTreeMap::from([
            (
                "--reset-type".to_string(),
                AccountsOptionValue::Text("general".to_string()),
            ),
            ("--yes".to_string(), AccountsOptionValue::Flag(true)),
        ]),
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(codex_rt.exit_code(), 2);
    assert_eq!(
        codex_rt.message(),
        "--reset-type is only supported for Claude accounts."
    );

    // 3. Invalid --reset-type rejected with exit 2 before any HTTP request
    let bad_rt = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.reset",
        operands: &["claude-max".to_string()],
        options: &BTreeMap::from([(
            "--reset-type".to_string(),
            AccountsOptionValue::Text("bogus".to_string()),
        )]),
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(bad_rt.exit_code(), 2);
    assert!(bad_rt.message().contains("Invalid --reset-type value"));

    // 4. reauth_required Claude seat suggests `--provider claude` (NOT codex!)
    let reauth_res = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.reset",
        operands: &["claude-reauth".to_string()],
        options: &BTreeMap::from([("--yes".to_string(), AccountsOptionValue::Flag(true))]),
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(reauth_res.exit_code(), 1);
    assert!(
        reauth_res
            .message()
            .contains("pdd accounts add --provider claude --label claude-reauth"),
        "msg={}",
        reauth_res.message()
    );

    // 5. paused Claude seat rejected cleanly
    let paused_res = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.reset",
        operands: &["claude-paused".to_string()],
        options: &BTreeMap::from([("--yes".to_string(), AccountsOptionValue::Flag(true))]),
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(paused_res.exit_code(), 1);
    assert!(paused_res
        .message()
        .contains("pdd accounts unpause claude-paused"));

    // 6. Automated agent env blocks real Claude reset without calling /reset
    let mut claude_agent_env = env.clone();
    claude_agent_env.insert("CLAUDECODE".to_string(), "1".to_string());
    let blocked = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.reset",
        operands: &["claude-max".to_string()],
        options: &BTreeMap::from([("--yes".to_string(), AccountsOptionValue::Flag(true))]),
        cwd: &cwd,
        env: &claude_agent_env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(blocked.exit_code(), 1);
    assert!(blocked
        .message()
        .contains("blocked by local Autopilot policy"));
    assert!(
        !recorded
            .lock()
            .unwrap()
            .iter()
            .any(|r| r.path.ends_with("/reset")),
        "no /reset calls should have been sent yet"
    );

    // 7. Dry-run succeeds inside automated env, omits reset_type when not passed,
    //    and shows exact full-reset-2612 details
    let dry = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.reset",
        operands: &["claude-max".to_string()],
        options: &BTreeMap::from([("--dry-run".to_string(), AccountsOptionValue::Flag(true))]),
        cwd: &cwd,
        env: &claude_agent_env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(dry.exit_code(), 0, "msg={}", dry.message());
    assert!(dry.message().contains("1 reset credit available"));
    assert!(dry
        .message()
        .contains("Full limit reset [general] (full-reset-2612)"));
    {
        let reqs = recorded.lock().unwrap();
        let last = reqs.last().unwrap();
        assert_eq!(last.path, "/v1/accounts/acc_claude_2612/reset");
        assert_eq!(last.body["dry_run"], json!(true));
        assert!(
            last.body.get("reset_type").is_none(),
            "omitted --reset-type must be omitted from wire body: {}",
            last.body
        );
    }

    // 8. Dry-run notes for usable_now: false and programmatic_redemption_enabled: false
    *mode_flag.lock().unwrap() = "dry_manual_unusable".to_string();
    let dry_notes = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.reset",
        operands: &["claude-max".to_string()],
        options: &BTreeMap::from([("--dry-run".to_string(), AccountsOptionValue::Flag(true))]),
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(dry_notes.exit_code(), 0);
    assert!(dry_notes.message().contains("usable_now: false"));
    assert!(dry_notes
        .message()
        .contains("Claude Settings > Usage -> Reset for free"));

    // 9. Dry-run with `--reset-type opus` normalizes to `fable_opus` and reports 0 available
    *mode_flag.lock().unwrap() = "dry_zero".to_string();
    let dry_zero = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.reset",
        operands: &["claude-max".to_string()],
        options: &BTreeMap::from([
            ("--dry-run".to_string(), AccountsOptionValue::Flag(true)),
            (
                "--reset-type".to_string(),
                AccountsOptionValue::Text("opus".to_string()),
            ),
        ]),
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(dry_zero.exit_code(), 0);
    assert!(dry_zero
        .message()
        .contains("0 available fable_opus usage-limit reset credits"));
    assert_eq!(
        recorded.lock().unwrap().last().unwrap().body["reset_type"],
        json!("fable_opus")
    );

    // 10. Fail-closed 409/403/503 errors surface cleanly and leave local state + all caches intact
    for (mode, expected_substr) in [
        (
            "manual_only_409",
            "Claude Settings > Usage -> Reset for free",
        ),
        (
            "forbidden_403",
            "Redemption is disabled by workspace policy",
        ),
        (
            "unavailable_503",
            "Claude reset endpoint temporarily unavailable",
        ),
    ] {
        *mode_flag.lock().unwrap() = mode.to_string();
        let err_res = run_accounts_cli(&AccountsCliInput {
            command_id: "accounts.reset",
            operands: &["claude-max".to_string()],
            options: &BTreeMap::from([("--yes".to_string(), AccountsOptionValue::Flag(true))]),
            cwd: &cwd,
            env: &env,
            stdin_is_tty: false,
            stdout_is_tty: false,
            stdin_text: None,
        });
        assert_eq!(err_res.exit_code(), 1, "mode={mode}");
        assert!(
            err_res.message().contains(expected_substr),
            "mode={mode} msg={}",
            err_res.message()
        );
        assert!(
            claude_lease_v2.exists(),
            "mode={mode} must keep claude lease"
        );
        assert!(codex_lease.exists(), "mode={mode} must keep codex lease");
        assert!(agy_lease.exists(), "mode={mode} must keep agy lease");
        let st = read_cloud_accounts_state(&env);
        assert_eq!(
            st.active_for("claude")
                .and_then(|c| c.get("state"))
                .and_then(Value::as_str),
            Some("cooling"),
            "mode={mode} must leave active claude state cooling"
        );
    }

    // 11. Partial `fable_opus` reset keeps `cooling["claude"]` when Cloud reports state="cooling"
    *mode_flag.lock().unwrap() = "fable_partial".to_string();
    let fable_res = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.reset",
        operands: &["claude-max".to_string()],
        options: &BTreeMap::from([
            (
                "--reset-type".to_string(),
                AccountsOptionValue::Text("fable".to_string()),
            ),
            ("--yes".to_string(), AccountsOptionValue::Flag(true)),
        ]),
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(fable_res.exit_code(), 0, "msg={}", fable_res.message());
    assert_eq!(
        recorded.lock().unwrap().last().unwrap().body,
        json!({ "dry_run": false, "reset_type": "fable_opus" })
    );
    {
        let st = read_cloud_accounts_state(&env);
        assert!(
            st.cooling().contains_key("claude"),
            "partial fable_opus reset while weekly is still cooling must preserve cooling entry"
        );
        assert_eq!(
            st.active_for("claude")
                .and_then(|c| c.get("five_hour_used_percent"))
                .and_then(Value::as_i64),
            Some(0)
        );
        assert_eq!(
            st.active_for("claude")
                .and_then(|c| c.get("weekly_used_percent"))
                .and_then(Value::as_i64),
            Some(100)
        );
    }
    assert!(
        !claude_lease_v2.exists(),
        "successful Claude reset must clear Claude shared lease cache"
    );
    assert!(
        codex_lease.exists() && agy_lease.exists(),
        "successful Claude reset must preserve Codex and AGY shared lease caches"
    );

    // Re-create Claude lease cache and run full general reset
    fs::write(&claude_lease_v2, r#"{"lease_id":"fixture-existing"}"#).unwrap();
    *mode_flag.lock().unwrap() = "ok".to_string();
    let full_res = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.reset",
        operands: &["claude-max".to_string()],
        options: &BTreeMap::from([
            (
                "--reset-type".to_string(),
                AccountsOptionValue::Text("general".to_string()),
            ),
            ("--yes".to_string(), AccountsOptionValue::Flag(true)),
        ]),
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(full_res.exit_code(), 0, "msg={}", full_res.message());
    assert!(full_res
        .message()
        .contains("Reset usage limits for \"claude-max\""));
    assert!(full_res.message().contains("0 reset credits remaining"));
    let st = read_cloud_accounts_state(&env);
    assert!(!st.cooling().contains_key("claude"));
    let cl_active = st.active_for("claude").expect("active claude");
    assert_eq!(
        cl_active.get("state").and_then(Value::as_str),
        Some("ready")
    );
    assert_eq!(
        cl_active
            .get("reset_credits_available")
            .and_then(Value::as_i64),
        Some(0)
    );
    assert!(cl_active.get("next_reset_credit_expires_at").is_none());
    assert!(!claude_lease_v2.exists());
    assert!(codex_lease.exists() && agy_lease.exists());

    // 12. `pdd accounts policy claude-max --reset-credits expiring_only` works cleanly
    let pol_res = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.policy",
        operands: &["claude-max".to_string()],
        options: &BTreeMap::from([(
            "--reset-credits".to_string(),
            AccountsOptionValue::Text("expiring_only".to_string()),
        )]),
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(pol_res.exit_code(), 0, "msg={}", pol_res.message());
    assert!(pol_res.message().contains("expiring_only"));
    let last_patch = recorded.lock().unwrap().last().unwrap().clone();
    assert_eq!(last_patch.method, "PATCH");
    assert_eq!(last_patch.path, "/v1/accounts/acc_claude_2612/policy");
    assert_eq!(
        last_patch.body,
        json!({ "reset_credits_mode": "expiring_only" })
    );
}

#[test]
fn claude_accounts_table_and_why_display_full_reset_2612_and_safe_to_reset_type() {
    let now = parse_iso_to_epoch_ms("2026-12-23T00:00:00Z").unwrap();
    let claude_general = full_reset_2612_claude_account("cooling");
    let claude_fable = json!({
        "account_id": "acc_claude_fable",
        "label": "claude-opus",
        "provider": "claude",
        "state": "cooling",
        "five_hour_used_percent": 100,
        "weekly_used_percent": 50,
        "reset_credits_mode": "expiring_only",
        "rotation_advisory": {
            "badge": "RESET_NOW",
            "safe_to_reset": true,
            "safe_to_reset_reason": "weekly_exhausted_long_wait",
            "safe_to_reset_type": "fable_opus"
        }
    });
    let claude_mismatch = json!({
        "account_id": "acc_claude_mismatch",
        "label": "claude-mismatch",
        "provider": "claude",
        "state": "cooling",
        "five_hour_used_percent": 100,
        "weekly_used_percent": 100,
        "rotation_advisory": {
            "badge": "COOLING",
            "safe_to_reset": false,
            "safe_to_reset_reason": "fable_opus_reset_scope_mismatch",
            "safe_to_reset_type": null
        }
    });

    // `accounts.list` renders RC column with `1` and expiry for Claude seat
    let _ = now;
    let list_acc = claude_general.clone();
    let (list_url, _) = spawn_mock_cloud_server(move |method, path, _| {
        if method == "GET" && path.starts_with("/v1/accounts") {
            return (
                200,
                json!({ "accounts": [list_acc], "pending_invites": [] }),
            );
        }
        (404, json!({ "error": "not_found" }))
    });
    let list_dir = tempdir().unwrap();
    let list_env = base_env(list_dir.path(), &list_url);
    let list_res = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.list",
        operands: &[],
        options: &BTreeMap::new(),
        cwd: list_dir.path(),
        env: &list_env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(list_res.exit_code(), 0, "msg={}", list_res.message());
    let table = list_res.message();
    assert!(table.contains("RC"), "table={table}");
    assert!(table.contains("RC EXPIRES"), "table={table}");
    assert!(table.contains("claude-max"), "table={table}");
    assert!(table.contains("12/31"), "table={table}");

    // `why` human + JSON exposes safe_to_reset_type
    let dir = tempdir().unwrap();
    let env = base_env(dir.path(), "http://127.0.0.1:1");
    let why_text = render_accounts_why(
        &[
            claude_general.clone(),
            claude_fable.clone(),
            claude_mismatch.clone(),
        ],
        Some("claude"),
        false,
        &env,
    );
    assert!(
        why_text.contains("safe to reset [general]"),
        "why_text={why_text}"
    );
    assert!(
        why_text.contains("safe to reset [fable_opus]"),
        "why_text={why_text}"
    );
    assert!(
        why_text.contains("reset-credits: expiring_only"),
        "why_text={why_text}"
    );

    let why_json_str = render_accounts_why(
        &[claude_general, claude_fable, claude_mismatch],
        Some("claude"),
        true,
        &env,
    );
    let why_json: Value = serde_json::from_str(&why_json_str).expect("valid why json");
    let accounts = why_json["accounts"].as_array().unwrap();
    assert_eq!(accounts.len(), 3);
    assert!(accounts
        .iter()
        .any(|a| a["label"] == "claude-max" && a["safe_to_reset_type"] == "general"));
    assert!(accounts
        .iter()
        .any(|a| a["label"] == "claude-opus" && a["safe_to_reset_type"] == "fable_opus"));
    assert!(accounts
        .iter()
        .any(|a| a["label"] == "claude-mismatch" && a["safe_to_reset_type"].is_null()));
}

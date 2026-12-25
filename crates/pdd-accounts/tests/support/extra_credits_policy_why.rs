// Integration tests for Extra Credits batch runner fix, launch notices,
// UI visibility (balance for owner and teammates), `pdd accounts policy`, and `pdd accounts why`.

use pdd_accounts::cli::{run_accounts_cli, AccountsCliInput, AccountsOptionValue};
use pdd_accounts::leases::{select_cloud_pool_login, SelectCloudPoolOptions};
use pdd_accounts::wrappers::claude::run_pdd_claude_cli;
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

pub(crate) struct RecordedReq {
    pub(crate) method: String,
    pub(crate) path: String,
    pub(crate) body: Value,
}

pub(crate) fn spawn_mock_cloud(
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

pub(crate) fn base_env(home: &Path, url: &str) -> BTreeMap<String, String> {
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
    env.insert(
        "PDD_CLAUDE_RUNTIME_ROOT".to_string(),
        home.join("claude-runtime").to_string_lossy().into_owned(),
    );
    for key in ["PATH", "SystemRoot", "USERPROFILE", "TEMP", "TMP"] {
        if let Ok(v) = std::env::var(key) {
            env.insert(key.to_string(), v);
        }
    }
    env
}

fn true_bin_path() -> String {
    ["/usr/bin/true", "/bin/true"]
        .into_iter()
        .find(|p| Path::new(p).exists())
        .unwrap_or("true")
        .to_string()
}

fn seed_enrolled(env: &BTreeMap<String, String>, providers: &[&str], active: Value) {
    let state_dir = Path::new(env.get("PDD_STATE_DIR").unwrap());
    fs::create_dir_all(state_dir).unwrap();
    fs::write(
        state_dir.join("accounts-state.json"),
        json!({
            "enrolled": true,
            "providers": providers,
            "active": active,
        })
        .to_string(),
    )
    .unwrap();
}

#[test]
fn batch_runner_accepts_paid_credits_lease_at_100_percent_without_reporting_limit_reached() {
    for mode_variant in ["billing_mode", "funding_tier"] {
        let dir = tempdir().unwrap();
        let home = dir.path().join("home");
        let cwd = dir.path().join("repo");
        fs::create_dir_all(&home).unwrap();
        fs::create_dir_all(&cwd).unwrap();

        let variant = mode_variant.to_string();
        let (url, recorded) = spawn_mock_cloud(move |method, path, _body| {
            if method == "POST" && path == "/v1/accounts/lease" {
                let mut reply = json!({
                    "state": "leased",
                    "account": {
                        "account_id": "acc-paid-1",
                        "label": "cx-paid",
                        "provider": "codex",
                        "state": "cooling",
                        "five_hour_used_percent": 100.0,
                        "weekly_used_percent": 100.0,
                        "funding_mode": "paid_active",
                    },
                    "lease": {
                        "lease_id": "lease-paid-1",
                        "delivery_mode": "gateway_grant",
                        "codex_gateway_token": "pddg_local_paid_token_123",
                        "codex_gateway_url": "http://127.0.0.1:9/v1",
                        "codex_backend_api_url": "http://127.0.0.1:9/backend-api",
                        "expires_at": "2099-01-01T00:00:00Z",
                    }
                });
                if variant == "billing_mode" {
                    reply["billing_mode"] = json!("paid_credits");
                } else {
                    reply["funding"] = json!({ "tier": "paid_credits" });
                }
                return (200, reply);
            }
            (200, json!({ "ok": true }))
        });

        let env = base_env(&home, &url);
        seed_enrolled(&env, &["codex"], json!({}));

        let selection = select_cloud_pool_login(&SelectCloudPoolOptions {
            cwd: &cwd,
            env: &env,
            fallback_agent: None,
            allowed_kinds: Some(&["codex"]),
            skip_account_ids: &[],
            preferred_account_id: None,
            holder_id: "pdd-step",
            allow_credits: true,
            probe_codex_limits: false,
            timeout_ms: 5000,
            now_ms: Some(1_800_000_000_000),
        });

        assert_eq!(
            selection.state(),
            "ready",
            "variant={mode_variant} should accept paid_credits lease at 100%"
        );
        assert_eq!(
            selection
                .account()
                .and_then(|a| a.get("account_id"))
                .and_then(Value::as_str),
            Some("acc-paid-1")
        );

        let reqs = recorded.lock().unwrap();
        let lease_req = reqs
            .iter()
            .find(|r| r.method == "POST" && r.path == "/v1/accounts/lease")
            .expect("lease request recorded");
        assert_eq!(
            lease_req
                .body
                .get("allow_paid_credits")
                .and_then(Value::as_bool),
            Some(true),
            "allow_credits=true must forward allow_paid_credits=true"
        );
        assert!(
            reqs.iter().all(|r| !r.path.contains("/usage-report")),
            "paid_credits lease must NOT POST limit_reached usage-report: variant={mode_variant}"
        );
    }
}

#[test]
fn batch_runner_still_rejects_and_reports_free_lease_at_100_percent() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    let cwd = dir.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    let (url, recorded) = spawn_mock_cloud(|method, path, body| {
        if method == "POST" && path == "/v1/accounts/lease" {
            let skipped = body
                .get("skip_account_ids")
                .and_then(Value::as_array)
                .is_some_and(|a| a.iter().any(|v| v == "acc-free-full"));
            if skipped {
                return (
                    200,
                    json!({ "state": "all_cooling", "wake_at": "2099-01-01T00:00:00Z" }),
                );
            }
            return (
                200,
                json!({
                    "state": "leased",
                    "billing_mode": "included",
                    "account": {
                        "account_id": "acc-free-full",
                        "label": "cx-full",
                        "provider": "codex",
                        "state": "ready",
                        "five_hour_used_percent": 100.0,
                        "weekly_used_percent": 50.0,
                    },
                    "lease": {
                        "lease_id": "lease-full-1",
                        "delivery_mode": "gateway_grant",
                        "codex_gateway_token": "pddg_local_token_123",
                        "codex_gateway_url": "http://127.0.0.1:9/v1",
                        "codex_backend_api_url": "http://127.0.0.1:9/backend-api",
                        "expires_at": "2099-01-01T00:00:00Z",
                    }
                }),
            );
        }
        (200, json!({ "ok": true }))
    });

    let env = base_env(&home, &url);
    seed_enrolled(&env, &["codex"], json!({}));

    let selection = select_cloud_pool_login(&SelectCloudPoolOptions {
        cwd: &cwd,
        env: &env,
        fallback_agent: None,
        allowed_kinds: Some(&["codex"]),
        skip_account_ids: &[],
        preferred_account_id: None,
        holder_id: "pdd-step",
        allow_credits: false,
        probe_codex_limits: false,
        timeout_ms: 5000,
        now_ms: Some(1_800_000_000_000),
    });

    assert_eq!(selection.state(), "exhausted");
    let reqs = recorded.lock().unwrap();
    let usage_rep = reqs
        .iter()
        .find(|r| r.method == "POST" && r.path == "/v1/accounts/acc-free-full/usage-report")
        .expect("free 100% seat must still report limit_reached");
    assert_eq!(
        usage_rep.body.get("limit_reached").and_then(Value::as_bool),
        Some(true)
    );
}

#[cfg(unix)]
#[test]
fn codex_and_claude_launch_forward_credit_flags_and_print_paid_credits_and_fallback_notices() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    let cwd = dir.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    let (url, recorded) = spawn_mock_cloud(|method, path, body| {
        if method == "POST" && path == "/v1/accounts/lease" {
            let provider = body.get("provider").and_then(Value::as_str).unwrap_or("");
            if provider == "codex" {
                return (
                    200,
                    json!({
                        "state": "leased",
                        "billing_mode": "paid_credits",
                        "account": {
                            "account_id": "cx-paid-id",
                            "label": "cx-paid",
                            "provider": "codex",
                            "state": "cooling",
                            "is_owner": true,
                        },
                        "lease": {
                            "lease_id": "lease-cx-paid",
                            "delivery_mode": "gateway_grant",
                            "codex_gateway_token": "pddg_local_paid_codex_123",
                            "codex_gateway_url": "http://127.0.0.1:9/v1",
                            "codex_backend_api_url": "http://127.0.0.1:9/backend-api",
                            "expires_at": "2099-01-01T00:00:00Z",
                        }
                    }),
                );
            }
            if provider == "claude" {
                return (
                    200,
                    json!({
                        "state": "leased",
                        "funding": { "tier": "paid_credits" },
                        "preferred_unavailable_fallback": {
                            "label": "cl-old",
                            "reason": "cooling"
                        },
                        "account": {
                            "account_id": "cl-paid-id",
                            "label": "cl-paid",
                            "provider": "claude",
                            "state": "cooling",
                            "is_owner": true,
                        },
                        "lease": {
                            "lease_id": "lease-cl-paid",
                            "delivery_mode": "gateway_grant",
                            "anthropic_base_url": "http://127.0.0.1:9/anthropic",
                            "claude_oauth_token": "pddg_local_paid_claude_123",
                            "expires_at": "2099-01-01T00:00:00Z",
                        }
                    }),
                );
            }
        }
        (200, json!({ "ok": true }))
    });

    let mut env = base_env(&home, &url);
    env.insert("PDD_CODEX_BIN".to_string(), true_bin_path());
    env.insert("PDD_CLAUDE_BIN".to_string(), true_bin_path());

    // 1. Codex with --allow-credits
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_pdd_codex_cli(
        &[
            "--allow-credits".to_string(),
            "exec".to_string(),
            "hi".to_string(),
        ],
        &cwd,
        &env,
        &mut out,
        &mut err,
    );
    assert_eq!(code, 0, "stderr={}", String::from_utf8_lossy(&err));
    let cx_err = String::from_utf8_lossy(&err);
    assert!(
        cx_err.contains(
            "Using extra credits on \"cx-paid\" (will switch back to free quota automatically when available)."
        ),
        "expected paid credits notice on codex stderr, got: {cx_err}"
    );

    // 2. Claude with --no-credits (forwarded cleanly) + fallback & paid_credits notices
    let mut cl_out = Vec::new();
    let mut cl_err = Vec::new();
    let cl_code = run_pdd_claude_cli(
        &[
            "--no-credits".to_string(),
            "-p".to_string(),
            "hi".to_string(),
        ],
        &cwd,
        &env,
        &mut cl_out,
        &mut cl_err,
    );
    assert_eq!(cl_code, 0, "stderr={}", String::from_utf8_lossy(&cl_err));
    let cl_err_str = String::from_utf8_lossy(&cl_err);
    assert!(
        cl_err_str.contains("Account \"cl-old\" is cooling; auto-rotated to \"cl-paid\"."),
        "expected fallback notice on claude stderr, got: {cl_err_str}"
    );
    assert!(
        cl_err_str.contains(
            "Using extra credits on \"cl-paid\" (will switch back to free quota automatically when available)."
        ),
        "expected paid credits notice on claude stderr, got: {cl_err_str}"
    );

    let reqs = recorded.lock().unwrap();
    let lease_posts: Vec<&RecordedReq> = reqs
        .iter()
        .filter(|r| r.method == "POST" && r.path == "/v1/accounts/lease")
        .collect();
    assert_eq!(lease_posts.len(), 2);
    assert_eq!(lease_posts[0].body["allow_paid_credits"], json!(true));
    assert_eq!(lease_posts[1].body["allow_paid_credits"], json!(false));
}

#[test]
fn accounts_status_and_list_show_extra_credits_reset_mode_and_borrower_balance() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    let cwd = dir.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    let (url, _recorded) = spawn_mock_cloud(|method, path, _body| {
        if method == "GET" && path.starts_with("/v1/accounts") {
            return (
                200,
                json!({
                    "accounts": [
                        {
                            "account_id": "acc-owner",
                            "label": "cx-owner",
                            "provider": "codex",
                            "state": "cooling",
                            "is_owner": true,
                            "five_hour_used_percent": 100,
                            "weekly_used_percent": 100,
                            "funding_mode": "paid_active",
                            "reset_credits_mode": "auto",
                            "overage_credits": { "enabled": true, "balance": 18.75 },
                            "paid_credits_policy": { "enabled": true }
                        },
                        {
                            "account_id": "acc-borrowed",
                            "label": "cx-shared",
                            "provider": "codex",
                            "state": "ready",
                            "is_owner": false,
                            "owner_login": "alice",
                            "five_hour_used_percent": 10,
                            "weekly_used_percent": 20,
                            "funding_mode": "paid_eligible",
                            "reset_credits_mode": "expiring_only",
                            "overage_credits": { "enabled": true, "balance": 555.55 },
                            "paid_credits_policy": { "enabled": true }
                        }
                    ],
                    "pending_invites": []
                }),
            );
        }
        (404, json!({ "error": "not_found" }))
    });

    let env = base_env(&home, &url);
    seed_enrolled(
        &env,
        &["codex"],
        json!({
            "codex": {
                "account_id": "acc-owner",
                "label": "cx-owner",
                "provider": "codex",
                "state": "cooling",
                "is_owner": true,
                "auto_rotate": true
            }
        }),
    );

    // 1. `pdd accounts list`
    let list_res = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.list",
        operands: &[],
        options: &BTreeMap::new(),
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(list_res.exit_code(), 0, "msg={}", list_res.message());
    assert!(
        list_res.message().contains("extra-credits")
            && list_res.message().contains("18.75")
            && !list_res.message().contains("extra-credits ("),
        "list={}",
        list_res.message()
    );
    assert!(
        !list_res.message().contains("(credits") && list_res.message().contains("555.55"),
        "list={}",
        list_res.message()
    );

    // 2. `pdd accounts status` (human)
    let status_res = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.status",
        operands: &[],
        options: &BTreeMap::new(),
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(status_res.exit_code(), 0, "msg={}", status_res.message());
    let st = status_res.message();
    assert!(st.contains("active (balance: 18.75)"), "status={st}");
    assert!(
        st.contains("Reset mode:") && st.contains("auto"),
        "status={st}"
    );
    assert!(st.contains("reset-credits: expiring_only"), "status={st}");
    assert!(
        st.contains("extra-credits eligible (balance: 555.55)"),
        "status={st}"
    );

    // 3. `pdd accounts status --json` shows the teammate balance too
    let mut json_opts = BTreeMap::new();
    json_opts.insert("--json".to_string(), AccountsOptionValue::Flag(true));
    let status_json_res = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.status",
        operands: &[],
        options: &json_opts,
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(status_json_res.exit_code(), 0);
    assert!(
        status_json_res.message().contains("555.55"),
        "status --json must show borrower balance: {}",
        status_json_res.message()
    );
    assert!(status_json_res.message().contains("18.75"));
}

#[test]
fn accounts_policy_read_update_and_validation() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    let cwd = dir.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    let (url, recorded) = spawn_mock_cloud(|method, path, body| {
        if method == "GET" && path.starts_with("/v1/accounts") {
            return (
                200,
                json!({
                    "accounts": [
                        {
                            "account_id": "acc-cx4",
                            "label": "cx4",
                            "provider": "codex",
                            "state": "ready",
                            "is_owner": true,
                            "funding_mode": "paid_eligible",
                            "reset_credits_mode": "manual",
                            "paid_credits_policy": {
                                "paid_credits_enabled": false,
                                "allow_shared_overage": false,
                                "max_daily_spend_delta": 10,
                                "min_balance_floor": 5
                            }
                        }
                    ]
                }),
            );
        }
        if method == "PATCH" && path == "/v1/accounts/acc-cx4/policy" {
            // Like PDD Cloud: only these two top-level fields are accepted.
            let obj = body.as_object().cloned().unwrap_or_default();
            if obj
                .keys()
                .any(|k| k != "paid_credits_policy" && k != "reset_credits_mode")
            {
                return (422, json!({ "error": "extra_forbidden" }));
            }
            return (
                200,
                json!({
                    "account": {
                        "account_id": "acc-cx4",
                        "label": "cx4",
                        "provider": "codex",
                        "paid_credits_policy": obj.get("paid_credits_policy").cloned(),
                        "reset_credits_mode": obj.get("reset_credits_mode").cloned(),
                    }
                }),
            );
        }
        (404, json!({ "error": "not_found" }))
    });

    let env = base_env(&home, &url);

    // 1. Read-only (no policy flags): 0 PATCH calls
    let read_res = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.policy",
        operands: &["cx4".to_string()],
        options: &BTreeMap::new(),
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(read_res.exit_code(), 0, "msg={}", read_res.message());
    assert!(read_res.message().contains("Policy for \"cx4\" (codex):"));
    assert!(read_res.message().contains("Reset credits mode:"));
    assert!(read_res.message().contains("manual"));
    assert!(read_res.message().contains("10"));
    assert!(
        recorded.lock().unwrap().iter().all(|r| r.method != "PATCH"),
        "read-only policy must not send PATCH"
    );

    // 2. Update with all flags (including expiring -> expiring_only mapping)
    let mut opts = BTreeMap::new();
    opts.insert(
        "--extra-credits".to_string(),
        AccountsOptionValue::Text("on".to_string()),
    );
    opts.insert(
        "--shared-extra-credits".to_string(),
        AccountsOptionValue::Text("off".to_string()),
    );
    opts.insert(
        "--reset-credits".to_string(),
        AccountsOptionValue::Text("expiring".to_string()),
    );
    opts.insert(
        "--daily-cap".to_string(),
        AccountsOptionValue::Text("25".to_string()),
    );
    opts.insert(
        "--balance-floor".to_string(),
        AccountsOptionValue::Text("5.5".to_string()),
    );

    let upd_res = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.policy",
        operands: &["cx4".to_string()],
        options: &opts,
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(upd_res.exit_code(), 0, "msg={}", upd_res.message());
    assert!(upd_res
        .message()
        .contains("Updated policy for \"cx4\" (codex):"));
    assert!(upd_res.message().contains("expiring_only"));
    assert!(upd_res.message().contains("25"));
    assert!(upd_res.message().contains("5.50"));

    let patch_reqs: Vec<Value> = recorded
        .lock()
        .unwrap()
        .iter()
        .filter(|r| r.method == "PATCH" && r.path == "/v1/accounts/acc-cx4/policy")
        .map(|r| r.body.clone())
        .collect();
    assert_eq!(patch_reqs.len(), 1);
    let paid = &patch_reqs[0]["paid_credits_policy"];
    assert_eq!(paid["enabled"], json!(true));
    assert_eq!(paid["allow_shared_overage"], json!(false));
    assert_eq!(paid["max_daily_spend_delta"], json!(25));
    assert_eq!(paid["min_balance_floor"], json!(5.5));
    assert_eq!(patch_reqs[0]["reset_credits_mode"], json!("expiring_only"));

    // 3. Invalid --daily-cap exits 2 with no PATCH
    let mut bad_opts = BTreeMap::new();
    bad_opts.insert(
        "--daily-cap".to_string(),
        AccountsOptionValue::Text("-5".to_string()),
    );
    let bad_res = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.policy",
        operands: &["cx4".to_string()],
        options: &bad_opts,
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(bad_res.exit_code(), 2);
}

#[test]
fn accounts_why_ranks_with_scores_and_gracefully_handles_missing_rotation_score() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    let cwd = dir.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    let (url, _recorded) = spawn_mock_cloud(|method, path, _body| {
        if method == "GET" && path.starts_with("/v1/accounts") {
            return (
                200,
                json!({
                    "accounts": [
                        {
                            "account_id": "cx-low",
                            "label": "cx-low",
                            "provider": "codex",
                            "state": "ready",
                            "five_hour_used_percent": 10,
                            "weekly_used_percent": 20,
                            "rotation_advisory": {
                                "badge": "READY",
                                "rotation_score": {
                                    "total": 0.80,
                                    "stranded_weekly": 0.40,
                                    "burst_pacing": 0.40
                                },
                                "drain_first": false,
                                "safe_to_reset": false
                            }
                        },
                        {
                            "account_id": "cx-top",
                            "label": "cx-top",
                            "provider": "codex",
                            "state": "ready",
                            "five_hour_used_percent": 20,
                            "weekly_used_percent": 40,
                            "reset_credits_mode": "auto",
                            "rotation_advisory": {
                                "badge": "DRAIN_FIRST",
                                "rotation_score": 1.95,
                                "drain_first": true,
                                "drain_first_reason": "expiring_reset_credit",
                                "safe_to_reset": false
                            }
                        },
                        {
                            "account_id": "cx-cool-paid",
                            "label": "cx-cool-paid",
                            "provider": "codex",
                            "state": "cooling",
                            "five_hour_used_percent": 100,
                            "weekly_used_percent": 100,
                            "funding_mode": "paid_eligible",
                            "reset_credits_mode": "expiring_only",
                            "rotation_advisory": {
                                "badge": "RESET_NOW",
                                "drain_first": false,
                                "safe_to_reset": true,
                                "safe_to_reset_reason": "weekly_exhausted_long_wait"
                            }
                        },
                        {
                            "account_id": "cl-legacy",
                            "label": "cl-legacy",
                            "provider": "claude",
                            "state": "ready",
                            "five_hour_used_percent": 30,
                            "weekly_used_percent": 50
                        }
                    ]
                }),
            );
        }
        (404, json!({ "error": "not_found" }))
    });

    let env = base_env(&home, &url);

    // 1. All providers (human)
    let res = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.why",
        operands: &[],
        options: &BTreeMap::new(),
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(res.exit_code(), 0, "msg={}", res.message());
    let out = res.message();
    assert!(out.contains("Codex rotation order:"), "out={out}");
    assert!(out.contains("Claude rotation order:"), "out={out}");
    let pos_top = out.find("cx-top").expect("cx-top present");
    let pos_low = out.find("cx-low").expect("cx-low present");
    let pos_cool = out.find("cx-cool-paid").expect("cx-cool-paid present");
    assert!(
        pos_top < pos_low && pos_low < pos_cool,
        "ranking order wrong: {out}"
    );
    assert!(out.contains("[DRAIN_FIRST]"), "out={out}");
    assert!(out.contains("score  1.95"), "out={out}");
    assert!(out.contains("terms: "), "out={out}");
    assert!(out.contains("[RESET_NOW]"), "out={out}");
    assert!(out.contains("extra-credits eligible"), "out={out}");
    assert!(out.contains("reset-credits: auto"), "out={out}");
    assert!(out.contains("reset-credits: expiring_only"), "out={out}");
    // Legacy server without rotation_advisory / rotation_score renders cleanly:
    assert!(
        out.contains("cl-legacy") && out.contains("[READY]"),
        "out={out}"
    );

    // 2. Filtered to codex + --json
    let mut opts = BTreeMap::new();
    opts.insert(
        "--provider".to_string(),
        AccountsOptionValue::Text("codex".to_string()),
    );
    opts.insert("--json".to_string(), AccountsOptionValue::Flag(true));
    let json_res = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.why",
        operands: &[],
        options: &opts,
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(json_res.exit_code(), 0);
    let parsed: Value = serde_json::from_str(json_res.message()).expect("valid json");
    let arr = parsed["accounts"].as_array().expect("accounts array");
    assert_eq!(arr.len(), 3);
    assert_eq!(arr[0]["label"], "cx-top");
    assert_eq!(arr[0]["rank"], 1);
    assert_eq!(arr[1]["label"], "cx-low");
    assert_eq!(arr[2]["label"], "cx-cool-paid");
}

#[test]
fn accounts_reauth_reason_surfaces_across_list_why_show_status_and_verify() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    let cwd = dir.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    let (url, _recorded) = spawn_mock_cloud(|method, path, _body| {
        if method == "GET" && path.starts_with("/v1/accounts/acc-reused") {
            return (
                200,
                json!({
                    "account": {
                        "account_id": "acc-reused",
                        "label": "maya-work",
                        "provider": "codex",
                        "state": "reauth_required",
                        "is_owner": true,
                        "provider_email": "maya@example.com",
                        "interpreter_enabled": true,
                        "reauth_reason": "refresh_token_reused",
                        "reauth_at": "2026-12-14T10:30:00Z",
                        "last_refresh_error": "refresh_token_reused"
                    }
                }),
            );
        }
        if method == "GET" && path.starts_with("/v1/accounts/acc-borrowed") {
            return (
                200,
                json!({
                    "account": {
                        "account_id": "acc-borrowed",
                        "label": "team-seat",
                        "provider": "codex",
                        "state": "reauth_required",
                        "is_owner": false,
                        "owner_login": "owner-b",
                        "interpreter_enabled": true,
                        "reauth_reason": null,
                        "reauth_at": null,
                        "last_refresh_error": "secret_owner_detail"
                    }
                }),
            );
        }
        if method == "GET" && path.starts_with("/v1/accounts") {
            return (
                200,
                json!({
                    "accounts": [
                        {
                            "account_id": "acc-reused",
                            "label": "maya-work",
                            "provider": "codex",
                            "state": "reauth_required",
                            "is_owner": true,
                            "provider_email": "maya@example.com",
                            "interpreter_enabled": true,
                            "reauth_reason": "refresh_token_reused",
                            "reauth_at": "2026-12-14T10:30:00Z",
                            "last_refresh_error": "refresh_token_reused"
                        },
                        {
                            "account_id": "acc-org",
                            "label": "maya-org",
                            "provider": "codex",
                            "state": "reauth_required",
                            "is_owner": true,
                            "interpreter_enabled": true,
                            "reauth_reason": "oauth_not_allowed_for_organization",
                            "reauth_at": "2026-12-14T11:00:00Z"
                        },
                        {
                            "account_id": "acc-legacy-owner",
                            "label": "maya-legacy-err",
                            "provider": "codex",
                            "state": "reauth_required",
                            "is_owner": true,
                            "interpreter_enabled": true,
                            "reauth_reason": null,
                            "reauth_at": null,
                            "last_refresh_error": "refresh_token_invalidated"
                        },
                        {
                            "account_id": "acc-legacy-clean",
                            "label": "maya-legacy",
                            "provider": "codex",
                            "state": "reauth_required",
                            "is_owner": true,
                            "interpreter_enabled": true,
                            "reauth_reason": null,
                            "reauth_at": null
                        },
                        {
                            "account_id": "acc-hostile",
                            "label": "maya-future",
                            "provider": "codex",
                            "state": "reauth_required",
                            "is_owner": true,
                            "interpreter_enabled": true,
                            "reauth_reason": "\x1b[31mfuture_policy_block\x1b[0m\nAuthorization: Bearer ghp_SYNTHETIC_FIXTURE",
                            "reauth_at": "2026-12-14T11:15:00Z"
                        },
                        {
                            "account_id": "acc-borrowed",
                            "label": "team-seat",
                            "provider": "codex",
                            "state": "reauth_required",
                            "is_owner": false,
                            "owner_login": "owner-b",
                            "interpreter_enabled": true,
                            "reauth_reason": null,
                            "reauth_at": null,
                            "last_refresh_error": "secret_owner_detail"
                        },
                        {
                            "account_id": "acc-ready",
                            "label": "maya-ready",
                            "provider": "codex",
                            "state": "ready",
                            "is_owner": true,
                            "weekly_used_percent": 15.0,
                            "reauth_reason": "stale_should_clear",
                            "reauth_at": "2026-12-14T08:00:00Z"
                        }
                    ],
                    "pending_invites": []
                }),
            );
        }
        if method == "POST" && path == "/v1/accounts/verify" {
            return (
                200,
                json!({
                    "accounts": [
                        {
                            "account_id": "acc-reused",
                            "label": "maya-work",
                            "provider": "codex",
                            "state": "reauth_required",
                            "is_owner": true,
                            "quota_checked_at": "2026-12-14T11:57:00Z",
                            "signin_verified_at": "2026-12-14T11:57:00Z",
                            "stale": true,
                            "verify_status": "refused",
                            "verify_error_code": "codex_invalid_grant",
                            "verify_error_message": "Provider rejected sign-in. Sign in again.",
                            "reauth_reason": "refresh_token_reused",
                            "reauth_at": "2026-12-14T10:30:00Z"
                        },
                        {
                            "account_id": "acc-legacy-clean",
                            "label": "maya-legacy",
                            "provider": "codex",
                            "state": "reauth_required",
                            "is_owner": true,
                            "quota_checked_at": "2026-12-14T11:57:00Z",
                            "signin_verified_at": "2026-12-14T11:57:00Z",
                            "stale": true,
                            "verify_status": "refused",
                            "verify_error_code": "codex_invalid_grant",
                            "verify_error_message": "Provider rejected sign-in. Sign in again.",
                            "reauth_reason": null,
                            "reauth_at": null
                        },
                        {
                            "account_id": "acc-refused-raw-ready",
                            "label": "maya-refused-ready",
                            "provider": "codex",
                            "state": "ready",
                            "is_owner": true,
                            "quota_checked_at": "2026-12-14T11:57:00Z",
                            "signin_verified_at": "2026-12-14T11:57:00Z",
                            "stale": false,
                            "verify_status": "refused",
                            "verify_error_code": "codex_invalid_grant",
                            "verify_error_message": "Provider rejected sign-in. Sign in again.",
                            "reauth_reason": "token_revoked",
                            "reauth_at": "2026-12-14T11:55:00Z"
                        }
                    ]
                }),
            );
        }
        (404, json!({ "error": "not_found" }))
    });

    let env = base_env(&home, &url);

    // 1. `pdd accounts` text
    let list_text = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.list",
        operands: &[],
        options: &BTreeMap::new(),
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(list_text.exit_code(), 0, "{}", list_text.message());
    let out = list_text.message();
    assert!(out.contains("sign in"), "{out}");
    assert!(
        !out.contains("sign in ("),
        "STATUS column stays clean: {out}"
    );
    assert!(out.contains("refresh token reused"), "{out}");
    assert!(out.contains("org OAuth not allowed"), "{out}");
    assert!(out.contains("refresh token invalidated"), "{out}");
    assert!(out.contains("future policy block"), "{out}");
    assert!(
        out.contains(
            "Check for older pdd versions or stock codex logins on machines sharing this seat."
        ),
        "{out}"
    );
    assert!(
        out.contains("Check organization/workspace OAuth settings."),
        "{out}"
    );
    assert!(!out.contains('\x1b'), "no ANSI escapes: {out}");
    assert!(
        !out.contains("SYNTHETIC_FIXTURE"),
        "secrets redacted: {out}"
    );
    assert!(
        !out.contains("secret_owner_detail"),
        "borrowed last_refresh_error never leaks: {out}"
    );
    assert!(
        !out.contains("stale_should_clear"),
        "healthy seat never shows stale reason: {out}"
    );

    // 2. `pdd accounts list --json`
    let list_json = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.list",
        operands: &[],
        options: &BTreeMap::from([("--json".to_string(), AccountsOptionValue::Flag(true))]),
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(list_json.exit_code(), 0);
    let parsed: Value = serde_json::from_str(list_json.message()).unwrap();
    let accs = parsed["accounts"].as_array().unwrap();
    assert_eq!(accs[0]["reauth_reason"], "refresh_token_reused");
    assert_eq!(accs[0]["reauth_at"], "2026-12-14T10:30:00Z");
    assert_eq!(accs[0]["last_refresh_error"], "refresh_token_reused");
    assert_eq!(accs[2]["reauth_reason"], Value::Null);
    assert_eq!(accs[2]["last_refresh_error"], "refresh_token_invalidated");
    assert_eq!(accs[3]["reauth_reason"], Value::Null);
    assert_eq!(accs[3]["reauth_at"], Value::Null);
    assert!(!accs[4]["reauth_reason"].as_str().unwrap().contains('\x1b'));
    assert!(!accs[4]["reauth_reason"]
        .as_str()
        .unwrap()
        .contains("SYNTHETIC_FIXTURE"));
    assert!(
        accs[5].get("last_refresh_error").is_none(),
        "non-owner strips last_refresh_error"
    );
    assert_eq!(
        accs[6]["reauth_reason"],
        Value::Null,
        "healthy seat clears reauth_reason"
    );
    assert_eq!(
        accs[6]["reauth_at"],
        Value::Null,
        "healthy seat clears reauth_at"
    );

    // 3. `pdd accounts why --provider codex` (text + --json)
    let why_text = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.why",
        operands: &[],
        options: &BTreeMap::from([(
            "--provider".to_string(),
            AccountsOptionValue::Text("codex".to_string()),
        )]),
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(why_text.exit_code(), 0);
    let wout = why_text.message();
    assert!(
        wout.contains("sign in required (refresh token reused)"),
        "{wout}"
    );
    assert!(
        wout.contains("sign in required (org OAuth not allowed)"),
        "{wout}"
    );
    assert!(
        wout.contains("sign in required (refresh token invalidated)"),
        "{wout}"
    );
    assert!(
        wout.contains(
            "Check for older pdd versions or stock codex logins on machines sharing this seat."
        ),
        "{wout}"
    );
    assert!(!wout.contains("secret_owner_detail"), "{wout}");
    assert!(!wout.contains("SYNTHETIC_FIXTURE"), "{wout}");

    let why_json = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.why",
        operands: &[],
        options: &BTreeMap::from([
            (
                "--provider".to_string(),
                AccountsOptionValue::Text("codex".to_string()),
            ),
            ("--json".to_string(), AccountsOptionValue::Flag(true)),
        ]),
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(why_json.exit_code(), 0);
    let wparsed: Value = serde_json::from_str(why_json.message()).unwrap();
    let waccs = wparsed["accounts"].as_array().unwrap();
    let by_label = |lbl: &str| waccs.iter().find(|a| a["label"] == lbl).unwrap();
    assert_eq!(by_label("maya-ready")["reauth_reason"], Value::Null);
    assert_eq!(by_label("maya-ready")["reauth_at"], Value::Null);
    assert_eq!(
        by_label("maya-work")["reauth_reason"],
        "refresh_token_reused"
    );
    assert_eq!(by_label("maya-work")["reauth_at"], "2026-12-14T10:30:00Z");
    assert_eq!(
        by_label("maya-work")["reasons"][0],
        "sign in required (refresh token reused)"
    );
    assert_eq!(by_label("maya-legacy")["reauth_reason"], Value::Null);
    assert_eq!(by_label("maya-legacy")["reauth_at"], Value::Null);
    assert_eq!(by_label("maya-legacy")["reasons"][0], "sign in required");
    assert_eq!(by_label("team-seat")["reasons"][0], "sign in required");

    // 4. `pdd accounts show` (text + --json) for owned and borrowed seats
    let show_owned = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.show",
        operands: &["maya-work".to_string()],
        options: &BTreeMap::new(),
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(show_owned.exit_code(), 0);
    assert!(
        show_owned
            .message()
            .contains("Re-auth:       refresh token reused (since 2026-12-14 10:30 UTC)"),
        "{}",
        show_owned.message()
    );
    assert!(
        show_owned.message().contains(
            "Hint:          Check for older pdd versions or stock codex logins on machines sharing this seat."
        ),
        "{}",
        show_owned.message()
    );

    let show_borrowed_json = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.show",
        operands: &["team-seat".to_string()],
        options: &BTreeMap::from([("--json".to_string(), AccountsOptionValue::Flag(true))]),
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(show_borrowed_json.exit_code(), 0);
    let sp: Value = serde_json::from_str(show_borrowed_json.message()).unwrap();
    assert!(sp["account"].get("last_refresh_error").is_none());
    assert_eq!(sp["account"]["reauth_reason"], Value::Null);

    // 5. `pdd accounts status` (text + --json)
    let status_text = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.status",
        operands: &[],
        options: &BTreeMap::new(),
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(status_text.exit_code(), 0);
    assert!(
        status_text
            .message()
            .contains("Reason: refresh token reused (since 2026-12-14 10:30 UTC)"),
        "{}",
        status_text.message()
    );
    assert!(
        status_text.message().contains(
            "Hint: Check for older pdd versions or stock codex logins on machines sharing this seat."
        ),
        "{}",
        status_text.message()
    );
    assert!(!status_text.message().contains("secret_owner_detail"));

    let status_json = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.status",
        operands: &[],
        options: &BTreeMap::from([("--json".to_string(), AccountsOptionValue::Flag(true))]),
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(status_json.exit_code(), 0);
    let stp: Value = serde_json::from_str(status_json.message()).unwrap();
    assert_eq!(
        stp["reauth_required"][0]["reauth_reason"],
        "refresh_token_reused"
    );
    assert_eq!(
        stp["reauth_required"][0]["reauth_at"],
        "2026-12-14T10:30:00Z"
    );
    assert!(!status_json.message().contains("secret_owner_detail"));

    // 6. `pdd accounts --verify` (text + --json)
    let verify_text = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts",
        operands: &[],
        options: &BTreeMap::from([("--verify".to_string(), AccountsOptionValue::Flag(true))]),
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(verify_text.exit_code(), 0);
    assert!(
        verify_text
            .message()
            .contains("Provider rejected sign-in (refresh token reused). Sign in again."),
        "{}",
        verify_text.message()
    );
    assert!(
        verify_text.message().contains("maya-legacy: sign in"),
        "{}",
        verify_text.message()
    );
    assert!(
        verify_text
            .message()
            .contains("— Provider rejected sign-in. Sign in again."),
        "{}",
        verify_text.message()
    );

    let verify_json = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts",
        operands: &[],
        options: &BTreeMap::from([
            ("--verify".to_string(), AccountsOptionValue::Flag(true)),
            ("--json".to_string(), AccountsOptionValue::Flag(true)),
        ]),
        cwd: &cwd,
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(verify_json.exit_code(), 0);
    let vp: Value = serde_json::from_str(verify_json.message()).unwrap();
    assert_eq!(vp["accounts"][0]["reauth_reason"], "refresh_token_reused");
    assert_eq!(vp["accounts"][0]["reauth_at"], "2026-12-14T10:30:00Z");
    assert_eq!(vp["accounts"][1]["reauth_reason"], Value::Null);
    assert_eq!(vp["accounts"][1]["reauth_at"], Value::Null);
    // Refused outcome keeps reauth_reason/reauth_at even if raw state was not yet "reauth_required".
    assert_eq!(vp["accounts"][2]["reauth_reason"], "token_revoked");
    assert_eq!(vp["accounts"][2]["reauth_at"], "2026-12-14T11:55:00Z");
}

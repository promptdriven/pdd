use super::{before_checked, seat, write_exec, FakeCloud, TableFixture};
use serde_json::{json, Value};
use std::fs;
use std::path::Path;
use std::sync::{Arc, Mutex};

#[test]
fn cooling_pin_survives_sign_in_and_a_confirmed_renewal_clears_the_mark() {
    let account = Arc::new(Mutex::new(seat(
        "cooling-seat",
        json!({
            "provider": "agy", "state": "cooling", "last_refresh_error": "agy_oauth_invalid_grant",
            "last_refresh_at": "2026-12-12T10:00:00Z", "quota_as_of": "2026-12-12T11:45:00Z"
        }),
    )));
    let served = Arc::clone(&account);
    let fx = TableFixture::with_cloud(FakeCloud::start(move |req, _| {
        assert_eq!(req.path, "/v1/accounts?refresh=true");
        (200, json!({ "accounts": [*served.lock().unwrap()] }))
    }));
    let path = Path::new(&fx.env["PDD_STATE_DIR"]).join("accounts-state.json");
    fs::write(
        &path,
        json!({
            "enrolled": true, "providers": ["agy"],
            "active": { "agy": {
                "account_id": "cooling-seat", "state": "cooling",
                "auto_rotate": false, "pinned_while_cooling": true
            }},
            "reauth": { "cooling-seat": { "marked_at": "2026-12-12T11:30:00Z" } }
        })
        .to_string(),
    )
    .unwrap();
    let saved = || serde_json::from_slice::<Value>(&fs::read(&path).unwrap()).unwrap();

    let rejected = fx.invoke(&["accounts"], &[]);
    assert!(
        rejected.lines().map(before_checked).any(|line| {
            line.trim_start().starts_with("cooling-seat") && line.ends_with("sign in")
        }),
        "{rejected}"
    );
    let while_rejected = saved();
    assert_eq!(while_rejected["active"]["agy"]["state"], "reauth_required");
    assert_eq!(
        while_rejected["active"]["agy"]["pinned_while_cooling"],
        true
    );
    assert!(while_rejected["reauth"].get("cooling-seat").is_some());

    account.lock().unwrap()["last_refresh_error"] = Value::Null;
    let unchanged: Value = serde_json::from_str(&fx.invoke(&["accounts", "--json"], &[])).unwrap();
    assert_eq!(unchanged["accounts"][0]["state"], "reauth_required");
    {
        let mut account = account.lock().unwrap();
        account["last_refresh_at"] = json!("2026-12-12T11:46:00Z");
        account["quota_as_of"] = json!("2026-12-12T11:47:00Z");
    }
    let recovered = fx.invoke(&["accounts"], &[]);
    assert!(
        recovered
            .lines()
            .map(before_checked)
            .any(|line| { line.starts_with("* cooling-seat") && line.ends_with("cooling") }),
        "{recovered}"
    );
    let after_recovery = saved();
    assert_eq!(
        after_recovery["active"]["agy"]["pinned_while_cooling"],
        true
    );
    assert_eq!(after_recovery["active"]["agy"]["state"], "cooling");
    assert!(after_recovery["reauth"].get("cooling-seat").is_none());
    fx.assert_only_refresh_gets(3);
}

#[test]
fn a_saved_rejection_after_replacement_cannot_recreate_the_mark() {
    use std::sync::atomic::{AtomicBool, Ordering};

    let healthy = seat(
        "replace-seat",
        json!({
            "provider": "agy", "state": "cooling",
            "last_refresh_at": "2026-12-12T10:00:00Z", "quota_as_of": "2026-12-12T11:00:00Z"
        }),
    );
    let mut rejected = healthy.clone();
    rejected["last_refresh_error"] = json!("agy_oauth_invalid_grant");
    let held = seat(
        "held-seat",
        json!({
            "provider": "agy", "state": "cooling", "last_refresh_at": "2026-12-12T11:45:00Z"
        }),
    );
    let offline = Arc::new(AtomicBool::new(false));
    let simulate_offline = Arc::clone(&offline);
    let fx = TableFixture::with_cloud(FakeCloud::start(move |req, _| {
        match (req.method.as_str(), req.path.as_str()) {
            ("POST", "/v1/accounts") => {
                (200, json!({ "already_enrolled": true, "account": healthy }))
            }
            ("GET", "/v1/accounts?refresh=true") if simulate_offline.load(Ordering::Relaxed) => {
                (503, json!({"error": "unavailable"}))
            }
            ("GET", "/v1/accounts?refresh=true") => (200, json!({ "accounts": [healthy] })),
            ("GET", "/v1/accounts") => (200, json!({ "accounts": [rejected, held] })),
            _ => (501, json!({})),
        }
    }));
    let path = Path::new(&fx.env["PDD_STATE_DIR"]).join("accounts-state.json");
    fs::write(
        &path,
        json!({
            "enrolled": true, "providers": ["agy"],
            "active": {"agy":{"account_id":"replace-seat", "state":"reauth_required",
                "auto_rotate":false, "pinned_while_cooling":true}},
            "reauth": {
            "replace-seat":{"marked_at":"2026-12-12T11:30:00Z"},
            "held-seat":{"marked_at":"2026-12-12T11:30:00Z"},
            "omitted-seat":{"marked_at":"2026-12-12T11:30:00Z"}
        }
        })
        .to_string(),
    )
    .unwrap();
    let agy = fx.cwd.join("fake-agy");
    write_exec(
        &agy,
        r#"#!/bin/sh
set -e
mkdir -p "$HOME/.gemini/antigravity-cli"
printf '%s' '{"auth_method":"consumer","token":{"access_token":"synthetic-access","refresh_token":"synthetic-refresh","expiry":"2099-01-01T00:00:00Z"}}' > "$HOME/.gemini/antigravity-cli/antigravity-oauth-token"
"#,
    );
    let result = fx.invoke(
        &[
            "accounts",
            "add",
            "--provider",
            "agy",
            "--label",
            "replace-seat",
            "--replace",
        ],
        &[("PDD_AGY_BIN", agy.to_str().unwrap())],
    );
    assert!(result.contains("refreshed credentials"));
    let repaired = fs::read(&path).unwrap();
    let state: Value = serde_json::from_slice(&repaired).unwrap();
    assert!(state["reauth"].get("replace-seat").is_none());

    offline.store(true, Ordering::Relaxed);
    let saved: Value = serde_json::from_str(&fx.invoke(&["accounts", "--json"], &[])).unwrap();
    assert_eq!(saved["list_source"], "saved");
    for account in saved["accounts"].as_array().unwrap() {
        assert_eq!(account["state"], "reauth_required");
    }
    assert_eq!(fs::read(&path).unwrap(), repaired);

    offline.store(false, Ordering::Relaxed);
    let live: Value = serde_json::from_str(&fx.invoke(&["accounts", "--json"], &[])).unwrap();
    assert_eq!(live["list_source"], "live");
    assert_eq!(live["accounts"][0]["state"], "cooling");
    let state: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    assert!(state["reauth"].get("replace-seat").is_none());
}

#[test]
fn status_keeps_a_rejection_recorded_while_the_live_fetch_is_in_flight() {
    use pdd_accounts::cloud::state::mark_local_account_reauth_required;
    use std::sync::mpsc;
    use std::thread;
    use std::time::Duration;

    for omitted in [false, true] {
        let (started, receiving_request) = mpsc::sync_channel(0);
        let (release, pending_reply) = mpsc::sync_channel(0);
        let pending_reply = Mutex::new(pending_reply);
        let fx = TableFixture::with_cloud(FakeCloud::start(move |req, _| {
            assert_eq!(req.path, "/v1/accounts?refresh=true");
            started.send(()).unwrap();
            pending_reply
                .lock()
                .unwrap()
                .recv_timeout(Duration::from_secs(15))
                .unwrap();
            let accounts = if omitted {
                Vec::new()
            } else {
                vec![seat("default-cx", json!({ "state": "ready" }))]
            };
            (200, json!({ "accounts": accounts }))
        }));
        thread::scope(|scope| {
            let status = scope.spawn(|| fx.invoke(&["accounts", "status", "--json"], &[]));
            receiving_request
                .recv_timeout(Duration::from_secs(15))
                .unwrap();
            let observed = pdd_accounts::core::types::now_epoch_ms() - 180_000;
            let marked =
                mark_local_account_reauth_required("default-cx", &fx.env, Some(observed)).unwrap();
            release.send(()).unwrap();
            let status: Value = serde_json::from_str(&status.join().unwrap()).unwrap();
            if !omitted {
                assert_eq!(status["accounts"][0]["state"], "reauth_required");
            }
            assert_eq!(status["reauth_required"][0]["account_id"], "default-cx");
            let saved = pdd_accounts::cloud::state::read_cloud_accounts_state(&fx.env);
            assert_eq!(saved.reauth(), marked.reauth());
        });
    }
}

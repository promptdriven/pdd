use super::{before_checked, iso_re, row, seat, write_exec, FakeCloud, TableFixture};
use serde_json::{json, Value};
use std::fs;
use std::path::{Path, PathBuf};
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
        recovered.lines().map(before_checked).any(|line| {
            line.starts_with("  cooling-seat")
                && line.contains("cooling")
                && line.contains("◆ pinned")
        }),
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
            ("POST", "/v1/accounts/replace-seat/credentials") => {
                (200, json!({ "replaced": true, "account": healthy }))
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
    replace_agy_seat(&fx, "replace-seat");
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

fn replace_agy_seat(fx: &TableFixture, label: &str) {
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
            label,
            "--replace",
        ],
        &[("PDD_AGY_BIN", agy.to_str().unwrap())],
    );
    assert!(result.contains("refreshed credentials"));
}

#[test]
fn a_delayed_live_rejection_cannot_undo_same_id_credential_replacement() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::mpsc;
    use std::thread;
    use std::time::Duration;

    let (started, receiving_request) = mpsc::sync_channel(0);
    let (release, pending_reply) = mpsc::sync_channel(0);
    let pending_reply = Mutex::new(pending_reply);
    let polls = AtomicUsize::new(0);
    let healthy = seat(
        "replace-seat",
        json!({
            "provider":"agy", "last_refresh_at":"2026-12-12T10:00:00Z",
            "quota_as_of":"2026-12-12T11:00:00Z"
        }),
    );
    let mut rejected = healthy.clone();
    rejected["state"] = json!("reauth_required");
    rejected["last_refresh_error"] = json!("agy_oauth_invalid_grant");
    let fx = TableFixture::with_cloud(FakeCloud::start(move |req, _| {
        match (req.method.as_str(), req.path.as_str()) {
            ("GET", "/v1/accounts") => (200, json!({"accounts": [rejected]})),
            ("POST", "/v1/accounts/replace-seat/credentials") => {
                (200, json!({"replaced": true, "account": healthy}))
            }
            ("GET", "/v1/accounts?refresh=true") => match polls.fetch_add(1, Ordering::SeqCst) {
                0 => {
                    started.send(()).unwrap();
                    pending_reply
                        .lock()
                        .unwrap()
                        .recv_timeout(Duration::from_secs(15))
                        .unwrap();
                    (200, json!({"accounts": [rejected]}))
                }
                1 => (200, json!({"accounts": [healthy]})),
                _ => (200, json!({"accounts": [rejected]})),
            },
            _ => (501, json!({})),
        }
    }));
    let path = Path::new(&fx.env["PDD_STATE_DIR"]).join("accounts-state.json");
    fs::write(
        &path,
        json!({
            "enrolled": true, "providers":["agy"],
            "active":{"agy":{"account_id":"replace-seat", "state":"reauth_required"}},
            "reauth":{"replace-seat":{"marked_at":"2026-12-12T11:30:00Z"}}
        })
        .to_string(),
    )
    .unwrap();
    let saved = || serde_json::from_slice::<Value>(&fs::read(&path).unwrap()).unwrap();

    thread::scope(|scope| {
        let status = scope.spawn(|| fx.invoke(&["accounts", "status", "--json"], &[]));
        receiving_request
            .recv_timeout(Duration::from_secs(15))
            .unwrap();
        replace_agy_seat(&fx, "replace-seat");
        let after_replace = saved();
        release.send(()).unwrap();
        assert!(after_replace["reauth"].get("replace-seat").is_none());
        let response: Value = serde_json::from_str(&status.join().unwrap()).unwrap();
        assert_eq!(response["accounts"][0]["state"], "ready");
        assert!(saved()["reauth"].get("replace-seat").is_none());
    });

    let list = || serde_json::from_str::<Value>(&fx.invoke(&["accounts", "--json"], &[])).unwrap();
    assert_eq!(list()["accounts"][0]["state"], "ready");
    assert!(saved()["reauth"].get("replace-seat").is_none());
    // The clearance fences only requests already in flight.
    assert_eq!(list()["accounts"][0]["state"], "reauth_required");
    assert!(saved()["reauth"].get("replace-seat").is_some());
}

#[test]
fn unusable_cloud_baselines_do_not_block_a_confirmed_shared_seat_renewal() {
    use std::sync::atomic::{AtomicBool, Ordering};

    let corrected = Arc::new(AtomicBool::new(false));
    let cloud_corrected = Arc::clone(&corrected);
    let fx = TableFixture::with_cloud(FakeCloud::start(move |req, _| {
        assert_eq!(req.path, "/v1/accounts?refresh=true");
        let accounts = ["future-record", "legacy-future", "no-baseline"].map(|id| {
            let mut account = seat(id, json!({"provider": "agy", "is_owner": false}));
            if cloud_corrected.load(Ordering::Relaxed) {
                account["last_refresh_at"] = json!("2026-12-12T11:35:00Z");
            } else {
                account["last_refresh_error"] = json!("agy_oauth_invalid_grant");
                if id != "no-baseline" {
                    account["last_refresh_at"] = json!("2099-01-01T00:00:00Z");
                }
            }
            account
        });
        (200, json!({"accounts": accounts}))
    }));
    let path = Path::new(&fx.env["PDD_STATE_DIR"]).join("accounts-state.json");
    let marked = json!({"marked_at":"2026-12-12T11:30:00Z"});
    fs::write(&path, json!({
        "enrolled":true, "providers":["agy"],
        "reauth":{"future-record":marked, "no-baseline":marked,
            "legacy-future":{"marked_at":"2026-12-12T11:30:00Z", "last_refresh_at":"2099-01-01T00:00:00Z"}}
    }).to_string()).unwrap();
    let list = || serde_json::from_str::<Value>(&fx.invoke(&["accounts", "--json"], &[])).unwrap();
    let state = || serde_json::from_slice::<Value>(&fs::read(&path).unwrap()).unwrap();
    for account in list()["accounts"].as_array().unwrap() {
        assert_eq!(account["state"], "reauth_required");
    }
    assert!(state()["reauth"]["future-record"]
        .get("last_refresh_at")
        .is_none());
    corrected.store(true, Ordering::Relaxed);
    for account in list()["accounts"].as_array().unwrap() {
        assert_eq!(account["state"], "ready", "{}", account["account_id"]);
    }
    assert!(state().get("reauth").is_none());
}

#[test]
fn accounts_list_shows_check_ages_and_known_sign_in_problems() {
    use pdd_accounts::core::types::{iso_from_epoch_ms, now_epoch_ms};
    let now = now_epoch_ms();
    let ago = |mins: i64| iso_from_epoch_ms(now - mins * 60_000);
    let fx = TableFixture::new(vec![
        seat(
            "maya-agy",
            json!({ "provider": "agy", "state": "cooling", "quota_as_of": ago(20),
            "last_refresh_at": ago(120), "access_token_expires_at": ago(60) }),
        ),
        seat(
            "fresh-agy",
            json!({ "provider": "agy", "quota_as_of": ago(3),
            "last_refresh_at": ago(120), "access_token_expires_at": ago(-60) }),
        ),
        seat(
            "revoked-agy",
            json!({ "provider": "agy", "state": "cooling", "last_refresh_error": "agy_oauth_invalid_grant" }),
        ),
        seat(
            "marked-agy",
            json!({ "provider": "agy", "state": "cooling", "last_refresh_at": ago(120) }),
        ),
        seat(
            "renewed-agy",
            json!({ "provider": "agy", "state": "cooling", "last_refresh_at": ago(15) }),
        ),
        seat(
            "quota-only",
            json!({ "provider": "agy", "state": "cooling", "last_refresh_error": null,
                "last_refresh_at": ago(120), "quota_as_of": ago(3) }),
        ),
        seat("blank-cx", json!({})),
    ]);
    // This machine marked these seats for sign-in 30 minutes ago.
    let state_dir = PathBuf::from(&fx.env["PDD_STATE_DIR"]);
    let mark = json!({ "marked_at": ago(30) });
    fs::write(
        state_dir.join("accounts-state.json"),
        json!({
            "version": 1, "enrolled": true, "providers": ["codex", "claude", "agy"], "active": {},
            "reauth": { "marked-agy": mark, "renewed-agy": mark, "quota-only": mark },
        })
        .to_string(),
    )
    .unwrap();

    let table = fx.invoke(&["accounts"], &[]);
    let table_elapsed_ms = now_epoch_ms().saturating_sub(now);
    let lines: Vec<_> = table.lines().collect();
    assert!(lines[0].starts_with("Cached ("), "{table}");
    assert!(
        lines
            .iter()
            .any(|l| l.starts_with("CODEX") && l.ends_with("  CHECKED")),
        "{table}"
    );
    let full = |label: &str| {
        *lines
            .iter()
            .find(|l| {
                let trimmed = l.trim_start();
                trimmed.starts_with(label)
                    && !trimmed[label.len()..].starts_with(':')
                    && !trimmed[label.len()..].starts_with(" (")
            })
            .unwrap()
    };
    for (label, status, checked) in [
        ("maya-agy", "cooling", "quota 20m old · sign-in 2h old"),
        ("fresh-agy", "ready", "quota 3m · sign-in 2h"),
        ("revoked-agy", "sign in", "quota unknown · sign-in unknown"),
        ("marked-agy", "sign in", "quota unknown · sign-in 2h"),
        ("renewed-agy", "cooling", "quota unknown · sign-in 15m"),
        ("quota-only", "sign in", "quota 3m · sign-in 2h"),
        ("blank-cx", "off", "quota unknown · sign-in unknown"),
    ] {
        if table_elapsed_ms < 60_000 {
            assert!(
                full(label).ends_with(&format!("  {checked}")),
                "{label}:\n{table}"
            );
        }
        assert!(row(&lines, label).ends_with(status), "{label}:\n{table}");
    }
    assert!(!table.contains("stale"));
    assert!(!iso_re().is_match(&table));

    let payload: Value = serde_json::from_str(&fx.invoke(&["accounts", "--json"], &[])).unwrap();
    let elapsed_seconds = now_epoch_ms().saturating_sub(now) / 1000;
    assert_eq!(payload["list_source"], "live");
    let seat_json = |label: &str| {
        payload["accounts"]
            .as_array()
            .unwrap()
            .iter()
            .find(|a| a["label"] == label)
            .unwrap()
            .clone()
    };
    let maya = seat_json("maya-agy");
    assert_eq!(maya["state"], "cooling");
    assert_eq!(maya["quota_checked_at"], json!(ago(20)));
    assert_eq!(maya["signin_verified_at"], json!(ago(120)));
    let age = maya["quota_age_seconds"].as_i64().unwrap();
    assert!((1200..=1200 + elapsed_seconds).contains(&age), "{age}");
    let age = maya["signin_age_seconds"].as_i64().unwrap();
    assert!((7200..=7200 + elapsed_seconds).contains(&age), "{age}");
    assert_eq!(maya["stale"], true);
    assert_eq!(maya["access_token_expires_at"], "[redacted]");
    assert_eq!(seat_json("fresh-agy")["stale"], false);
    assert_eq!(seat_json("revoked-agy")["state"], "reauth_required");
    assert_eq!(seat_json("marked-agy")["state"], "reauth_required");
    assert_eq!(seat_json("renewed-agy")["state"], "cooling");
    assert_eq!(seat_json("quota-only")["state"], "reauth_required");
    let saved: Value =
        serde_json::from_slice(&fs::read(state_dir.join("accounts-state.json")).unwrap()).unwrap();
    assert!(saved["reauth"].get("quota-only").is_some());
    let blank = seat_json("blank-cx");
    for key in [
        "quota_checked_at",
        "quota_age_seconds",
        "signin_verified_at",
        "signin_age_seconds",
    ] {
        assert_eq!(blank[key], Value::Null, "{key}");
    }
    assert_eq!(blank["stale"], false);
    fx.assert_only_refresh_gets(2);
}

#[cfg(unix)]
#[test]
fn accounts_interactive_reauth_pty_e2e_replaces_multiple_seats_and_respects_suppression() {
    use super::{env_map, pdd, run, run_on_pty, tempdir, PtyHandle};
    use std::collections::BTreeMap;
    use std::time::{Duration, Instant};

    let b64url = |bytes: &[u8]| -> String {
        const TABLE: &[u8; 64] =
            b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
        let mut out = String::new();
        for chunk in bytes.chunks(3) {
            let b0 = chunk[0];
            let b1 = chunk.get(1).copied().unwrap_or(0);
            let b2 = chunk.get(2).copied().unwrap_or(0);
            out.push(TABLE[(b0 >> 2) as usize] as char);
            out.push(TABLE[(((b0 & 0x03) << 4) | (b1 >> 4)) as usize] as char);
            if chunk.len() > 1 {
                out.push(TABLE[(((b1 & 0x0f) << 2) | (b2 >> 6)) as usize] as char);
            }
            if chunk.len() > 2 {
                out.push(TABLE[(b2 & 0x3f) as usize] as char);
            }
        }
        out
    };
    let make_jwt = |email: &str| {
        let header = b64url(br#"{"alg":"none"}"#);
        let payload = b64url(format!(r#"{{"email":"{email}"}}"#).as_bytes());
        format!("{header}.{payload}.sig")
    };

    let seats_two_owned = vec![
        json!({
            "account_id": "acc_work",
            "label": "maya-work",
            "provider": "codex",
            "state": "reauth_required",
            "is_owner": true,
            "provider_email": "maya@example.com",
            "reauth_reason": "refresh_token_reused"
        }),
        json!({
            "account_id": "acc_home",
            "label": "maya-home",
            "provider": "codex",
            "state": "reauth_required",
            "is_owner": true,
            "provider_email": "maya-home@example.com"
        }),
    ];

    let replaced_paths: Arc<Mutex<Vec<String>>> = Arc::new(Mutex::new(Vec::new()));
    let replaced_paths_srv = Arc::clone(&replaced_paths);
    let seats_for_srv = Arc::new(Mutex::new(seats_two_owned.clone()));
    let seats_srv = Arc::clone(&seats_for_srv);

    let cloud = FakeCloud::start(move |req, _| {
        if req.method == "GET" && req.path.starts_with("/v1/accounts") {
            let current = seats_srv.lock().unwrap().clone();
            return (200, json!({ "accounts": current, "pending_invites": [] }));
        }
        if req.method == "POST" && req.path.ends_with("/credentials") {
            replaced_paths_srv.lock().unwrap().push(req.path.clone());
            let (acc_id, label, email) = if req.path.contains("acc_work") {
                ("acc_work", "maya-work", "maya@example.com")
            } else {
                ("acc_home", "maya-home", "maya-home@example.com")
            };
            return (
                200,
                json!({
                    "account": {
                        "account_id": acc_id,
                        "label": label,
                        "provider": "codex",
                        "state": "ready",
                        "is_owner": true,
                        "provider_email": email
                    },
                    "replaced": true
                }),
            );
        }
        if req.method == "POST" && req.path == "/v1/accounts/verify" {
            let current = seats_srv.lock().unwrap().clone();
            let verified: Vec<Value> = current
                .into_iter()
                .map(|mut s| {
                    s["verify_status"] = json!("refused");
                    s["verify_error_code"] = json!("codex_invalid_grant");
                    s["stale"] = json!(false);
                    s["quota_checked_at"] = json!("2026-12-14T11:57:00Z");
                    s["signin_verified_at"] = json!("2026-12-14T11:57:00Z");
                    s
                })
                .collect();
            return (200, json!({ "accounts": verified }));
        }
        if req.method == "POST" && req.path == "/v1/accounts/lease" {
            return (200, json!({ "ok": false, "state": "all_cooling" }));
        }
        (404, json!({ "error": "not_found" }))
    });

    let root = tempdir().unwrap();
    let home = root.path().join("home");
    let state = root.path().join("state");
    let cwd = root.path().join("work");
    let bin_dir = root.path().join("bin");
    for d in [&home, &state, &cwd, &bin_dir] {
        fs::create_dir_all(d).unwrap();
    }

    let codex_log = root.path().join("codex.log");
    let clip_log = root.path().join("clipboard.log");
    let jwt_1 = make_jwt("maya@example.com");
    let jwt_2 = make_jwt("maya-home@example.com");
    let count_file = root.path().join("codex-count");

    write_exec(
        &bin_dir.join("codex"),
        &format!(
            r#"#!/bin/sh
set -e
printf '%s\n' "$*" >> "{codex_log}"
if [ "$1" = "login" ]; then
  n=0
  if [ -f "{count_file}" ]; then n=$(cat "{count_file}"); fi
  n=$((n + 1))
  printf '%s' "$n" > "{count_file}"
  if [ "$n" = "1" ]; then jwt="{jwt_1}"; else jwt="{jwt_2}"; fi
  mkdir -p "$CODEX_HOME"
  cat > "$CODEX_HOME/auth.json" <<EOF
{{"tokens":{{"access_token":"tok-access-$n","refresh_token":"tok-refresh-$n","id_token":"$jwt","account_id":"subj-$n"}}}}
EOF
  exit 0
fi
exit 0
"#,
            codex_log = codex_log.display(),
            count_file = count_file.display(),
            jwt_1 = jwt_1,
            jwt_2 = jwt_2,
        ),
    );
    let clip_shim = format!(
        "#!/bin/sh\ncat >> \"{}\"\nprintf '\\n' >> \"{}\"\n",
        clip_log.display(),
        clip_log.display()
    );
    for clip_bin in ["pbcopy", "wl-copy", "xclip", "xsel"] {
        write_exec(&bin_dir.join(clip_bin), &clip_shim);
    }

    let path_env = format!("{}:/usr/bin:/bin", bin_dir.display());
    let base_env = env_map(&[
        ("HOME", home.to_str().unwrap().to_string()),
        ("PATH", path_env),
        ("PDD_STATE_DIR", state.to_str().unwrap().to_string()),
        ("PDD_ACCOUNTS_URL", cloud.origin.clone()),
        ("GH_TOKEN", "gho_fixture_token".to_string()),
        ("PDD_NO_UPDATE_CHECK", "1".to_string()),
        ("NO_COLOR", "1".to_string()),
        ("TZ", "UTC".to_string()),
    ]);

    // 1. Non-TTY, --json, and CI=true on PTY: exact commands, never prompt, never invoke codex.
    let non_tty = run(&["accounts"], &cwd, &base_env);
    assert_eq!(non_tty.code, 0, "stderr: {}", non_tty.stderr);
    assert!(
        non_tty
            .stdout
            .contains("pdd accounts add --provider codex --label maya-work --replace")
            && non_tty
                .stdout
                .contains("pdd accounts add --provider codex --label maya-home --replace")
            && !non_tty.stdout.contains("[y/N]")
            && !non_tty.stdout.contains("select an unambiguous seat"),
        "{}",
        non_tty.stdout
    );
    let json_out = run(&["accounts", "--json"], &cwd, &base_env);
    assert_eq!(json_out.code, 0);
    assert!(!json_out.stdout.contains("[y/N]"));
    let mut ci_env = base_env.clone();
    ci_env.insert("CI".into(), "true".into());
    let ci_pty = run_on_pty(&["accounts"], &cwd, &ci_env);
    assert!(
        ci_pty.contains("pdd accounts add --provider codex --label maya-work --replace")
            && !ci_pty.contains("[y/N]"),
        "{ci_pty}"
    );
    assert!(!codex_log.exists());

    // Helper: run on a real PTY, wait for prompt (if expected), write reply, return (exit_code, output).
    let run_pty_with_reply =
        |reply: Option<&str>, env: &BTreeMap<String, String>| -> (i32, String) {
            let args = vec!["accounts".to_string()];
            let mut pty = PtyHandle::spawn(pdd(), &args, &cwd, env, 50, 200).unwrap();
            let deadline = Instant::now() + Duration::from_secs(20);
            let mut acc = Vec::new();
            let mut sent = reply.is_none();
            loop {
                let chunk = pty.read_available(100).unwrap_or_default();
                acc.extend_from_slice(&chunk);
                if !sent {
                    let text = String::from_utf8_lossy(&acc);
                    if text.contains("[y/N]") {
                        pty.write_all(reply.unwrap().as_bytes()).unwrap();
                        sent = true;
                    }
                }
                if chunk.is_empty() && pty.try_wait().unwrap().is_some() {
                    loop {
                        let rest = pty.read_available(50).unwrap_or_default();
                        if rest.is_empty() {
                            break;
                        }
                        acc.extend_from_slice(&rest);
                    }
                    break;
                }
                assert!(
                    Instant::now() < deadline,
                    "pdd on PTY timed out:\n{}",
                    String::from_utf8_lossy(&acc)
                );
            }
            let code = pty.wait_exit().unwrap();
            (code, String::from_utf8_lossy(&acc).replace("\r\n", "\n"))
        };

    // 2. Interactive PTY decline ("n\n" and Enter "\n"): prompts cleanly, exits 0, zero codex calls.
    for reply in ["n\n", "\n"] {
        let (code, out) = run_pty_with_reply(Some(reply), &base_env);
        assert_eq!(code, 0, "reply={reply:?} out:\n{out}");
        assert!(
            out.contains("Re-sign in 2 seats now (maya-work, maya-home)? [y/N]")
                && out.contains("pdd accounts add --provider codex --label maya-work --replace")
                && out.contains("pdd accounts add --provider codex --label maya-home --replace"),
            "reply={reply:?} out:\n{out}"
        );
        assert!(!codex_log.exists(), "decline must not launch codex");
        assert!(!clip_log.exists(), "decline must not copy clipboard");
    }

    // 3. Interactive PTY accept ("y\n"): replaces Seat 1 then Seat 2, copying each email before login.
    let (code, out) = run_pty_with_reply(Some("y\n"), &base_env);
    assert_eq!(code, 0, "accept out:\n{out}");
    assert!(
        out.contains("[1/2] Re-signing in maya-work (codex)...")
            && out.contains("Replacing maya-work (maya@example.com) — copied email to clipboard.")
            && out.contains("[2/2] Re-signing in maya-home (codex)...")
            && out.contains(
                "Replacing maya-home (maya-home@example.com) — copied email to clipboard."
            ),
        "accept out:\n{out}"
    );
    let paths = replaced_paths.lock().unwrap().clone();
    assert_eq!(
        paths,
        vec![
            "/v1/accounts/acc_work/credentials".to_string(),
            "/v1/accounts/acc_home/credentials".to_string(),
        ]
    );
    let clips = fs::read_to_string(&clip_log).unwrap();
    assert_eq!(
        clips.lines().collect::<Vec<_>>(),
        vec!["maya@example.com", "maya-home@example.com"]
    );
    let codex_calls = fs::read_to_string(&codex_log).unwrap();
    assert_eq!(
        codex_calls
            .lines()
            .filter(|l| l.split_whitespace().next() == Some("login"))
            .count(),
        2,
        "codex calls:\n{codex_calls}"
    );

    // 4. `pdd accounts --verify` on PTY never prompts, whereas `pdd accounts --fresh` DOES prompt.
    let verify_pty = run_on_pty(&["accounts", "--verify"], &cwd, &base_env);
    assert!(
        verify_pty.contains("Live quota and sign-in check") && !verify_pty.contains("[y/N]"),
        "verify must never prompt:\n{verify_pty}"
    );
    let mut fresh_pty = PtyHandle::spawn(
        pdd(),
        &["accounts".to_string(), "--fresh".to_string()],
        &cwd,
        &base_env,
        50,
        200,
    )
    .unwrap();
    let deadline = Instant::now() + Duration::from_secs(20);
    let mut fresh_acc = Vec::new();
    let mut fresh_sent = false;
    loop {
        let chunk = fresh_pty.read_available(100).unwrap_or_default();
        fresh_acc.extend_from_slice(&chunk);
        if !fresh_sent && String::from_utf8_lossy(&fresh_acc).contains("[y/N]") {
            fresh_pty.write_all(b"n\n").unwrap();
            fresh_sent = true;
        }
        if chunk.is_empty() && fresh_pty.try_wait().unwrap().is_some() {
            break;
        }
        assert!(Instant::now() < deadline, "fresh PTY timed out");
    }
    assert_eq!(fresh_pty.wait_exit().unwrap(), 0);
    let fresh_out = String::from_utf8_lossy(&fresh_acc).replace("\r\n", "\n");
    assert!(
        fresh_out.contains("Live quota and sign-in check")
            && fresh_out.contains("Re-sign in 2 seats now (maya-work, maya-home)? [y/N]"),
        "fresh PTY out:\n{fresh_out}"
    );

    // 5. Borrowed-only + ambiguous duplicate-label seats: never emit --replace and never prompt.
    *seats_for_srv.lock().unwrap() = vec![
        json!({
            "account_id": "acc_borrowed",
            "label": "team-seat",
            "provider": "codex",
            "state": "reauth_required",
            "is_owner": false,
            "owner_login": "owner-b"
        }),
        json!({
            "account_id": "acc_dup_1",
            "label": "dup-seat",
            "provider": "codex",
            "state": "reauth_required",
            "is_owner": true
        }),
        json!({
            "account_id": "acc_dup_2",
            "label": "dup-seat",
            "provider": "codex",
            "state": "ready",
            "is_owner": true
        }),
    ];
    let (code, out) = run_pty_with_reply(None, &base_env);
    assert_eq!(code, 0, "ambiguous/borrowed out:\n{out}");
    assert!(
        !out.contains("[y/N]")
            && !out.contains("--replace")
            && out.contains("select an unambiguous seat in pdd accounts status before replacing"),
        "ambiguous/borrowed out:\n{out}"
    );
}

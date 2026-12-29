use super::{run, seat, FakeCloud, TableFixture};
use pdd_accounts::core::types::{iso_from_epoch_ms, now_epoch_ms};
use serde_json::{json, Value};
use std::fs;
use std::path::Path;

fn verification_seat(
    label: &str,
    state: &str,
    status: &str,
    code: Option<&str>,
    checked_at: &str,
) -> Value {
    seat(
        label,
        json!({
            "provider": "agy",
            "state": state,
            "verify_status": status,
            "verify_error_code": code,
            "verify_error_message": null,
            "quota_checked_at": checked_at,
            "signin_verified_at": checked_at,
            "stale": false,
        }),
    )
}

fn fixture(status: u16, payload: Value) -> TableFixture {
    TableFixture::with_cloud(FakeCloud::start(move |_, _| (status, payload.clone())))
}

fn assert_verify_posts(fx: &TableFixture, count: usize) {
    let requests = fx.cloud.requests();
    assert_eq!(requests.len(), count, "{requests:?}");
    for request in requests {
        assert_eq!(request.method, "POST");
        assert_eq!(request.path, "/v1/accounts/verify");
        assert_eq!(request.body, json!({}));
    }
}

#[test]
fn explicit_verification_prints_each_outcome_without_writing_local_state() {
    let checked = iso_from_epoch_ms(now_epoch_ms() - 125_000);
    let fresh = verification_seat("maya-agy", "ready", "verified", None, &checked);
    let mut slow = verification_seat(
        "slow-agy",
        "ready",
        "unverifiable",
        Some("verification_unavailable"),
        &checked,
    );
    slow["stale"] = json!(true);
    let old = verification_seat(
        "old-agy",
        "reauth_required",
        "refused",
        Some("agy_oauth_invalid_grant"),
        &checked,
    );
    let fx = fixture(200, json!({"accounts": [fresh, slow, old]}));
    let state_dir = Path::new(&fx.env["PDD_STATE_DIR"]);
    let state_path = state_dir.join("accounts-state.json");
    let state = br#"{"active": {}, "reauth": {"maya-agy": {"marked_at": "2026-12-14T12:01:00Z"}}}"#;
    fs::write(&state_path, state).unwrap();

    let out = run(&["accounts", "--verify"], &fx.cwd, &fx.env);
    assert_eq!(out.code, 0, "{}", out.stderr);
    assert!(out.stderr.is_empty(), "{}", out.stderr);
    let lines: Vec<_> = out.stdout.lines().collect();
    assert_eq!(lines[0], "Live quota and sign-in check");
    assert!(lines[1].starts_with("agy maya-agy: verified"), "{lines:?}");
    assert!(
        lines[2].contains("slow-agy: unverifiable · quota 2m") && lines[2].contains("cached quota"),
        "{lines:?}"
    );
    assert!(lines[3].contains("old-agy: sign in"), "{lines:?}");
    assert_eq!(fs::read(state_path).unwrap(), state);
    assert!(!state_dir.join("pdd-auto-switch-cleanup.version").exists());
    assert_verify_posts(&fx, 1);
}

#[test]
fn verify_json_preserves_each_seats_independent_evidence_and_diagnostic() {
    let checked = "2026-12-14T11:57:00Z";
    let mut slow = verification_seat(
        "slow-agy",
        "ready",
        "unverifiable",
        Some("verification_unavailable"),
        checked,
    );
    slow["stale"] = json!(true);
    slow["signin_verified_at"] = Value::Null;
    slow["last_refresh_at"] = json!("2026-12-14T11:58:00Z");
    slow["verify_error_message"] = json!("Untrusted response diagnostic");
    slow["is_owner"] = json!(false);
    slow["provider_email"] = json!("shared@example.test");
    let verified = verification_seat("maya-agy", "ready", "verified", None, checked);
    let rejected = verification_seat(
        "old-agy",
        "reauth_required",
        "refused",
        Some("agy_oauth_invalid_grant"),
        checked,
    );
    let cooling = verification_seat(
        "cool-agy",
        "cooling",
        "cooldown",
        Some("quota_cooldown"),
        checked,
    );
    let fx = fixture(
        200,
        json!({"accounts": [slow, verified, rejected, cooling]}),
    );

    let out = run(
        &["accounts", "list", "--verify", "--json"],
        &fx.cwd,
        &fx.env,
    );
    assert_eq!(out.code, 0, "{}", out.stderr);
    assert!(out.stderr.is_empty(), "{}", out.stderr);
    let reply: Value = serde_json::from_str(&out.stdout).unwrap();
    let accounts = reply["accounts"].as_array().unwrap();
    assert_eq!(accounts.len(), 4);
    let slow = &accounts[0];
    assert_eq!(slow["label"], "slow-agy");
    assert_eq!(slow["verify_status"], "unverifiable");
    assert_eq!(slow["verify_error_code"], "verification_unavailable");
    assert_eq!(
        slow["verify_error_message"],
        "Could not complete the live check."
    );
    assert_eq!(slow["state"], "ready");
    assert_eq!(slow["quota_checked_at"], "2026-12-14T11:57:00.000Z");
    assert_eq!(slow["stale"], true);
    for field in ["signin_verified_at", "signin_age_seconds", "provider_email"] {
        assert_eq!(slow.get(field), Some(&Value::Null), "{field}");
    }
    assert_eq!(accounts[1]["verify_status"], "verified");
    assert_eq!(accounts[1]["stale"], false);
    assert_eq!(accounts[1].get("verify_error_message"), Some(&Value::Null));
    assert_eq!(accounts[2]["verify_status"], "refused");
    assert_eq!(accounts[2]["verify_error_code"], "agy_oauth_invalid_grant");
    assert_eq!(accounts[2]["state"], "reauth_required");
    assert_eq!(accounts[3]["verify_status"], "cooldown");
    assert_eq!(accounts[3]["verify_error_code"], "quota_cooldown");
    assert_verify_posts(&fx, 1);
}

#[test]
fn failure_and_malformed_successes_exit_with_empty_stdout_and_no_fallback() {
    let mut malformed_owner = verification_seat(
        "unknown-owner",
        "ready",
        "verified",
        None,
        "2026-12-14T11:57:00Z",
    );
    malformed_owner["is_owner"] = Value::Null;
    malformed_owner["provider_email"] = json!("owner@example.test");
    for (status, payload) in [
        (503, json!({"detail": "failure"})),
        (200, json!({"accounts": [{}]})),
        (200, json!({"accounts": [malformed_owner]})),
        (201, json!({"accounts": []})),
    ] {
        let fx = fixture(status, payload);
        let out = run(&["accounts", "--verify", "--json"], &fx.cwd, &fx.env);
        assert_eq!(out.code, 1);
        assert!(out.stdout.is_empty(), "{}", out.stdout);
        assert_eq!(out.stderr, "Could not verify Cloud accounts.\n");
        assert_verify_posts(&fx, 1);
    }
    let fx = fixture(
        401,
        json!({"detail": "untrusted authentication failure -----BEGIN PRIVATE KEY-----"}),
    );
    let out = run(&["accounts", "--verify"], &fx.cwd, &fx.env);
    assert_eq!(out.code, 1);
    assert!(out.stdout.is_empty(), "{}", out.stdout);
    assert!(out.stderr.starts_with("Could not verify Cloud accounts.\n"));
    assert!(out
        .stderr
        .contains("Token from GH_TOKEN was rejected (401)."));
    assert!(!out.stderr.contains("untrusted"), "{}", out.stderr);
    assert_verify_posts(&fx, 1);
}

#[test]
fn verification_does_not_follow_a_redirect_that_would_replay_the_post() {
    let cloud = FakeCloud::start_with_headers(|req, origin| {
        if req.path == "/v1/accounts/verify" {
            (307, json!({}), format!("Location: {origin}/redirected\r\n"))
        } else {
            (200, json!({"accounts": []}), String::new())
        }
    });
    let fx = TableFixture::with_cloud(cloud);
    let out = run(&["accounts", "--verify"], &fx.cwd, &fx.env);
    assert_eq!(out.code, 1);
    assert!(out.stdout.is_empty(), "{}", out.stdout);
    assert_eq!(out.stderr, "Could not verify Cloud accounts.\n");
    assert_verify_posts(&fx, 1);
}

#[test]
fn empty_results_and_focused_help_are_supported_only_for_list_forms() {
    let fx = fixture(200, json!({"accounts": []}));
    assert_eq!(
        fx.invoke(&["accounts", "list", "--verify"], &[]),
        "Live quota and sign-in check\nNo enrolled seats to verify.\n"
    );
    assert_eq!(
        serde_json::from_str::<Value>(&fx.invoke(&["accounts", "--verify", "--json"], &[]))
            .unwrap(),
        json!({"accounts": []})
    );
    let top_help = fx.invoke(&["accounts", "--help"], &[]);
    assert!(top_help.contains("--fresh"), "{top_help}");
    let list_help = fx.invoke(&["accounts", "list", "--help"], &[]);
    assert!(
        list_help.contains("--fresh")
            && list_help.contains("--verify")
            && list_help.contains("live quota and sign-in"),
        "{list_help}"
    );
    let out = run(&["accounts", "status", "--verify"], &fx.cwd, &fx.env);
    assert_eq!(out.code, 2);
    assert_verify_posts(&fx, 2);
}

#[test]
fn ordinary_list_and_detail_prefer_cloud_evidence_to_legacy_times() {
    let seat = seat(
        "older-agy",
        json!({
            "provider": "agy",
            "quota_as_of": "2026-12-14T11:59:00Z",
            "last_refresh_at": "2026-12-14T11:58:00Z",
            "quota_checked_at": "2026-12-14T11:57:00Z",
            "signin_verified_at": null,
        }),
    );
    let fx = TableFixture::with_cloud(FakeCloud::start(move |req, _| {
        if req.path == "/v1/accounts/older-agy" {
            (200, json!({"account": seat}))
        } else {
            (200, json!({"accounts": [seat]}))
        }
    }));
    let list: Value = serde_json::from_str(&fx.invoke(&["accounts", "--json"], &[])).unwrap();
    let detail: Value =
        serde_json::from_str(&fx.invoke(&["accounts", "show", "older-agy", "--json"], &[]))
            .unwrap();
    for account in [&list["accounts"][0], &detail["account"]] {
        assert_eq!(account["quota_checked_at"], "2026-12-14T11:57:00.000Z");
        assert_eq!(account.get("signin_verified_at"), Some(&Value::Null));
        assert_eq!(account.get("signin_age_seconds"), Some(&Value::Null));
    }
}

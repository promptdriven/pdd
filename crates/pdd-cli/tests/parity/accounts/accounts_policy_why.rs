use super::*;

#[test]
fn accounts_policy_why_and_use_pin_help_and_dispatch() {
    let fx = TableFixture::new(vec![]);
    let help = run(&["accounts", "--help"], &fx.cwd, &fx.env);
    assert_eq!(help.code, 0);
    assert!(
        help.stdout.contains("pdd accounts policy"),
        "{}",
        help.stdout
    );
    assert!(help.stdout.contains("pdd accounts why"), "{}", help.stdout);
    assert!(help.stdout.contains("--pin"), "{}", help.stdout);

    let policy_help = run(&["accounts", "policy", "--help"], &fx.cwd, &fx.env);
    assert_eq!(policy_help.code, 0);
    assert!(policy_help.stdout.contains("--extra-credits"));
    assert!(policy_help.stdout.contains("--shared-extra-credits"));
    assert!(policy_help.stdout.contains("--reset-credits"));
    assert!(policy_help.stdout.contains("--free-credits-until"));
    assert!(policy_help.stdout.contains("--provider"));
    assert!(policy_help.stdout.contains("--all"));
    assert!(policy_help.stdout.contains("--json"));
    assert!(!policy_help.stdout.contains("--daily-cap"));
    assert!(!policy_help.stdout.contains("--balance-floor"));

    let why_help = run(&["accounts", "why", "--help"], &fx.cwd, &fx.env);
    assert_eq!(why_help.code, 0);
    assert!(why_help.stdout.contains("pdd accounts why"));

    let cloud = FakeCloud::start(|req, _| {
        if req.method == "GET" && req.path.starts_with("/v1/accounts") {
            (
                200,
                json!({
                    "accounts": [{
                        "account_id": "cx-1",
                        "label": "cx-1",
                        "provider": "codex",
                        "state": "ready",
                        "is_owner": true,
                        "five_hour_used_percent": 15,
                        "weekly_used_percent": 30,
                        "funding_mode": "paid_eligible",
                        "reset_credits_mode": "auto",
                        "rotation_advisory": {
                            "badge": "READY",
                            "drain_first": false,
                            "safe_to_reset": false
                        }
                    }]
                }),
            )
        } else if req.method == "PATCH" && req.path == "/v1/accounts/cx-1/policy" {
            let mut echoed = req.body.clone();
            if let Some(paid) = echoed
                .get_mut("paid_credits_policy")
                .and_then(Value::as_object_mut)
            {
                paid.insert("max_daily_spend_delta".to_string(), json!(10));
                paid.insert("min_balance_floor".to_string(), json!(5));
                paid.insert(
                    "nested_legacy".to_string(),
                    json!([{"max_daily_spend_delta": 9, "min_balance_floor": 2}]),
                );
            }
            (
                200,
                json!({
                    "account_id": "cx-1",
                    "policy": echoed
                }),
            )
        } else {
            (404, json!({ "error": "not_found" }))
        }
    });
    let mut env = fx.env.clone();
    env.insert("PDD_CLOUD_URL".into(), cloud.origin.clone());

    let why_out = run(&["accounts", "why", "--provider", "codex"], &fx.cwd, &env);
    assert_eq!(why_out.code, 0, "stderr={}", why_out.stderr);
    assert!(
        why_out.stdout.contains("Codex rotation order:"),
        "{}",
        why_out.stdout
    );
    assert!(why_out.stdout.contains("cx-1"), "{}", why_out.stdout);

    let pol_out = run(
        &[
            "accounts",
            "policy",
            "cx-1",
            "--extra-credits",
            "on",
            "--shared-extra-credits",
            "on",
            "--reset-credits",
            "expiring",
            "--json",
        ],
        &fx.cwd,
        &env,
    );
    assert_eq!(pol_out.code, 0, "stderr={}", pol_out.stderr);
    let parsed: Value = serde_json::from_str(&pol_out.stdout).expect("json");
    // The mock echoes the request body: credit fields are nested, the mode is top level.
    assert_eq!(parsed["policy"]["paid_credits_policy"]["enabled"], true);
    assert_eq!(
        parsed["policy"]["paid_credits_policy"]["allow_shared_overage"],
        true
    );
    assert_eq!(parsed["policy"]["reset_credits_mode"], "expiring_only");
    assert!(parsed["policy"]["paid_credits_policy"]
        .get("max_daily_spend_delta")
        .is_none());
    assert!(parsed["policy"]["paid_credits_policy"]
        .get("min_balance_floor")
        .is_none());
    assert!(!pol_out.stdout.contains("max_daily_spend_delta"));
    assert!(!pol_out.stdout.contains("min_balance_floor"));

    for removed_flag in ["--daily-cap", "--balance-floor"] {
        let rej = run(
            &["accounts", "policy", "cx-1", removed_flag, "5"],
            &fx.cwd,
            &env,
        );
        assert_eq!(
            rej.code, 2,
            "expected exit 2 for {removed_flag}, stderr={}",
            rej.stderr
        );
        assert!(
            rej.stderr.contains(removed_flag),
            "expected {removed_flag} in stderr: {}",
            rej.stderr
        );
    }
}

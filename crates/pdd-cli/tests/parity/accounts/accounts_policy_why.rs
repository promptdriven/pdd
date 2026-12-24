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
    assert!(policy_help.stdout.contains("--reset-credits"));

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
            (
                200,
                json!({
                    "account_id": "cx-1",
                    "policy": req.body.clone()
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
            "--reset-credits",
            "expiring",
            "--daily-cap",
            "20",
            "--json",
        ],
        &fx.cwd,
        &env,
    );
    assert_eq!(pol_out.code, 0, "stderr={}", pol_out.stderr);
    let parsed: Value = serde_json::from_str(&pol_out.stdout).expect("json");
    // The mock echoes the request body: credit fields are nested, the mode is top level.
    assert_eq!(parsed["policy"]["paid_credits_policy"]["enabled"], true);
    assert_eq!(parsed["policy"]["reset_credits_mode"], "expiring_only");
    assert_eq!(
        parsed["policy"]["paid_credits_policy"]["max_daily_spend_delta"],
        20
    );
}

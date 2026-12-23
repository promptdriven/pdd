//! Real-binary E2E parity tests for Claude `pdd accounts reset`, `pdd accounts`,
//! `pdd accounts policy --reset-credits expiring_only`, and `pdd accounts why`.

use super::{run, FakeCloud, TableFixture};
use serde_json::{json, Value};

#[test]
fn claude_reset_list_policy_why_and_agy_rejection_through_real_binary() {
    let fx = TableFixture::new(vec![]);

    let help = run(&["accounts", "reset", "--help"], &fx.cwd, &fx.env);
    assert_eq!(help.code, 0, "stderr={}", help.stderr);
    assert!(
        help.stdout.contains("Codex or Claude"),
        "help={}",
        help.stdout
    );
    assert!(help.stdout.contains("--reset-type"), "help={}", help.stdout);

    let cloud = FakeCloud::start(|req, _| {
        if req.method == "GET" && req.path.starts_with("/v1/accounts") {
            return (
                200,
                json!({
                    "accounts": [
                        {
                            "account_id": "acc_claude_2612",
                            "label": "claude-max",
                            "provider": "claude",
                            "plan": "max",
                            "state": "cooling",
                            "is_owner": true,
                            "five_hour_used_percent": 100,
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
                                        "clears": ["five_hour", "seven_day"]
                                    }
                                ]
                            },
                            "rotation_advisory": {
                                "badge": "RESET_NOW",
                                "safe_to_reset": true,
                                "safe_to_reset_reason": "weekly_exhausted_long_wait",
                                "safe_to_reset_type": "general"
                            }
                        },
                        {
                            "account_id": "acc_codex_1",
                            "label": "codex-work",
                            "provider": "codex",
                            "state": "cooling",
                            "is_owner": true
                        },
                        {
                            "account_id": "acc_agy_1",
                            "label": "agy-work",
                            "provider": "agy",
                            "state": "ready",
                            "is_owner": true
                        }
                    ],
                    "pending_invites": []
                }),
            );
        }
        if req.method == "POST" && req.path == "/v1/accounts/acc_claude_2612/reset" {
            let dry = req
                .body
                .get("dry_run")
                .and_then(Value::as_bool)
                .unwrap_or(false);
            if dry {
                return (
                    200,
                    json!({
                        "dry_run": true,
                        "provider": "claude",
                        "reset_type": req.body.get("reset_type").cloned().unwrap_or(Value::Null),
                        "programmatic_redemption_enabled": true,
                        "available_count": 1,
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
            return (
                200,
                json!({
                    "reset": true,
                    "outcome": "reset",
                    "provider": "claude",
                    "reset_type": req.body.get("reset_type").cloned().unwrap_or(json!("general")),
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
            );
        }
        if req.method == "PATCH" && req.path == "/v1/accounts/acc_claude_2612/policy" {
            let mode = req
                .body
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
    let mut env = fx.env.clone();
    env.insert("PDD_CLOUD_URL".into(), cloud.origin.clone());
    env.insert("TZ".into(), "UTC".into());

    // 1. `pdd accounts` shows Claude seat with `1` RC and expiry
    let list = run(&["accounts"], &fx.cwd, &env);
    assert_eq!(list.code, 0, "stderr={}", list.stderr);
    assert!(list.stdout.contains("claude-max"), "{}", list.stdout);
    assert!(list.stdout.contains("RC EXPIRES"), "{}", list.stdout);
    assert!(list.stdout.contains("12/31"), "{}", list.stdout);

    // 2. `pdd accounts reset claude-max --dry-run` (human + --json)
    let dry = run(
        &["accounts", "reset", "claude-max", "--dry-run"],
        &fx.cwd,
        &env,
    );
    assert_eq!(dry.code, 0, "stderr={}", dry.stderr);
    assert!(
        dry.stdout
            .contains("1 reset credit available, earliest expires 2026-12-31T23:59:59Z; next selected: Full limit reset [general] (full-reset-2612)."),
        "stdout={}",
        dry.stdout
    );

    let dry_json = run(
        &["accounts", "reset", "claude-max", "--dry-run", "--json"],
        &fx.cwd,
        &env,
    );
    assert_eq!(dry_json.code, 0, "stderr={}", dry_json.stderr);
    let parsed_dry: Value = serde_json::from_str(&dry_json.stdout).expect("dry json");
    assert_eq!(parsed_dry["available_count"], 1);
    assert_eq!(parsed_dry["selected_credit"]["id"], "full-reset-2612");
    assert_eq!(parsed_dry["by_type"]["general"]["available_count"], 1);

    // 3. `pdd accounts reset claude-max --reset-type general --yes`
    let reset_yes = run(
        &[
            "accounts",
            "reset",
            "claude-max",
            "--reset-type",
            "general",
            "--yes",
        ],
        &fx.cwd,
        &env,
    );
    assert_eq!(reset_yes.code, 0, "stderr={}", reset_yes.stderr);
    assert!(
        reset_yes
            .stdout
            .contains("Reset usage limits for \"claude-max\""),
        "stdout={}",
        reset_yes.stdout
    );
    assert!(
        reset_yes.stdout.contains("0 reset credits remaining"),
        "stdout={}",
        reset_yes.stdout
    );

    // 4. `pdd accounts reset agy-work --yes` rejected with exit 2
    let agy = run(&["accounts", "reset", "agy-work", "--yes"], &fx.cwd, &env);
    assert_eq!(agy.code, 2, "stdout={} stderr={}", agy.stdout, agy.stderr);
    assert!(
        agy.stderr
            .contains("Usage limit resets are only supported for Codex and Claude accounts"),
        "stderr={}",
        agy.stderr
    );

    // 5. `pdd accounts reset codex-work --reset-type general --yes` rejected with exit 2
    let codex_rt = run(
        &[
            "accounts",
            "reset",
            "codex-work",
            "--reset-type",
            "general",
            "--yes",
        ],
        &fx.cwd,
        &env,
    );
    assert_eq!(codex_rt.code, 2);
    assert!(
        codex_rt
            .stderr
            .contains("--reset-type is only supported for Claude accounts."),
        "stderr={}",
        codex_rt.stderr
    );

    // 6. `pdd accounts policy claude-max --reset-credits expiring_only` succeeds end-to-end
    let pol = run(
        &[
            "accounts",
            "policy",
            "claude-max",
            "--reset-credits",
            "expiring_only",
        ],
        &fx.cwd,
        &env,
    );
    assert_eq!(pol.code, 0, "stderr={}", pol.stderr);
    assert!(
        pol.stdout.contains("expiring_only"),
        "stdout={}",
        pol.stdout
    );

    // 7. `pdd accounts why --provider claude --json` includes safe_to_reset_type
    let why = run(
        &["accounts", "why", "--provider", "claude", "--json"],
        &fx.cwd,
        &env,
    );
    assert_eq!(why.code, 0, "stderr={}", why.stderr);
    let parsed_why: Value = serde_json::from_str(&why.stdout).expect("why json");
    assert_eq!(parsed_why["accounts"][0]["safe_to_reset_type"], "general");
}

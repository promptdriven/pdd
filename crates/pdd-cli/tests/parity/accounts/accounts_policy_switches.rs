//! `pdd accounts policy --all` and `--free-credits-until` through the real program.

use super::{run, FakeCloud, TableFixture};
use serde_json::{json, Value};

#[test]
fn accounts_policy_sets_every_owned_codex_seat_and_the_free_credits_end() {
    let fx = TableFixture::new(vec![]);
    let help = run(&["accounts", "policy", "--help"], &fx.cwd, &fx.env);
    assert!(help.stdout.contains("--all"), "{}", help.stdout);
    assert!(
        help.stdout.contains("--free-credits-until"),
        "{}",
        help.stdout
    );

    let cloud = FakeCloud::start(|req, _| {
        if req.method == "GET" && req.path.starts_with("/v1/accounts") {
            return (
                200,
                json!({ "accounts": [
                    { "account_id": "cx-1", "label": "cx-1", "provider": "codex", "is_owner": true },
                    { "account_id": "cx-2", "label": "cx-2", "provider": "codex", "is_owner": false,
                        "owner_login": "owner-b" }
                ] }),
            );
        }
        if req.method == "PATCH" && req.path == "/v1/accounts/cx-1/policy" {
            let mut account = json!({ "account_id": "cx-1", "provider": "codex" });
            for (key, value) in req.body.as_object().into_iter().flatten() {
                account[key] = value.clone();
            }
            return (200, json!({ "account": account }));
        }
        (404, json!({ "error": "not_found" }))
    });
    let mut env = fx.env.clone();
    env.insert("PDD_CLOUD_URL".into(), cloud.origin.clone());

    let all = run(
        &["accounts", "policy", "--all", "--reset-credits", "auto"],
        &fx.cwd,
        &env,
    );
    assert_eq!(all.code, 0, "stderr={}", all.stderr);
    assert_eq!(
        all.stdout,
        "\"cx-1\": reset credits mode auto\n\"cx-2\": skipped, owned by owner-b\n\
         Set 1 of 1 owned Codex accounts to auto. Skipped 1 shared account.\n"
    );

    let until = run(
        &[
            "accounts",
            "policy",
            "cx-1",
            "--free-credits-until",
            "2099-01-02",
        ],
        &fx.cwd,
        &env,
    );
    assert_eq!(until.code, 0, "stderr={}", until.stderr);
    assert!(
        until.stdout.contains("Free credits end:      ")
            && until.stdout.contains("2099 at ")
            && until.stdout.contains("left)"),
        "{}",
        until.stdout
    );

    let neither = run(&["accounts", "policy"], &fx.cwd, &env);
    assert_eq!(neither.code, 2);
    assert!(
        neither.stderr.contains("Specify either LABEL or --all"),
        "{}",
        neither.stderr
    );
}

#[test]
fn accounts_policy_all_json_report_goes_to_stdout_even_when_a_seat_failed() {
    let fx = TableFixture::new(vec![]);
    let cloud = FakeCloud::start(|req, _| {
        if req.method == "GET" && req.path.starts_with("/v1/accounts") {
            return (
                200,
                json!({ "accounts": [
                    { "account_id": "cx-1", "label": "cx-1", "provider": "codex", "is_owner": true }
                ] }),
            );
        }
        (500, json!({ "error": "internal_error" }))
    });
    let mut env = fx.env.clone();
    env.insert("PDD_CLOUD_URL".into(), cloud.origin.clone());
    let all = ["accounts", "policy", "--all", "--reset-credits", "auto"];

    let mut as_json = all.to_vec();
    as_json.push("--json");
    let out = run(&as_json, &fx.cwd, &env);
    assert_eq!(out.code, 1);
    let report: Value = serde_json::from_str(&out.stdout).expect("a JSON report on stdout");
    assert_eq!(report["failed"], 1);
    assert_eq!(report["accounts"][0]["result"], "failed");
    assert_eq!(out.stderr, "");

    let out = run(&all, &fx.cwd, &env);
    assert_eq!(out.code, 1);
    assert_eq!(out.stdout, "");
    assert!(out.stderr.contains("1 failed."), "{}", out.stderr);
}

#[test]
fn accounts_policy_help_explains_the_modes_and_the_times() {
    let fx = TableFixture::new(vec![]);
    let help = run(&["accounts", "policy", "--help"], &fx.cwd, &fx.env).stdout;
    for text in [
        "  manual    PDD never uses one by itself.",
        "  expiring  PDD Cloud may use one shortly before it expires.",
        "  auto      PDD Cloud may also use one when a seat has no weekly quota left (default).",
        "A month is 30 days. A date means 00:00 UTC at the start of that day.",
        "A time without a zone is UTC",
    ] {
        assert!(help.contains(text), "missing {text:?} in:\n{help}");
    }
}

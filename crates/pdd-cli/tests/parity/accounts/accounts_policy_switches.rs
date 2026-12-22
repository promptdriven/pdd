//! `pdd accounts policy --all` and `--free-credits-until` through the real program.

use super::{run, FakeCloud, TableFixture};
use serde_json::json;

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
        until
            .stdout
            .contains("Free credits end:      2099-01-02 00:00 UTC"),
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

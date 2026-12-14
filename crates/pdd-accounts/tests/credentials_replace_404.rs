//! Credentials replacement and legacy fallback against the loopback Cloud.

#[path = "support/js_accounts_fixture.rs"]
pub mod js_accounts_fixture;

use js_accounts_fixture::{claude_seat, write_json, FakeCloud, Sandbox};
use pdd_accounts::cloud::state::{mark_local_account_reauth_required, read_cloud_accounts_state};
use pdd_accounts::wrappers::claude::shared_claude_runtime_dir;
use serde_json::json;

#[test]
fn claude_credential_replacement_and_route_only_legacy_fallback() {
    let oauth = "sk-ant-oat01-syntheticFixtureToken4151";
    for (status, body, fallback) in [
        (200, json!(null), false),
        (405, json!({"detail":"Method Not Allowed"}), true),
        (404, json!({"detail":"Not Found"}), true),
        (404, json!("404 Not Found"), true),
        (404, json!("Not Found"), true),
        (
            404,
            json!({
                "detail": {"error": "not_found", "message": "Not Found"},
                "error": {"code": "not_found", "message": "Not Found"},
                "code": "not_found",
                "message": "Not Found",
            }),
            true,
        ),
        (
            404,
            json!({"detail":{"code":"account_not_found","message":"Not Found"}}),
            false,
        ),
        (
            404,
            json!({"code":"not_found", "message":"Account acc_1 was not found"}),
            false,
        ),
        (404, json!({"code":"not_found"}), false),
        (404, json!({"code":"not_found", "message":""}), false),
        (404, json!({"code":"route_not_found"}), true),
        (
            404,
            json!({"code":"endpoint_not_found", "detail":"Endpoint not found"}),
            true,
        ),
        (
            404,
            json!({
                "detail": "Not Found",
                "code": "not_found",
                "message": "Not Found",
                "error": [{"code":"account_not_found", "message":"Account not found"}],
            }),
            false,
        ),
        (
            404,
            json!({
                "detail": "Not Found",
                "code": "not_found",
                "message": "Not Found",
                "error": {
                    "code": "not_found",
                    "message": "Not Found",
                    "detail": {"code":"account_not_found", "message":"Account not found"},
                },
            }),
            false,
        ),
        (
            404,
            json!({"detail":"Not Found", "code":"not_found", "message":"Not Found"}),
            false,
        ),
        (
            404,
            json!({"code":"route_not_found", "detail":"Not Found", "error":{}}),
            false,
        ),
        (
            404,
            json!({
                "detail": {"error": "not_found", "message": "Not Found"},
                "error": {"code": "not_found", "message": "Account \"acc_1\" was not found."},
            }),
            false,
        ),
        (
            404,
            json!({
                "detail": {"code": "not_found", "message": "Not Found"},
                "code": "account_not_found",
                "message": "Not Found",
            }),
            false,
        ),
        (
            404,
            json!({"detail":"Not Found", "message":"Account not found"}),
            false,
        ),
        (404, json!({"detail":"Account not found"}), false),
        (404, json!("Account not found"), false),
        (400, json!({"detail":"Invalid replacement"}), false),
        (403, json!({"detail":"Replacement forbidden"}), false),
        (409, json!({"detail":"Replacement conflict"}), false),
    ] {
        let mut seat = claude_seat("fixture-a");
        seat["org_shares"] = json!(["fixture-existing-org"]);
        let cloud = FakeCloud::start(vec![seat]);
        let sb = Sandbox::new(&cloud);
        if status != 200 {
            cloud.state.lock().unwrap().replacement_error = Some((status, body));
        }
        mark_local_account_reauth_required("fixture-a", &sb.env, None).unwrap();
        let cache = shared_claude_runtime_dir(&sb.env, None).join("v2/lease.json");
        write_json(&cache, &json!({"lease_id":"fixture-stale"}));
        let (code, msg) = sb.cli_tty(
            "accounts.add",
            &[],
            &[
                ("--provider", "claude"),
                ("--label", "fixture-a"),
                ("--replace", ""),
                ("--with", "fixture-org/fixture-team"),
            ],
            false,
            Some(oauth),
        );
        let mutations: Vec<_> = cloud
            .requests()
            .into_iter()
            .filter(|req| {
                req.method == "DELETE"
                    || req.path == "/v1/accounts" && req.method == "POST"
                    || req.path.ends_with("/credentials")
                    || req.path.ends_with("/share")
            })
            .collect();
        assert_eq!(mutations[0].path, "/v1/accounts/fixture-a/credentials");
        assert_eq!(mutations[0].body["provider"], "claude");
        assert!(mutations[0].body["plan"].is_string());
        assert_eq!(mutations[0].body["bundle"]["oauth_token"], oauth);
        assert!(mutations[0].body.get("label").is_none());
        if status == 200 {
            assert_eq!(code, 0, "{msg}");
            assert_eq!(cloud.accounts()[0]["account_id"], "fixture-a");
            assert_eq!(
                cloud.accounts()[0]["org_shares"],
                json!(["fixture-existing-org"])
            );
            assert_eq!(mutations.len(), 2);
            assert_eq!(
                mutations[1].body,
                json!({"org":"fixture-org","team":"fixture-team"})
            );
            assert!(!cache.exists());
            assert!(!read_cloud_accounts_state(&sb.env)
                .reauth()
                .contains_key("fixture-a"));
        } else if fallback {
            assert_eq!(code, 0, "{msg}");
            assert_eq!(mutations[1].method, "DELETE");
            assert_eq!(mutations[1].path, "/v1/accounts/fixture-a");
            assert_eq!(mutations[2].method, "POST");
            assert_eq!(mutations[2].path, "/v1/accounts");
            assert!(!cache.exists());
        } else {
            assert!(
                mutations.iter().all(|req| req.method != "DELETE"),
                "{status}: unexpected DELETE",
            );
            assert!(
                mutations
                    .iter()
                    .all(|req| req.method != "POST" || req.path != "/v1/accounts"),
                "{status}: unexpected create",
            );
            assert_eq!(code, 1, "{status}: {msg}");
            assert_eq!(mutations.len(), 1, "{status}: destructive fallback");
            assert_eq!(cloud.accounts()[0]["account_id"], "fixture-a");
            assert!(cache.exists());
            assert!(read_cloud_accounts_state(&sb.env)
                .reauth()
                .contains_key("fixture-a"));
        }
    }
}

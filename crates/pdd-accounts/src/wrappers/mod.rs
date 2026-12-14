// Prompt: prompts/cli/pdd-codex.prompt.md

//! Layer 5a: Dedicated native wrappers (`pdd-codex`, `pdd-claude`) and their shared
//! runtime-session engine.

pub mod agy;
pub(crate) mod agy_profile;
mod agy_proxy;
pub(crate) mod agy_selection;
pub mod claude;
pub mod claude_args;
pub mod codex;
pub mod codex_exec;
pub(crate) mod codex_session;
pub mod live_seats;
pub mod seat_visibility;
pub mod session;

#[cfg(test)]
#[test]
fn lease_heartbeat_metadata_matches_across_providers() {
    use crate::core::types::CLOUD_PROVIDERS;
    use pdd_infra::fs_safe::read_json_object_quiet;
    use serde_json::{json, Value};
    use std::fs;

    let dir = tempfile::tempdir().unwrap();
    let lease = dir.path().join("lease.json");
    let initial = json!({
        "lease_id": "fixture-lease",
        "route": "https://example.test/fixture",
        "grant": "synthetic-value",
        "email": "",
        "expires_at": "2030-01-01T00:00:00Z",
        "last_heartbeat_at": "2029-12-31T23:00:00Z",
        "account_id": "fixture-account-1",
        "label": "fixture-first",
        "is_owner": true,
        "owner_login": "fixture-owner-1"
    });
    for &provider in CLOUD_PROVIDERS {
        fs::write(&lease, initial.to_string()).unwrap();
        let apply = |holder, reply: &Value| {
            match provider {
                "codex" => codex_session::apply_codex_heartbeat_refresh(&lease, holder, reply, 42),
                "claude" => {
                    claude::apply_claude_heartbeat_refresh(&lease, holder, holder, reply, 42)
                }
                "agy" => agy::apply_agy_heartbeat_refresh(&lease, holder, reply),
                _ => panic!("unhandled provider {provider}"),
            }
            read_json_object_quiet(&lease).expect("lease metadata")
        };
        let rotated = json!({
            "expires_at": "2030-01-01T01:00:00Z",
            "account": {
                "account_id": "fixture-account-2",
                "label": "fixture-second",
                "shared": true,
                "owner_login": "fixture-owner-2"
            }
        });
        let stale = apply("fixture-old-lease", &rotated);
        assert_eq!(Value::Object(stale), initial, "{provider}");
        let updated = apply("fixture-lease", &rotated);
        assert_eq!(updated["expires_at"], rotated["expires_at"], "{provider}");
        assert_eq!(updated["account_id"], "fixture-account-2", "{provider}");
        assert_eq!(updated["label"], "fixture-second", "{provider}");
        assert_eq!(updated["is_owner"], false, "{provider}");
        assert_eq!(updated["owner_login"], "fixture-owner-2", "{provider}");
        let incomplete = json!({"expires_at": "2030-01-01T01:00:00Z", "label": null});
        let same = apply("fixture-lease", &incomplete);
        assert_eq!(same["label"], "fixture-second", "{provider}");
        assert_eq!(same["is_owner"], false, "{provider}");
        assert_eq!(same["owner_login"], "fixture-owner-2", "{provider}");
        let switched = apply(
            "fixture-lease",
            &json!({
                "expires_at": "2030-01-01T01:00:00Z", "account_id": "fixture-account-3"
            }),
        );
        assert_eq!(switched["account_id"], "fixture-account-3", "{provider}");
        assert!(
            switched["label"].as_str().unwrap_or_default().is_empty(),
            "{provider}"
        );
        assert!(switched["is_owner"].is_null(), "{provider}");
        assert!(switched["owner_login"].is_null(), "{provider}");
    }
}

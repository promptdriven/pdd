//! When Cloud moves a running lease to another seat, the heartbeat reply names
//! the new seat. The local active entry must follow it, so `pdd accounts`
//! marks the seat that the session really uses.

use pdd_accounts::cloud::state::{
    follow_lease_rebind, read_cloud_accounts_state, write_cloud_accounts_state, StateUpdate,
};
use serde_json::{json, Map, Value};
use std::collections::BTreeMap;
use tempfile::tempdir;

fn seed(env: &BTreeMap<String, String>) {
    let mut active = Map::new();
    active.insert(
        "codex".to_string(),
        json!({
            "account_id": "acc-old",
            "label": "glt-oai6",
            "lease_id": "lease-1",
            "state": "ready",
            "weekly_used_percent": 100.0,
        }),
    );
    write_cloud_accounts_state(
        &StateUpdate {
            enrolled: true,
            providers: vec!["codex".to_string()],
            active,
            cooling: Map::new(),
            reauth: None,
            managed_claude_token_hashes: None,
        },
        env,
        Some(0),
    )
    .unwrap();
}

fn active_codex(env: &BTreeMap<String, String>) -> Map<String, Value> {
    read_cloud_accounts_state(env)
        .active_for("codex")
        .cloned()
        .unwrap()
}

#[test]
fn rebind_moves_active_seat_to_new_account() {
    let dir = tempdir().unwrap();
    let env = BTreeMap::from([(
        "PDD_STATE_DIR".to_string(),
        dir.path().display().to_string(),
    )]);
    seed(&env);

    let beat = json!({
        "expires_at": "2026-12-07T00:00:00Z",
        "account": { "account_id": "acc-new", "label": "glt-oai2" },
    });
    assert!(follow_lease_rebind("lease-1", &beat, &env, Some(1)).is_some());

    let active = active_codex(&env);
    assert_eq!(active["account_id"], "acc-new");
    assert_eq!(active["label"], "glt-oai2");
    assert_eq!(active["lease_id"], "lease-1");
    assert!(active["weekly_used_percent"].is_null());
}

#[test]
fn heartbeat_for_other_lease_or_same_seat_changes_nothing() {
    let dir = tempdir().unwrap();
    let env = BTreeMap::from([(
        "PDD_STATE_DIR".to_string(),
        dir.path().display().to_string(),
    )]);
    seed(&env);

    let other = json!({ "account_id": "acc-new" });
    assert!(follow_lease_rebind("lease-2", &other, &env, Some(1)).is_none());
    let same = json!({ "account_id": "acc-old" });
    assert!(follow_lease_rebind("lease-1", &same, &env, Some(1)).is_none());
    assert_eq!(active_codex(&env)["account_id"], "acc-old");
}

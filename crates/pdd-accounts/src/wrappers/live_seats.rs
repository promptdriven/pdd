// Prompt: prompts/cli/pdd-codex.prompt.md

//! Read-only scan of the seats that live `pdd-codex`, `pdd-claude`, and `pdd-agy`
//! sessions on this machine use now. It sits above `session` and `claude` so
//! neither depends on the other through it.

use super::claude::{resolve_claude_runtime_root, shared_claude_runtime_dir};
use super::session::{
    read_live_agy_runtime_leases_in, read_live_runtime_leases_in, resolve_codex_runtime_root,
    shared_codex_runtime_dir_path,
};
use crate::core::types::parse_iso_to_epoch_ms;
use crate::wrappers::session::default_is_pid_alive;
use pdd_infra::fs_safe::{current_uid, resolve_absolute, resolve_pdd_state_base};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

/// Read-only: per provider, the account IDs of live, unexpired `pdd-codex`,
/// `pdd-claude`, and `pdd-agy` session leases. Each runtime `lease.json`
/// follows Cloud rebinds through the heartbeat, so this names the seats
/// sessions really use now.
pub fn live_session_seats(
    env: &BTreeMap<String, String>,
    now_ms: i64,
) -> BTreeMap<String, BTreeSet<String>> {
    let uid = Some(current_uid());
    let alive: &dyn Fn(u32) -> bool = &default_is_pid_alive;
    let codex = {
        let root = resolve_absolute(&resolve_codex_runtime_root(env, None));
        let shared = shared_codex_runtime_dir_path(env, None, None);
        read_live_runtime_leases_in(&root, &shared, "pdd-codex-pin-", uid, alive, false)
    };
    let claude = {
        let root = resolve_claude_runtime_root(env);
        let shared = shared_claude_runtime_dir(env, None);
        read_live_runtime_leases_in(&root, &shared, "pdd-claude-pin-", uid, alive, true)
    };
    let agy = {
        let root = resolve_absolute(&resolve_pdd_state_base(env).join("agy-runtime"));
        read_live_agy_runtime_leases_in(&root, uid, alive)
    };
    let mut seats = BTreeMap::<String, BTreeSet<String>>::new();
    for (provider, leases) in [("codex", codex), ("claude", claude), ("agy", agy)] {
        for lease in leases {
            let expired = lease
                .get("expires_at")
                .and_then(Value::as_str)
                .and_then(parse_iso_to_epoch_ms)
                .is_some_and(|ms| ms <= now_ms);
            let id = lease
                .get("account_id")
                .and_then(Value::as_str)
                .map(str::trim)
                .filter(|id| !id.is_empty());
            if let (false, Some(id)) = (expired, id) {
                seats
                    .entry(provider.to_string())
                    .or_default()
                    .insert(id.to_string());
            }
        }
    }
    seats
}

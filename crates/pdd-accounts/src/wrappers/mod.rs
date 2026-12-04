//! Layer 5a: Dedicated native wrappers (`pdd-codex`, `pdd-claude`) and their shared
//! runtime-session engine.

pub mod claude;
pub mod claude_args;
pub mod codex;
pub mod seat_visibility;
pub mod session;

use std::collections::BTreeMap;
use std::path::Path;

fn has_usable_account(reply: &serde_json::Value, provider: &str) -> bool {
    reply["accounts"].as_array().is_some_and(|accounts| {
        accounts.iter().any(|account| {
            account["provider"].as_str() == Some(provider)
                && account["revoked"] != true
                && !crate::core::types::is_credit_or_reset_json(account)
                && crate::cli::format::account_display_state(account, None, None) == "ready"
        })
    })
}

fn account_pool_status(provider: &str, cwd: &Path, env: &BTreeMap<String, String>) -> i32 {
    let ready = crate::cloud::client::list_cloud_accounts(false, cwd, env, 1500, Some(0))
        .is_ok_and(|reply| has_usable_account(&reply, provider));
    i32::from(!ready)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn pool_status_requires_a_ready_provider_without_reset_credits() {
        let mut reply = json!({"accounts": [
            {"provider": "claude", "state": "ready"},
            {"provider": "codex", "state": "ready", "credits": true},
            {"provider": "codex", "state": "ready", "revoked": true},
            {"provider": "codex", "state": "cooling"},
            {"provider": "codex", "state": "reauth_required"}
        ]});
        assert!(has_usable_account(&reply, "claude"));
        assert!(!has_usable_account(&reply, "codex"));
        assert!(!has_usable_account(&reply, "agy"));
        reply["accounts"]
            .as_array_mut()
            .unwrap()
            .push(json!({"provider": "codex", "state": "ready"}));
        assert!(has_usable_account(&reply, "codex"));
    }
}

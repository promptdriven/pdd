// Prompt: prompts/cli/billing.prompt.md

//! Secret redaction and internal-field scrubbing for PDD Billing CLI and MCP outputs.

use pdd_infra::redact::redact_secrets;
use regex::Regex;
use serde_json::Value;
use std::sync::OnceLock;

fn stripe_pm_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"\bpm_[A-Za-z0-9_]{4,}\b").expect("valid pm regex"))
}

/// Redacts bearer tokens, remembered/env secrets, and raw Stripe payment method IDs (`pm_...`).
pub fn redact_billing_text(text: &str, extra_secrets: &[String]) -> String {
    let base = redact_secrets(text, extra_secrets);
    stripe_pm_re().replace_all(&base, "[redacted]").into_owned()
}

fn is_forbidden_billing_key(key: &str) -> bool {
    let lower = key.to_ascii_lowercase();
    if matches!(
        lower.as_str(),
        "api_usd"
            | "stripe_payment_method_id"
            | "stripe_customer_id"
            | "stripe_secret_key"
            | "oauth_token"
            | "claude_oauth_token"
            | "codex_gateway_token"
            | "agy_gateway_token"
            | "gateway_bearer_token"
            | "access_token"
            | "refresh_token"
            | "id_token"
            | "raw_credential"
            | "credentials"
            | "authorization"
            | "cookie"
            | "password"
            | "secret"
            | "codex_auth_json"
    ) {
        return true;
    }
    if matches!(
        lower.as_str(),
        "input_tokens" | "output_tokens" | "cached_input_tokens" | "cache_write_tokens"
    ) {
        return false;
    }
    lower.ends_with("_token")
        || lower.ends_with("_secret")
        || lower.ends_with("_password")
        || lower.ends_with("_cookie")
        || lower.ends_with("_credential")
}

/// Recursively removes internal pricing knobs (`api_usd`), raw payment method IDs,
/// and credential keys while redacting all remaining string values.
pub fn scrub_billing_json(value: &mut Value, extra_secrets: &[String]) {
    scrub_billing_json_inner(value, extra_secrets, 0);
}

fn scrub_billing_json_inner(value: &mut Value, extra_secrets: &[String], depth: usize) {
    if depth >= 32 {
        // Fail closed at max depth so deeply nested payloads can never bypass scrubbing.
        *value = Value::String("[redacted: max depth]".to_string());
        return;
    }
    match value {
        Value::Object(map) => {
            let drop_keys: Vec<String> = map
                .keys()
                .filter(|k| is_forbidden_billing_key(k))
                .cloned()
                .collect();
            for k in drop_keys {
                map.remove(&k);
            }
            for v in map.values_mut() {
                scrub_billing_json_inner(v, extra_secrets, depth + 1);
            }
        }
        Value::Array(items) => {
            for item in items {
                scrub_billing_json_inner(item, extra_secrets, depth + 1);
            }
        }
        Value::String(s) => {
            *s = redact_billing_text(s, extra_secrets);
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn scrubs_internal_knobs_raw_pm_ids_and_bearer_tokens() {
        let mut payload = json!({
            "wallet": {
                "balance_pddc": 12000,
                "api_usd": 42.5,
                "input_tokens": 500
            },
            "auto_reload": {
                "card": { "brand": "visa", "last4": "4242" },
                "stripe_payment_method_id": "pm_1SecretMethod99",
                "note": "err with pm_1SecretMethod99 and gho_TestToken99999"
            }
        });
        let extras = vec!["gho_TestToken99999".to_string()];
        scrub_billing_json(&mut payload, &extras);
        let serialized = payload.to_string();
        assert!(!serialized.contains("api_usd"), "{serialized}");
        assert!(!serialized.contains("pm_1SecretMethod99"), "{serialized}");
        assert!(!serialized.contains("gho_TestToken99999"), "{serialized}");
        assert_eq!(payload["wallet"]["balance_pddc"], 12000);
        assert_eq!(payload["wallet"]["input_tokens"], 500);
        assert_eq!(payload["auto_reload"]["card"]["last4"], "4242");
    }
}

// Prompt: prompts/cli/pdd-codex.prompt.md

//! Synthetic Codex `auth.json` identity: seat-scoped pseudonymous `id_token` claims for
//! explicitly pinned (`auto_rotate: false`) leases when PDD Cloud advertises
//! `codex_seat_scoped_ids`, and the rotation-invariant gateway identity (`acct_pdd_gateway`)
//! for all auto-rotating or legacy leases.

use crate::core::types::{base64url_decode, base64url_encode, iso_from_epoch_ms, now_epoch_ms};
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::{json, Map, Value};
use sha2::{Digest, Sha256};
use std::sync::OnceLock;

pub const CODEX_GATEWAY_SYNTHETIC_ACCOUNT_ID: &str = "acct_pdd_gateway";

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SyntheticCodexIdTokenClaims {
    pub exp: i64,
    pub iat: i64,
    pub sub: String,
    pub email: Option<String>,
    pub chatgpt_account_id: String,
    pub chatgpt_user_id: String,
    pub chatgpt_plan_type: String,
    pub tokens_account_id: String,
}

fn sanitize_codex_seat_label_for_email(label: Option<&str>) -> Option<String> {
    let raw = label?.trim();
    if raw.is_empty() {
        return None;
    }
    let mut out = String::with_capacity(raw.len().min(48));
    let mut prev_dash = false;
    for ch in raw.chars() {
        let lower = ch.to_ascii_lowercase();
        let allowed = lower.is_ascii_lowercase()
            || lower.is_ascii_digit()
            || matches!(lower, '.' | '_' | '-');
        if allowed {
            if lower == '-' {
                if !prev_dash {
                    out.push('-');
                    prev_dash = true;
                }
            } else {
                out.push(lower);
                prev_dash = false;
            }
        } else if !prev_dash {
            out.push('-');
            prev_dash = true;
        }
    }
    let trimmed = out.trim_matches(['.', '_', '-']);
    if trimmed.is_empty() {
        return None;
    }
    let truncated: String = trimmed.chars().take(48).collect();
    let final_clean = truncated.trim_matches(['.', '_', '-']);
    if final_clean.is_empty() {
        None
    } else {
        Some(final_clean.to_string())
    }
}

fn normalize_codex_plan_type(plan_type: Option<&str>) -> String {
    static PLAN_RE: OnceLock<Regex> = OnceLock::new();
    let re = PLAN_RE.get_or_init(|| Regex::new(r"^[a-z0-9._-]{1,32}$").expect("re"));
    let Some(lower) = plan_type
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_ascii_lowercase)
        .filter(|s| re.is_match(s))
    else {
        return "pro".to_string();
    };
    if lower == "business" {
        "team".to_string()
    } else {
        lower
    }
}

fn is_valid_hash12(s: &str) -> bool {
    s.len() == 12 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

/// PDD Cloud opts an explicitly pinned (`auto_rotate: false`) Codex lease into
/// seat-scoped synthetic identities with `codex_seat_scoped_ids: true` (top level
/// or inside `lease`). Auto-rotating or unspecified leases (`auto_rotate` is
/// `true`, `null`, or omitted) always fail closed to the rotation-invariant
/// gateway identity (`acct_pdd_gateway`).
pub fn codex_seat_scoped_ids_enabled(reply: &Value) -> bool {
    let flag = |v: &Value| v.get("codex_seat_scoped_ids").and_then(Value::as_bool) == Some(true);
    if !(flag(reply) || reply.get("lease").is_some_and(flag)) {
        return false;
    }
    let top_auto_rotate = reply.get("auto_rotate");
    let lease_auto_rotate = reply.get("lease").and_then(|l| l.get("auto_rotate"));
    if top_auto_rotate.and_then(Value::as_bool) == Some(true)
        || lease_auto_rotate.and_then(Value::as_bool) == Some(true)
    {
        return false;
    }
    let effective = lease_auto_rotate.or(top_auto_rotate);
    effective.and_then(Value::as_bool) == Some(false)
}

/// Extract `https://api.openai.com/auth.chatgpt_account_id` from a JWT `id_token`.
/// Returns `None` if malformed, non-JSON, or missing the claim.
pub fn extract_codex_id_token_chatgpt_account_id(id_token: &str) -> Option<String> {
    let mut parts = id_token.split('.');
    let _header = parts.next()?;
    let payload_b64 = parts.next()?;
    let _sig = parts.next()?;
    if parts.next().is_some() || payload_b64.is_empty() {
        return None;
    }
    let payload_bytes = base64url_decode(payload_b64)?;
    let payload: Value = serde_json::from_slice(&payload_bytes).ok()?;
    payload
        .get("https://api.openai.com/auth")
        .and_then(|a| a.get("chatgpt_account_id"))
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(String::from)
}

/// Verify that runtime `auth.json` matches the expected synthetic identity for `lease.json`.
///
/// - Rotating or unspecified leases (`auto_rotate != Some(false)`) must NOT have
///   `codex_seat_scoped_ids: true`, and any `tokens.account_id` or JWT `chatgpt_account_id`
///   present in `auth.json` must equal `"acct_pdd_gateway"`.
/// - Explicitly pinned leases (`auto_rotate == Some(false)`) with `codex_seat_scoped_ids: true`
///   require both `tokens.account_id` and JWT `chatgpt_account_id` to equal the seat's
///   deterministic synthetic account ID (`acct_pdd_<hash12>` or `"acct_pdd_gateway"` if blank).
pub fn codex_runtime_auth_matches_lease(
    meta: &Map<String, Value>,
    auth: &Map<String, Value>,
) -> bool {
    let auto_rotate = meta.get("auto_rotate").and_then(Value::as_bool);
    let meta_seat_scoped = meta.get("codex_seat_scoped_ids").and_then(Value::as_bool) == Some(true);
    let is_pinned = auto_rotate == Some(false);
    if !is_pinned && meta_seat_scoped {
        return false;
    }
    let expected_account_id = if is_pinned && meta_seat_scoped {
        let seat_id = meta.get("account_id").and_then(Value::as_str);
        build_codex_synthetic_id_token_claims(seat_id, None, None, None, true, Some(false))
            .tokens_account_id
    } else {
        CODEX_GATEWAY_SYNTHETIC_ACCOUNT_ID.to_string()
    };

    let Some(tokens) = auth.get("tokens").and_then(Value::as_object) else {
        return false;
    };

    match tokens.get("account_id") {
        Some(val) => {
            let Some(actual) = val.as_str().map(str::trim).filter(|s| !s.is_empty()) else {
                return false;
            };
            if actual != expected_account_id {
                return false;
            }
        }
        None => {
            if is_pinned && meta_seat_scoped {
                return false;
            }
        }
    }

    match tokens.get("id_token") {
        Some(val) => {
            let Some(jwt) = val.as_str().map(str::trim).filter(|s| !s.is_empty()) else {
                return false;
            };
            let Some(jwt_acct) = extract_codex_id_token_chatgpt_account_id(jwt) else {
                return false;
            };
            if jwt_acct != expected_account_id {
                return false;
            }
        }
        None => {
            if is_pinned && meta_seat_scoped {
                return false;
            }
        }
    }

    true
}

/// Refresh URL that asks PDD Cloud to mint the same identity scope the
/// runtime `auth.json` uses. Legacy or auto-rotating scope leaves the URL unchanged.
pub fn codex_refresh_url_for_scope(url: &str, seat_scoped_ids: bool) -> String {
    if !seat_scoped_ids || url.contains("codex_seat_scoped_ids=") {
        return url.to_string();
    }
    let sep = if url.contains('?') { '&' } else { '?' };
    format!("{url}{sep}codex_seat_scoped_ids=1")
}

pub fn build_codex_synthetic_id_token_claims(
    account_id: Option<&str>,
    account_id_hash12: Option<&str>,
    label: Option<&str>,
    plan_type: Option<&str>,
    seat_scoped_ids: bool,
    auto_rotate: Option<bool>,
) -> SyntheticCodexIdTokenClaims {
    let effective_seat_scoped = seat_scoped_ids && auto_rotate == Some(false);
    let (account_id, label) = if effective_seat_scoped {
        (account_id, label)
    } else {
        (None, None)
    };
    let clean_account_id = account_id.map(str::trim).filter(|s| !s.is_empty());
    let (acct_id, user_id) = match clean_account_id {
        Some(aid) => {
            let hash12 = match account_id_hash12.map(str::trim) {
                Some(h) if is_valid_hash12(h) => h.to_string(),
                _ => {
                    let mut hasher = Sha256::new();
                    hasher.update(aid.as_bytes());
                    format!("{:x}", hasher.finalize())[..12].to_string()
                }
            };
            (format!("acct_pdd_{hash12}"), format!("user_pdd_{hash12}"))
        }
        None => (
            "acct_pdd_gateway".to_string(),
            "user_pdd_gateway".to_string(),
        ),
    };
    let normalized_plan = normalize_codex_plan_type(plan_type);
    let email = sanitize_codex_seat_label_for_email(label).map(|s| format!("{s}@pdd.local"));
    SyntheticCodexIdTokenClaims {
        exp: 4_102_444_800i64,
        iat: 1_700_000_000i64,
        sub: user_id.clone(),
        email,
        chatgpt_account_id: acct_id.clone(),
        chatgpt_user_id: user_id,
        chatgpt_plan_type: normalized_plan,
        tokens_account_id: acct_id,
    }
}

pub fn build_synthetic_gateway_id_token_for_seat(
    plan_type: Option<&str>,
    account_id: Option<&str>,
    label: Option<&str>,
    seat_scoped_ids: bool,
) -> String {
    let claims = build_codex_synthetic_id_token_claims(
        account_id,
        None,
        label,
        plan_type,
        seat_scoped_ids,
        seat_scoped_ids.then_some(false),
    );
    let header = base64url_encode(br#"{"alg":"none","typ":"JWT"}"#);
    let mut payload_map = Map::new();
    payload_map.insert("exp".to_string(), json!(claims.exp));
    payload_map.insert("iat".to_string(), json!(claims.iat));
    payload_map.insert("sub".to_string(), json!(claims.sub));
    if let Some(email) = claims.email {
        payload_map.insert("email".to_string(), json!(email));
    }
    payload_map.insert(
        "https://api.openai.com/auth".to_string(),
        json!({
            "chatgpt_account_id": claims.chatgpt_account_id,
            "chatgpt_plan_type": claims.chatgpt_plan_type,
            "chatgpt_user_id": claims.chatgpt_user_id,
        }),
    );
    let payload_json = Value::Object(payload_map).to_string();
    let payload = base64url_encode(payload_json.as_bytes());
    format!("{header}.{payload}.sig")
}

pub fn build_synthetic_gateway_id_token(plan_type: Option<&str>) -> String {
    build_synthetic_gateway_id_token_for_seat(plan_type, None, None, false)
}

pub fn build_gateway_auth_json_for_seat(
    grant_token: &str,
    plan_type: Option<&str>,
    account_id: Option<&str>,
    label: Option<&str>,
    seat_scoped_ids: bool,
    now_ms: Option<i64>,
) -> Value {
    let claims = build_codex_synthetic_id_token_claims(
        account_id,
        None,
        label,
        plan_type,
        seat_scoped_ids,
        seat_scoped_ids.then_some(false),
    );
    json!({
        "auth_mode": "chatgpt",
        "OPENAI_API_KEY": null,
        "tokens": {
            "id_token": build_synthetic_gateway_id_token_for_seat(
                plan_type,
                account_id,
                label,
                seat_scoped_ids,
            ),
            "access_token": grant_token,
            "refresh_token": grant_token,
            "account_id": claims.tokens_account_id,
        },
        "last_refresh": iso_from_epoch_ms(now_ms.unwrap_or_else(now_epoch_ms)),
    })
}

pub fn build_gateway_auth_json(
    grant_token: &str,
    plan_type: Option<&str>,
    now_ms: Option<i64>,
) -> Value {
    build_gateway_auth_json_for_seat(grant_token, plan_type, None, None, false, now_ms)
}

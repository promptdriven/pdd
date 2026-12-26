// Prompt: prompts/cli/pdd-codex.prompt.md

//! Synthetic Codex `auth.json` identity: seat-scoped pseudonymous `id_token` claims that
//! PDD Cloud opts into with `codex_seat_scoped_ids`, and the legacy gateway identity otherwise.

use crate::core::types::{base64url_encode, iso_from_epoch_ms, now_epoch_ms};
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::{json, Map, Value};
use sha2::{Digest, Sha256};
use std::sync::OnceLock;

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

/// PDD Cloud opts a Codex lease into seat-scoped synthetic identities with
/// `codex_seat_scoped_ids: true` (top level or inside `lease`). Without it the
/// client keeps the legacy gateway identity that older PDD Cloud routing expects.
pub fn codex_seat_scoped_ids_enabled(reply: &Value) -> bool {
    let flag = |v: &Value| v.get("codex_seat_scoped_ids").and_then(Value::as_bool) == Some(true);
    flag(reply) || reply.get("lease").is_some_and(flag)
}

/// Refresh URL that asks PDD Cloud to mint the same identity scope the
/// runtime `auth.json` uses. Legacy scope leaves the URL unchanged.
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
) -> SyntheticCodexIdTokenClaims {
    let (account_id, label) = if seat_scoped_ids {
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
    let claims =
        build_codex_synthetic_id_token_claims(account_id, None, label, plan_type, seat_scoped_ids);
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
    let claims =
        build_codex_synthetic_id_token_claims(account_id, None, label, plan_type, seat_scoped_ids);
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

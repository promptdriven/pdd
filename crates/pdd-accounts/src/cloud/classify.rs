// Prompt: prompts/cli/login-pool.prompt.md

//! Auth, reauth, gateway-grant revocation, and quota/rate-limit classifiers
//! matching `src/accounts/cloud-client.mjs`.

use crate::core::types::{iso_from_epoch_ms, parse_iso_to_epoch_ms, CloudAccountsError};
use regex::Regex;
use serde_json::{json, Map, Value};
use std::sync::OnceLock;

/// Reauth codes also match with a provider prefix joined by `_`, such as
/// `agy_oauth_invalid_grant`; the code itself must still end at a word boundary.
fn reauth_code_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(
            r"(?i)(?:\b|_)(?:reauth_required|needs_reauth|token_revoked|invalid_grant|refresh_token_reused|refresh_token_expired|oauth_token_revoked|oauth_not_allowed_for_organization|oauth_org_not_allowed)\b|disabled\s+claude\s+subscription\s+access\s+for\s+claude\s+code",
        )
        .expect("valid regex")
    })
}

fn reauth_text_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(
            r"(?i)(?:\b|_)(?:reauth_required|needs_reauth|token_revoked|invalid_grant|refresh_token_reused|refresh_token_expired|oauth_token_revoked|oauth_not_allowed_for_organization|oauth_org_not_allowed)\b|disabled\s+claude\s+subscription\s+access\s+for\s+claude\s+code|(?:status|http|error)[:=\s]+401\b|\b401\s+unauthorized\b",
        )
        .expect("valid regex")
    })
}

fn gateway_grant_revoked_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(
            r"(?i)\b(?:gateway_grant_revoked|share_revoked)\b|gateway\s+grant\s+(?:was\s+revoked|expired|request\s+limit\s+reached|principal\s+mismatch)|shared\s+account\s+(?:is\s+not\s+active|no\s+longer\s+exists|authorization\s+epoch\s+changed)",
        )
        .expect("valid regex")
    })
}

fn hard_quota_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(
            r"(?i)out of credits|credit balance is too low|insufficient[_ ]quota|exceeded your current quota|quota (?:exceeded|has been exhausted|exhausted)|hit your usage limit|usage[_ ]limit(?:_reached)?|weekly limit|daily limit|monthly limit|5-?hour limit|five[ _-]hour|spend[_ ]control|spending limit",
        )
        .expect("valid regex")
    })
}

fn workspace_out_of_credits_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(
            r"(?i)your\s+workspace\s+is\s+out\s+of\s+credits|out\s+of\s+credits|credit\s+balance\s+is\s+too\s+low",
        )
        .expect("valid regex")
    })
}

fn workspace_routing_failed_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)workspace\s+routing\s+discovery\s+failed").expect("valid regex")
    })
}

fn strip_ansi_csi(raw: &str) -> String {
    static CSI_RE: OnceLock<Regex> = OnceLock::new();
    CSI_RE
        .get_or_init(|| Regex::new(r"\x1b\[[0-9;?]*[ -/]*[@-~]").expect("valid regex"))
        .replace_all(raw, "")
        .into_owned()
}

fn looks_like_test_diagnostic(s: &str) -> bool {
    static RE1: OnceLock<Regex> = OnceLock::new();
    static RE2: OnceLock<Regex> = OnceLock::new();
    let r1 = RE1.get_or_init(|| {
        Regex::new(r"(?i)\b(?:test|tests|spec|specs|assert|assertion|expected|fixture|fixtures)\b")
            .expect("valid regex")
    });
    let r2 = RE2.get_or_init(|| {
        Regex::new(r"(?i)\b(?:fail|failed|expected|got|fixture|spec)\b").expect("valid regex")
    });
    r1.is_match(s) && r2.is_match(s)
}

pub fn is_reauth_required_account(entry: &Value) -> bool {
    static AUTH_401_RE: OnceLock<Regex> = OnceLock::new();
    let Some(obj) = entry.as_object() else {
        return false;
    };
    let state = obj
        .get("state")
        .and_then(Value::as_str)
        .map(|s| s.trim().to_ascii_lowercase())
        .unwrap_or_default();
    if state == "reauth_required"
        || state == "needs_reauth"
        || obj.get("needs_reauth").and_then(Value::as_bool) == Some(true)
    {
        return true;
    }
    let err_fields: Vec<&str> = ["last_refresh_error", "auth_error", "error_code", "reason"]
        .iter()
        .filter_map(|k| obj.get(*k).and_then(Value::as_str).map(str::trim))
        .filter(|s| !s.is_empty())
        .collect();
    if err_fields.is_empty() {
        return false;
    }
    let joined = err_fields.join(" ");
    let auth_401 = AUTH_401_RE.get_or_init(|| Regex::new(r"(?i)\b401\b|unauthorized").expect("re"));
    reauth_code_re().is_match(&joined) || auth_401.is_match(&joined)
}

pub fn is_local_reauth_unresolved(
    account_id: Option<&str>,
    refreshed_at_iso: Option<&str>,
    reauth_map: Option<&Map<String, Value>>,
) -> bool {
    let Some(acc_id) = account_id.filter(|s| !s.is_empty()) else {
        return false;
    };
    is_account_reauth_unresolved(acc_id, None, refreshed_at_iso, reauth_map)
}

pub(crate) fn is_account_reauth_unresolved(
    account_id: &str,
    account: Option<&Value>,
    lease_refresh_at: Option<&str>,
    reauth_map: Option<&Map<String, Value>>,
) -> bool {
    reauth_map
        .and_then(|marks| marks.get(account_id))
        .filter(|mark| mark.is_object())
        .is_some_and(|mark| !account_reauth_recovered(account, lease_refresh_at, mark))
}

pub(crate) fn account_reauth_recovered(
    account: Option<&Value>,
    lease_refresh_at: Option<&str>,
    mark: &Value,
) -> bool {
    let Some(marked_ms) = mark["marked_at"].as_str().and_then(parse_iso_to_epoch_ms) else {
        return false;
    };
    if account.is_some_and(|account| {
        is_reauth_required_account(account)
            || account.get("last_refresh_error").is_some_and(|error| {
                !error.is_null() && !error.as_str().is_some_and(|text| text.trim().is_empty())
            })
    }) {
        return false;
    }
    let refreshed_at = account
        .and_then(|account| {
            account["last_refresh_at"]
                .as_str()
                .filter(|time| !time.trim().is_empty())
                .or_else(|| account["refreshed_at"].as_str())
        })
        .or(lease_refresh_at);
    let quota_at = account.and_then(|account| account["quota_as_of"].as_str());
    [refreshed_at, quota_at]
        .into_iter()
        .flatten()
        .filter_map(parse_iso_to_epoch_ms)
        .any(|checked_ms| checked_ms > marked_ms)
}

fn is_gateway_grant_revoked_text(text: &str) -> bool {
    let s = text.trim();
    !s.is_empty() && !looks_like_test_diagnostic(s) && gateway_grant_revoked_re().is_match(s)
}

pub(in crate::cloud) fn is_gateway_grant_revoked_error(err: &CloudAccountsError) -> bool {
    let re = gateway_grant_revoked_re();
    if re.is_match(err.code()) || re.is_match(err.message()) {
        return true;
    }
    if let Some(payload) = err.payload() {
        for key in ["reason", "state", "error"] {
            if payload
                .get(key)
                .and_then(Value::as_str)
                .is_some_and(|v| re.is_match(v))
            {
                return true;
            }
        }
        if payload.is_object() {
            if let Ok(s) = serde_json::to_string(payload) {
                if re.is_match(&s) {
                    return true;
                }
            }
        }
    }
    false
}

fn is_explicit_reauth_code_text(text: &str) -> bool {
    let s = text.trim();
    !s.is_empty() && !looks_like_test_diagnostic(s) && reauth_code_re().is_match(s)
}

pub(in crate::cloud) fn is_explicit_reauth_code_error(err: &CloudAccountsError) -> bool {
    if err.code() == "missing_auth_token" {
        return false;
    }
    let re = reauth_code_re();
    if re.is_match(err.code()) || re.is_match(err.message()) {
        return true;
    }
    if let Some(payload) = err.payload() {
        for key in ["reason", "state"] {
            if payload
                .get(key)
                .and_then(Value::as_str)
                .is_some_and(|v| re.is_match(v))
            {
                return true;
            }
        }
        if payload.is_object() {
            if let Ok(s) = serde_json::to_string(payload) {
                if re.is_match(&s) {
                    return true;
                }
            }
        }
    }
    false
}

pub fn is_reauth_required_text(text: &str) -> bool {
    if is_explicit_reauth_code_text(text) {
        return true;
    }
    if is_gateway_grant_revoked_text(text) {
        return false;
    }
    let s = text.trim();
    !s.is_empty() && !looks_like_test_diagnostic(s) && reauth_text_re().is_match(s)
}

pub fn is_reauth_required_error(err: &CloudAccountsError) -> bool {
    if is_explicit_reauth_code_error(err) {
        return true;
    }
    if is_gateway_grant_revoked_error(err) {
        return false;
    }
    if err.code() == "missing_auth_token" {
        return false;
    }
    if err.status() == 401 {
        if let Some(p) = err.payload() {
            let has_ctx = p.get("account_id").and_then(Value::as_str).is_some()
                || p.pointer("/detail/account_id")
                    .and_then(Value::as_str)
                    .is_some()
                || p.pointer("/account/account_id")
                    .and_then(Value::as_str)
                    .is_some();
            if has_ctx {
                return true;
            }
        }
    }
    false
}

pub fn extract_error_account_id(err: &CloudAccountsError) -> Option<String> {
    let p = err.payload()?;
    p.get("account_id")
        .or_else(|| p.pointer("/detail/account_id"))
        .or_else(|| p.pointer("/account/account_id"))
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .map(String::from)
}

fn is_auth_failure_message(text: &str) -> bool {
    static AUTH_RE: OnceLock<Regex> = OnceLock::new();
    let s = text.trim();
    if s.is_empty() || looks_like_test_diagnostic(s) {
        return false;
    }
    let re = AUTH_RE.get_or_init(|| {
        Regex::new(
            r"(?i)\b(?:failed to authenticate|oauth access token is invalid|failed to refresh token|authentication_error|invalid[_ ]api[_ ]key|not logged in|please (?:run /login|log ?in|sign ?in)|oauth_not_allowed_for_organization|oauth_org_not_allowed)\b|disabled\s+claude\s+subscription\s+access\s+for\s+claude\s+code|\b(?:api error|http|status(?: code)?)\W{0,3}401\b|\b401\s+unauthorized\b",
        )
        .expect("valid regex")
    });
    re.is_match(s) || reauth_text_re().is_match(s) || gateway_grant_revoked_re().is_match(s)
}

fn is_quota_exhaustion_message(text: &str) -> bool {
    static QUOTA_RE: OnceLock<Regex> = OnceLock::new();
    let s = text.trim();
    if s.is_empty() || looks_like_test_diagnostic(s) {
        return false;
    }
    let re = QUOTA_RE.get_or_init(|| {
        Regex::new(
            r"(?i)out of credits|credit balance is too low|insufficient[_ ]quota|exceeded your current quota|quota (?:exceeded|has been exhausted|exhausted)|resource_exhausted|hit your usage limit|usage[_ ]limit|weekly limit|daily limit|monthly limit|spend[_ ]control|spending limit|rate[_ ]limit|too many requests|\b(?:status|http|error|code)[:\s]+429\b|\b429\s+too many requests\b",
        )
        .expect("valid regex")
    });
    re.is_match(s)
}

pub fn classify_rate_limit_failure(
    text: &str,
    usage_windows: Option<&Value>,
) -> Option<&'static str> {
    if !is_quota_exhaustion_message(text) {
        return None;
    }
    let five_h = usage_windows
        .and_then(|u| u.get("five_hour_used_percent"))
        .and_then(Value::as_f64);
    let seven_d = usage_windows
        .and_then(|u| u.get("weekly_used_percent"))
        .and_then(Value::as_f64);
    if five_h.is_some_and(|v| v >= 100.0) || seven_d.is_some_and(|v| v >= 100.0) {
        return Some("quota_exhausted");
    }
    if hard_quota_re().is_match(text) {
        Some("quota_exhausted")
    } else {
        Some("burst_rate_limit")
    }
}

pub(in crate::cloud) fn normalize_usage_percent_int(value: Option<f64>) -> Option<i64> {
    let v = value.filter(|v| v.is_finite())?;
    if v >= 100.0 {
        Some(100)
    } else {
        Some(v.floor().max(0.0) as i64)
    }
}

pub fn extract_rate_limit_report(
    text: &str,
    account_or_windows: Option<&Value>,
    now_ms: i64,
) -> Value {
    static ISO_RE: OnceLock<Regex> = OnceLock::new();
    static RESETS_SEC_RE: OnceLock<Regex> = OnceLock::new();
    static WEEKLY_RE: OnceLock<Regex> = OnceLock::new();

    let mut five_h = account_or_windows
        .and_then(|v| v.get("five_hour_used_percent"))
        .and_then(Value::as_f64);
    let mut five_reset = account_or_windows
        .and_then(|v| v.get("five_hour_reset_at"))
        .and_then(Value::as_str)
        .map(String::from);
    let mut seven_d = account_or_windows
        .and_then(|v| v.get("weekly_used_percent"))
        .and_then(Value::as_f64);
    let mut seven_reset = account_or_windows
        .and_then(|v| v.get("weekly_reset_at"))
        .and_then(Value::as_str)
        .map(String::from);

    let iso_re = ISO_RE.get_or_init(|| {
        Regex::new(r"\b(20\d{2}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z)\b").expect("re")
    });
    let resets_re = RESETS_SEC_RE
        .get_or_init(|| Regex::new(r#""resets[_A-Za-z]*":\s*(\d{9,12})"#).expect("re"));
    let weekly_re =
        WEEKLY_RE.get_or_init(|| Regex::new(r"(?i)weekly|7[ -]?day|seven[ -]?day").expect("re"));

    let parsed_iso = iso_re
        .captures(text)
        .and_then(|c| c.get(1))
        .map(|m| m.as_str().to_string())
        .or_else(|| {
            resets_re
                .captures(text)
                .and_then(|c| c.get(1))
                .and_then(|m| m.as_str().parse::<i64>().ok())
                .map(|secs| iso_from_epoch_ms(secs * 1000))
        });

    if weekly_re.is_match(text) {
        seven_d = Some(seven_d.unwrap_or(0.0).max(100.0));
        if seven_reset.is_none() {
            if let Some(ref iso) = parsed_iso {
                seven_reset = Some(iso.clone());
            }
        }
    } else if five_h.is_none_or(|v| v < 100.0) && seven_d.is_none_or(|v| v < 100.0) {
        five_h = Some(100.0);
        if five_reset.is_none() {
            if let Some(ref iso) = parsed_iso {
                five_reset = Some(iso.clone());
            }
        }
    }

    if five_reset.is_none() && five_h.unwrap_or(0.0) >= 100.0 {
        five_reset = Some(
            parsed_iso
                .clone()
                .unwrap_or_else(|| iso_from_epoch_ms(now_ms + 5 * 3600 * 1000)),
        );
    }
    if seven_reset.is_none() && seven_d.unwrap_or(0.0) >= 100.0 {
        seven_reset =
            Some(parsed_iso.unwrap_or_else(|| iso_from_epoch_ms(now_ms + 24 * 3600 * 1000)));
    }

    json!({
        "five_hour_used_percent": normalize_usage_percent_int(Some(five_h.unwrap_or(100.0))),
        "five_hour_reset_at": five_reset,
        "weekly_used_percent": normalize_usage_percent_int(Some(seven_d.unwrap_or(0.0))),
        "weekly_reset_at": seven_reset,
        "limit_reached": true,
    })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LeaseFailureKind {
    QuotaExhausted,
    ExplicitReauth,
    GatewayGrantRevoked,
    AuthFailure,
    Other,
}

pub fn classify_lease_failure_text(text: &str) -> LeaseFailureKind {
    if is_quota_exhaustion_message(text) {
        LeaseFailureKind::QuotaExhausted
    } else if is_explicit_reauth_code_text(text) {
        LeaseFailureKind::ExplicitReauth
    } else if is_gateway_grant_revoked_text(text) {
        LeaseFailureKind::GatewayGrantRevoked
    } else if is_auth_failure_message(text) {
        LeaseFailureKind::AuthFailure
    } else {
        LeaseFailureKind::Other
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CodexExecFailureKind {
    WorkspaceOutOfCredits,
    SharedAccountInactive,
    WorkspaceRoutingFailed,
    QuotaExhausted,
    AuthFailure,
}

impl CodexExecFailureKind {
    pub fn code(self) -> &'static str {
        match self {
            Self::WorkspaceOutOfCredits => "workspace_out_of_credits",
            Self::SharedAccountInactive => "shared_account_inactive",
            Self::WorkspaceRoutingFailed => "workspace_routing_failed",
            Self::QuotaExhausted => "quota_exhausted",
            Self::AuthFailure => "auth_failure",
        }
    }

    pub fn should_report_usage(self) -> bool {
        matches!(self, Self::WorkspaceOutOfCredits | Self::QuotaExhausted)
    }

    pub fn priority(self) -> u8 {
        match self {
            Self::WorkspaceOutOfCredits => 5,
            Self::SharedAccountInactive => 4,
            Self::WorkspaceRoutingFailed => 3,
            Self::QuotaExhausted => 2,
            Self::AuthFailure => 1,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CodexExecFailureMatch {
    pub kind: CodexExecFailureKind,
    pub matched_line: String,
    pub is_explicit_reauth: bool,
}

impl CodexExecFailureMatch {
    pub fn code(&self) -> &'static str {
        if self.kind == CodexExecFailureKind::AuthFailure && self.is_explicit_reauth {
            "reauth_required"
        } else {
            self.kind.code()
        }
    }
}

pub fn is_workspace_out_of_credits_text(text: &str) -> bool {
    let s = strip_ansi_csi(text);
    let trimmed = s.trim();
    !trimmed.is_empty()
        && !looks_like_test_diagnostic(trimmed)
        && workspace_out_of_credits_re().is_match(trimmed)
}

pub fn is_workspace_routing_failed_text(text: &str) -> bool {
    let s = strip_ansi_csi(text);
    let trimmed = s.trim();
    !trimmed.is_empty()
        && !looks_like_test_diagnostic(trimmed)
        && workspace_routing_failed_re().is_match(trimmed)
}

pub fn classify_codex_exec_failure_line(line: &str) -> Option<CodexExecFailureMatch> {
    let cleaned = strip_ansi_csi(line);
    let trimmed = cleaned.trim();
    if trimmed.is_empty() || looks_like_test_diagnostic(trimmed) {
        return None;
    }
    if workspace_out_of_credits_re().is_match(trimmed) {
        return Some(CodexExecFailureMatch {
            kind: CodexExecFailureKind::WorkspaceOutOfCredits,
            matched_line: trimmed.to_string(),
            is_explicit_reauth: false,
        });
    }
    if gateway_grant_revoked_re().is_match(trimmed) {
        return Some(CodexExecFailureMatch {
            kind: CodexExecFailureKind::SharedAccountInactive,
            matched_line: trimmed.to_string(),
            is_explicit_reauth: false,
        });
    }
    if workspace_routing_failed_re().is_match(trimmed) {
        return Some(CodexExecFailureMatch {
            kind: CodexExecFailureKind::WorkspaceRoutingFailed,
            matched_line: trimmed.to_string(),
            is_explicit_reauth: false,
        });
    }
    if classify_rate_limit_failure(trimmed, None) == Some("quota_exhausted") {
        return Some(CodexExecFailureMatch {
            kind: CodexExecFailureKind::QuotaExhausted,
            matched_line: trimmed.to_string(),
            is_explicit_reauth: false,
        });
    }
    let explicit_reauth = is_explicit_reauth_code_text(trimmed);
    if explicit_reauth || is_auth_failure_message(trimmed) {
        return Some(CodexExecFailureMatch {
            kind: CodexExecFailureKind::AuthFailure,
            matched_line: trimmed.to_string(),
            is_explicit_reauth: explicit_reauth,
        });
    }
    None
}

pub fn classify_codex_exec_failure_stderr(stderr_text: &str) -> Option<CodexExecFailureMatch> {
    let mut best: Option<CodexExecFailureMatch> = None;
    for line in stderr_text.lines() {
        if let Some(cand) = classify_codex_exec_failure_line(line) {
            if best
                .as_ref()
                .is_none_or(|cur| cand.kind.priority() > cur.kind.priority())
            {
                best = Some(cand);
            }
        }
    }
    best
}

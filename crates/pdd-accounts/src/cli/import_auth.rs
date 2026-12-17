// Prompt: prompts/cli/accounts-cli.prompt.md

//! Local Codex/Claude credential reading, ANSI-wrapped token unwrapping, provider detection,
//! symlink guards, and refresh_token scrubbing matching `src/accounts/import-auth.mjs`.

use super::format::extract_codex_email;
use crate::cloud::state::{local_claude_paths, local_codex_home, pdd_managed_codex_home};
use crate::config::wrapper_native_parity::{classify_claude_enrollment, ClaudeEnrollmentInput};
use crate::core::types::{now_epoch_ms, parse_iso_to_epoch_ms, CloudAccountsError};
use pdd_infra::fs_safe::{is_path_at_or_inside, resolve_absolute, write_atomic_private};
use pdd_infra::redact::{remember_secret, remember_secrets_from_json};
use regex::Regex;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

pub fn strip_ansi_text(raw: &str) -> String {
    static OSC_RE: OnceLock<Regex> = OnceLock::new();
    static CSI_RE: OnceLock<Regex> = OnceLock::new();
    static ESC_RE: OnceLock<Regex> = OnceLock::new();
    let osc = OSC_RE.get_or_init(|| Regex::new(r"\x1b\][^\x07\x1b]*(?:\x07|\x1b\\)").expect("re"));
    let csi = CSI_RE.get_or_init(|| Regex::new(r"\x1b\[[0-?]*[ -/]*[@-~]").expect("re"));
    let esc = ESC_RE.get_or_init(|| Regex::new(r"\x1b[@-Z\\-_]").expect("re"));
    let s = osc.replace_all(raw, "");
    let s = csi.replace_all(&s, "");
    let s = esc.replace_all(&s, "");
    s.replace("\r\n", "\n").replace('\r', "\n")
}

fn unwrap_claude_token_lines(clean_text: &str) -> String {
    static TAIL_RE: OnceLock<Regex> = OnceLock::new();
    static CONT_RE: OnceLock<Regex> = OnceLock::new();
    let tail_re =
        TAIL_RE.get_or_init(|| Regex::new(r"(sk-ant-oat[A-Za-z0-9_-]{8,})\s*$").expect("re"));
    let cont_re = CONT_RE.get_or_init(|| Regex::new(r"^\s*([A-Za-z0-9_-]+)\s*$").expect("re"));

    let lines: Vec<&str> = clean_text.split('\n').collect();
    let mut out = Vec::with_capacity(lines.len());
    let mut i = 0;
    while i < lines.len() {
        let mut cur = lines[i].to_string();
        let tail_len = tail_re
            .captures(&cur)
            .and_then(|caps| caps.get(1))
            .map(|m| m.as_str().len());
        if let Some(mut tok_len) = tail_len {
            if cur.trim_end().len() >= 50 || tok_len >= 45 {
                cur = cur.trim_end().to_string();
                while i + 1 < lines.len() {
                    let Some(cont_caps) = cont_re.captures(lines[i + 1]) else {
                        break;
                    };
                    let frag = cont_caps.get(1).map(|m| m.as_str()).unwrap_or("");
                    if tok_len >= 95
                        && !frag
                            .bytes()
                            .any(|b| b.is_ascii_digit() || b == b'_' || b == b'-')
                    {
                        break;
                    }
                    cur.push_str(frag);
                    tok_len += frag.len();
                    i += 1;
                }
            }
        }
        out.push(cur);
        i += 1;
    }
    out.join("\n")
}

pub fn extract_claude_token(text: &str) -> Option<String> {
    static TOK_RE: OnceLock<Regex> = OnceLock::new();
    let re = TOK_RE.get_or_init(|| Regex::new(r"\b(sk-ant-oat[A-Za-z0-9_-]{8,})\b").expect("re"));
    let unwrapped = unwrap_claude_token_lines(&strip_ansi_text(text));
    re.captures(&unwrapped)
        .and_then(|c| c.get(1))
        .map(|m| m.as_str().to_string())
}

fn remember_codex_payload_secrets(raw: &Value) {
    remember_secrets_from_json(raw);
    if let Some(tokens) = raw.get("tokens").and_then(Value::as_object) {
        for val in tokens.values() {
            if let Some(s) = val.as_str() {
                if s.len() >= 8 {
                    remember_secret(s);
                }
            }
        }
    }
}

fn remember_claude_payload_secrets(parsed: &Value) {
    static KEY_RE: OnceLock<Regex> = OnceLock::new();
    remember_secrets_from_json(parsed);
    if let Some(env_val) = parsed.get("env") {
        remember_secrets_from_json(env_val);
    }
    for k in ["oauth_token", "claude_oauth_token"] {
        if let Some(s) = parsed.get(k).and_then(Value::as_str) {
            if !s.trim().is_empty() {
                remember_secret(s);
                remember_secret(s.trim());
            }
        }
    }
    if let Some(oauth) = parsed.get("claudeAiOauth").and_then(Value::as_object) {
        remember_secrets_from_json(&Value::Object(oauth.clone()));
        let key_re =
            KEY_RE.get_or_init(|| Regex::new(r"(?i)token|secret|key|credential").expect("re"));
        for (k, v) in oauth {
            if let Some(s) = v.as_str() {
                let t = s.trim();
                if !t.is_empty() && (key_re.is_match(k) || t.starts_with("sk-")) {
                    remember_secret(s);
                    remember_secret(t);
                }
            }
        }
    }
}

fn parse_claude_expires_at_ms(val: &Value) -> Option<i64> {
    static NUM_RE: OnceLock<Regex> = OnceLock::new();
    match val {
        Value::Number(n) => n.as_f64().filter(|f| f.is_finite()).map(|f| f as i64),
        Value::String(s) => {
            let t = s.trim();
            if t.is_empty() {
                return None;
            }
            let num_re = NUM_RE.get_or_init(|| Regex::new(r"^-?\d+(?:\.\d+)?$").expect("re"));
            if num_re.is_match(t) {
                t.parse::<f64>()
                    .ok()
                    .filter(|f| f.is_finite())
                    .map(|f| f as i64)
            } else {
                parse_iso_to_epoch_ms(t)
            }
        }
        _ => None,
    }
}

pub fn parse_claude_token_text(
    raw_text: &str,
    target: &str,
    now_ms: i64,
    allow_bare_token: bool,
) -> Result<Option<String>, CloudAccountsError> {
    if let Ok(parsed) = serde_json::from_str::<Value>(raw_text) {
        remember_claude_payload_secrets(&parsed);
        if let Some(obj) = parsed.as_object() {
            let candidate = obj
                .get("env")
                .and_then(|e| e.get("CLAUDE_CODE_OAUTH_TOKEN"))
                .or_else(|| obj.get("oauth_token"))
                .or_else(|| obj.get("claude_oauth_token"))
                .and_then(Value::as_str);
            if let Some(cand) = candidate.map(str::trim).filter(|s| !s.is_empty()) {
                if !cand.chars().any(char::is_whitespace) {
                    remember_secret(cand);
                    return Ok(Some(cand.to_string()));
                }
            }
            if let Some(oauth) = obj.get("claudeAiOauth").and_then(Value::as_object) {
                if let Some(raw_exp) = oauth.get("expiresAt") {
                    let is_empty_str = raw_exp.as_str().is_some_and(|s| s.trim().is_empty());
                    if !raw_exp.is_null() && !is_empty_str {
                        let exp_ms = parse_claude_expires_at_ms(raw_exp);
                        if exp_ms.is_none_or(|ms| ms <= now_ms + 60_000) {
                            return Err(CloudAccountsError::new(
                                format!(
                                    "{target} contains an expired short-lived Claude OAuth access token. Run pdd accounts add --provider claude or claude setup-token."
                                ),
                                "expired_local_login",
                            ));
                        }
                    }
                }
                if let Some(tok) = oauth
                    .get("accessToken")
                    .and_then(Value::as_str)
                    .map(str::trim)
                    .filter(|s| !s.is_empty() && !s.chars().any(char::is_whitespace))
                {
                    remember_secret(tok);
                    return Ok(Some(tok.to_string()));
                }
                return Ok(None);
            }
            if let Some(ext) = extract_claude_token(raw_text) {
                remember_secret(&ext);
                return Ok(Some(ext));
            }
            return Ok(None);
        }
        if let Some(s) = parsed.as_str() {
            let cand = extract_claude_token(s).or_else(|| {
                allow_bare_token
                    .then(|| s.trim().to_string())
                    .filter(|t| !t.is_empty())
            });
            if let Some(tok) = cand.filter(|t| !t.chars().any(char::is_whitespace)) {
                remember_secret(&tok);
                return Ok(Some(tok));
            }
        }
        return Ok(None);
    }

    let cand = extract_claude_token(raw_text).or_else(|| {
        allow_bare_token
            .then(|| raw_text.trim().to_string())
            .filter(|t| !t.is_empty())
    });
    if let Some(tok) = cand.filter(|t| !t.chars().any(char::is_whitespace)) {
        remember_secret(&tok);
        return Ok(Some(tok));
    }
    Ok(None)
}

fn has_claude_json_credentials(raw: &Value) -> bool {
    let Some(obj) = raw.as_object() else {
        return false;
    };
    if obj
        .get("env")
        .and_then(|e| e.get("CLAUDE_CODE_OAUTH_TOKEN"))
        .and_then(Value::as_str)
        .is_some_and(|s| !s.trim().is_empty())
    {
        return true;
    }
    if obj
        .get("oauth_token")
        .and_then(Value::as_str)
        .is_some_and(|s| !s.trim().is_empty())
        || obj
            .get("claude_oauth_token")
            .and_then(Value::as_str)
            .is_some_and(|s| !s.trim().is_empty())
    {
        return true;
    }
    if let Some(o) = obj.get("claudeAiOauth").and_then(Value::as_object) {
        return o
            .get("accessToken")
            .and_then(Value::as_str)
            .is_some_and(|s| !s.trim().is_empty())
            || o.contains_key("expiresAt")
            || o.get("refreshToken")
                .and_then(Value::as_str)
                .is_some_and(|s| !s.trim().is_empty());
    }
    false
}

pub struct CodexAuthBundle {
    auth_path: PathBuf,
    auth_json: Value,
    bundle: Value,
}

impl CodexAuthBundle {
    pub fn auth_path(&self) -> &Path {
        &self.auth_path
    }

    pub fn auth_json(&self) -> &Value {
        &self.auth_json
    }

    pub fn bundle(&self) -> &Value {
        &self.bundle
    }
}

pub fn read_codex_full_auth_bundle(
    env: &BTreeMap<String, String>,
    explicit_auth_path: Option<&Path>,
) -> Result<CodexAuthBundle, CloudAccountsError> {
    let auth_path = explicit_auth_path
        .map(Path::to_path_buf)
        .unwrap_or_else(|| local_codex_home(env).join("auth.json"));
    let raw_str = fs::read_to_string(&auth_path).map_err(|_| {
        CloudAccountsError::new(
            format!(
                "No Codex login found at {}. Run codex login first.",
                auth_path.display()
            ),
            "missing_local_login",
        )
    })?;
    let raw: Value = serde_json::from_str(&raw_str).map_err(|_| {
        CloudAccountsError::new(
            format!(
                "No Codex login found at {}. Run codex login first.",
                auth_path.display()
            ),
            "missing_local_login",
        )
    })?;
    remember_codex_payload_secrets(&raw);
    let Some(tokens) = raw.get("tokens").and_then(Value::as_object) else {
        return Err(CloudAccountsError::new(
            "Local Codex auth.json is missing OAuth tokens (access_token, refresh_token, id_token, account_id). Run codex login first.",
            "invalid_local_login",
        ));
    };
    let has_access = tokens
        .get("access_token")
        .and_then(Value::as_str)
        .is_some_and(|s| !s.trim().is_empty());
    let has_refresh = tokens
        .get("refresh_token")
        .and_then(Value::as_str)
        .is_some_and(|s| !s.trim().is_empty());
    if has_access && !has_refresh {
        return Err(CloudAccountsError::new(
            "Local Codex auth.json already has a stripped refresh token. Run pdd accounts add --provider codex to sign in fresh.",
            "already_stripped",
        ));
    }
    let missing: Vec<&str> = ["access_token", "refresh_token", "id_token", "account_id"]
        .into_iter()
        .filter(|k| {
            !tokens
                .get(*k)
                .and_then(Value::as_str)
                .is_some_and(|s| !s.trim().is_empty())
        })
        .collect();
    if !missing.is_empty() {
        let plural = if missing.len() > 1 { "s" } else { "" };
        return Err(CloudAccountsError::new(
            format!(
                "Local Codex auth.json is missing required OAuth token field{plural}: {}. Run codex login first.",
                missing.join(", ")
            ),
            "invalid_local_login",
        ));
    }

    let mut bundle = json!({
        "auth_json": {
            "OPENAI_API_KEY": raw.get("OPENAI_API_KEY").cloned().unwrap_or(Value::Null),
            "tokens": {
                "access_token": tokens["access_token"].as_str().unwrap_or("").trim(),
                "refresh_token": tokens["refresh_token"].as_str().unwrap_or("").trim(),
                "id_token": tokens["id_token"].as_str().unwrap_or("").trim(),
                "account_id": tokens["account_id"].as_str().unwrap_or("").trim(),
            }
        }
    });

    let email = extract_codex_email(&raw);
    if !email.is_empty() {
        bundle["provider_email"] = Value::String(email);
    }

    Ok(CodexAuthBundle {
        auth_path,
        auth_json: raw,
        bundle,
    })
}

pub fn read_local_claude_token(
    env: &BTreeMap<String, String>,
    extra_text: &str,
    now_ms: Option<i64>,
) -> Result<String, CloudAccountsError> {
    let now = now_ms.unwrap_or_else(now_epoch_ms);
    if !extra_text.trim().is_empty() {
        if let Some(tok) = parse_claude_token_text(extra_text, "stdin", now, false)? {
            return Ok(tok);
        }
    }
    if let Some(env_tok) = env
        .get("CLAUDE_CODE_OAUTH_TOKEN")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        remember_secret(env_tok);
        return Ok(env_tok.to_string());
    }
    let settings_path = local_claude_paths(env).settings_path().to_path_buf();
    let creds_path = settings_path
        .parent()
        .map(|p| p.join(".credentials.json"))
        .unwrap_or_else(|| PathBuf::from(".credentials.json"));
    for cand in [settings_path, creds_path] {
        if let Ok(raw) = fs::read_to_string(&cand) {
            if let Some(tok) = parse_claude_token_text(&raw, &cand.to_string_lossy(), now, false)? {
                return Ok(tok);
            }
        }
    }
    Err(CloudAccountsError::new(
        "No Claude OAuth token found. Run pdd accounts add --provider claude or claude setup-token, or pass CLAUDE_CODE_OAUTH_TOKEN.",
        "missing_local_login",
    ))
}

pub fn read_claude_token_from_path(
    from_path: &Path,
    now_ms: Option<i64>,
) -> Result<String, CloudAccountsError> {
    let now = now_ms.unwrap_or_else(now_epoch_ms);
    let is_dir = fs::metadata(from_path).is_ok_and(|m| m.file_type().is_dir());
    if is_dir {
        let settings_path = from_path.join("settings.json");
        let creds_path = from_path.join(".credentials.json");
        let mut found_any = false;
        let mut last_path = settings_path.clone();
        for p in [&settings_path, &creds_path] {
            if let Ok(raw) = fs::read_to_string(p) {
                found_any = true;
                last_path = p.clone();
                if let Some(tok) = parse_claude_token_text(&raw, &p.to_string_lossy(), now, false)?
                {
                    return Ok(tok);
                }
            }
        }
        if !found_any {
            return Err(CloudAccountsError::new(
                format!(
                    "No Claude token file found at {} or {}.",
                    settings_path.display(),
                    creds_path.display()
                ),
                "missing_local_login",
            ));
        }
        return Err(CloudAccountsError::new(
            format!(
                "No valid Claude OAuth token found in {}.",
                last_path.display()
            ),
            "invalid_local_login",
        ));
    }

    let raw = fs::read_to_string(from_path).map_err(|_| {
        CloudAccountsError::new(
            format!("No Claude token file found at {}.", from_path.display()),
            "missing_local_login",
        )
    })?;
    if let Some(tok) = parse_claude_token_text(&raw, &from_path.to_string_lossy(), now, true)? {
        return Ok(tok);
    }
    Err(CloudAccountsError::new(
        format!(
            "No valid Claude OAuth token found in {}.",
            from_path.display()
        ),
        "invalid_local_login",
    ))
}

/// Structured Claude enrollment bundle preserving full-scope refreshable OAuth
/// credentials when available alongside legacy setup-token fallback.
#[derive(Debug, Clone)]
pub struct ClaudeCredentialBundle {
    pub oauth_token: String,
    pub refresh_token: Option<String>,
    pub expires_at_ms: Option<i64>,
    pub enrollment_mode: String,
    pub inference_only: bool,
    pub scopes: Vec<String>,
    pub subscription_type: Option<String>,
    pub rate_limit_tier: Option<String>,
}

impl ClaudeCredentialBundle {
    pub fn to_upload_json(&self) -> Value {
        let mut obj = serde_json::Map::new();
        obj.insert("oauth_token".to_string(), json!(self.oauth_token));
        obj.insert("enrollment_mode".to_string(), json!(self.enrollment_mode));
        obj.insert("inference_only".to_string(), json!(self.inference_only));
        obj.insert("scopes".to_string(), json!(self.scopes));
        if let Some(rt) = self
            .refresh_token
            .as_deref()
            .map(str::trim)
            .filter(|s| !s.is_empty())
        {
            obj.insert("refresh_token".to_string(), json!(rt));
            if let Some(exp) = self.expires_at_ms {
                obj.insert("expires_at".to_string(), json!(exp));
            }
        }
        if let Some(ref st) = self.subscription_type {
            obj.insert("subscription_type".to_string(), json!(st));
        }
        if let Some(ref tier) = self.rate_limit_tier {
            obj.insert("rate_limit_tier".to_string(), json!(tier));
        }
        Value::Object(obj)
    }

    pub fn from_setup_token(oauth_token: String) -> Self {
        let classified = classify_claude_enrollment(&ClaudeEnrollmentInput {
            mode: "setup_token".to_string(),
            access_token: Some(oauth_token.clone()),
            has_refresh_token: false,
            scopes: Some(Vec::new()),
            subscription_type: None,
            rate_limit_tier: None,
        });
        Self {
            oauth_token,
            refresh_token: None,
            expires_at_ms: None,
            enrollment_mode: classified.mode.unwrap_or_else(|| "setup_token".to_string()),
            inference_only: classified.inference_only.unwrap_or(true),
            scopes: classified
                .scopes
                .unwrap_or_else(|| vec!["user:inference".to_string()]),
            subscription_type: classified.subscription_type.flatten(),
            rate_limit_tier: classified.rate_limit_tier.flatten(),
        }
    }
}

fn extract_string_array(val: Option<&Value>) -> Vec<String> {
    val.and_then(Value::as_array)
        .map(|arr| {
            arr.iter()
                .filter_map(Value::as_str)
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
                .collect()
        })
        .unwrap_or_default()
}

pub fn parse_claude_credential_bundle_text(
    raw_text: &str,
    target: &str,
    now_ms: i64,
    allow_bare_token: bool,
) -> Result<Option<ClaudeCredentialBundle>, CloudAccountsError> {
    if let Ok(parsed) = serde_json::from_str::<Value>(raw_text) {
        remember_claude_payload_secrets(&parsed);
        if let Some(obj) = parsed.as_object() {
            if let Some(oauth) = obj.get("claudeAiOauth").and_then(Value::as_object) {
                let refresh_token = oauth
                    .get("refreshToken")
                    .or_else(|| oauth.get("refresh_token"))
                    .and_then(Value::as_str)
                    .map(str::trim)
                    .filter(|s| !s.is_empty() && !s.chars().any(char::is_whitespace))
                    .map(String::from);
                if let Some(ref rt) = refresh_token {
                    remember_secret(rt);
                }
                let expires_at_ms = oauth.get("expiresAt").and_then(parse_claude_expires_at_ms);
                // Short-lived access tokens without a refresh token must not be expired.
                if refresh_token.is_none() {
                    if let Some(raw_exp) = oauth.get("expiresAt") {
                        let is_empty_str = raw_exp.as_str().is_some_and(|s| s.trim().is_empty());
                        if !raw_exp.is_null()
                            && !is_empty_str
                            && expires_at_ms.is_none_or(|ms| ms <= now_ms + 60_000)
                        {
                            return Err(CloudAccountsError::new(
                                format!(
                                    "{target} contains an expired short-lived Claude OAuth access token. Run pdd accounts add --provider claude or claude setup-token."
                                ),
                                "expired_local_login",
                            ));
                        }
                    }
                }
                if let Some(tok) = oauth
                    .get("accessToken")
                    .or_else(|| oauth.get("access_token"))
                    .and_then(Value::as_str)
                    .map(str::trim)
                    .filter(|s| !s.is_empty() && !s.chars().any(char::is_whitespace))
                {
                    remember_secret(tok);
                    let mode = if refresh_token.is_some() {
                        "full_oauth"
                    } else {
                        "setup_token"
                    };
                    let scopes = extract_string_array(oauth.get("scopes"));
                    let subscription_type = oauth
                        .get("subscriptionType")
                        .or_else(|| oauth.get("subscription_type"))
                        .and_then(Value::as_str)
                        .map(String::from);
                    let rate_limit_tier = oauth
                        .get("rateLimitTier")
                        .or_else(|| oauth.get("rate_limit_tier"))
                        .and_then(Value::as_str)
                        .map(String::from);
                    let classified = classify_claude_enrollment(&ClaudeEnrollmentInput {
                        mode: mode.to_string(),
                        access_token: Some(tok.to_string()),
                        has_refresh_token: refresh_token.is_some(),
                        scopes: Some(scopes),
                        subscription_type,
                        rate_limit_tier,
                    });
                    if !classified.ok {
                        return Err(CloudAccountsError::new(
                            format!("Invalid Claude OAuth bundle in {target}."),
                            "invalid_local_login",
                        ));
                    }
                    let stored_expires_at_ms = if refresh_token.is_some() {
                        expires_at_ms
                    } else {
                        None
                    };
                    return Ok(Some(ClaudeCredentialBundle {
                        oauth_token: tok.to_string(),
                        refresh_token,
                        expires_at_ms: stored_expires_at_ms,
                        enrollment_mode: classified.mode.unwrap_or_else(|| mode.to_string()),
                        inference_only: classified.inference_only.unwrap_or(mode != "full_oauth"),
                        scopes: classified.scopes.unwrap_or_default(),
                        subscription_type: classified.subscription_type.flatten(),
                        rate_limit_tier: classified.rate_limit_tier.flatten(),
                    }));
                }
            }
            // Top-level structured refreshable bundle (e.g. explicit JSON file with oauth_token + refresh_token).
            let top_access = obj
                .get("oauth_token")
                .or_else(|| obj.get("claude_oauth_token"))
                .or_else(|| obj.get("access_token"))
                .and_then(Value::as_str)
                .map(str::trim)
                .filter(|s| !s.is_empty() && !s.chars().any(char::is_whitespace));
            let top_refresh = obj
                .get("refresh_token")
                .or_else(|| obj.get("refreshToken"))
                .and_then(Value::as_str)
                .map(str::trim)
                .filter(|s| !s.is_empty() && !s.chars().any(char::is_whitespace))
                .map(String::from);
            if let (Some(tok), Some(rt)) = (top_access, top_refresh) {
                remember_secret(tok);
                remember_secret(&rt);
                let classified = classify_claude_enrollment(&ClaudeEnrollmentInput {
                    mode: "full_oauth".to_string(),
                    access_token: Some(tok.to_string()),
                    has_refresh_token: true,
                    scopes: Some(extract_string_array(obj.get("scopes"))),
                    subscription_type: obj
                        .get("subscription_type")
                        .or_else(|| obj.get("subscriptionType"))
                        .and_then(Value::as_str)
                        .map(String::from),
                    rate_limit_tier: obj
                        .get("rate_limit_tier")
                        .or_else(|| obj.get("rateLimitTier"))
                        .and_then(Value::as_str)
                        .map(String::from),
                });
                if classified.ok {
                    return Ok(Some(ClaudeCredentialBundle {
                        oauth_token: tok.to_string(),
                        refresh_token: Some(rt),
                        expires_at_ms: obj
                            .get("expires_at")
                            .or_else(|| obj.get("expiresAt"))
                            .and_then(parse_claude_expires_at_ms),
                        enrollment_mode: "full_oauth".to_string(),
                        inference_only: false,
                        scopes: classified.scopes.unwrap_or_default(),
                        subscription_type: classified.subscription_type.flatten(),
                        rate_limit_tier: classified.rate_limit_tier.flatten(),
                    }));
                }
            }
        }
    }
    Ok(
        parse_claude_token_text(raw_text, target, now_ms, allow_bare_token)?
            .map(ClaudeCredentialBundle::from_setup_token),
    )
}

pub fn read_local_claude_credential_bundle(
    env: &BTreeMap<String, String>,
    piped_stdin: &str,
    now_ms: Option<i64>,
) -> Result<ClaudeCredentialBundle, CloudAccountsError> {
    let now = now_ms.unwrap_or_else(now_epoch_ms);
    if !piped_stdin.trim().is_empty() {
        if let Some(bundle) = parse_claude_credential_bundle_text(piped_stdin, "stdin", now, true)?
        {
            return Ok(bundle);
        }
    }
    if let Some(env_tok) = env
        .get("CLAUDE_CODE_OAUTH_TOKEN")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        remember_secret(env_tok);
        return Ok(ClaudeCredentialBundle::from_setup_token(
            env_tok.to_string(),
        ));
    }
    let settings_path = local_claude_paths(env).settings_path().to_path_buf();
    let creds_path = settings_path
        .parent()
        .map(|p| p.join(".credentials.json"))
        .unwrap_or_else(|| PathBuf::from(".credentials.json"));
    // Prefer full-scope OAuth credentials in .credentials.json if present and valid; fall back to settings.json.
    let mut first_err: Option<CloudAccountsError> = None;
    for cand in [creds_path, settings_path] {
        if let Ok(raw) = fs::read_to_string(&cand) {
            match parse_claude_credential_bundle_text(&raw, &cand.to_string_lossy(), now, false) {
                Ok(Some(bundle)) => return Ok(bundle),
                Ok(None) => {}
                Err(err) => {
                    if first_err.is_none() {
                        first_err = Some(err);
                    }
                }
            }
        }
    }
    if let Some(err) = first_err {
        return Err(err);
    }
    Err(CloudAccountsError::new(
        "No Claude OAuth token found. Run pdd accounts add --provider claude or claude setup-token, or pass CLAUDE_CODE_OAUTH_TOKEN.",
        "missing_local_login",
    ))
}

pub fn read_claude_credential_bundle_from_path(
    from_path: &Path,
    now_ms: Option<i64>,
) -> Result<ClaudeCredentialBundle, CloudAccountsError> {
    let now = now_ms.unwrap_or_else(now_epoch_ms);
    let is_dir = fs::metadata(from_path).is_ok_and(|m| m.file_type().is_dir());
    if is_dir {
        let settings_path = from_path.join("settings.json");
        let creds_path = from_path.join(".credentials.json");
        let mut found_any = false;
        let mut last_path = creds_path.clone();
        let mut first_err: Option<CloudAccountsError> = None;
        for p in [&creds_path, &settings_path] {
            if let Ok(raw) = fs::read_to_string(p) {
                found_any = true;
                last_path = p.clone();
                match parse_claude_credential_bundle_text(&raw, &p.to_string_lossy(), now, false) {
                    Ok(Some(bundle)) => return Ok(bundle),
                    Ok(None) => {}
                    Err(err) => {
                        if first_err.is_none() {
                            first_err = Some(err);
                        }
                    }
                }
            }
        }
        if let Some(err) = first_err {
            return Err(err);
        }
        if !found_any {
            return Err(CloudAccountsError::new(
                format!("No Claude credentials found in {}.", from_path.display()),
                "missing_local_login",
            ));
        }
        return Err(CloudAccountsError::new(
            format!(
                "No valid Claude OAuth token found in {}.",
                last_path.display()
            ),
            "invalid_local_login",
        ));
    }
    let raw = fs::read_to_string(from_path).map_err(|_| {
        CloudAccountsError::new(
            format!("No Claude token file found at {}.", from_path.display()),
            "missing_local_login",
        )
    })?;
    if let Some(bundle) =
        parse_claude_credential_bundle_text(&raw, &from_path.to_string_lossy(), now, true)?
    {
        return Ok(bundle);
    }
    Err(CloudAccountsError::new(
        format!(
            "No valid Claude OAuth token found in {}.",
            from_path.display()
        ),
        "invalid_local_login",
    ))
}

fn resolve_allowed_import_auth_file(
    auth_path: &Path,
    env: &BTreeMap<String, String>,
    action: &str,
) -> Result<PathBuf, CloudAccountsError> {
    let refuse = || {
        CloudAccountsError::new(
            format!(
                "Refusing to {action} symlinked Codex credential file: {}",
                auth_path.display()
            ),
            "symlink_refused",
        )
    };
    let real_target = fs::canonicalize(auth_path).map_err(|_| refuse())?;
    if !fs::metadata(&real_target).is_ok_and(|m| m.file_type().is_file()) {
        return Err(refuse());
    }
    if let Some(parent) = real_target.parent() {
        let dir_ok = fs::symlink_metadata(parent)
            .is_ok_and(|st| !st.file_type().is_symlink() && st.file_type().is_dir());
        if !dir_ok {
            return Err(refuse());
        }
    }
    let managed_home = pdd_managed_codex_home(env);
    if is_path_at_or_inside(&real_target, &managed_home) {
        return Err(refuse());
    }
    if let Ok(real_managed) = fs::canonicalize(&managed_home) {
        if is_path_at_or_inside(&real_target, &real_managed) {
            return Err(refuse());
        }
    }
    Ok(real_target)
}

pub struct ResolvedCodexImportSource {
    auth_path: PathBuf,
    probe_codex_home: Option<PathBuf>,
}

impl ResolvedCodexImportSource {
    pub fn auth_path(&self) -> &Path {
        &self.auth_path
    }

    pub fn probe_codex_home(&self) -> Option<&Path> {
        self.probe_codex_home.as_deref()
    }
}

pub fn resolve_codex_import_source(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    from_option: Option<&str>,
) -> Result<ResolvedCodexImportSource, CloudAccountsError> {
    let default_auth = local_codex_home(env).join("auth.json");
    let Some(from_str) = from_option.map(str::trim).filter(|s| !s.is_empty()) else {
        return Ok(ResolvedCodexImportSource {
            auth_path: default_auth,
            probe_codex_home: Some(local_codex_home(env)),
        });
    };
    let resolved = resolve_absolute(&cwd.join(from_str));
    if let Ok(st) = fs::symlink_metadata(&resolved) {
        if st.file_type().is_symlink() {
            return Err(CloudAccountsError::new(
                format!(
                    "Refusing to import symlinked Codex credential path: {}",
                    resolved.display()
                ),
                "symlink_refused",
            ));
        }
        if st.file_type().is_dir() {
            return Ok(ResolvedCodexImportSource {
                auth_path: resolved.join("auth.json"),
                probe_codex_home: Some(resolved),
            });
        }
    }
    Ok(ResolvedCodexImportSource {
        auth_path: resolved,
        probe_codex_home: None,
    })
}

pub fn assert_non_symlink_import_file(
    auth_path: &Path,
    env: &BTreeMap<String, String>,
) -> Result<PathBuf, CloudAccountsError> {
    if let Some(parent) = auth_path.parent() {
        if fs::symlink_metadata(parent).is_ok_and(|st| st.file_type().is_symlink()) {
            return Err(CloudAccountsError::new(
                format!(
                    "Refusing to import Codex credential file from symlinked directory: {}",
                    parent.display()
                ),
                "symlink_refused",
            ));
        }
    }
    match fs::symlink_metadata(auth_path) {
        Ok(st) if st.file_type().is_symlink() => {
            resolve_allowed_import_auth_file(auth_path, env, "import")
        }
        _ => Ok(auth_path.to_path_buf()),
    }
}

pub fn scrub_imported_codex_source_refresh_token(
    auth_path: &Path,
    uploaded_refresh_token: &str,
    env: &BTreeMap<String, String>,
) -> Result<bool, CloudAccountsError> {
    if let Some(dir) = auth_path.parent() {
        let dir_st = fs::symlink_metadata(dir)
            .map_err(|err| CloudAccountsError::new(err.to_string(), "io_error"))?;
        if dir_st.file_type().is_symlink() {
            return Err(CloudAccountsError::new(
                format!(
                    "Refusing to rewrite Codex credential file in symlinked directory: {}",
                    dir.display()
                ),
                "symlink_refused",
            ));
        }
        if !dir_st.file_type().is_dir() {
            return Err(CloudAccountsError::new(
                format!(
                    "Codex credential parent is not a directory: {}",
                    dir.display()
                ),
                "io_error",
            ));
        }
    }
    let st = fs::symlink_metadata(auth_path)
        .map_err(|err| CloudAccountsError::new(err.to_string(), "io_error"))?;
    let target_file = if st.file_type().is_symlink() {
        resolve_allowed_import_auth_file(auth_path, env, "rewrite")?
    } else if st.file_type().is_file() {
        auth_path.to_path_buf()
    } else {
        return Err(CloudAccountsError::new(
            format!(
                "Codex credential path is not a regular file: {}",
                auth_path.display()
            ),
            "io_error",
        ));
    };

    let raw_text = fs::read_to_string(&target_file)
        .map_err(|err| CloudAccountsError::new(err.to_string(), "io_error"))?;
    let mut parsed = serde_json::from_str::<Value>(&raw_text)
        .map_err(|err| CloudAccountsError::new(err.to_string(), "invalid_local_login"))?;
    remember_codex_payload_secrets(&parsed);
    let Some(refresh_token) = parsed.pointer_mut("/tokens/refresh_token") else {
        return Ok(false);
    };
    let Some(current_token) = refresh_token
        .as_str()
        .map(str::trim)
        .filter(|token| !token.is_empty())
    else {
        return Ok(false);
    };
    if current_token != uploaded_refresh_token {
        return Err(CloudAccountsError::new(
            "The source Codex refresh token changed during import.",
            "source_credentials_changed",
        ));
    }
    *refresh_token = Value::String(String::new());
    let mut text = serde_json::to_string_pretty(&parsed)
        .map_err(|err| CloudAccountsError::new(err.to_string(), "invalid_local_login"))?;
    text.push('\n');
    write_atomic_private(&target_file, text.as_bytes(), 0o700, 0o600)
        .map_err(|e| CloudAccountsError::new(e, "io_error"))?;
    Ok(true)
}

pub fn detect_import_provider(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    from_option: Option<&str>,
    now_ms: Option<i64>,
) -> Result<&'static str, CloudAccountsError> {
    if let Some(from_str) = from_option.map(str::trim).filter(|s| !s.is_empty()) {
        let resolved = resolve_absolute(&cwd.join(from_str));
        if let Some(parent) = resolved.parent() {
            if let Ok(pst) = fs::symlink_metadata(parent) {
                if pst.file_type().is_symlink() && metadata_uid(&pst) != 0 {
                    return Err(CloudAccountsError::new(
                        format!(
                            "Refusing to import credential file from symlinked directory: {}. Pass a real non-symlinked credential directory or file to --from, then rerun.",
                            parent.display()
                        ),
                        "symlink_refused",
                    ));
                }
            }
        }
        let raw_st = fs::symlink_metadata(&resolved).ok();
        if raw_st.as_ref().is_some_and(|s| s.file_type().is_symlink()) {
            return Err(CloudAccountsError::new(
                format!(
                    "Refusing to import symlinked credential path: {}. Pass the real credential file or directory path to --from (not a symlink), then rerun.",
                    resolved.display()
                ),
                "symlink_refused",
            ));
        }
        let check_regular = |p: &Path| -> Result<bool, CloudAccountsError> {
            match fs::symlink_metadata(p) {
                Ok(st) if st.file_type().is_symlink() => Err(CloudAccountsError::new(
                    format!(
                        "Refusing to import symlinked credential file: {}. Pass a real non-symlinked credential file to --from, then rerun.",
                        p.display()
                    ),
                    "symlink_refused",
                )),
                Ok(st) => Ok(st.file_type().is_file()),
                Err(_) => Ok(false),
            }
        };

        if raw_st.as_ref().is_some_and(|s| s.file_type().is_dir()) {
            let auth_cand = resolved.join("auth.json");
            if check_regular(&auth_cand)? {
                if let Ok(raw_text) = fs::read_to_string(&auth_cand) {
                    if let Ok(raw) = serde_json::from_str::<Value>(&raw_text) {
                        remember_codex_payload_secrets(&raw);
                        if raw.get("tokens").is_some_and(Value::is_object) {
                            return Ok("codex");
                        }
                    }
                }
            }
            for fname in ["settings.json", ".credentials.json"] {
                let cand = resolved.join(fname);
                if !check_regular(&cand)? {
                    continue;
                }
                if let Ok(txt) = fs::read_to_string(&cand) {
                    if let Ok(raw) = serde_json::from_str::<Value>(&txt) {
                        remember_claude_payload_secrets(&raw);
                        if has_claude_json_credentials(&raw) {
                            return Ok("claude");
                        }
                    }
                    if let Some(ext) = extract_claude_token(&txt) {
                        remember_secret(&ext);
                        return Ok("claude");
                    }
                }
            }
            return Ok("codex");
        }

        if !raw_st.as_ref().is_some_and(|s| s.file_type().is_file()) {
            return Ok("codex");
        }
        if let Ok(txt) = fs::read_to_string(&resolved) {
            if let Ok(raw) = serde_json::from_str::<Value>(&txt) {
                remember_codex_payload_secrets(&raw);
                remember_claude_payload_secrets(&raw);
                if raw.get("tokens").is_some_and(Value::is_object) {
                    return Ok("codex");
                }
                if has_claude_json_credentials(&raw) {
                    return Ok("claude");
                }
            }
            if let Some(ext) = extract_claude_token(&txt) {
                remember_secret(&ext);
                return Ok("claude");
            }
        }
        return Ok("codex");
    }

    if let Ok(raw_text) = fs::read_to_string(local_codex_home(env).join("auth.json")) {
        if let Ok(raw) = serde_json::from_str::<Value>(&raw_text) {
            remember_codex_payload_secrets(&raw);
            if let Some(t) = raw.get("tokens").and_then(Value::as_object) {
                if ["access_token", "refresh_token", "id_token", "account_id"]
                    .iter()
                    .all(|k| {
                        t.get(*k)
                            .and_then(Value::as_str)
                            .is_some_and(|s| !s.trim().is_empty())
                    })
                {
                    return Ok("codex");
                }
            }
        }
    }
    match read_local_claude_token(env, "", now_ms) {
        Ok(_) => return Ok("claude"),
        Err(err) if err.code() == "expired_local_login" => return Ok("claude"),
        Err(_) => {}
    }
    Ok("codex")
}

fn metadata_uid(meta: &std::fs::Metadata) -> u32 {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        meta.uid()
    }
    #[cfg(not(unix))]
    {
        let _ = meta;
        0
    }
}

#[cfg(test)]
mod claude_fallback_tests {
    use super::*;

    #[test]
    fn claude_bundle_reader_falls_back_to_settings_when_credentials_json_is_expired() {
        let tmp = tempfile::tempdir().unwrap();
        let claude_dir = tmp.path().join(".claude");
        fs::create_dir_all(&claude_dir).unwrap();
        let now_ms = 1_800_000_000_000i64;
        let expired_ms = now_ms - 60_000;

        // Expired short-lived OAuth token in .credentials.json
        fs::write(
            claude_dir.join(".credentials.json"),
            serde_json::json!({
                "claudeAiOauth": {
                    "accessToken": "sk-ant-oat01-expiredShortLivedToken000000000000",
                    "expiresAt": expired_ms
                }
            })
            .to_string(),
        )
        .unwrap();

        // Valid long-lived setup token in settings.json
        let valid_tok = "sk-ant-oat01-validFallbackSettingsToken00000000";
        fs::write(
            claude_dir.join("settings.json"),
            serde_json::json!({
                "env": {
                    "CLAUDE_CODE_OAUTH_TOKEN": valid_tok
                }
            })
            .to_string(),
        )
        .unwrap();

        let env = BTreeMap::from([("HOME".into(), tmp.path().display().to_string())]);
        let local_bundle = read_local_claude_credential_bundle(&env, "", Some(now_ms))
            .expect("should fall back from expired .credentials.json to valid settings.json");
        assert_eq!(local_bundle.oauth_token, valid_tok);

        let dir_bundle = read_claude_credential_bundle_from_path(&claude_dir, Some(now_ms))
            .expect("directory import should fall back from expired .credentials.json to valid settings.json");
        assert_eq!(dir_bundle.oauth_token, valid_tok);

        // When settings.json has no valid token, both surface the saved expired_local_login error.
        fs::write(claude_dir.join("settings.json"), "{}").unwrap();
        let err_local = read_local_claude_credential_bundle(&env, "", Some(now_ms)).unwrap_err();
        assert_eq!(err_local.code(), "expired_local_login");
        let err_dir =
            read_claude_credential_bundle_from_path(&claude_dir, Some(now_ms)).unwrap_err();
        assert_eq!(err_dir.code(), "expired_local_login");
    }

    #[test]
    fn non_refreshable_claude_bundle_omits_expires_at_while_refreshable_keeps_it() {
        let now_ms = 1_800_000_000_000i64;
        let future_ms = now_ms + 3_600_000;

        // (a) Non-refreshable (.credentials.json with accessToken + expiresAt, NO refreshToken)
        let non_refreshable_raw = serde_json::json!({
            "claudeAiOauth": {
                "accessToken": "sk-ant-oat01-nonRefreshableToken0000000000000000",
                "expiresAt": future_ms
            }
        })
        .to_string();
        let non_ref = parse_claude_credential_bundle_text(
            &non_refreshable_raw,
            ".credentials.json",
            now_ms,
            false,
        )
        .unwrap()
        .expect("should parse non-refreshable bundle");
        assert!(non_ref.refresh_token.is_none());
        assert!(non_ref.expires_at_ms.is_none());
        let non_ref_upload = non_ref.to_upload_json();
        assert!(
            non_ref_upload.get("expires_at").is_none(),
            "non-refreshable bundle must omit expires_at: {non_ref_upload}"
        );
        assert!(non_ref_upload.get("refresh_token").is_none());

        // (b) Refreshable (.credentials.json with accessToken + refreshToken + expiresAt)
        let refreshable_raw = serde_json::json!({
            "claudeAiOauth": {
                "accessToken": "sk-ant-oat01-refreshableToken000000000000000000",
                "refreshToken": "sk-ant-ort01-refreshToken00000000000000000000",
                "expiresAt": future_ms,
                "scopes": ["user:inference", "user:profile"]
            }
        })
        .to_string();
        let ref_bundle = parse_claude_credential_bundle_text(
            &refreshable_raw,
            ".credentials.json",
            now_ms,
            false,
        )
        .unwrap()
        .expect("should parse refreshable bundle");
        assert_eq!(ref_bundle.expires_at_ms, Some(future_ms));
        let ref_upload = ref_bundle.to_upload_json();
        assert_eq!(ref_upload["expires_at"], future_ms);
        assert_eq!(
            ref_upload["refresh_token"],
            "sk-ant-ort01-refreshToken00000000000000000000"
        );
    }
}

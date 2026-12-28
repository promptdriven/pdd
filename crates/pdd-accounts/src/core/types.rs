// Prompt: prompts/cli/login-pool.prompt.md

//! Core error type, pool environment constants/isolation, RFC 7914 scrypt, base64url, and time helpers.

use chrono::{DateTime, TimeZone, Utc};
use pdd_infra::redact::redact_secrets;
use regex::Regex;
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fmt;
use std::sync::OnceLock;
use std::time::{SystemTime, UNIX_EPOCH};

pub const KINDS: &[&str] = &["codex", "claude", "gemini", "agy"];
pub const CLOUD_PROVIDERS: &[&str] = &["codex", "claude", "agy"];
pub const ALL_CONFIG_VARS: &[&str] = &[
    "CODEX_HOME",
    "CLAUDE_CONFIG_DIR",
    "GEMINI_CLI_HOME",
    "ANTIGRAVITY_APP_DATA_DIR",
];
pub const ALL_FOLDER_KEYS: &[&str] = &[
    "codexHome",
    "claudeConfigDir",
    "geminiCliHome",
    "appDataDir",
    "configHome",
];
pub const POOL_FALLBACK_COOLDOWN_MS: i64 = 30 * 60 * 1000;

pub fn config_var_for_kind(kind: &str) -> Option<&'static str> {
    match kind {
        "codex" => Some("CODEX_HOME"),
        "claude" => Some("CLAUDE_CONFIG_DIR"),
        "gemini" => Some("GEMINI_CLI_HOME"),
        "agy" => Some("ANTIGRAVITY_APP_DATA_DIR"),
        _ => None,
    }
}

pub fn folder_key_for_kind(kind: &str) -> Option<&'static str> {
    match kind {
        "codex" => Some("codexHome"),
        "claude" => Some("claudeConfigDir"),
        "gemini" => Some("geminiCliHome"),
        "agy" => Some("appDataDir"),
        _ => None,
    }
}

pub fn is_managed_claude_gateway_url(url: &str) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| {
        Regex::new(r"(?i)/v1/(?:accounts/)?claude-gateway(?:/|$)").expect("valid regex")
    });
    re.is_match(url)
}

#[derive(Debug, Clone)]
pub struct CloudAccountsError {
    message: String,
    status: u16,
    code: String,
    // Boxed: keeps the error small (clippy::result_large_err).
    payload: Option<Box<Value>>,
    exit_code: i32,
    pre_redacted: bool,
    // Locally generated recovery hint (e.g. 401 token source advice), never server-supplied text.
    local_hint: Option<String>,
}

impl CloudAccountsError {
    pub fn new(message: impl AsRef<str>, code: impl Into<String>) -> Self {
        Self {
            message: redact_secrets(message.as_ref(), &[]),
            status: 0,
            code: code.into(),
            payload: None,
            exit_code: 1,
            pre_redacted: false,
            local_hint: None,
        }
    }

    /// Construct from an already-redacted `CloudTransportDiagnosis` whose variable host and
    /// detail fields were redacted individually so fixed remediation prose (such as
    /// `Check /etc/hosts`) is never mangled by short ambient environment secrets.
    pub fn from_transport_diagnosis(diag: pdd_infra::http::CloudTransportDiagnosis) -> Self {
        Self {
            message: diag.message,
            status: 0,
            code: diag.code.to_string(),
            payload: None,
            exit_code: 1,
            pre_redacted: true,
            local_hint: None,
        }
    }

    pub fn redacted_message(&self) -> String {
        if self.pre_redacted {
            self.message.clone()
        } else {
            redact_secrets(&self.message, &[])
        }
    }

    /// True when this error came from a locally diagnosed transport failure
    /// (DNS, TLS certificate, proxy, connection, or timeout — never untrusted HTTP text).
    pub fn is_transport_diagnosis(&self) -> bool {
        self.status == 0 && self.pre_redacted
    }

    pub fn with_status(mut self, status: u16) -> Self {
        self.status = status;
        self
    }

    pub fn with_local_hint(mut self, hint: impl Into<String>) -> Self {
        self.local_hint = Some(hint.into());
        self
    }

    pub fn local_hint(&self) -> Option<&str> {
        self.local_hint.as_deref()
    }

    pub fn with_payload(mut self, payload: Option<Value>) -> Self {
        self.payload = payload.map(Box::new);
        self
    }

    pub fn with_exit_code(mut self, exit_code: i32) -> Self {
        self.exit_code = exit_code;
        self
    }

    pub fn message(&self) -> &str {
        &self.message
    }

    pub fn status(&self) -> u16 {
        self.status
    }

    pub fn code(&self) -> &str {
        &self.code
    }

    pub fn payload(&self) -> Option<&Value> {
        self.payload.as_deref()
    }

    pub fn exit_code(&self) -> i32 {
        self.exit_code
    }
}

impl fmt::Display for CloudAccountsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for CloudAccountsError {}

/// Canonical login specification shared by Cloud pool and local pool.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoginSpec {
    id: String,
    kind: String,
    command: String,
    model: Option<String>,
    plan: Option<String>,
    credits: bool,
    allow_reset: bool,
    paused: bool,
    config_var: Option<String>,
    config_dir: Option<String>,
    env: BTreeMap<String, String>,
}

impl LoginSpec {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        id: String,
        kind: String,
        command: String,
        model: Option<String>,
        plan: Option<String>,
        credits: bool,
        allow_reset: bool,
        paused: bool,
        config_var: Option<String>,
        config_dir: Option<String>,
        env: BTreeMap<String, String>,
    ) -> Self {
        Self {
            id,
            kind,
            command,
            model,
            plan,
            credits,
            allow_reset,
            paused,
            config_var,
            config_dir,
            env,
        }
    }

    pub fn minimal(kind: &str) -> Self {
        Self {
            id: kind.to_string(),
            kind: kind.to_string(),
            command: kind.to_string(),
            model: None,
            plan: None,
            credits: false,
            allow_reset: false,
            paused: false,
            config_var: config_var_for_kind(kind).map(String::from),
            config_dir: None,
            env: BTreeMap::new(),
        }
    }

    pub fn id(&self) -> &str {
        &self.id
    }

    pub fn kind(&self) -> &str {
        &self.kind
    }

    pub fn command(&self) -> &str {
        &self.command
    }

    pub fn model(&self) -> Option<&str> {
        self.model.as_deref()
    }

    pub fn plan(&self) -> Option<&str> {
        self.plan.as_deref()
    }

    pub fn credits(&self) -> bool {
        self.credits
    }

    pub fn allow_reset(&self) -> bool {
        self.allow_reset
    }

    pub fn paused(&self) -> bool {
        self.paused
    }

    pub fn config_var(&self) -> Option<&str> {
        self.config_var.as_deref()
    }

    pub fn config_dir(&self) -> Option<&str> {
        self.config_dir.as_deref()
    }

    pub fn env(&self) -> &BTreeMap<String, String> {
        &self.env
    }

    pub fn is_credit_or_reset(&self) -> bool {
        self.credits || self.allow_reset
    }
}

pub fn is_credit_or_reset_json(entry: &Value) -> bool {
    entry.get("credits").and_then(Value::as_bool) == Some(true)
        || entry.get("allowReset").and_then(Value::as_bool) == Some(true)
        || entry.get("allow_reset").and_then(Value::as_bool) == Some(true)
}

/// Build an isolated child environment for one login entry, stripping cross-provider config vars,
/// ambient gateway grants, and PDD-managed Claude gateway URLs before applying login overrides.
pub fn login_environment(
    base_env: &BTreeMap<String, String>,
    login: Option<&LoginSpec>,
) -> BTreeMap<String, String> {
    let mut out = base_env.clone();
    for key in ALL_CONFIG_VARS {
        out.remove(*key);
    }
    for key in [
        "CLAUDECODE",
        "CLAUDE_CODE_OAUTH_TOKEN",
        "PDD_CODEX_GATEWAY_GRANT",
    ] {
        out.remove(key);
    }
    remove_herdr_pane_env(&mut out);
    if out
        .get("ANTHROPIC_BASE_URL")
        .is_some_and(|v| is_managed_claude_gateway_url(v))
    {
        out.remove("ANTHROPIC_BASE_URL");
    }
    if let Some(l) = login {
        if let (Some(var), Some(dir)) = (l.config_var(), l.config_dir()) {
            if !var.is_empty() && !dir.is_empty() {
                out.insert(var.to_string(), dir.to_string());
            }
        }
        for (k, v) in l.env() {
            out.insert(k.clone(), v.clone());
        }
    }
    out
}

pub fn now_epoch_ms() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis() as i64)
        .unwrap_or(0)
}

pub fn iso_from_epoch_ms(ms: i64) -> String {
    let dt: DateTime<Utc> = Utc
        .timestamp_millis_opt(ms)
        .single()
        .unwrap_or_else(|| Utc.timestamp_millis_opt(0).single().expect("epoch"));
    dt.format("%Y-%m-%dT%H:%M:%S%.3fZ").to_string()
}

pub fn parse_iso_to_epoch_ms(raw: &str) -> Option<i64> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return None;
    }
    DateTime::parse_from_rfc3339(trimmed)
        .ok()
        .map(|dt| dt.timestamp_millis())
}

const B64URL_ALPHABET: &[u8; 64] =
    b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";

pub fn base64url_encode(input: &[u8]) -> String {
    let mut out = String::with_capacity(input.len().div_ceil(3) * 4);
    for chunk in input.chunks(3) {
        let b0 = chunk[0] as u32;
        let b1 = if chunk.len() > 1 { chunk[1] as u32 } else { 0 };
        let b2 = if chunk.len() > 2 { chunk[2] as u32 } else { 0 };
        let n = (b0 << 16) | (b1 << 8) | b2;
        out.push(B64URL_ALPHABET[((n >> 18) & 0x3f) as usize] as char);
        out.push(B64URL_ALPHABET[((n >> 12) & 0x3f) as usize] as char);
        if chunk.len() > 1 {
            out.push(B64URL_ALPHABET[((n >> 6) & 0x3f) as usize] as char);
        }
        if chunk.len() > 2 {
            out.push(B64URL_ALPHABET[(n & 0x3f) as usize] as char);
        }
    }
    out
}

pub fn base64url_decode(input: &str) -> Option<Vec<u8>> {
    let mut vals = Vec::with_capacity(input.len());
    for b in input.bytes() {
        let v = match b {
            b'A'..=b'Z' => b - b'A',
            b'a'..=b'z' => b - b'a' + 26,
            b'0'..=b'9' => b - b'0' + 52,
            b'-' | b'+' => 62,
            b'_' | b'/' => 63,
            b'=' => continue,
            _ => return None,
        };
        vals.push(v);
    }
    let mut out = Vec::with_capacity(vals.len() * 3 / 4);
    for chunk in vals.chunks(4) {
        if chunk.len() < 2 {
            return None;
        }
        let n0 = chunk[0] as u32;
        let n1 = chunk[1] as u32;
        out.push(((n0 << 2) | (n1 >> 4)) as u8);
        if chunk.len() > 2 {
            let n2 = chunk[2] as u32;
            out.push((((n1 & 0x0f) << 4) | (n2 >> 2)) as u8);
            if chunk.len() > 3 {
                let n3 = chunk[3] as u32;
                out.push((((n2 & 0x03) << 6) | n3) as u8);
            }
        }
    }
    Some(out)
}

fn hmac_sha256(key: &[u8], data: &[u8]) -> [u8; 32] {
    let mut k_pad = [0u8; 64];
    if key.len() > 64 {
        let hashed = Sha256::digest(key);
        k_pad[..32].copy_from_slice(&hashed);
    } else {
        k_pad[..key.len()].copy_from_slice(key);
    }
    let mut ipad = [0x36u8; 64];
    let mut opad = [0x5cu8; 64];
    for i in 0..64 {
        ipad[i] ^= k_pad[i];
        opad[i] ^= k_pad[i];
    }
    let mut inner = Sha256::new();
    inner.update(ipad);
    inner.update(data);
    let inner_hash = inner.finalize();

    let mut outer = Sha256::new();
    outer.update(opad);
    outer.update(inner_hash);
    let out = outer.finalize();
    let mut res = [0u8; 32];
    res.copy_from_slice(&out);
    res
}

fn pbkdf2_hmac_sha256_iter1(password: &[u8], salt: &[u8], dk_len: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(dk_len);
    let blocks = dk_len.div_ceil(32);
    let mut msg = Vec::with_capacity(salt.len() + 4);
    for i in 1..=blocks {
        msg.clear();
        msg.extend_from_slice(salt);
        msg.extend_from_slice(&(i as u32).to_be_bytes());
        let u = hmac_sha256(password, &msg);
        let take = (dk_len - out.len()).min(32);
        out.extend_from_slice(&u[..take]);
    }
    out
}

fn salsa20_8_core(b: &mut [u8; 64]) {
    let mut x = [0u32; 16];
    for i in 0..16 {
        x[i] = u32::from_le_bytes([b[4 * i], b[4 * i + 1], b[4 * i + 2], b[4 * i + 3]]);
    }
    let orig = x;
    for _ in 0..4 {
        x[4] ^= x[0].wrapping_add(x[12]).rotate_left(7);
        x[8] ^= x[4].wrapping_add(x[0]).rotate_left(9);
        x[12] ^= x[8].wrapping_add(x[4]).rotate_left(13);
        x[0] ^= x[12].wrapping_add(x[8]).rotate_left(18);

        x[9] ^= x[5].wrapping_add(x[1]).rotate_left(7);
        x[13] ^= x[9].wrapping_add(x[5]).rotate_left(9);
        x[1] ^= x[13].wrapping_add(x[9]).rotate_left(13);
        x[5] ^= x[1].wrapping_add(x[13]).rotate_left(18);

        x[14] ^= x[10].wrapping_add(x[6]).rotate_left(7);
        x[2] ^= x[14].wrapping_add(x[10]).rotate_left(9);
        x[6] ^= x[2].wrapping_add(x[14]).rotate_left(13);
        x[10] ^= x[6].wrapping_add(x[2]).rotate_left(18);

        x[3] ^= x[15].wrapping_add(x[11]).rotate_left(7);
        x[7] ^= x[3].wrapping_add(x[15]).rotate_left(9);
        x[11] ^= x[7].wrapping_add(x[3]).rotate_left(13);
        x[15] ^= x[11].wrapping_add(x[7]).rotate_left(18);

        x[1] ^= x[0].wrapping_add(x[3]).rotate_left(7);
        x[2] ^= x[1].wrapping_add(x[0]).rotate_left(9);
        x[3] ^= x[2].wrapping_add(x[1]).rotate_left(13);
        x[0] ^= x[3].wrapping_add(x[2]).rotate_left(18);

        x[6] ^= x[5].wrapping_add(x[4]).rotate_left(7);
        x[7] ^= x[6].wrapping_add(x[5]).rotate_left(9);
        x[4] ^= x[7].wrapping_add(x[6]).rotate_left(13);
        x[5] ^= x[4].wrapping_add(x[7]).rotate_left(18);

        x[11] ^= x[10].wrapping_add(x[9]).rotate_left(7);
        x[8] ^= x[11].wrapping_add(x[10]).rotate_left(9);
        x[9] ^= x[8].wrapping_add(x[11]).rotate_left(13);
        x[10] ^= x[9].wrapping_add(x[8]).rotate_left(18);

        x[12] ^= x[15].wrapping_add(x[14]).rotate_left(7);
        x[13] ^= x[12].wrapping_add(x[15]).rotate_left(9);
        x[14] ^= x[13].wrapping_add(x[12]).rotate_left(13);
        x[15] ^= x[14].wrapping_add(x[13]).rotate_left(18);
    }
    for i in 0..16 {
        let sum = x[i].wrapping_add(orig[i]).to_le_bytes();
        b[4 * i..4 * i + 4].copy_from_slice(&sum);
    }
}

fn scrypt_block_mix(b: &[u8], out: &mut [u8], r: usize) {
    let mut x = [0u8; 64];
    x.copy_from_slice(&b[(2 * r - 1) * 64..2 * r * 64]);
    for i in 0..(2 * r) {
        let src = &b[i * 64..(i + 1) * 64];
        for j in 0..64 {
            x[j] ^= src[j];
        }
        salsa20_8_core(&mut x);
        let dest_idx = if i % 2 == 0 { i / 2 } else { r + i / 2 };
        out[dest_idx * 64..(dest_idx + 1) * 64].copy_from_slice(&x);
    }
}

fn scrypt_romix(b: &mut [u8], n: usize, r: usize) {
    let block_len = 128 * r;
    let mut v = vec![0u8; block_len * n];
    let mut x = b.to_vec();
    let mut y = vec![0u8; block_len];
    for i in 0..n {
        v[i * block_len..(i + 1) * block_len].copy_from_slice(&x);
        scrypt_block_mix(&x, &mut y, r);
        std::mem::swap(&mut x, &mut y);
    }
    let mask = (n - 1) as u64;
    for _ in 0..n {
        let off = (2 * r - 1) * 64;
        let j_val = u64::from_le_bytes([
            x[off],
            x[off + 1],
            x[off + 2],
            x[off + 3],
            x[off + 4],
            x[off + 5],
            x[off + 6],
            x[off + 7],
        ]);
        let j = (j_val & mask) as usize;
        let vj = &v[j * block_len..(j + 1) * block_len];
        for k in 0..block_len {
            x[k] ^= vj[k];
        }
        scrypt_block_mix(&x, &mut y, r);
        std::mem::swap(&mut x, &mut y);
    }
    b.copy_from_slice(&x);
}

/// RFC 7914 scrypt key derivation compatible with Node.js `crypto.scryptSync`.
pub fn scrypt_derive(
    password: &[u8],
    salt: &[u8],
    n: usize,
    r: usize,
    p: usize,
    dk_len: usize,
) -> Vec<u8> {
    let block_len = 128 * r;
    let mut b = pbkdf2_hmac_sha256_iter1(password, salt, p * block_len);
    for i in 0..p {
        scrypt_romix(&mut b[i * block_len..(i + 1) * block_len], n, r);
    }
    pbkdf2_hmac_sha256_iter1(password, &b, dk_len)
}

/// Strip ANSI CSI escape sequences and ASCII control characters, collapsing whitespace into
/// single spaces so untrusted labels/logins can never inject terminal escapes or extra lines.
pub fn sanitize_inline_text(value: Option<&str>) -> String {
    let Some(raw) = value else {
        return String::new();
    };
    let chars: Vec<char> = raw.chars().collect();
    let mut out = String::with_capacity(raw.len());
    let mut i = 0;
    while i < chars.len() {
        let code = chars[i] as u32;
        if code == 0x1b && chars.get(i + 1).is_some_and(|&c| c as u32 == 0x5b) {
            i += 2;
            while i < chars.len() {
                let c = chars[i] as u32;
                i += 1;
                if (0x40..=0x7e).contains(&c) {
                    break;
                }
            }
            continue;
        }
        if code < 0x20 || code == 0x7f {
            out.push(' ');
        } else {
            out.push(chars[i]);
        }
        i += 1;
    }
    let mut collapsed = String::with_capacity(out.len());
    let mut in_space = false;
    for ch in out.trim().chars() {
        if ch.is_whitespace() {
            if !in_space {
                collapsed.push(' ');
                in_space = true;
            }
        } else {
            collapsed.push(ch);
            in_space = false;
        }
    }
    collapsed
}

pub fn sanitize_status_text(value: Option<&str>) -> String {
    sanitize_inline_text(value)
}

pub fn remove_env_key_for_platform(
    env: &mut std::collections::BTreeMap<String, String>,
    key: &str,
    is_windows: bool,
) {
    if is_windows {
        env.retain(|name, _| !name.eq_ignore_ascii_case(key));
    } else {
        env.remove(key);
    }
}

pub fn get_env_key_for_platform<'a>(
    env: &'a std::collections::BTreeMap<String, String>,
    key: &str,
    is_windows: bool,
) -> Option<&'a str> {
    if let Some(v) = env.get(key) {
        return Some(v.as_str());
    }
    if is_windows {
        env.iter()
            .find(|(name, _)| name.eq_ignore_ascii_case(key))
            .map(|(_, v)| v.as_str())
    } else {
        None
    }
}

pub fn get_env_key<'a>(
    env: &'a std::collections::BTreeMap<String, String>,
    key: &str,
) -> Option<&'a str> {
    get_env_key_for_platform(env, key, cfg!(windows))
}

pub const HERDR_PANE_ENV_KEYS: [&str; 5] = [
    "HERDR_PDD_WRAPPER",
    "HERDR_PDD_WRAPPER_PID",
    "HERDR_ENV",
    "HERDR_PANE_ID",
    "HERDR_SOCKET_PATH",
];

/// Herdr reporting keys stripped from ephemeral/non-interactive wrapper children while
/// preserving `HERDR_PANE_ID` passively so `pdd accounts whoami` still sees the parent pane.
pub const HERDR_REPORTING_ENV_KEYS: [&str; 4] = [
    "HERDR_PDD_WRAPPER",
    "HERDR_PDD_WRAPPER_PID",
    "HERDR_ENV",
    "HERDR_SOCKET_PATH",
];

pub fn remove_herdr_pdd_wrapper(env: &mut std::collections::BTreeMap<String, String>) {
    remove_env_key_for_platform(env, "HERDR_PDD_WRAPPER", cfg!(windows));
    remove_env_key_for_platform(env, "HERDR_PDD_WRAPPER_PID", cfg!(windows));
}

pub fn remove_herdr_reporting_env_for_platform(
    env: &mut std::collections::BTreeMap<String, String>,
    is_windows: bool,
) {
    for key in HERDR_REPORTING_ENV_KEYS {
        remove_env_key_for_platform(env, key, is_windows);
    }
}

pub fn remove_herdr_reporting_env(env: &mut std::collections::BTreeMap<String, String>) {
    remove_herdr_reporting_env_for_platform(env, cfg!(windows));
}

pub fn remove_herdr_pane_env_for_platform(
    env: &mut std::collections::BTreeMap<String, String>,
    is_windows: bool,
) {
    for key in HERDR_PANE_ENV_KEYS {
        remove_env_key_for_platform(env, key, is_windows);
    }
}

pub fn remove_herdr_pane_env(env: &mut std::collections::BTreeMap<String, String>) {
    remove_herdr_pane_env_for_platform(env, cfg!(windows));
}

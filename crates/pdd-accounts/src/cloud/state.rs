// Prompt: prompts/cli/login-pool.prompt.md

//! Local `accounts-state.json` persistence, managed/user path resolution,
//! scrypt Claude token fingerprinting, and Codex auth bundle sanitization.

use super::classify::{
    account_reauth_recovered, is_account_reauth_unresolved, is_reauth_required_account,
};
use crate::core::types::{
    base64url_decode, iso_from_epoch_ms, now_epoch_ms, parse_iso_to_epoch_ms, scrypt_derive,
    CLOUD_PROVIDERS,
};
use pdd_infra::fs_safe::{
    create_private_dir_atomic, current_uid, is_path_at_or_inside, open_options_mode,
    open_options_nofollow, read_json_object_quiet, resolve_absolute, resolve_pdd_state_base,
    write_atomic_private,
};
use pdd_infra::redact::{redact_secrets, remember_secret, remember_secrets_from_json};
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, OpenOptions};
use std::io::Read;
use std::path::{Component, Path, PathBuf};
use std::sync::OnceLock;
use uuid::Uuid;

fn strip_ansi_and_collapse(raw: &str) -> String {
    static CSI: OnceLock<Regex> = OnceLock::new();
    let stripped = CSI
        .get_or_init(|| Regex::new(r"\x1b\[[0-9;?]*[ -/]*[@-~]").expect("csi"))
        .replace_all(raw, "");
    let cleaned: String = stripped
        .chars()
        .map(|c| if c.is_control() { ' ' } else { c })
        .collect();
    cleaned.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn has_valid_email_shape(email: &str) -> bool {
    static EMAIL: OnceLock<Regex> = OnceLock::new();
    let shape =
        EMAIL.get_or_init(|| Regex::new(r"^[^@\s]+@[^@\s]+\.[^@\s]+$").expect("email shape"));
    email.chars().count() <= 254
        && !email.chars().any(char::is_control)
        && shape.is_match(email)
        && redact_secrets(email, &[]) == email
}

pub(crate) fn normalize_provider_email(raw: &str) -> Option<String> {
    let email = strip_ansi_and_collapse(raw).to_lowercase();
    has_valid_email_shape(&email).then_some(email)
}

pub(crate) fn account_provider_email(account: &Value) -> Option<String> {
    if account.get("is_owner").and_then(Value::as_bool) == Some(false)
        || account.get("revoked").and_then(Value::as_bool) == Some(true)
    {
        return None;
    }
    normalize_provider_email(account.get("provider_email")?.as_str()?)
}

fn account_email_metadata(account: &Value) -> Option<Value> {
    account.get("provider_email")?;
    Some(account_provider_email(account).map_or(Value::Null, Value::String))
}

pub(in crate::cloud) fn accounts_state_path(env: &BTreeMap<String, String>) -> PathBuf {
    resolve_pdd_state_base(env).join("accounts-state.json")
}

/// Lock the stable sibling file, since saving state replaces the JSON inode.
pub(crate) fn lock_cloud_accounts_state(env: &BTreeMap<String, String>) -> std::io::Result<File> {
    let base = resolve_pdd_state_base(env);
    create_private_dir_atomic(&base, true)?;
    let mut options = OpenOptions::new();
    options.read(true).write(true).create(true).truncate(false);
    open_options_mode(&mut options, 0o600);
    open_options_nofollow(&mut options);
    let lock = options.open(base.join("accounts-state.lock"))?;
    if !lock.metadata()?.is_file() {
        return Err(std::io::Error::other(
            "accounts state lock must be a regular file",
        ));
    }
    lock.lock()?;
    Ok(lock)
}

pub fn pdd_managed_codex_home(env: &BTreeMap<String, String>) -> PathBuf {
    resolve_pdd_state_base(env).join("codex-home")
}

pub fn managed_codex_auth_path(env: &BTreeMap<String, String>) -> PathBuf {
    pdd_managed_codex_home(env).join("auth.json")
}

pub fn managed_codex_config_path(env: &BTreeMap<String, String>) -> PathBuf {
    pdd_managed_codex_home(env).join("config.toml")
}

fn pdd_managed_claude_home(env: &BTreeMap<String, String>) -> PathBuf {
    resolve_pdd_state_base(env).join("claude-home")
}

pub fn managed_claude_settings_path(env: &BTreeMap<String, String>) -> PathBuf {
    pdd_managed_claude_home(env).join("settings.json")
}

pub(crate) const AGY_SESSION_METADATA_FILE: &str = "session.json";
const MAX_AGY_SESSION_METADATA_BYTES: u64 = 64 * 1024;

#[derive(Serialize, Deserialize)]
pub(crate) struct AgySessionMetadata {
    personal_home: String,
    pid: u32,
}

impl AgySessionMetadata {
    pub(crate) fn new(personal_home: &Path, pid: u32) -> Self {
        Self {
            personal_home: personal_home.to_string_lossy().into_owned(),
            pid,
        }
    }

    pub(crate) fn personal_home(&self) -> &str {
        &self.personal_home
    }

    pub(crate) fn pid(&self) -> u32 {
        self.pid
    }
}

fn is_strict_private_dir(path: &Path, expected_uid: u32) -> bool {
    let Ok(meta) = fs::symlink_metadata(path) else {
        return false;
    };
    if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::{MetadataExt, PermissionsExt};
        if meta.uid() != expected_uid || (meta.permissions().mode() & 0o777) != 0o700 {
            return false;
        }
    }
    #[cfg(not(unix))]
    let _ = expected_uid;
    true
}

fn has_safe_ancestors(target: &Path, expected_uid: u32) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let mut cursor = target.parent();
        while let Some(ancestor) = cursor {
            if ancestor.parent().is_none() || ancestor.parent() == Some(ancestor) {
                break;
            }
            match fs::symlink_metadata(ancestor) {
                Ok(meta) => {
                    if meta.file_type().is_symlink() {
                        let uid = meta.uid();
                        if uid != 0 && uid != expected_uid {
                            return false;
                        }
                    }
                }
                Err(_) => return false,
            }
            cursor = ancestor.parent();
        }
    }
    #[cfg(not(unix))]
    let _ = (target, expected_uid);
    true
}

fn read_strict_session_metadata(path: &Path, expected_uid: u32) -> Option<AgySessionMetadata> {
    let lstat = fs::symlink_metadata(path).ok()?;
    if lstat.file_type().is_symlink() || !lstat.file_type().is_file() {
        return None;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::{MetadataExt, PermissionsExt};
        if lstat.uid() != expected_uid || (lstat.permissions().mode() & 0o777) != 0o600 {
            return None;
        }
    }
    let mut opts = fs::OpenOptions::new();
    opts.read(true);
    open_options_nofollow(&mut opts);
    let file = opts.open(path).ok()?;
    let fstat = file.metadata().ok()?;
    if !fstat.file_type().is_file() {
        return None;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::{MetadataExt, PermissionsExt};
        if fstat.uid() != expected_uid
            || (fstat.permissions().mode() & 0o777) != 0o600
            || (fstat.dev(), fstat.ino()) != (lstat.dev(), lstat.ino())
        {
            return None;
        }
    }
    #[cfg(not(unix))]
    let _ = expected_uid;
    if fstat.len() > MAX_AGY_SESSION_METADATA_BYTES {
        return None;
    }
    let mut buf = Vec::new();
    file.take(MAX_AGY_SESSION_METADATA_BYTES + 1)
        .read_to_end(&mut buf)
        .ok()?;
    if buf.len() as u64 > MAX_AGY_SESSION_METADATA_BYTES {
        return None;
    }
    let parsed: AgySessionMetadata = serde_json::from_slice(&buf).ok()?;
    if parsed.pid() == 0 || parsed.personal_home().trim().is_empty() {
        return None;
    }
    Some(parsed)
}

fn resolve_verified_agy_session_personal_home(env: &BTreeMap<String, String>) -> Option<PathBuf> {
    let raw_home = env
        .get("HOME")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())?;
    let raw_path = Path::new(raw_home);
    if !raw_path.is_absolute()
        || raw_path
            .components()
            .any(|c| matches!(c, Component::ParentDir))
    {
        return None;
    }
    let home_path = resolve_absolute(raw_path);
    let home_name = home_path.file_name().and_then(|n| n.to_str())?;
    let session_dir = home_path.parent()?;
    let session_name = session_dir.file_name()?.to_str()?;
    let runtime_root = session_dir.parent()?;
    let runtime_root_name = runtime_root.file_name().and_then(|n| n.to_str())?;
    let is_short_layout = home_name == "h"
        && runtime_root_name == "agy-rt"
        && session_name
            .strip_prefix("s-")
            .is_some_and(|hex| hex.len() == 8 && hex.bytes().all(|b| b.is_ascii_hexdigit()));
    let is_legacy_layout = home_name == "home"
        && runtime_root_name == "agy-runtime"
        && session_name
            .strip_prefix("session-")
            .is_some_and(|id| Uuid::parse_str(id).is_ok());
    if !is_short_layout && !is_legacy_layout {
        return None;
    }

    let expected_uid = current_uid();
    if !has_safe_ancestors(runtime_root, expected_uid)
        || !is_strict_private_dir(runtime_root, expected_uid)
        || !is_strict_private_dir(session_dir, expected_uid)
        || !is_strict_private_dir(&home_path, expected_uid)
    {
        return None;
    }

    let metadata =
        read_strict_session_metadata(&session_dir.join(AGY_SESSION_METADATA_FILE), expected_uid)?;
    let personal_path = Path::new(metadata.personal_home());
    if !personal_path.is_absolute()
        || personal_path
            .components()
            .any(|c| matches!(c, Component::ParentDir))
    {
        return None;
    }
    let personal_meta = fs::symlink_metadata(personal_path).ok()?;
    if personal_meta.file_type().is_symlink() || !personal_meta.file_type().is_dir() {
        return None;
    }

    let canon_runtime = fs::canonicalize(runtime_root).ok()?;
    let canon_personal = fs::canonicalize(personal_path).ok()?;
    if personal_path.starts_with(runtime_root) || canon_personal.starts_with(&canon_runtime) {
        return None;
    }

    let has_explicit_state_base = env
        .get("PDD_STATE_DIR")
        .map(|s| s.trim())
        .is_some_and(|s| !s.is_empty())
        || env
            .get("XDG_STATE_HOME")
            .map(|s| s.trim())
            .is_some_and(|s| !s.is_empty());
    let expected_runtime_root = if has_explicit_state_base {
        resolve_absolute(&resolve_pdd_state_base(env).join(runtime_root_name))
    } else {
        canon_personal
            .join(".local")
            .join("state")
            .join("pdd")
            .join(runtime_root_name)
    };
    let other_root_name = if runtime_root_name == "agy-rt" {
        "agy-runtime"
    } else {
        "agy-rt"
    };
    if let Some(state_parent) = expected_runtime_root.parent() {
        let other_root = state_parent.join(other_root_name);
        if personal_path.starts_with(&other_root)
            || fs::canonicalize(&other_root).is_ok_and(|c| canon_personal.starts_with(&c))
        {
            return None;
        }
    }
    if !is_strict_private_dir(&expected_runtime_root, expected_uid) {
        return None;
    }
    if fs::canonicalize(&expected_runtime_root).ok()? != canon_runtime {
        return None;
    }

    Some(canon_personal)
}

pub(crate) fn resolve_explicit_home_dir(env: &BTreeMap<String, String>) -> Option<PathBuf> {
    if let Some(personal) = resolve_verified_agy_session_personal_home(env) {
        return Some(personal);
    }
    env.get("HOME")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
}

pub(crate) fn resolve_home_dir_opt(env: &BTreeMap<String, String>) -> Option<PathBuf> {
    resolve_explicit_home_dir(env).or_else(dirs::home_dir)
}

pub fn resolve_home_dir(env: &BTreeMap<String, String>) -> PathBuf {
    resolve_home_dir_opt(env).unwrap_or_else(|| PathBuf::from("."))
}

pub fn claude_token_fingerprint(token: &str) -> String {
    let clean = token.trim();
    if clean.is_empty() {
        return String::new();
    }
    let derived = scrypt_derive(
        clean.as_bytes(),
        b"pdd-managed-claude-token-v1",
        16_384,
        8,
        1,
        32,
    );
    hex::encode(derived)
}

pub fn normalize_token_hashes(value: Option<&Value>) -> Vec<String> {
    static HEX64_RE: OnceLock<Regex> = OnceLock::new();
    let Some(arr) = value.and_then(Value::as_array) else {
        return Vec::new();
    };
    let re = HEX64_RE.get_or_init(|| Regex::new(r"^[a-fA-F0-9]{64}$").expect("re"));
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for item in arr {
        if let Some(s) = item.as_str().map(str::trim) {
            if re.is_match(s) {
                let lower = s.to_ascii_lowercase();
                if seen.insert(lower.clone()) {
                    out.push(lower);
                }
            }
        }
    }
    out
}

fn opt_str_val(obj: &Map<String, Value>, key: &str) -> Value {
    match obj.get(key).and_then(Value::as_str) {
        Some(s) => Value::String(s.to_string()),
        None => Value::Null,
    }
}

fn opt_nonempty_str_val(obj: &Map<String, Value>, key: &str) -> Value {
    match obj
        .get(key)
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
    {
        Some(s) => Value::String(s.to_string()),
        None => Value::Null,
    }
}

fn opt_finite_num_val(obj: &Map<String, Value>, key: &str) -> Value {
    match obj
        .get(key)
        .and_then(Value::as_f64)
        .filter(|v| v.is_finite())
    {
        Some(n) => obj.get(key).cloned().unwrap_or_else(|| json!(n)),
        None => Value::Null,
    }
}

fn normalize_active_entry(provider: &str, entry: &Map<String, Value>) -> Value {
    let account_id = entry
        .get("account_id")
        .and_then(Value::as_str)
        .unwrap_or("")
        .to_string();
    let label = entry
        .get("label")
        .and_then(Value::as_str)
        .map(String::from)
        .unwrap_or_else(|| account_id.clone());
    let state = entry
        .get("state")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .unwrap_or("ready")
        .to_string();
    let is_owner = entry
        .get("is_owner")
        .and_then(Value::as_bool)
        .map(Value::Bool)
        .unwrap_or(Value::Null);
    let auto_rotate = entry
        .get("auto_rotate")
        .and_then(Value::as_bool)
        .map(Value::Bool)
        .unwrap_or(Value::Null);
    let pinned_while_cooling = entry
        .get("pinned_while_cooling")
        .and_then(Value::as_bool)
        .map(Value::Bool)
        .unwrap_or(Value::Null);

    let mut out = match json!({
        "account_id": account_id,
        "label": label,
        "provider": provider,
        "is_owner": is_owner,
        "state": state,
        "lease_id": opt_str_val(entry, "lease_id"),
        "leased_at": opt_str_val(entry, "leased_at"),
        "expires_at": opt_str_val(entry, "expires_at"),
        "last_refresh_at": opt_str_val(entry, "last_refresh_at"),
        "access_token_expires_at": opt_str_val(entry, "access_token_expires_at"),
        "materialized_local": entry.get("materialized_local").and_then(Value::as_bool) == Some(true),
        "delivery_mode": opt_str_val(entry, "delivery_mode"),
        "anthropic_base_url": opt_str_val(entry, "anthropic_base_url"),
        "managed_anthropic_base_url": entry.get("managed_anthropic_base_url").and_then(Value::as_bool) == Some(true),
        "codex_gateway_url": opt_str_val(entry, "codex_gateway_url"),
        "codex_backend_api_url": opt_str_val(entry, "codex_backend_api_url"),
        "auto_rotate": auto_rotate,
        "pinned_while_cooling": pinned_while_cooling,
        "managed_codex_gateway": entry.get("managed_codex_gateway").and_then(Value::as_bool) == Some(true),
        "previous_codex_model_provider": opt_nonempty_str_val(entry, "previous_codex_model_provider"),
        "five_hour_used_percent": opt_finite_num_val(entry, "five_hour_used_percent"),
        "five_hour_reset_at": opt_str_val(entry, "five_hour_reset_at"),
        "weekly_used_percent": opt_finite_num_val(entry, "weekly_used_percent"),
        "weekly_reset_at": opt_str_val(entry, "weekly_reset_at"),
    }) {
        Value::Object(m) => m,
        _ => Map::new(),
    };
    if let Some(email) = entry.get("provider_email") {
        let email = email
            .as_str()
            .filter(|_| entry.get("is_owner").and_then(Value::as_bool) != Some(false))
            .and_then(normalize_provider_email);
        out.insert(
            "provider_email".to_string(),
            email.map_or(Value::Null, Value::String),
        );
    }
    for key in [
        "plan",
        "billing_status",
        "billing_issue_message",
        "next_reset_credit_expires_at",
    ] {
        if let Some(s) = entry
            .get(key)
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
        {
            out.insert(key.to_string(), Value::String(s.to_string()));
        }
    }
    if let Some(count) = entry.get("reset_credits_available").and_then(|v| {
        v.as_i64()
            .filter(|n| *n >= 0)
            .or_else(|| v.as_u64().and_then(|u| i64::try_from(u).ok()))
    }) {
        out.insert("reset_credits_available".to_string(), Value::from(count));
    }
    Value::Object(out)
}

pub(crate) fn reauth_recorded_since(mark: &Value, started_ms: i64) -> bool {
    mark["recorded_at"]
        .as_str()
        .or_else(|| mark["marked_at"].as_str())
        .and_then(parse_iso_to_epoch_ms)
        .is_some_and(|recorded| recorded >= started_ms)
}

fn normalize_reauth_map(source: Option<&Value>) -> Map<String, Value> {
    let mut reauth = Map::new();
    if let Some(obj) = source.and_then(Value::as_object) {
        for (acc_id, meta) in obj {
            if !acc_id.is_empty() {
                if let Some(m) = meta.as_object() {
                    let marked_at = m
                        .get("marked_at")
                        .and_then(Value::as_str)
                        .map(|s| Value::String(s.to_string()))
                        .unwrap_or(Value::Null);
                    let mut entry = json!({ "marked_at": marked_at });
                    for key in ["recorded_at", "last_refresh_at"] {
                        if let Some(time) = m.get(key).and_then(Value::as_str) {
                            entry[key] = json!(time);
                        }
                    }
                    reauth.insert(acc_id.clone(), entry);
                }
            }
        }
    }
    reauth
}

#[derive(Debug, Clone)]
pub struct CloudAccountsState {
    enrolled: bool,
    providers: Vec<String>,
    active: Map<String, Value>,
    cooling: Map<String, Value>,
    reauth: Map<String, Value>,
    sign_in_clearances: BTreeMap<String, i64>,
    managed_claude_token_hashes: Vec<String>,
    updated_at: Option<String>,
}

impl CloudAccountsState {
    pub fn empty() -> Self {
        Self {
            enrolled: false,
            providers: Vec::new(),
            active: Map::new(),
            cooling: Map::new(),
            reauth: Map::new(),
            sign_in_clearances: BTreeMap::new(),
            managed_claude_token_hashes: Vec::new(),
            updated_at: None,
        }
    }

    pub fn enrolled(&self) -> bool {
        self.enrolled
    }

    pub fn providers(&self) -> &[String] {
        &self.providers
    }

    pub fn active(&self) -> &Map<String, Value> {
        &self.active
    }

    pub fn active_for(&self, provider: &str) -> Option<&Map<String, Value>> {
        self.active.get(provider).and_then(Value::as_object)
    }

    pub fn cooling(&self) -> &Map<String, Value> {
        &self.cooling
    }

    pub fn reauth(&self) -> &Map<String, Value> {
        &self.reauth
    }

    pub(crate) fn sign_in_clearances(&self) -> &BTreeMap<String, i64> {
        &self.sign_in_clearances
    }

    pub(crate) fn sign_in_supersedes_fetch(&self, id: &str, fetch_started_ms: i64) -> bool {
        self.sign_in_clearances
            .get(id)
            .is_some_and(|cleared| *cleared >= fetch_started_ms)
    }

    pub fn managed_claude_token_hashes(&self) -> &[String] {
        &self.managed_claude_token_hashes
    }

    pub fn to_json_value(&self) -> Value {
        let mut obj = Map::new();
        obj.insert("enrolled".to_string(), Value::Bool(self.enrolled));
        if let Some(ref ts) = self.updated_at {
            obj.insert("updated_at".to_string(), Value::String(ts.clone()));
        }
        obj.insert(
            "providers".to_string(),
            Value::Array(self.providers.iter().cloned().map(Value::String).collect()),
        );
        obj.insert("active".to_string(), Value::Object(self.active.clone()));
        obj.insert("cooling".to_string(), Value::Object(self.cooling.clone()));
        if !self.reauth.is_empty() {
            obj.insert("reauth".to_string(), Value::Object(self.reauth.clone()));
        }
        if !self.sign_in_clearances.is_empty() {
            obj.insert(
                "sign_in_clearances".to_string(),
                json!(self.sign_in_clearances),
            );
        }
        if !self.managed_claude_token_hashes.is_empty() {
            obj.insert(
                "managed_claude_token_hashes".to_string(),
                Value::Array(
                    self.managed_claude_token_hashes
                        .iter()
                        .cloned()
                        .map(Value::String)
                        .collect(),
                ),
            );
        }
        Value::Object(obj)
    }
}

pub struct StateUpdate {
    pub enrolled: bool,
    pub providers: Vec<String>,
    pub active: Map<String, Value>,
    pub cooling: Map<String, Value>,
    pub reauth: Option<Map<String, Value>>,
    pub managed_claude_token_hashes: Option<Vec<String>>,
}

fn saved_active_entry<'a>(
    raw: &'a Map<String, Value>,
    provider: &str,
) -> Option<&'a Map<String, Value>> {
    let entry = raw.get("active")?.as_object()?.get(provider)?.as_object()?;
    entry
        .get("account_id")
        .and_then(Value::as_str)
        .filter(|id| !id.is_empty())?;
    Some(entry)
}

/// Returns the stored selection before filling any display defaults.
pub(crate) fn read_saved_active_entry(
    env: &BTreeMap<String, String>,
    provider: &str,
) -> Option<Map<String, Value>> {
    let raw = read_json_object_quiet(&accounts_state_path(env))?;
    saved_active_entry(&raw, provider).cloned()
}

pub fn read_cloud_accounts_state(env: &BTreeMap<String, String>) -> CloudAccountsState {
    let Some(raw) = read_json_object_quiet(&accounts_state_path(env)) else {
        return CloudAccountsState::empty();
    };
    let mut active = Map::new();
    for provider in CLOUD_PROVIDERS {
        if let Some(entry) = saved_active_entry(&raw, provider) {
            active.insert(
                (*provider).to_string(),
                normalize_active_entry(provider, entry),
            );
        }
    }
    let mut provider_set: Vec<String> = Vec::new();
    if let Some(arr) = raw.get("providers").and_then(Value::as_array) {
        for item in arr {
            if let Some(p) = item.as_str() {
                if CLOUD_PROVIDERS.contains(&p) && !provider_set.iter().any(|x| x == p) {
                    provider_set.push(p.to_string());
                }
            }
        }
    }
    for k in active.keys() {
        if !provider_set.iter().any(|x| x == k) {
            provider_set.push(k.clone());
        }
    }
    let cooling = raw
        .get("cooling")
        .and_then(Value::as_object)
        .cloned()
        .unwrap_or_default();
    let reauth = normalize_reauth_map(raw.get("reauth"));
    let sign_in_clearances = raw
        .get("sign_in_clearances")
        .and_then(Value::as_object)
        .into_iter()
        .flatten()
        .filter_map(|(id, value)| Some((id.clone(), value.as_i64()?)))
        .collect();
    let managed_claude_token_hashes =
        normalize_token_hashes(raw.get("managed_claude_token_hashes"));
    CloudAccountsState {
        enrolled: raw.get("enrolled").and_then(Value::as_bool) == Some(true),
        providers: provider_set,
        active,
        cooling,
        reauth,
        sign_in_clearances,
        managed_claude_token_hashes,
        updated_at: raw
            .get("updated_at")
            .and_then(Value::as_str)
            .map(String::from),
    }
}

pub fn write_cloud_accounts_state(
    update: &StateUpdate,
    env: &BTreeMap<String, String>,
    now_ms: Option<i64>,
) -> Result<CloudAccountsState, String> {
    let lock = lock_cloud_accounts_state(env).map_err(|err| err.to_string())?;
    write_locked_cloud_accounts_state(&lock, update, env, now_ms, None)
}

pub(crate) fn write_locked_cloud_accounts_state(
    lock: &File,
    update: &StateUpdate,
    env: &BTreeMap<String, String>,
    now_ms: Option<i64>,
    sign_in_clearance: Option<(&str, i64)>,
) -> Result<CloudAccountsState, String> {
    write_locked_cloud_accounts_state_inner(lock, update, env, now_ms, sign_in_clearance, None)
}

pub(crate) fn write_locked_cloud_accounts_state_pruning_clearances(
    lock: &File,
    update: &StateUpdate,
    env: &BTreeMap<String, String>,
    retain_clearance_ids: &BTreeSet<&str>,
) -> Result<CloudAccountsState, String> {
    write_locked_cloud_accounts_state_inner(
        lock,
        update,
        env,
        None,
        None,
        Some(retain_clearance_ids),
    )
}

fn write_locked_cloud_accounts_state_inner(
    _lock: &File,
    update: &StateUpdate,
    env: &BTreeMap<String, String>,
    now_ms: Option<i64>,
    sign_in_clearance: Option<(&str, i64)>,
    retain_clearance_ids: Option<&BTreeSet<&str>>,
) -> Result<CloudAccountsState, String> {
    let mut active = Map::new();
    for provider in CLOUD_PROVIDERS {
        if let Some(entry) = update.active.get(*provider).and_then(Value::as_object) {
            if entry
                .get("account_id")
                .and_then(Value::as_str)
                .is_some_and(|s| !s.is_empty())
            {
                active.insert(
                    (*provider).to_string(),
                    normalize_active_entry(provider, entry),
                );
            }
        }
    }
    let mut providers = Vec::new();
    for p in &update.providers {
        if CLOUD_PROVIDERS.contains(&p.as_str()) && !providers.iter().any(|x| x == p) {
            providers.push(p.clone());
        }
    }
    for k in active.keys() {
        if !providers.iter().any(|x| x == k) {
            providers.push(k.clone());
        }
    }

    let existing = read_cloud_accounts_state(env);
    let reauth = match &update.reauth {
        Some(r) => normalize_reauth_map(Some(&Value::Object(r.clone()))),
        None if update.enrolled || !providers.is_empty() => existing.reauth,
        None => Map::new(),
    };
    let mut sign_in_clearances = existing.sign_in_clearances;
    if let Some(retain) = retain_clearance_ids {
        sign_in_clearances.retain(|id, _| retain.contains(id.as_str()));
    }
    if let Some((id, cleared_at)) = sign_in_clearance {
        sign_in_clearances.insert(id.to_string(), cleared_at);
    }
    let hashes_raw = Value::Array(match &update.managed_claude_token_hashes {
        Some(hashes) => hashes.iter().cloned().map(Value::String).collect(),
        None => existing
            .managed_claude_token_hashes
            .into_iter()
            .map(Value::String)
            .collect(),
    });
    let managed_claude_token_hashes = normalize_token_hashes(Some(&hashes_raw));

    let state = CloudAccountsState {
        enrolled: update.enrolled,
        providers,
        active,
        cooling: update.cooling.clone(),
        reauth,
        sign_in_clearances,
        managed_claude_token_hashes,
        updated_at: Some(iso_from_epoch_ms(now_ms.unwrap_or_else(now_epoch_ms))),
    };
    let text = format!(
        "{}\n",
        serde_json::to_string_pretty(&state.to_json_value()).map_err(|e| e.to_string())?
    );
    write_atomic_private(&accounts_state_path(env), text.as_bytes(), 0o700, 0o600)?;
    Ok(state)
}

impl CloudAccountsState {
    pub(crate) fn resolve_account_reauth(
        &mut self,
        account: &Value,
        fetch_started_ms: Option<i64>,
    ) {
        let Some(id) = account["account_id"].as_str().filter(|id| !id.is_empty()) else {
            return;
        };
        if self.reauth.get(id).is_some_and(|mark| {
            !fetch_started_ms.is_some_and(|started| reauth_recorded_since(mark, started))
                && account_reauth_recovered(Some(account), None, mark, now_epoch_ms())
        }) {
            self.clear_account_reauth(id, account);
        }
    }

    fn clear_account_reauth(&mut self, account_id: &str, account: &Value) {
        let removed_mark = self.reauth.remove(account_id).is_some();
        if is_reauth_required_account(account) {
            return;
        }
        let cloud_state = account["state"]
            .as_str()
            .map(str::trim)
            .filter(|s| !s.is_empty());
        for entry in self.active.values_mut() {
            if entry["account_id"].as_str() != Some(account_id) {
                continue;
            }
            let was_revoked = entry["state"] == "reauth_required";
            if removed_mark || was_revoked {
                entry["materialized_local"] = Value::Bool(false);
            }
            if was_revoked {
                entry["state"] = json!(cloud_state.unwrap_or("ready"));
                if cloud_state.is_some_and(|state| state != "cooling") {
                    entry["pinned_while_cooling"] = Value::Null;
                }
            }
        }
    }
}

pub(crate) fn record_account_sign_in(account: &Value, env: &BTreeMap<String, String>, now_ms: i64) {
    let Some(account_id) = account["account_id"].as_str().filter(|id| !id.is_empty()) else {
        return;
    };
    let Ok(lock) = lock_cloud_accounts_state(env) else {
        return;
    };
    let mut current = read_cloud_accounts_state(env);
    current.clear_account_reauth(account_id, account);
    if let (Some(entry), Some(email)) = (
        account["provider"]
            .as_str()
            .and_then(|provider| current.active.get_mut(provider)),
        account_email_metadata(account),
    ) {
        if entry["account_id"].as_str() == Some(account_id)
            && entry.get("provider_email") != Some(&email)
        {
            if email.is_string() {
                entry["is_owner"] = Value::Bool(true);
            }
            entry["provider_email"] = email;
        }
    }
    let _ = write_locked_cloud_accounts_state(
        &lock,
        &StateUpdate {
            enrolled: current.enrolled,
            providers: current.providers,
            active: current.active,
            cooling: current.cooling,
            reauth: Some(current.reauth),
            managed_claude_token_hashes: Some(current.managed_claude_token_hashes),
        },
        env,
        Some(now_ms),
        Some((account_id, now_epoch_ms())),
    );
}

pub fn mark_local_account_reauth_required(
    account_id: &str,
    env: &BTreeMap<String, String>,
    now_ms: Option<i64>,
) -> Option<CloudAccountsState> {
    if account_id.is_empty() {
        return None;
    }
    let lock = lock_cloud_accounts_state(env).ok()?;
    let recorded_ms = now_epoch_ms();
    let now_iso = iso_from_epoch_ms(now_ms.unwrap_or(recorded_ms));
    let saved = read_cloud_accounts_state(env);
    let mut next_active = saved.active.clone();
    for entry in next_active.values_mut() {
        if let Some(obj) = entry.as_object_mut() {
            if obj.get("account_id").and_then(Value::as_str) == Some(account_id)
                && obj.get("state").and_then(Value::as_str) != Some("reauth_required")
            {
                obj.insert(
                    "state".to_string(),
                    Value::String("reauth_required".to_string()),
                );
            }
        }
    }
    let mut next_reauth = saved.reauth.clone();
    next_reauth.insert(
        account_id.to_string(),
        json!({
            "marked_at": now_iso,
            "recorded_at": iso_from_epoch_ms(recorded_ms),
        }),
    );
    write_locked_cloud_accounts_state(
        &lock,
        &StateUpdate {
            enrolled: saved.enrolled,
            providers: saved.providers,
            active: next_active,
            cooling: saved.cooling,
            reauth: Some(next_reauth),
            managed_claude_token_hashes: Some(saved.managed_claude_token_hashes),
        },
        env,
        now_ms,
        None,
    )
    .ok()
}

pub fn is_cloud_accounts_active(
    env: &BTreeMap<String, String>,
    pool_path: Option<&str>,
    provider: Option<&str>,
) -> bool {
    if pool_path.is_some_and(|p| !p.trim().is_empty()) {
        return false;
    }
    if let Some(prov) = provider {
        if !CLOUD_PROVIDERS.contains(&prov) {
            return false;
        }
    }
    let saved = read_cloud_accounts_state(env);
    if !saved.enrolled {
        return false;
    }
    if let Some(prov) = provider {
        return saved.providers.iter().any(|p| p == prov);
    }
    !saved.providers.is_empty() || !saved.active.is_empty()
}

pub fn strip_codex_auth_bundle(auth_json: &Value) -> Value {
    remember_secrets_from_json(auth_json);
    let tokens_obj = auth_json
        .get("tokens")
        .and_then(Value::as_object)
        .cloned()
        .unwrap_or_default();
    for val in tokens_obj.values() {
        if let Some(s) = val.as_str() {
            if s.len() >= 8 {
                remember_secret(s);
            }
        }
    }
    let has_oauth = tokens_obj
        .get("access_token")
        .and_then(Value::as_str)
        .is_some_and(|s| !s.trim().is_empty())
        || tokens_obj
            .get("id_token")
            .and_then(Value::as_str)
            .is_some_and(|s| !s.trim().is_empty());
    let auth_mode = auth_json
        .get("auth_mode")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(String::from)
        .or_else(|| has_oauth.then(|| "chatgpt".to_string()));

    let mut stripped_tokens = tokens_obj;
    let access_tok = stripped_tokens
        .get("access_token")
        .and_then(Value::as_str)
        .unwrap_or("")
        .to_string();
    let id_tok = stripped_tokens
        .get("id_token")
        .and_then(Value::as_str)
        .unwrap_or("")
        .to_string();
    let acc_id = stripped_tokens
        .get("account_id")
        .and_then(Value::as_str)
        .unwrap_or("")
        .to_string();
    stripped_tokens.insert("access_token".to_string(), Value::String(access_tok));
    stripped_tokens.insert("refresh_token".to_string(), Value::String(String::new()));
    stripped_tokens.insert("id_token".to_string(), Value::String(id_tok));
    stripped_tokens.insert("account_id".to_string(), Value::String(acc_id));

    let mut out = Map::new();
    if let Some(m) = auth_mode {
        out.insert("auth_mode".to_string(), Value::String(m));
    }
    out.insert(
        "OPENAI_API_KEY".to_string(),
        auth_json
            .get("OPENAI_API_KEY")
            .cloned()
            .unwrap_or(Value::Null),
    );
    out.insert("tokens".to_string(), Value::Object(stripped_tokens));
    if let Some(lr) = auth_json.get("last_refresh").and_then(Value::as_str) {
        out.insert("last_refresh".to_string(), Value::String(lr.to_string()));
    }
    Value::Object(out)
}

pub fn local_codex_home(env: &BTreeMap<String, String>) -> PathBuf {
    let default_home = resolve_home_dir(env).join(".codex");
    let explicit = env
        .get("CODEX_HOME")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty());
    let Some(exp) = explicit else {
        return default_home;
    };
    let exp_path = Path::new(exp);
    let mut managed_roots = vec![
        pdd_managed_codex_home(env),
        resolve_pdd_state_base(env).join("codex-runtime"),
    ];
    if let Some(rt) = env
        .get("PDD_CODEX_RUNTIME_ROOT")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        managed_roots.push(PathBuf::from(rt));
    }
    if managed_roots
        .iter()
        .any(|root| is_path_at_or_inside(exp_path, root))
    {
        default_home
    } else {
        PathBuf::from(exp)
    }
}

pub struct LocalClaudePaths {
    settings_path: PathBuf,
    onboarding_path: PathBuf,
}

impl LocalClaudePaths {
    pub fn settings_path(&self) -> &Path {
        &self.settings_path
    }

    pub fn onboarding_path(&self) -> &Path {
        &self.onboarding_path
    }
}

pub fn local_claude_paths(env: &BTreeMap<String, String>) -> LocalClaudePaths {
    let home = resolve_home_dir(env);
    let claude_dir = env
        .get("CLAUDE_CONFIG_DIR")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| home.join(".claude"));
    LocalClaudePaths {
        settings_path: claude_dir.join("settings.json"),
        onboarding_path: home.join(".claude.json"),
    }
}

fn extract_jwt_expires_at_iso(jwt: Option<&str>) -> Option<String> {
    let token = jwt?.trim();
    if token.is_empty() {
        return None;
    }
    let mut parts = token.split('.');
    let _header = parts.next()?;
    let payload_b64 = parts.next()?;
    let bytes = base64url_decode(payload_b64)?;
    let parsed: Value = serde_json::from_slice(&bytes).ok()?;
    let exp = parsed.get("exp").and_then(Value::as_f64)?;
    if exp.is_finite() && exp > 0.0 {
        Some(iso_from_epoch_ms((exp * 1000.0) as i64))
    } else {
        None
    }
}

#[derive(Default)]
pub struct SaveLeaseMetadataOptions {
    pub materialized_local: Option<bool>,
    pub managed_base_url: Option<bool>,
    pub managed_codex_gateway: Option<bool>,
    pub codex_gateway_url: Option<Option<String>>,
    pub previous_codex_model_provider: Option<Option<String>>,
    /// Seat state established by the caller's validated account selection.
    /// Used only when the lease reply omits `account.state`; it never
    /// overrides a state the reply actually reports.
    pub selection_state: Option<String>,
    /// Deliberate cooling-selection intent from `pdd accounts use`: `Some(true)`
    /// records the cooling pin, `Some(false)` clears it, and `None` keeps the
    /// lease-derived behavior.
    pub cooling_pin: Option<bool>,
    /// Explicit `--pin` hard-pin override from `pdd accounts use --pin`.
    pub explicit_pin: bool,
    pub now_ms: Option<i64>,
}

pub fn save_active_lease_metadata(
    lease_reply: &Value,
    env: &BTreeMap<String, String>,
    opts: &SaveLeaseMetadataOptions,
) -> Option<CloudAccountsState> {
    let account = lease_reply.get("account")?;
    let acc = account.as_object()?;
    let lease = lease_reply.get("lease")?.as_object()?;
    let provider = acc.get("provider")?.as_str()?;
    let account_id = acc.get("account_id")?.as_str()?;
    let lock = lock_cloud_accounts_state(env).ok()?;
    let current = read_cloud_accounts_state(env);
    let prev = current.active_for(provider);
    let now_ms = opts.now_ms.unwrap_or_else(now_epoch_ms);
    let now_iso = iso_from_epoch_ms(now_ms);

    let lease_refresh_at = lease
        .get("last_refresh_at")
        .or_else(|| {
            lease
                .get("codex_auth_json")
                .and_then(|v| v.get("last_refresh"))
        })
        .and_then(Value::as_str);
    let explicit_refresh_at = account["last_refresh_at"]
        .as_str()
        .or_else(|| account["refreshed_at"].as_str())
        .or(lease_refresh_at);

    let last_refresh_at = explicit_refresh_at
        .or_else(|| {
            prev.filter(|p| p.get("account_id").and_then(Value::as_str) == Some(account_id))
                .and_then(|p| p.get("last_refresh_at").and_then(Value::as_str))
        })
        .map(String::from);

    let access_token_expires_at = acc
        .get("access_token_expires_at")
        .or_else(|| lease.get("access_token_expires_at"))
        .and_then(Value::as_str)
        .map(String::from)
        .or_else(|| {
            let tok = lease
                .get("codex_auth_json")
                .and_then(|v| v.pointer("/tokens/access_token"))
                .and_then(Value::as_str);
            extract_jwt_expires_at_iso(tok)
        });

    let still_locally_revoked = is_account_reauth_unresolved(
        account_id,
        Some(account),
        lease_refresh_at,
        Some(&current.reauth),
        now_ms,
    );
    let reply_state = acc
        .get("state")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty());
    let state_from_reply = reply_state.is_some();
    let account_state = if is_reauth_required_account(account) || still_locally_revoked {
        "reauth_required".to_string()
    } else {
        reply_state
            .or_else(|| {
                opts.selection_state
                    .as_deref()
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
            })
            .unwrap_or("ready")
            .to_string()
    };

    let lease_id_str = lease.get("lease_id").and_then(Value::as_str);
    let is_materialized = opts.materialized_local.unwrap_or_else(|| {
        prev.is_some_and(|p| {
            p.get("account_id").and_then(Value::as_str) == Some(account_id)
                && lease_id_str.is_some()
                && p.get("lease_id").and_then(Value::as_str) == lease_id_str
                && p.get("materialized_local").and_then(Value::as_bool) == Some(true)
        })
    });

    let summary_email = lease_reply.get("account").and_then(account_email_metadata);
    let is_owner: Option<bool> = acc.get("is_owner").and_then(Value::as_bool).or_else(|| {
        if summary_email.as_ref().is_some_and(Value::is_string) {
            Some(true)
        } else if acc.get("shared").and_then(Value::as_bool) == Some(true) {
            Some(false)
        } else {
            prev.filter(|p| p.get("account_id").and_then(Value::as_str) == Some(account_id))
                .and_then(|p| p.get("is_owner").and_then(Value::as_bool))
        }
    });

    let managed_base = opts.managed_base_url.unwrap_or_else(|| {
        prev.and_then(|p| p.get("managed_anthropic_base_url").and_then(Value::as_bool))
            .unwrap_or(false)
    });
    let codex_gw_url = match &opts.codex_gateway_url {
        Some(v) => v.clone(),
        None => lease
            .get("codex_gateway_url")
            .and_then(Value::as_str)
            .or_else(|| prev.and_then(|p| p.get("codex_gateway_url").and_then(Value::as_str)))
            .map(String::from),
    };
    let codex_backend_url = lease
        .get("codex_backend_api_url")
        .and_then(Value::as_str)
        .or_else(|| prev.and_then(|p| p.get("codex_backend_api_url").and_then(Value::as_str)))
        .map(String::from);
    let prev_same_account =
        prev.filter(|p| p.get("account_id").and_then(Value::as_str) == Some(account_id));
    let lease_auto_rotate = lease.get("auto_rotate").and_then(Value::as_bool);
    let auto_rotate = if opts.explicit_pin {
        Some(false)
    } else {
        lease_auto_rotate.or_else(|| {
            prev_same_account.and_then(|p| p.get("auto_rotate").and_then(Value::as_bool))
        })
    };
    // The marker preserves one documented contract: the user deliberately
    // selected an already-cooling seat (or passed `--pin`). Record it only from
    // selection-time intent or from a lease reply that is itself explicit about
    // the cooling seat. Never inherit it when switching accounts or when the
    // reply does not confirm the same seat is still cooling.
    let pinned_while_cooling = if opts.explicit_pin {
        Some(true)
    } else if reply_state == Some("cooling") && account_state == "reauth_required" {
        prev_same_account.and_then(|p| p.get("pinned_while_cooling").and_then(Value::as_bool))
    } else if account_state == "cooling" {
        if let Some(pin) = opts.cooling_pin {
            Some(pin)
        } else if let Some(rotating) = lease_auto_rotate {
            Some(!rotating)
        } else if state_from_reply {
            prev_same_account.and_then(|p| p.get("pinned_while_cooling").and_then(Value::as_bool))
        } else {
            None
        }
    } else if lease_auto_rotate.is_some() {
        Some(false)
    } else {
        None
    };
    let managed_codex_gw = opts.managed_codex_gateway.unwrap_or_else(|| {
        prev.and_then(|p| p.get("managed_codex_gateway").and_then(Value::as_bool))
            .unwrap_or(false)
    });
    let prev_model_provider = match &opts.previous_codex_model_provider {
        Some(v) => v.clone(),
        None => prev
            .and_then(|p| {
                p.get("previous_codex_model_provider")
                    .and_then(Value::as_str)
            })
            .map(String::from),
    };

    let mut next_active = current.active.clone();
    next_active.insert(
        provider.to_string(),
        json!({
            "account_id": account_id,
            "label": acc.get("label").and_then(Value::as_str).unwrap_or(account_id),
            "provider": provider,
            "is_owner": is_owner,
            "state": account_state,
            "lease_id": lease.get("lease_id").and_then(Value::as_str),
            "leased_at": lease.get("leased_at").and_then(Value::as_str).unwrap_or(&now_iso),
            "expires_at": lease.get("expires_at").and_then(Value::as_str),
            "last_refresh_at": last_refresh_at,
            "access_token_expires_at": access_token_expires_at,
            "materialized_local": is_materialized,
            "delivery_mode": lease.get("delivery_mode").and_then(Value::as_str),
            "anthropic_base_url": lease.get("anthropic_base_url").and_then(Value::as_str),
            "managed_anthropic_base_url": managed_base,
            "codex_gateway_url": codex_gw_url,
            "codex_backend_api_url": codex_backend_url,
            "auto_rotate": auto_rotate,
            "pinned_while_cooling": pinned_while_cooling,
            "managed_codex_gateway": managed_codex_gw,
            "previous_codex_model_provider": prev_model_provider,
            "five_hour_used_percent": acc.get("five_hour_used_percent").filter(|v| v.is_number()),
            "five_hour_reset_at": acc.get("five_hour_reset_at").and_then(Value::as_str),
            "weekly_used_percent": acc.get("weekly_used_percent").filter(|v| v.is_number()),
            "weekly_reset_at": acc.get("weekly_reset_at").and_then(Value::as_str),
        }),
    );

    let same_account =
        prev.filter(|entry| entry.get("account_id").and_then(Value::as_str) == Some(account_id));
    let email = summary_email.or_else(|| {
        (is_owner != Some(false))
            .then(|| same_account?.get("provider_email").cloned())
            .flatten()
    });
    if let Some(email) = email {
        next_active[provider]["provider_email"] = email;
    }

    let mut next_cooling = current.cooling.clone();
    next_cooling.remove(provider);
    let mut next_reauth = current.reauth.clone();
    if account_state != "reauth_required" {
        next_reauth.remove(account_id);
    }
    let mut next_providers = current.providers.clone();
    if !next_providers.iter().any(|p| p == provider) {
        next_providers.push(provider.to_string());
    }

    write_locked_cloud_accounts_state(
        &lock,
        &StateUpdate {
            enrolled: true,
            providers: next_providers,
            active: next_active,
            cooling: next_cooling,
            reauth: Some(next_reauth),
            managed_claude_token_hashes: Some(current.managed_claude_token_hashes),
        },
        env,
        opts.now_ms,
        None,
    )
    .ok()
}

#[cfg(all(test, unix))]
mod agy_real_home_tests {
    use super::*;
    use pdd_infra::fs_safe::{create_private_dir_atomic, set_unix_mode};
    use std::os::unix::fs::symlink;
    use tempfile::tempdir;

    fn stage_verified_session(
        runtime_root: &Path,
        personal_home: &Path,
        pid: u32,
    ) -> (PathBuf, PathBuf) {
        create_private_dir_atomic(runtime_root, true).unwrap();
        set_unix_mode(runtime_root, 0o700).unwrap();
        let session_dir = runtime_root.join(format!("session-{}", Uuid::new_v4()));
        create_private_dir_atomic(&session_dir, false).unwrap();
        let session_home = session_dir.join("home");
        create_private_dir_atomic(&session_home, false).unwrap();
        let meta = AgySessionMetadata::new(personal_home, pid);
        let bytes = serde_json::to_vec(&meta).unwrap();
        write_atomic_private(
            &session_dir.join(AGY_SESSION_METADATA_FILE),
            &bytes,
            0o700,
            0o600,
        )
        .unwrap();
        (session_dir, session_home)
    }

    #[test]
    fn resolves_verified_agy_session_home_across_state_modes() {
        let tmp = tempdir().unwrap();
        let real_home = fs::canonicalize(tmp.path()).unwrap().join("personal");
        fs::create_dir_all(&real_home).unwrap();

        // Mode 1: XDG_STATE_HOME pointing to <real_home>/.local/state
        let xdg_state = real_home.join(".local/state");
        let runtime_root = xdg_state.join("pdd/agy-runtime");
        let (_session_dir, session_home) =
            stage_verified_session(&runtime_root, &real_home, std::process::id());

        let env_xdg = BTreeMap::from([
            ("HOME".into(), session_home.to_string_lossy().into_owned()),
            (
                "XDG_STATE_HOME".into(),
                xdg_state.to_string_lossy().into_owned(),
            ),
        ]);
        assert_eq!(resolve_home_dir(&env_xdg), real_home);
        assert_eq!(local_codex_home(&env_xdg), real_home.join(".codex"));
        assert_eq!(
            local_claude_paths(&env_xdg).settings_path(),
            real_home.join(".claude/settings.json")
        );

        // Mode 2: Neither PDD_STATE_DIR nor XDG_STATE_HOME set, runtime under <real_home>/.local/state/pdd
        let env_default =
            BTreeMap::from([("HOME".into(), session_home.to_string_lossy().into_owned())]);
        assert_eq!(resolve_home_dir(&env_default), real_home);

        // Mode 3: Explicit PDD_STATE_DIR
        let custom_state = fs::canonicalize(tmp.path()).unwrap().join("custom-state");
        let custom_runtime = custom_state.join("agy-runtime");
        let (_s2, session_home_2) =
            stage_verified_session(&custom_runtime, &real_home, std::process::id());
        let env_pdd_state = BTreeMap::from([
            ("HOME".into(), session_home_2.to_string_lossy().into_owned()),
            (
                "PDD_STATE_DIR".into(),
                custom_state.to_string_lossy().into_owned(),
            ),
        ]);
        assert_eq!(resolve_home_dir(&env_pdd_state), real_home);
    }

    #[test]
    fn refuses_forged_insecure_or_symlinked_agy_session_metadata() {
        let tmp = tempdir().unwrap();
        let root = fs::canonicalize(tmp.path()).unwrap();
        let real_home = root.join("personal");
        fs::create_dir_all(&real_home).unwrap();

        let real_state = root.join("real-state");
        let real_runtime = real_state.join("agy-runtime");
        create_private_dir_atomic(&real_runtime, true).unwrap();

        // 1. Forged HOME outside real PDD_STATE_DIR/agy-runtime
        let forged_runtime = root.join("forged/agy-runtime");
        let (_forged_dir, forged_home) =
            stage_verified_session(&forged_runtime, &real_home, std::process::id());
        let env_forged = BTreeMap::from([
            ("HOME".into(), forged_home.to_string_lossy().into_owned()),
            (
                "PDD_STATE_DIR".into(),
                real_state.to_string_lossy().into_owned(),
            ),
        ]);
        assert_eq!(resolve_home_dir(&env_forged), forged_home);

        // 2. Forged HOME with unverified env var alone (no agy-runtime)
        let plain_home = root.join("plain-home");
        fs::create_dir_all(&plain_home).unwrap();
        let env_unverified = BTreeMap::from([
            ("HOME".into(), plain_home.to_string_lossy().into_owned()),
            (
                "PDD_REAL_HOME".into(),
                real_home.to_string_lossy().into_owned(),
            ),
        ]);
        assert_eq!(resolve_home_dir(&env_unverified), plain_home);

        // 3. Relaxed permissions on session.json (0644 instead of 0600)
        let (s_bad_meta, h_bad_meta) =
            stage_verified_session(&real_runtime, &real_home, std::process::id());
        set_unix_mode(&s_bad_meta.join(AGY_SESSION_METADATA_FILE), 0o644).unwrap();
        let env_bad_meta = BTreeMap::from([
            ("HOME".into(), h_bad_meta.to_string_lossy().into_owned()),
            (
                "PDD_STATE_DIR".into(),
                real_state.to_string_lossy().into_owned(),
            ),
        ]);
        assert_eq!(resolve_home_dir(&env_bad_meta), h_bad_meta);

        // 4. Symlinked session.json
        let (s_sym_meta, h_sym_meta) =
            stage_verified_session(&real_runtime, &real_home, std::process::id());
        let external_meta = root.join("ext-session.json");
        let meta_bytes =
            serde_json::to_vec(&AgySessionMetadata::new(&real_home, std::process::id())).unwrap();
        write_atomic_private(&external_meta, &meta_bytes, 0o700, 0o600).unwrap();
        fs::remove_file(s_sym_meta.join(AGY_SESSION_METADATA_FILE)).unwrap();
        symlink(&external_meta, s_sym_meta.join(AGY_SESSION_METADATA_FILE)).unwrap();
        let env_sym_meta = BTreeMap::from([
            ("HOME".into(), h_sym_meta.to_string_lossy().into_owned()),
            (
                "PDD_STATE_DIR".into(),
                real_state.to_string_lossy().into_owned(),
            ),
        ]);
        assert_eq!(resolve_home_dir(&env_sym_meta), h_sym_meta);

        // 5. Relaxed permissions on session-<id> dir (0755 instead of 0700)
        let (s_bad_dir, h_bad_dir) =
            stage_verified_session(&real_runtime, &real_home, std::process::id());
        set_unix_mode(&s_bad_dir, 0o755).unwrap();
        let env_bad_dir = BTreeMap::from([
            ("HOME".into(), h_bad_dir.to_string_lossy().into_owned()),
            (
                "PDD_STATE_DIR".into(),
                real_state.to_string_lossy().into_owned(),
            ),
        ]);
        assert_eq!(resolve_home_dir(&env_bad_dir), h_bad_dir);

        // 6. personal_home is a symlink
        let sym_personal = root.join("sym-personal");
        symlink(&real_home, &sym_personal).unwrap();
        let (_s_sym_home, h_sym_home) =
            stage_verified_session(&real_runtime, &sym_personal, std::process::id());
        let env_sym_home = BTreeMap::from([
            ("HOME".into(), h_sym_home.to_string_lossy().into_owned()),
            (
                "PDD_STATE_DIR".into(),
                real_state.to_string_lossy().into_owned(),
            ),
        ]);
        assert_eq!(resolve_home_dir(&env_sym_home), h_sym_home);

        // 7. personal_home inside agy-runtime
        let inside_runtime = real_runtime.join("nested-home");
        create_private_dir_atomic(&inside_runtime, false).unwrap();
        let (_s_inside, h_inside) =
            stage_verified_session(&real_runtime, &inside_runtime, std::process::id());
        let env_inside = BTreeMap::from([
            ("HOME".into(), h_inside.to_string_lossy().into_owned()),
            (
                "PDD_STATE_DIR".into(),
                real_state.to_string_lossy().into_owned(),
            ),
        ]);
        assert_eq!(resolve_home_dir(&env_inside), h_inside);

        // 8. Relaxed permissions on agy-runtime root (0755)
        let (_s_ok, h_ok) = stage_verified_session(&real_runtime, &real_home, std::process::id());
        set_unix_mode(&real_runtime, 0o755).unwrap();
        let env_bad_root = BTreeMap::from([
            ("HOME".into(), h_ok.to_string_lossy().into_owned()),
            (
                "PDD_STATE_DIR".into(),
                real_state.to_string_lossy().into_owned(),
            ),
        ]);
        assert_eq!(resolve_home_dir(&env_bad_root), h_ok);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::tempdir;

    fn test_env() -> (tempfile::TempDir, BTreeMap<String, String>) {
        let dir = tempdir().unwrap();
        let home = dir.path().join("home");
        std::fs::create_dir_all(&home).unwrap();
        let mut env = BTreeMap::new();
        env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
        env.insert(
            "PDD_STATE_DIR".to_string(),
            home.join(".state").to_string_lossy().into_owned(),
        );
        (dir, env)
    }

    fn seed_active(
        env: &BTreeMap<String, String>,
        account_id: &str,
        state: &str,
        auto_rotate: Option<bool>,
        pinned_while_cooling: Option<bool>,
    ) {
        let path = accounts_state_path(env);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        let mut entry = json!({
            "account_id": account_id,
            "label": account_id,
            "provider": "codex",
            "state": state,
        });
        if let Some(v) = auto_rotate {
            entry["auto_rotate"] = json!(v);
        }
        if let Some(v) = pinned_while_cooling {
            entry["pinned_while_cooling"] = json!(v);
        }
        std::fs::write(
            &path,
            json!({
                "enrolled": true,
                "providers": ["codex"],
                "active": { "codex": entry },
            })
            .to_string(),
        )
        .unwrap();
    }

    fn lease_reply(account_id: &str, state: &str, lease_auto_rotate: Option<bool>) -> Value {
        let mut lease = json!({
            "lease_id": "lease-1",
            "delivery_mode": "gateway_grant",
        });
        if let Some(v) = lease_auto_rotate {
            lease["auto_rotate"] = json!(v);
        }
        json!({
            "state": "leased",
            "account": {
                "account_id": account_id,
                "label": account_id,
                "provider": "codex",
                "state": state,
            },
            "lease": lease,
        })
    }

    fn lease_reply_without_state(account_id: &str, lease_auto_rotate: Option<bool>) -> Value {
        let mut reply = lease_reply(account_id, "ready", lease_auto_rotate);
        reply["account"].as_object_mut().unwrap().remove("state");
        reply
    }

    fn saved(env: &BTreeMap<String, String>) -> Map<String, Value> {
        read_cloud_accounts_state(env)
            .active_for("codex")
            .cloned()
            .expect("active codex entry")
    }

    #[test]
    fn different_account_without_rotation_field_does_not_inherit_stale_false() {
        let (_dir, env) = test_env();
        seed_active(&env, "acc-a", "cooling", Some(false), Some(true));
        save_active_lease_metadata(
            &lease_reply("acc-b", "ready", None),
            &env,
            &SaveLeaseMetadataOptions::default(),
        );
        let entry = saved(&env);
        assert_eq!(
            entry.get("account_id").and_then(Value::as_str),
            Some("acc-b")
        );
        assert_eq!(entry.get("auto_rotate"), Some(&Value::Null));
        assert_eq!(entry.get("pinned_while_cooling"), Some(&Value::Null));
    }

    #[test]
    fn same_account_refresh_keeps_rotation_and_cooling_pin() {
        let (_dir, env) = test_env();
        seed_active(&env, "acc-a", "cooling", Some(false), Some(true));
        save_active_lease_metadata(
            &lease_reply("acc-a", "cooling", None),
            &env,
            &SaveLeaseMetadataOptions::default(),
        );
        let entry = saved(&env);
        assert_eq!(
            entry.get("auto_rotate").and_then(Value::as_bool),
            Some(false)
        );
        assert_eq!(
            entry.get("pinned_while_cooling").and_then(Value::as_bool),
            Some(true)
        );
    }

    #[test]
    fn same_account_refresh_to_ready_drops_the_cooling_pin() {
        let (_dir, env) = test_env();
        seed_active(&env, "acc-a", "cooling", Some(false), Some(true));
        save_active_lease_metadata(
            &lease_reply("acc-a", "ready", None),
            &env,
            &SaveLeaseMetadataOptions::default(),
        );
        let entry = saved(&env);
        assert_eq!(
            entry.get("auto_rotate").and_then(Value::as_bool),
            Some(false)
        );
        assert_eq!(entry.get("pinned_while_cooling"), Some(&Value::Null));
    }

    #[test]
    fn explicit_rotation_field_wins_over_previous_account() {
        let (_dir, env) = test_env();
        seed_active(&env, "acc-a", "cooling", Some(false), Some(true));
        save_active_lease_metadata(
            &lease_reply("acc-b", "ready", Some(true)),
            &env,
            &SaveLeaseMetadataOptions::default(),
        );
        let entry = saved(&env);
        assert_eq!(
            entry.get("auto_rotate").and_then(Value::as_bool),
            Some(true)
        );
        assert_eq!(
            entry.get("pinned_while_cooling").and_then(Value::as_bool),
            Some(false)
        );
    }

    #[test]
    fn explicit_cooling_pin_records_the_marker() {
        let (_dir, env) = test_env();
        save_active_lease_metadata(
            &lease_reply("acc-c", "cooling", Some(false)),
            &env,
            &SaveLeaseMetadataOptions::default(),
        );
        let entry = saved(&env);
        assert_eq!(
            entry.get("auto_rotate").and_then(Value::as_bool),
            Some(false)
        );
        assert_eq!(
            entry.get("pinned_while_cooling").and_then(Value::as_bool),
            Some(true)
        );
    }

    #[test]
    fn missing_rotation_field_without_previous_account_stays_unset() {
        let (_dir, env) = test_env();
        save_active_lease_metadata(
            &lease_reply("acc-d", "ready", None),
            &env,
            &SaveLeaseMetadataOptions::default(),
        );
        let entry = saved(&env);
        assert_eq!(entry.get("auto_rotate"), Some(&Value::Null));
        assert_eq!(entry.get("pinned_while_cooling"), Some(&Value::Null));
    }

    #[test]
    fn missing_lease_state_does_not_inherit_a_cooling_pin() {
        let (_dir, env) = test_env();
        seed_active(&env, "acc-a", "cooling", Some(false), Some(true));
        save_active_lease_metadata(
            &lease_reply_without_state("acc-a", None),
            &env,
            &SaveLeaseMetadataOptions::default(),
        );
        let entry = saved(&env);
        assert_eq!(entry.get("state").and_then(Value::as_str), Some("ready"));
        assert_eq!(
            entry.get("pinned_while_cooling"),
            Some(&Value::Null),
            "a reply without state must not keep a stale pin: {entry:?}"
        );
    }

    #[test]
    fn selection_state_records_explicit_cooling_choice_when_reply_omits_state() {
        let (_dir, env) = test_env();
        let opts = SaveLeaseMetadataOptions {
            selection_state: Some("cooling".to_string()),
            cooling_pin: Some(true),
            ..Default::default()
        };
        save_active_lease_metadata(
            &lease_reply_without_state("acc-e", Some(false)),
            &env,
            &opts,
        );
        let entry = saved(&env);
        assert_eq!(entry.get("state").and_then(Value::as_str), Some("cooling"));
        assert_eq!(
            entry.get("pinned_while_cooling").and_then(Value::as_bool),
            Some(true)
        );
    }

    #[test]
    fn selection_of_ready_seat_clears_previous_pin_when_reply_omits_state() {
        let (_dir, env) = test_env();
        seed_active(&env, "acc-a", "cooling", Some(false), Some(true));
        let opts = SaveLeaseMetadataOptions {
            selection_state: Some("ready".to_string()),
            cooling_pin: Some(false),
            ..Default::default()
        };
        save_active_lease_metadata(
            &lease_reply_without_state("acc-a", Some(false)),
            &env,
            &opts,
        );
        let entry = saved(&env);
        assert_eq!(entry.get("state").and_then(Value::as_str), Some("ready"));
        assert_eq!(
            entry.get("pinned_while_cooling").and_then(Value::as_bool),
            Some(false)
        );
    }

    #[test]
    fn reply_state_wins_over_selection_state() {
        let (_dir, env) = test_env();
        let opts = SaveLeaseMetadataOptions {
            selection_state: Some("cooling".to_string()),
            cooling_pin: Some(true),
            ..Default::default()
        };
        save_active_lease_metadata(&lease_reply("acc-f", "ready", Some(false)), &env, &opts);
        let entry = saved(&env);
        assert_eq!(entry.get("state").and_then(Value::as_str), Some("ready"));
        assert_eq!(
            entry.get("pinned_while_cooling").and_then(Value::as_bool),
            Some(false)
        );
    }

    #[test]
    fn explicit_pin_flag_records_hard_pin_even_on_ready_seat() {
        let (_dir, env) = test_env();
        let opts = SaveLeaseMetadataOptions {
            selection_state: Some("ready".to_string()),
            cooling_pin: Some(true),
            explicit_pin: true,
            ..Default::default()
        };
        save_active_lease_metadata(&lease_reply("acc-pin", "ready", Some(false)), &env, &opts);
        let entry = saved(&env);
        assert_eq!(entry.get("state").and_then(Value::as_str), Some("ready"));
        assert_eq!(
            entry.get("auto_rotate").and_then(Value::as_bool),
            Some(false)
        );
        assert_eq!(
            entry.get("pinned_while_cooling").and_then(Value::as_bool),
            Some(true)
        );
    }

    #[test]
    fn explicit_auto_rotate_true_clears_a_cooling_marker() {
        let (_dir, env) = test_env();
        seed_active(&env, "acc-a", "cooling", Some(false), Some(true));
        save_active_lease_metadata(
            &lease_reply("acc-a", "cooling", Some(true)),
            &env,
            &SaveLeaseMetadataOptions::default(),
        );
        let entry = saved(&env);
        assert_eq!(
            entry.get("auto_rotate").and_then(Value::as_bool),
            Some(true)
        );
        assert_eq!(
            entry.get("pinned_while_cooling").and_then(Value::as_bool),
            Some(false)
        );
    }

    #[test]
    fn auto_rotate_false_on_a_ready_seat_is_not_a_cooling_pin() {
        let (_dir, env) = test_env();
        save_active_lease_metadata(
            &lease_reply("acc-g", "ready", Some(false)),
            &env,
            &SaveLeaseMetadataOptions::default(),
        );
        let entry = saved(&env);
        assert_eq!(
            entry.get("auto_rotate").and_then(Value::as_bool),
            Some(false)
        );
        assert_eq!(
            entry.get("pinned_while_cooling").and_then(Value::as_bool),
            Some(false)
        );
    }

    #[test]
    fn selection_state_without_pin_intent_does_not_inherit_a_marker() {
        let (_dir, env) = test_env();
        seed_active(&env, "acc-a", "cooling", Some(false), Some(true));
        let opts = SaveLeaseMetadataOptions {
            selection_state: Some("cooling".to_string()),
            ..Default::default()
        };
        save_active_lease_metadata(&lease_reply_without_state("acc-a", None), &env, &opts);
        let entry = saved(&env);
        assert_eq!(entry.get("state").and_then(Value::as_str), Some("cooling"));
        assert_eq!(
            entry.get("pinned_while_cooling"),
            Some(&Value::Null),
            "state without explicit pin intent must not inherit the marker: {entry:?}"
        );
    }

    #[test]
    fn malformed_marker_is_normalized_away() {
        let (_dir, env) = test_env();
        let path = accounts_state_path(&env);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(
            &path,
            json!({
                "enrolled": true,
                "providers": ["codex"],
                "active": { "codex": {
                    "account_id": "acc-h", "label": "acc-h", "provider": "codex",
                    "state": "cooling", "auto_rotate": false,
                    "pinned_while_cooling": "true",
                } },
            })
            .to_string(),
        )
        .unwrap();
        let entry = saved(&env);
        assert_eq!(entry.get("pinned_while_cooling"), Some(&Value::Null));
    }
}

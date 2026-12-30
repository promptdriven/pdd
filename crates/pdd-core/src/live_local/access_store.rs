// Prompt: prompts/cli/live-local-access.prompt.md

//! Persistent outside-repo storage for:
//! - Repo-bound `test-api` keychain bindings (`keychain-bindings.json` + signed OS keychain helper)
//! - Passkey-signed skip-mode owner policy (`auto-approve.json`, path-independent)
//! - Pending approval queue (`approvals-queue.json`)
//! - Atomic, file-locked rolling 24-hour usage counters (`usage-24h.json` + `usage-24h.lock`)
//! - Pre-approved unexpired `real` grants (`real-grants.json`)

use super::common::{resolve_live_local_state_dir, sha256_hex};
use super::schema::TestApiLimits;
use pdd_infra::fs_safe::write_atomic_private;
use pdd_infra::git::git_exec;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, OpenOptions};
use std::path::{Path, PathBuf};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

pub const SIGNED_KEYCHAIN_HELPER: &str = "signed-pdd-keychain";
const ROLLING_WINDOW_SECS: u64 = 24 * 60 * 60;
const USAGE_LOCK_TIMEOUT_MS: u64 = 3_000;

/// Type-safe usage counter category (prevents swapping `kind` and `repo` arguments).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum UsageKind {
    TestApi,
    Real,
}

impl UsageKind {
    pub const fn as_str(&self) -> &'static str {
        match self {
            Self::TestApi => "test-api",
            Self::Real => "real",
        }
    }
}

/// Type-safe wrapper for canonical repository identity in usage accounting APIs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct RepoKey<'a>(pub &'a str);

/// Auth mode stored on a `KeychainBinding`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TestApiAuthMode {
    Key,
    ScopedToken,
    SeparateLogin,
}

impl TestApiAuthMode {
    pub const fn as_str(&self) -> &'static str {
        match self {
            Self::Key => "key",
            Self::ScopedToken => "scoped_token",
            Self::SeparateLogin => "separate_login",
        }
    }
}

/// Source of the trusted `must_match` regex used when storing a `test-api` secret.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PatternSource {
    Builtin,
    Owner,
}

/// Repo-bound, server-signed connection record for one `test-api` need.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct KeychainBinding {
    pub need: String,
    pub repo: String,
    pub hosts: Vec<String>,
    pub approved_limits: TestApiLimits,
    pub auth_mode: TestApiAuthMode,
    pub pattern_source: PatternSource,
    pub server_signed: bool,
    pub token_id: String,
    pub helper: String,
}

/// Machine-wide, path-independent server-signed skip-mode policy.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct AutoApprovePolicy {
    pub enabled: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub owner: Option<String>,
    #[serde(default)]
    pub approved_owners: BTreeSet<String>,
    #[serde(default)]
    pub server_signed: bool,
    #[serde(default)]
    pub path_independent: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub token_id: Option<String>,
}

impl AutoApprovePolicy {
    pub fn approves_owner(&self, owner: &str) -> bool {
        if !self.enabled || !self.server_signed || owner.trim().is_empty() {
            return false;
        }
        self.owner.as_deref() == Some(owner) || self.approved_owners.contains(owner)
    }
}

/// One pending approval queued during skip mode (`pdd approvals`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ApprovalQueueItem {
    pub id: String,
    pub kind: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub repo: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub owner: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub need: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub target: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub host: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub limits: Option<TestApiLimits>,
    pub detail: String,
}

/// Pre-approved time-bounded grant for a `real` need (used in skip mode).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RealApprovalGrant {
    pub need: String,
    pub repo: String,
    pub target: String,
    pub max_calls_per_run: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_calls_per_24h: Option<u64>,
    pub expires_at_secs: u64,
}

impl RealApprovalGrant {
    pub fn is_expired(&self) -> bool {
        now_secs() >= self.expires_at_secs
    }
}

pub fn now_secs() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0)
}

#[derive(Debug, Default, Serialize, Deserialize)]
struct KeychainBindingsFile {
    #[serde(default)]
    bindings: Vec<KeychainBinding>,
}

#[derive(Debug, Default, Serialize, Deserialize)]
struct ApprovalQueueFile {
    #[serde(default)]
    items: Vec<ApprovalQueueItem>,
}

#[derive(Debug, Default, Serialize, Deserialize)]
struct UsageLogFile {
    #[serde(default)]
    events: BTreeMap<String, Vec<u64>>,
}

#[derive(Debug, Default, Serialize, Deserialize)]
struct RealGrantsFile {
    #[serde(default)]
    grants: Vec<RealApprovalGrant>,
}

fn bindings_path(env: &BTreeMap<String, String>) -> PathBuf {
    resolve_live_local_state_dir(env).join("keychain-bindings.json")
}

#[cfg(any(test, debug_assertions))]
fn secret_vault_path(token_id: &str, env: &BTreeMap<String, String>) -> PathBuf {
    let safe = sha256_hex(token_id.as_bytes());
    resolve_live_local_state_dir(env)
        .join("keychain-vault")
        .join(format!("{safe}.secret"))
}

fn auto_approve_path(env: &BTreeMap<String, String>) -> PathBuf {
    resolve_live_local_state_dir(env).join("auto-approve.json")
}

fn approvals_queue_path(env: &BTreeMap<String, String>) -> PathBuf {
    resolve_live_local_state_dir(env).join("approvals-queue.json")
}

fn usage_log_path(env: &BTreeMap<String, String>) -> PathBuf {
    resolve_live_local_state_dir(env).join("usage-24h.json")
}

fn usage_lock_path(env: &BTreeMap<String, String>) -> PathBuf {
    resolve_live_local_state_dir(env).join("usage-24h.lock")
}

fn real_grants_path(env: &BTreeMap<String, String>) -> PathBuf {
    resolve_live_local_state_dir(env).join("real-grants.json")
}

/// Load all persisted `test-api` keychain bindings outside any checkout.
pub fn load_keychain_bindings(env: &BTreeMap<String, String>) -> Vec<KeychainBinding> {
    let Ok(raw) = fs::read_to_string(bindings_path(env)) else {
        return Vec::new();
    };
    serde_json::from_str::<KeychainBindingsFile>(&raw)
        .map(|f| f.bindings)
        .unwrap_or_default()
}

/// Look up a `test-api` binding strictly linked to `(repo, need)`.
pub fn find_keychain_binding(
    repo: &str,
    need: &str,
    env: &BTreeMap<String, String>,
) -> Option<KeychainBinding> {
    load_keychain_bindings(env)
        .into_iter()
        .find(|b| b.repo == repo && b.need == need)
}

/// Look up any binding for `need` regardless of repo (used to distinguish `repo_mismatch`).
pub fn find_any_binding_for_need(
    need: &str,
    env: &BTreeMap<String, String>,
) -> Option<KeychainBinding> {
    load_keychain_bindings(env)
        .into_iter()
        .find(|b| b.need == need)
}

/// Store a `test-api` secret via the signed OS keychain helper and persist
/// the repo-linked binding metadata outside the checkout.
pub fn save_keychain_binding(
    binding: &KeychainBinding,
    secret_value: &str,
    env: &BTreeMap<String, String>,
) -> Result<(), String> {
    #[cfg(any(test, debug_assertions))]
    if env.get("PDD_TEST_KEYCHAIN_FAIL").is_some_and(|v| v == "1") {
        return Err("signed OS keychain helper write failed".to_string());
    }
    store_secret_in_helper(&binding.token_id, secret_value, env)?;

    let path = bindings_path(env);
    let mut file = fs::read_to_string(&path)
        .ok()
        .and_then(|raw| serde_json::from_str::<KeychainBindingsFile>(&raw).ok())
        .unwrap_or_default();
    file.bindings
        .retain(|b| !(b.repo == binding.repo && b.need == binding.need));
    file.bindings.push(binding.clone());
    let payload = serde_json::to_string_pretty(&file)
        .map_err(|e| format!("Failed to encode keychain bindings: {e}"))?;
    write_atomic_private(&path, format!("{payload}\n").as_bytes(), 0o700, 0o600)?;
    Ok(())
}

/// Retrieve the secret value for `token_id` strictly outside the sandbox.
pub fn load_keychain_secret(token_id: &str, env: &BTreeMap<String, String>) -> Option<String> {
    if let Some(sec) = load_secret_from_os_keychain(token_id, env) {
        return Some(sec);
    }
    #[cfg(any(test, debug_assertions))]
    {
        fs::read_to_string(secret_vault_path(token_id, env))
            .ok()
            .map(|s| s.trim_end_matches(&['\r', '\n'][..]).to_string())
            .filter(|s| !s.is_empty())
    }
    #[cfg(not(any(test, debug_assertions)))]
    {
        None
    }
}

fn store_secret_in_helper(
    token_id: &str,
    secret_value: &str,
    env: &BTreeMap<String, String>,
) -> Result<(), String> {
    #[cfg(any(test, debug_assertions))]
    {
        if env.contains_key("PDD_STATE_DIR") {
            let vault = secret_vault_path(token_id, env);
            write_atomic_private(&vault, secret_value.as_bytes(), 0o700, 0o600)?;
            return Ok(());
        }
        store_secret_in_os_keychain(token_id, secret_value, env)?;
        let vault = secret_vault_path(token_id, env);
        write_atomic_private(&vault, secret_value.as_bytes(), 0o700, 0o600)?;
        Ok(())
    }
    #[cfg(not(any(test, debug_assertions)))]
    {
        // Release builds strictly require real OS keychain storage (no plaintext fallback).
        store_secret_in_os_keychain(token_id, secret_value, env)
    }
}

#[cfg(target_os = "macos")]
fn escape_security_interactive_arg(raw: &str) -> Result<String, String> {
    if raw.contains('\n') || raw.contains('\r') || raw.contains('\0') {
        return Err("Secret contains unsupported control characters.".to_string());
    }
    let escaped = raw.replace('\\', "\\\\").replace('"', "\\\"");
    Ok(format!("\"{escaped}\""))
}

#[cfg(target_os = "macos")]
fn store_secret_in_os_keychain(
    token_id: &str,
    secret_value: &str,
    env: &BTreeMap<String, String>,
) -> Result<(), String> {
    // Pass secret over stdin to `/usr/bin/security -i` so it NEVER appears in `ps` argv!
    let svc = escape_security_interactive_arg(SIGNED_KEYCHAIN_HELPER)?;
    let acct = escape_security_interactive_arg(token_id)?;
    let sec = escape_security_interactive_arg(secret_value)?;
    let stdin_script = format!("add-generic-password -U -s {svc} -a {acct} -w {sec}\n");
    let mut cmd = std::process::Command::new("/usr/bin/security");
    cmd.arg("-i").current_dir(Path::new("/")).envs(env);
    let res =
        pdd_infra::subprocess::run_prepared_command(cmd, Some(stdin_script.as_bytes()), 5_000);
    if res.ok() {
        Ok(())
    } else {
        Err("macOS Keychain write failed".to_string())
    }
}

#[cfg(target_os = "linux")]
fn store_secret_in_os_keychain(
    token_id: &str,
    secret_value: &str,
    env: &BTreeMap<String, String>,
) -> Result<(), String> {
    // Use Linux `secret-tool store` reading the secret from stdin (never argv).
    let mut cmd = std::process::Command::new("secret-tool");
    cmd.args([
        "store",
        "--label",
        SIGNED_KEYCHAIN_HELPER,
        "service",
        SIGNED_KEYCHAIN_HELPER,
        "account",
        token_id,
    ])
    .current_dir(Path::new("/"))
    .envs(env);
    let res =
        pdd_infra::subprocess::run_prepared_command(cmd, Some(secret_value.as_bytes()), 5_000);
    if res.ok() {
        Ok(())
    } else {
        Err("Linux OS keyring (`secret-tool`) write failed".to_string())
    }
}

#[cfg(not(any(target_os = "macos", target_os = "linux")))]
fn store_secret_in_os_keychain(
    _token_id: &str,
    _secret_value: &str,
    _env: &BTreeMap<String, String>,
) -> Result<(), String> {
    Err("Signed OS keychain helper is unavailable on this platform.".to_string())
}

#[cfg(target_os = "macos")]
fn load_secret_from_os_keychain(token_id: &str, env: &BTreeMap<String, String>) -> Option<String> {
    #[cfg(any(test, debug_assertions))]
    if env.contains_key("PDD_STATE_DIR") {
        return None;
    }
    let args = vec![
        "find-generic-password".to_string(),
        "-s".to_string(),
        SIGNED_KEYCHAIN_HELPER.to_string(),
        "-a".to_string(),
        token_id.to_string(),
        "-w".to_string(),
    ];
    let res = pdd_infra::subprocess::run_direct_command(
        "/usr/bin/security",
        &args,
        Path::new("/"),
        env,
        2_000,
    );
    if res.ok() {
        let trimmed = res.stdout().trim().to_string();
        (!trimmed.is_empty()).then_some(trimmed)
    } else {
        None
    }
}

#[cfg(target_os = "linux")]
fn load_secret_from_os_keychain(token_id: &str, env: &BTreeMap<String, String>) -> Option<String> {
    #[cfg(any(test, debug_assertions))]
    if env.contains_key("PDD_STATE_DIR") {
        return None;
    }
    let args = vec![
        "lookup".to_string(),
        "service".to_string(),
        SIGNED_KEYCHAIN_HELPER.to_string(),
        "account".to_string(),
        token_id.to_string(),
    ];
    let res =
        pdd_infra::subprocess::run_direct_command("secret-tool", &args, Path::new("/"), env, 2_000);
    if res.ok() {
        let trimmed = res.stdout().trim().to_string();
        (!trimmed.is_empty()).then_some(trimmed)
    } else {
        None
    }
}

#[cfg(not(any(target_os = "macos", target_os = "linux")))]
fn load_secret_from_os_keychain(
    _token_id: &str,
    _env: &BTreeMap<String, String>,
) -> Option<String> {
    None
}

/// Load machine-wide server-signed skip-mode policy (`auto-approve.json`).
/// Ignores `pdd.json`, `.env`, env vars, and prompts.
pub fn load_auto_approve_policy(env: &BTreeMap<String, String>) -> AutoApprovePolicy {
    let Ok(raw) = fs::read_to_string(auto_approve_path(env)) else {
        return AutoApprovePolicy::default();
    };
    serde_json::from_str::<AutoApprovePolicy>(&raw).unwrap_or_default()
}

/// Save machine-wide skip-mode policy outside any repository checkout.
pub fn save_auto_approve_policy(
    policy: &AutoApprovePolicy,
    env: &BTreeMap<String, String>,
) -> Result<(), String> {
    let path = auto_approve_path(env);
    let payload = serde_json::to_string_pretty(policy)
        .map_err(|e| format!("Failed to encode auto-approve policy: {e}"))?;
    write_atomic_private(&path, format!("{payload}\n").as_bytes(), 0o700, 0o600)
}

/// Load pending skip-mode approval items from `approvals-queue.json`.
pub fn load_approval_queue(env: &BTreeMap<String, String>) -> Vec<ApprovalQueueItem> {
    let Ok(raw) = fs::read_to_string(approvals_queue_path(env)) else {
        return Vec::new();
    };
    serde_json::from_str::<ApprovalQueueFile>(&raw)
        .map(|f| f.items)
        .unwrap_or_default()
}

/// Append a distinct approval item to `approvals-queue.json` (idempotent by item id).
pub fn enqueue_approval_item(
    item: ApprovalQueueItem,
    env: &BTreeMap<String, String>,
) -> Result<(), String> {
    let path = approvals_queue_path(env);
    let mut file = fs::read_to_string(&path)
        .ok()
        .and_then(|raw| serde_json::from_str::<ApprovalQueueFile>(&raw).ok())
        .unwrap_or_default();
    if file.items.iter().any(|existing| {
        existing.kind == item.kind
            && existing.repo == item.repo
            && existing.owner == item.owner
            && existing.need == item.need
            && existing.host == item.host
            && existing.target == item.target
            && existing.limits == item.limits
    }) {
        return Ok(());
    }
    file.items.push(item);
    save_approval_queue(&file.items, env)
}

/// Overwrite the pending approval queue file atomically.
pub fn save_approval_queue(
    items: &[ApprovalQueueItem],
    env: &BTreeMap<String, String>,
) -> Result<(), String> {
    let path = approvals_queue_path(env);
    let payload = serde_json::to_string_pretty(&ApprovalQueueFile {
        items: items.to_vec(),
    })
    .map_err(|e| format!("Failed to encode approval queue: {e}"))?;
    write_atomic_private(&path, format!("{payload}\n").as_bytes(), 0o700, 0o600)
}

struct UsageLock(File);

impl Drop for UsageLock {
    fn drop(&mut self) {
        let _ = self.0.unlock();
    }
}

fn acquire_usage_lock(env: &BTreeMap<String, String>) -> Result<UsageLock, String> {
    let lock_path = usage_lock_path(env);
    if let Some(parent) = lock_path.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("Failed to prepare usage lock dir: {e}"))?;
    }
    let file = OpenOptions::new()
        .create(true)
        .read(true)
        .write(true)
        .truncate(false)
        .open(&lock_path)
        .map_err(|e| format!("Failed to open usage lock: {e}"))?;
    let deadline = Instant::now() + Duration::from_millis(USAGE_LOCK_TIMEOUT_MS);
    loop {
        match file.try_lock() {
            Ok(()) => return Ok(UsageLock(file)),
            Err(_) if Instant::now() < deadline => thread::sleep(Duration::from_millis(5)),
            Err(e) => return Err(format!("Timed out acquiring usage lock: {e}")),
        }
    }
}

/// Count calls recorded in the rolling 24-hour window for `(kind, repo, need)`.
pub fn count_rolling_24h_usage(
    kind: UsageKind,
    repo: RepoKey<'_>,
    need: &str,
    env: &BTreeMap<String, String>,
) -> u64 {
    let key = usage_key(kind, repo, need);
    let cutoff = now_secs().saturating_sub(ROLLING_WINDOW_SECS);
    let Ok(raw) = fs::read_to_string(usage_log_path(env)) else {
        return 0;
    };
    let Ok(file) = serde_json::from_str::<UsageLogFile>(&raw) else {
        return 0;
    };
    file.events
        .get(&key)
        .map(|stamps| stamps.iter().filter(|&&ts| ts >= cutoff).count() as u64)
        .unwrap_or(0)
}

/// Atomically check `< max_per_24h` and reserve one call in the persistent rolling
/// 24-hour usage log under an OS advisory file lock.
///
/// Returns `Ok(Some(new_count))` if the call was admitted and recorded,
/// `Ok(None)` if `used_24h >= max_per_24h` (nothing written), or `Err` on I/O failure.
pub fn reserve_rolling_24h_call(
    kind: UsageKind,
    repo: RepoKey<'_>,
    need: &str,
    max_per_24h: u64,
    env: &BTreeMap<String, String>,
) -> Result<Option<u64>, String> {
    let _lock = acquire_usage_lock(env)?;
    let path = usage_log_path(env);
    let now = now_secs();
    let cutoff = now.saturating_sub(ROLLING_WINDOW_SECS);
    let mut file = fs::read_to_string(&path)
        .ok()
        .and_then(|raw| serde_json::from_str::<UsageLogFile>(&raw).ok())
        .unwrap_or_default();
    let key = usage_key(kind, repo, need);
    let entry = file.events.entry(key).or_default();
    entry.retain(|&ts| ts >= cutoff);
    if (entry.len() as u64) >= max_per_24h {
        return Ok(None);
    }
    entry.push(now);
    let count = entry.len() as u64;
    let payload = serde_json::to_string_pretty(&file)
        .map_err(|e| format!("Failed to encode 24h usage log: {e}"))?;
    write_atomic_private(&path, format!("{payload}\n").as_bytes(), 0o700, 0o600)?;
    Ok(Some(count))
}

/// Record one call timestamp into the persistent rolling 24-hour usage log under lock
/// and prune expired entries older than 24 hours.
pub fn record_rolling_24h_call(
    kind: UsageKind,
    repo: RepoKey<'_>,
    need: &str,
    env: &BTreeMap<String, String>,
) -> Result<u64, String> {
    let _lock = acquire_usage_lock(env)?;
    let path = usage_log_path(env);
    let now = now_secs();
    let cutoff = now.saturating_sub(ROLLING_WINDOW_SECS);
    let mut file = fs::read_to_string(&path)
        .ok()
        .and_then(|raw| serde_json::from_str::<UsageLogFile>(&raw).ok())
        .unwrap_or_default();
    let key = usage_key(kind, repo, need);
    let entry = file.events.entry(key).or_default();
    entry.retain(|&ts| ts >= cutoff);
    entry.push(now);
    let count = entry.len() as u64;
    let payload = serde_json::to_string_pretty(&file)
        .map_err(|e| format!("Failed to encode 24h usage log: {e}"))?;
    write_atomic_private(&path, format!("{payload}\n").as_bytes(), 0o700, 0o600)?;
    Ok(count)
}

fn usage_key(kind: UsageKind, repo: RepoKey<'_>, need: &str) -> String {
    format!("{}:{}:{need}", kind.as_str(), sha256_hex(repo.0.as_bytes()))
}

/// Find a persisted `real` approval grant for `(repo, need)`.
pub fn find_real_grant(
    repo: &str,
    need: &str,
    env: &BTreeMap<String, String>,
) -> Option<RealApprovalGrant> {
    let raw = fs::read_to_string(real_grants_path(env)).ok()?;
    let file: RealGrantsFile = serde_json::from_str(&raw).ok()?;
    file.grants
        .into_iter()
        .find(|g| g.repo == repo && g.need == need)
}

/// Persist a time-bounded `real` approval grant outside the checkout.
pub fn save_real_grant(
    grant: &RealApprovalGrant,
    env: &BTreeMap<String, String>,
) -> Result<(), String> {
    let path = real_grants_path(env);
    let mut file = fs::read_to_string(&path)
        .ok()
        .and_then(|raw| serde_json::from_str::<RealGrantsFile>(&raw).ok())
        .unwrap_or_default();
    file.grants
        .retain(|g| !(g.repo == grant.repo && g.need == grant.need));
    file.grants.push(grant.clone());
    let payload = serde_json::to_string_pretty(&file)
        .map_err(|e| format!("Failed to encode real grants: {e}"))?;
    write_atomic_private(&path, format!("{payload}\n").as_bytes(), 0o700, 0o600)
}

/// Derive a path-independent canonical owner slug from `origin` remote URL
/// (e.g. `https://github.com/promptdriven/pdd.git` -> `Some("promptdriven")`).
pub fn detect_repo_owner(repo_root: &Path) -> Option<String> {
    let res = git_exec(repo_root, &["remote", "get-url", "origin"]);
    if !res.ok() {
        return None;
    }
    parse_git_remote_owner(res.stdout_utf8().trim())
}

/// Extract owner segment from HTTPS or SSH git remote URLs.
pub fn parse_git_remote_owner(url: &str) -> Option<String> {
    let trimmed = url.trim().trim_end_matches('/');
    if trimmed.is_empty() {
        return None;
    }
    let path_part = if let Some(rest) = trimmed
        .strip_prefix("https://")
        .or_else(|| trimmed.strip_prefix("http://"))
        .or_else(|| trimmed.strip_prefix("ssh://"))
    {
        rest.split_once('/')?.1
    } else if let Some((_, rhs)) = trimmed.split_once(':') {
        rhs
    } else {
        return None;
    };
    let owner = path_part.split('/').next()?.trim();
    (!owner.is_empty()).then(|| owner.to_ascii_lowercase())
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::tempdir;

    #[test]
    fn keychain_binding_is_repo_scoped_and_rolling_24h_reservation_is_atomic() {
        let dir = tempdir().unwrap();
        let mut env = BTreeMap::new();
        env.insert(
            "PDD_STATE_DIR".to_string(),
            dir.path().to_string_lossy().into_owned(),
        );

        let b = KeychainBinding {
            need: "stripe".to_string(),
            repo: "/repo/a".to_string(),
            hosts: vec!["api.stripe.com".to_string()],
            approved_limits: TestApiLimits {
                max_calls_per_run: 5,
                max_calls_per_24h: 20,
            },
            auth_mode: TestApiAuthMode::Key,
            pattern_source: PatternSource::Builtin,
            server_signed: true,
            token_id: "tok_123".to_string(),
            helper: SIGNED_KEYCHAIN_HELPER.to_string(),
        };
        save_keychain_binding(&b, "sk_test_999", &env).unwrap();

        assert!(find_keychain_binding("/repo/a", "stripe", &env).is_some());
        assert!(find_keychain_binding("/repo/b", "stripe", &env).is_none());
        assert_eq!(
            load_keychain_secret("tok_123", &env).as_deref(),
            Some("sk_test_999")
        );

        assert_eq!(
            count_rolling_24h_usage(UsageKind::TestApi, RepoKey("/repo/a"), "stripe", &env),
            0
        );
        assert_eq!(
            reserve_rolling_24h_call(UsageKind::TestApi, RepoKey("/repo/a"), "stripe", 2, &env)
                .unwrap(),
            Some(1)
        );
        assert_eq!(
            reserve_rolling_24h_call(UsageKind::TestApi, RepoKey("/repo/a"), "stripe", 2, &env)
                .unwrap(),
            Some(2)
        );
        assert_eq!(
            reserve_rolling_24h_call(UsageKind::TestApi, RepoKey("/repo/a"), "stripe", 2, &env)
                .unwrap(),
            None
        );
        assert_eq!(
            count_rolling_24h_usage(UsageKind::TestApi, RepoKey("/repo/a"), "stripe", &env),
            2
        );
    }

    #[test]
    fn parses_git_remote_owners() {
        assert_eq!(
            parse_git_remote_owner("https://github.com/PromptDriven/pdd.git").as_deref(),
            Some("promptdriven")
        );
        assert_eq!(
            parse_git_remote_owner("git@github.com:acme-org/billing.git").as_deref(),
            Some("acme-org")
        );
    }
}

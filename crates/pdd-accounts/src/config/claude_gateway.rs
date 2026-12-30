// Prompt: prompts/cli/login-pool.prompt.md

//! Claude gateway settings overlay, local cleanup, step environment, and active overlay
//! cleanup registry.

use crate::cloud::state::{
    claude_token_fingerprint, local_claude_paths, managed_claude_settings_path,
    normalize_token_hashes, read_cloud_accounts_state,
};
use crate::core::types::{is_managed_claude_gateway_url, CloudAccountsError};
use pdd_infra::fs_safe::{
    create_private_dir_atomic, is_path_at_or_inside, read_json_object_quiet,
    resolve_pdd_state_base, write_atomic_private,
};
use pdd_infra::redact::remember_secret;
use serde_json::{Map, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock};
use url::Url;
use uuid::Uuid;

static NEXT_OVERLAY_ID: AtomicU64 = AtomicU64::new(1);

fn active_overlays() -> &'static Mutex<BTreeMap<u64, PathBuf>> {
    static REGISTRY: OnceLock<Mutex<BTreeMap<u64, PathBuf>>> = OnceLock::new();
    REGISTRY.get_or_init(|| Mutex::new(BTreeMap::new()))
}

pub fn register_overlay_dir(dir: PathBuf) -> u64 {
    let id = NEXT_OVERLAY_ID.fetch_add(1, Ordering::Relaxed);
    if let Ok(mut guard) = active_overlays().lock() {
        guard.insert(id, dir);
    }
    id
}

pub fn unregister_overlay_dir(id: u64) {
    if let Ok(mut guard) = active_overlays().lock() {
        guard.remove(&id);
    }
}

pub fn sweep_active_overlays() {
    let dirs: Vec<PathBuf> = if let Ok(mut guard) = active_overlays().lock() {
        std::mem::take(&mut *guard).into_values().collect()
    } else {
        Vec::new()
    };
    for dir in dirs {
        let _ = fs::remove_dir_all(dir);
    }
}

pub struct OverlayCleanupGuard {
    id: Option<u64>,
    dir: PathBuf,
    cleaned: bool,
}

impl OverlayCleanupGuard {
    pub fn new(dir: PathBuf, detached: bool) -> Self {
        let id = if detached {
            None
        } else {
            Some(register_overlay_dir(dir.clone()))
        };
        Self {
            id,
            dir,
            cleaned: false,
        }
    }

    pub fn dir(&self) -> &Path {
        &self.dir
    }

    pub fn cleanup(&mut self) {
        if self.cleaned {
            return;
        }
        self.cleaned = true;
        if let Some(id) = self.id.take() {
            unregister_overlay_dir(id);
        }
        let _ = fs::remove_dir_all(&self.dir);
    }
}

impl Drop for OverlayCleanupGuard {
    fn drop(&mut self) {
        if self.id.is_some() {
            self.cleanup();
        }
    }
}

pub fn validate_claude_gateway_url(raw_url: &str) -> Result<String, CloudAccountsError> {
    let raw = raw_url.trim().trim_end_matches('/').to_string();
    if raw.is_empty() {
        return Err(CloudAccountsError::new(
            "Cloud lease returned no Claude gateway URL.",
            "invalid_lease",
        ));
    }
    let parsed = Url::parse(&raw).map_err(|_| {
        CloudAccountsError::new(
            "Invalid Claude gateway URL in Cloud lease.",
            "invalid_lease",
        )
    })?;
    if !parsed.username().is_empty() || parsed.password().is_some() {
        return Err(CloudAccountsError::new(
            "Claude gateway URL must not include embedded credentials.",
            "invalid_lease",
        ));
    }
    let host = parsed.host_str().unwrap_or("").to_ascii_lowercase();
    let loopback = matches!(host.as_str(), "127.0.0.1" | "localhost" | "[::1]" | "::1");
    if parsed.scheme() != "https" && !(parsed.scheme() == "http" && loopback) {
        return Err(CloudAccountsError::new(
            "Claude gateway URL requires https://.",
            "invalid_lease",
        ));
    }
    Ok(raw)
}

#[derive(Debug, Clone)]
pub struct ClaudeSettingsOverlay {
    settings: Value,
    managed_base_url: bool,
}

impl ClaudeSettingsOverlay {
    pub fn settings(&self) -> &Value {
        &self.settings
    }

    pub fn managed_base_url(&self) -> bool {
        self.managed_base_url
    }
}

pub(crate) fn is_stripped_claude_env_key(key: &str) -> bool {
    if key
        .as_bytes()
        .get(..4)
        .is_some_and(|prefix| prefix.eq_ignore_ascii_case(b"pdd_"))
    {
        return true;
    }
    let upper = key.to_ascii_uppercase();
    if super::wrapper_native_parity::MODERN_CLAUDE_STRIPPED_ENV_VARS
        .iter()
        .any(|&v| upper == v)
    {
        return true;
    }
    matches!(
        upper.as_str(),
        "CLAUDE_CODE_OAUTH_TOKEN"
            | "ANTHROPIC_API_KEY"
            | "ANTHROPIC_AUTH_TOKEN"
            | "ANTHROPIC_BASE_URL"
            | "CLAUDE_CODE_USE_BEDROCK"
            | "CLAUDE_CODE_USE_VERTEX"
            | "CLAUDE_CODE_USE_FOUNDRY"
            | "CLAUDE_CODE_GB_BASE_URL"
            | "CLAUDE_CODE_RATE_LIMIT_TIER"
            | "GH_TOKEN"
            | "GITHUB_TOKEN"
            | "GH_ENTERPRISE_TOKEN"
            | "HTTP_PROXY"
            | "HTTPS_PROXY"
            | "ALL_PROXY"
            | "NO_PROXY"
            | "FTP_PROXY"
            | "NODE_EXTRA_CA_CERTS"
            | "SSL_CERT_FILE"
            | "SSL_CERT_DIR"
            | "REQUESTS_CA_BUNDLE"
            | "CURL_CA_BUNDLE"
            | "NODE_TLS_REJECT_UNAUTHORIZED"
            | "DENO_CERT"
            | "AWS_CA_BUNDLE"
    )
}

pub fn build_claude_gateway_settings_overlay(
    lease: &Value,
    env: &BTreeMap<String, String>,
    user_settings: Option<&Map<String, Value>>,
) -> Result<ClaudeSettingsOverlay, CloudAccountsError> {
    build_claude_gateway_settings_overlay_with_options(lease, env, user_settings, false)
}

pub fn build_claude_gateway_settings_overlay_with_options(
    lease: &Value,
    env: &BTreeMap<String, String>,
    user_settings: Option<&Map<String, Value>>,
    has_bare_flag: bool,
) -> Result<ClaudeSettingsOverlay, CloudAccountsError> {
    let token = lease
        .get("claude_oauth_token")
        .or_else(|| lease.get("gateway_bearer_token"))
        .and_then(Value::as_str)
        .map(str::trim)
        .unwrap_or("")
        .to_string();
    if token.is_empty() {
        return Err(CloudAccountsError::new(
            "Cloud lease returned no Claude OAuth token.",
            "invalid_lease",
        ));
    }
    remember_secret(&token);

    let mut base = user_settings.cloned().unwrap_or_default();
    let mut merged_env = base
        .get("env")
        .and_then(Value::as_object)
        .cloned()
        .unwrap_or_default();
    merged_env.retain(|key, _| !is_stripped_claude_env_key(key));
    if has_bare_flag {
        merged_env.remove("CLAUDE_CODE_OAUTH_TOKEN");
        merged_env.insert("ANTHROPIC_API_KEY".to_string(), Value::String(token));
    } else {
        merged_env.insert("CLAUDE_CODE_OAUTH_TOKEN".to_string(), Value::String(token));
        merged_env.insert(
            "ANTHROPIC_API_KEY".to_string(),
            Value::String(String::new()),
        );
    }
    merged_env.insert(
        "ANTHROPIC_AUTH_TOKEN".to_string(),
        Value::String(String::new()),
    );
    merged_env.insert(
        "CLAUDE_CODE_USE_BEDROCK".to_string(),
        Value::String("0".to_string()),
    );
    merged_env.insert(
        "CLAUDE_CODE_USE_VERTEX".to_string(),
        Value::String("0".to_string()),
    );
    merged_env.insert(
        "CLAUDE_CODE_USE_FOUNDRY".to_string(),
        Value::String("0".to_string()),
    );
    for key in [
        "CLAUDE_CODE_USE_MANTLE",
        "CLAUDE_CODE_USE_GATEWAY",
        "CLAUDE_CODE_USE_ANTHROPIC_AWS",
        "CLAUDE_CODE_USE_ANTHROPIC_GOOGLE_CLOUD",
    ] {
        merged_env.insert(key.to_string(), Value::String("0".to_string()));
    }
    for key in [
        "ANTHROPIC_UNIX_SOCKET",
        "ANTHROPIC_CUSTOM_HEADERS",
        "CLAUDE_CODE_OAUTH_REFRESH_TOKEN",
        "CLAUDE_CODE_OAUTH_TOKEN_FILE_DESCRIPTOR",
        "CLAUDE_CODE_API_KEY_FILE_DESCRIPTOR",
        "CLAUDE_CODE_HOST_CREDS_FILE",
    ] {
        merged_env.insert(key.to_string(), Value::String(String::new()));
    }
    merged_env.insert(
        "DISABLE_LOGIN_COMMAND".to_string(),
        Value::String("1".to_string()),
    );
    merged_env.insert(
        "DISABLE_LOGOUT_COMMAND".to_string(),
        Value::String("1".to_string()),
    );
    if let Some(tier) = lease
        .get("rate_limit_tier")
        .or_else(|| lease.pointer("/account/rate_limit_tier"))
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        merged_env.insert(
            "CLAUDE_CODE_RATE_LIMIT_TIER".to_string(),
            Value::String(tier.to_string()),
        );
    } else {
        merged_env.remove("CLAUDE_CODE_RATE_LIMIT_TIER");
    }
    if let Some(seat_label) = lease
        .get("label")
        .or_else(|| lease.pointer("/account/label"))
        .or_else(|| lease.get("account_id"))
        .or_else(|| lease.pointer("/account/account_id"))
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        merged_env.insert(
            "PDD_ACTIVE_SEAT".to_string(),
            Value::String(seat_label.to_string()),
        );
    } else {
        merged_env.remove("PDD_ACTIVE_SEAT");
    }
    if let Some(owner_login) = lease
        .get("owner_login")
        .or_else(|| lease.pointer("/account/owner_login"))
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        merged_env.insert(
            "PDD_ACTIVE_ACCOUNT_OWNER".to_string(),
            Value::String(owner_login.to_string()),
        );
    } else {
        merged_env.remove("PDD_ACTIVE_ACCOUNT_OWNER");
    }

    let managed_base_url =
        if lease.get("delivery_mode").and_then(Value::as_str) == Some("gateway_grant") {
            let raw_url = lease
                .get("gateway_api_base_url")
                .and_then(Value::as_str)
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .or_else(|| {
                    lease
                        .get("anthropic_base_url")
                        .and_then(Value::as_str)
                        .map(str::trim)
                        .filter(|s| !s.is_empty())
                })
                .unwrap_or("");
            let validated = validate_claude_gateway_url(raw_url)?;
            let validated_gb = match lease
                .get("gateway_gb_base_url")
                .and_then(Value::as_str)
                .map(str::trim)
                .filter(|s| !s.is_empty())
            {
                Some(gb_raw) => validate_claude_gateway_url(gb_raw)?,
                None => validated.clone(),
            };
            merged_env.insert(
                "ANTHROPIC_BASE_URL".to_string(),
                Value::String(validated.clone()),
            );
            merged_env.insert(
                "CLAUDE_CODE_API_BASE_URL".to_string(),
                Value::String(validated),
            );
            merged_env.insert(
                "CLAUDE_CODE_GB_BASE_URL".to_string(),
                Value::String(validated_gb),
            );
            merged_env.insert(
                "CLAUDE_CODE_ENDPOINT_SERVES_WEB_SEARCH".to_string(),
                Value::String("1".to_string()),
            );
            // Do not force CLAUDE_CODE_ENABLE_GATEWAY_MODEL_DISCOVERY on OAuth sessions;
            // Claude Code 2.1.354 skips it for OAuth and uses its native catalog.
            merged_env.remove("CLAUDE_CODE_ENABLE_GATEWAY_MODEL_DISCOVERY");
            true
        } else {
            merged_env.remove("ANTHROPIC_BASE_URL");
            merged_env.insert(
                "CLAUDE_CODE_API_BASE_URL".to_string(),
                Value::String(String::new()),
            );
            let user_global = read_json_object_quiet(local_claude_paths(env).settings_path());
            if user_global
                .as_ref()
                .and_then(|g| g.get("env"))
                .and_then(|e| e.get("ANTHROPIC_BASE_URL"))
                .and_then(Value::as_str)
                .is_some_and(|s| !s.trim().is_empty())
            {
                merged_env.insert(
                    "ANTHROPIC_BASE_URL".to_string(),
                    Value::String("https://api.anthropic.com".to_string()),
                );
            }
            false
        };

    base.insert("apiKeyHelper".to_string(), Value::String(String::new()));
    base.insert("env".to_string(), Value::Object(merged_env));
    Ok(ClaudeSettingsOverlay {
        settings: Value::Object(base),
        managed_base_url,
    })
}

pub struct ClaudeStepOverlay {
    overlay_dir: PathBuf,
    settings_path: PathBuf,
    managed_base_url: bool,
    guard: OverlayCleanupGuard,
}

impl ClaudeStepOverlay {
    pub fn overlay_dir(&self) -> &Path {
        &self.overlay_dir
    }

    pub fn settings_path(&self) -> &Path {
        &self.settings_path
    }

    pub fn managed_base_url(&self) -> bool {
        self.managed_base_url
    }

    pub fn cleanup(&mut self) {
        self.guard.cleanup();
    }

    pub fn into_parts(self) -> (PathBuf, PathBuf, OverlayCleanupGuard) {
        (self.overlay_dir, self.settings_path, self.guard)
    }
}

pub fn create_claude_step_settings_overlay(
    lease: &Value,
    env: &BTreeMap<String, String>,
    tmp_root: Option<&Path>,
    user_settings: Option<&Map<String, Value>>,
    detached: bool,
) -> Result<ClaudeStepOverlay, CloudAccountsError> {
    let built = build_claude_gateway_settings_overlay(lease, env, user_settings)?;
    let root_dir = match tmp_root {
        Some(dir) => dir.to_path_buf(),
        None => resolve_pdd_state_base(env).join("claude-runtime"),
    };
    if !root_dir.exists() {
        create_private_dir_atomic(&root_dir, true).map_err(|e| {
            CloudAccountsError::new(format!("mkdir {}: {e}", root_dir.display()), "io_error")
        })?;
    }

    let unique = &Uuid::new_v4().simple().to_string()[..12];
    let overlay_dir = root_dir.join(format!("pdd-cl-{unique}"));
    create_private_dir_atomic(&overlay_dir, false).map_err(|e| {
        CloudAccountsError::new(format!("mkdir {}: {e}", overlay_dir.display()), "io_error")
    })?;

    let mut guard = OverlayCleanupGuard::new(overlay_dir.clone(), detached);
    let settings_path = overlay_dir.join("settings.json");
    let text = format!(
        "{}\n",
        serde_json::to_string_pretty(built.settings()).unwrap_or_else(|_| "{}".to_string())
    );
    if let Err(err) = write_atomic_private(&settings_path, text.as_bytes(), 0o700, 0o600) {
        guard.cleanup();
        return Err(CloudAccountsError::new(err, "io_error"));
    }
    Ok(ClaudeStepOverlay {
        overlay_dir,
        settings_path,
        managed_base_url: built.managed_base_url(),
        guard,
    })
}

pub struct MaterializedClaudeOutcome {
    claude_home: PathBuf,
    settings_path: PathBuf,
    managed_base_url: bool,
}

impl MaterializedClaudeOutcome {
    pub fn claude_home(&self) -> &Path {
        &self.claude_home
    }

    pub fn settings_path(&self) -> &Path {
        &self.settings_path
    }

    pub fn managed_base_url(&self) -> bool {
        self.managed_base_url
    }
}

pub fn materialize_local_claude_auth(
    lease: &Value,
    env: &BTreeMap<String, String>,
) -> Result<MaterializedClaudeOutcome, CloudAccountsError> {
    let built = build_claude_gateway_settings_overlay(lease, env, None)?;
    let settings_path = managed_claude_settings_path(env);
    let claude_home = settings_path
        .parent()
        .map(Path::to_path_buf)
        .unwrap_or_else(|| settings_path.clone());
    if !claude_home.exists() {
        create_private_dir_atomic(&claude_home, true).map_err(|e| {
            CloudAccountsError::new(format!("mkdir {}: {e}", claude_home.display()), "io_error")
        })?;
    }
    let text = format!(
        "{}\n",
        serde_json::to_string_pretty(built.settings()).unwrap_or_else(|_| "{}".to_string())
    );
    write_atomic_private(&settings_path, text.as_bytes(), 0o700, 0o600)
        .map_err(|e| CloudAccountsError::new(e, "io_error"))?;
    Ok(MaterializedClaudeOutcome {
        claude_home,
        settings_path,
        managed_base_url: built.managed_base_url(),
    })
}

pub struct RestoreClaudeOutcome {
    settings_path: PathBuf,
    managed_path: PathBuf,
    removed_managed_settings: bool,
    restored_settings: bool,
}

impl RestoreClaudeOutcome {
    pub fn settings_path(&self) -> &Path {
        &self.settings_path
    }

    pub fn managed_path(&self) -> &Path {
        &self.managed_path
    }

    pub fn removed_managed_settings(&self) -> bool {
        self.removed_managed_settings
    }

    pub fn restored_settings(&self) -> bool {
        self.restored_settings
    }
}

/// Returns `true` when PDD's managed Claude gateway settings file or PDD-managed
/// gateway keys inside `~/.claude/settings.json` are present and need restore.
pub fn has_local_claude_gateway_config(env: &BTreeMap<String, String>) -> bool {
    let managed_path = managed_claude_settings_path(env);
    if fs::symlink_metadata(&managed_path).is_ok() {
        return true;
    }
    let settings_path = local_claude_paths(env).settings_path().to_path_buf();
    let Some(settings) = read_json_object_quiet(&settings_path) else {
        return false;
    };
    let Some(settings_env) = settings.get("env").and_then(Value::as_object) else {
        return false;
    };
    if settings_env
        .get("ANTHROPIC_BASE_URL")
        .and_then(Value::as_str)
        .is_some_and(|u| is_managed_claude_gateway_url(u.trim()))
    {
        return true;
    }
    if let Some(tok_str) = settings_env
        .get("CLAUDE_CODE_OAUTH_TOKEN")
        .and_then(Value::as_str)
    {
        let tok = tok_str.trim();
        if tok.starts_with("pddg_") {
            return true;
        }
        if !tok.is_empty() {
            let saved = read_cloud_accounts_state(env);
            let hash_set: BTreeSet<String> = saved
                .managed_claude_token_hashes()
                .iter()
                .cloned()
                .collect();
            if !hash_set.is_empty() && hash_set.contains(&claude_token_fingerprint(tok)) {
                return true;
            }
        }
    }
    false
}

pub fn restore_local_claude_gateway_config(
    env: &BTreeMap<String, String>,
    managed_token_hashes: Option<&[String]>,
    remove_managed_file: bool,
) -> Result<RestoreClaudeOutcome, CloudAccountsError> {
    let managed_path = managed_claude_settings_path(env);
    let remove_managed = |path: &Path| -> Result<bool, CloudAccountsError> {
        if !remove_managed_file {
            return Ok(false);
        }
        match fs::remove_file(path) {
            Ok(()) => Ok(true),
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => Ok(false),
            Err(err) => Err(CloudAccountsError::new(
                format!("remove {}: {err}", path.display()),
                "io_error",
            )),
        }
    };

    let settings_path = local_claude_paths(env).settings_path().to_path_buf();
    let Some(settings) = read_json_object_quiet(&settings_path) else {
        let removed_managed = remove_managed(&managed_path)?;
        return Ok(RestoreClaudeOutcome {
            settings_path,
            managed_path,
            removed_managed_settings: removed_managed,
            restored_settings: false,
        });
    };
    let Some(settings_env_orig) = settings.get("env").and_then(Value::as_object) else {
        let removed_managed = remove_managed(&managed_path)?;
        return Ok(RestoreClaudeOutcome {
            settings_path,
            managed_path,
            removed_managed_settings: removed_managed,
            restored_settings: false,
        });
    };

    let mut hash_set = BTreeSet::new();
    if let Some(list) = managed_token_hashes {
        let arr = Value::Array(list.iter().cloned().map(Value::String).collect());
        for h in normalize_token_hashes(Some(&arr)) {
            hash_set.insert(h);
        }
    }
    let saved = read_cloud_accounts_state(env);
    for h in saved.managed_claude_token_hashes() {
        hash_set.insert(h.clone());
    }

    let mut settings_env = settings_env_orig.clone();
    let mut changed = false;
    if let Some(tok_str) = settings_env
        .get("CLAUDE_CODE_OAUTH_TOKEN")
        .and_then(Value::as_str)
    {
        let tok = tok_str.trim();
        let is_managed = tok.starts_with("pddg_")
            || (!tok.is_empty()
                && !hash_set.is_empty()
                && hash_set.contains(&claude_token_fingerprint(tok)));
        if is_managed {
            remember_secret(tok);
            settings_env.remove("CLAUDE_CODE_OAUTH_TOKEN");
            changed = true;
        }
    }
    if settings_env
        .get("ANTHROPIC_BASE_URL")
        .and_then(Value::as_str)
        .is_some_and(|u| is_managed_claude_gateway_url(u.trim()))
    {
        settings_env.remove("ANTHROPIC_BASE_URL");
        changed = true;
    }

    let mut restored = false;
    if changed {
        let mut next_settings = settings.clone();
        if settings_env.is_empty() {
            next_settings.remove("env");
        } else {
            next_settings.insert("env".to_string(), Value::Object(settings_env));
        }
        let mut write_target = settings_path.clone();
        let managed_home = managed_claude_settings_path(env)
            .parent()
            .map(Path::to_path_buf)
            .unwrap_or_default();
        if let Ok(st) = fs::symlink_metadata(&settings_path) {
            if st.file_type().is_symlink() {
                let resolved = fs::canonicalize(&settings_path).ok();
                let safe = resolved.as_ref().is_some_and(|r| {
                    fs::metadata(r).is_ok_and(|m| m.file_type().is_file())
                        && !is_path_at_or_inside(r, &managed_home)
                });
                if !safe {
                    return Err(CloudAccountsError::new(
                        format!(
                            "Refusing unsafe symlinked Claude settings path \"{}\". Ensure ~/.claude/settings.json is a regular file (or a symlink to a regular file outside PDD-managed directories), then rerun.",
                            settings_path.display()
                        ),
                        "symlink_refused",
                    ));
                }
                if let Some(r) = resolved {
                    write_target = r;
                }
            }
        }
        let text = format!(
            "{}\n",
            serde_json::to_string_pretty(&Value::Object(next_settings))
                .unwrap_or_else(|_| "{}".to_string())
        );
        write_atomic_private(&write_target, text.as_bytes(), 0o700, 0o600)
            .map_err(|err| CloudAccountsError::new(err, "io_error"))?;
        restored = true;
    }

    let removed_managed = remove_managed(&managed_path)?;

    Ok(RestoreClaudeOutcome {
        settings_path,
        managed_path,
        removed_managed_settings: removed_managed,
        restored_settings: restored,
    })
}

pub fn build_claude_step_env(
    base_env: &BTreeMap<String, String>,
    lease: &Value,
) -> Result<BTreeMap<String, String>, CloudAccountsError> {
    let mut out: BTreeMap<String, String> = base_env
        .iter()
        .filter(|(k, _)| !is_stripped_claude_env_key(k))
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    let token = lease
        .get("claude_oauth_token")
        .or_else(|| lease.get("gateway_bearer_token"))
        .and_then(Value::as_str)
        .map(str::trim)
        .unwrap_or("");
    if !token.is_empty() {
        remember_secret(token);
        out.insert("CLAUDE_CODE_OAUTH_TOKEN".to_string(), token.to_string());
    }
    if lease.get("delivery_mode").and_then(Value::as_str) == Some("gateway_grant") {
        let raw_url = lease
            .get("anthropic_base_url")
            .and_then(Value::as_str)
            .unwrap_or("");
        out.insert(
            "ANTHROPIC_BASE_URL".to_string(),
            validate_claude_gateway_url(raw_url)?,
        );
    } else {
        out.remove("ANTHROPIC_BASE_URL");
        let settings = read_json_object_quiet(local_claude_paths(base_env).settings_path());
        if settings
            .as_ref()
            .and_then(|s| s.get("env"))
            .and_then(|e| e.get("ANTHROPIC_BASE_URL"))
            .and_then(Value::as_str)
            .is_some_and(|s| !s.trim().is_empty())
        {
            out.insert(
                "ANTHROPIC_BASE_URL".to_string(),
                "https://api.anthropic.com".to_string(),
            );
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[cfg(unix)]
    #[test]
    fn restore_propagates_permission_error_instead_of_swallowing_and_preserves_managed_file() {
        use std::os::unix::fs::PermissionsExt;

        if unsafe { libc::geteuid() } == 0 {
            return;
        }

        let tmp = tempfile::tempdir().unwrap();
        let home = tmp.path().join("home");
        let state = tmp.path().join("state");
        let claude_dir = home.join(".claude");
        let managed_dir = state.join("claude-home");
        fs::create_dir_all(&claude_dir).unwrap();
        fs::create_dir_all(&managed_dir).unwrap();

        let settings_path = claude_dir.join("settings.json");
        fs::write(
            &settings_path,
            serde_json::to_string_pretty(&json!({
                "env": {
                    "CLAUDE_CODE_OAUTH_TOKEN": "pddg_test_token_12345",
                    "ANTHROPIC_BASE_URL": "https://pdd.example/v1/accounts/claude-gateway",
                    "KEEP": "yes"
                }
            }))
            .unwrap(),
        )
        .unwrap();
        let managed_settings = managed_dir.join("settings.json");
        fs::write(&managed_settings, "{}\n").unwrap();

        let mut env = BTreeMap::new();
        env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
        env.insert(
            "PDD_STATE_DIR".to_string(),
            state.to_string_lossy().into_owned(),
        );

        // Make ~/.claude read-only so atomic temp-file creation fails with EACCES.
        fs::set_permissions(&claude_dir, fs::Permissions::from_mode(0o555)).unwrap();
        let res = restore_local_claude_gateway_config(&env, None, true);
        // Restore writable permissions immediately so TempDir cleans up cleanly.
        fs::set_permissions(&claude_dir, fs::Permissions::from_mode(0o700)).unwrap();

        let err = match res {
            Ok(_) => panic!("permission error must return Err, not Ok"),
            Err(err) => err,
        };
        assert_eq!(err.code(), "io_error");
        assert!(
            managed_settings.is_file(),
            "managed settings file must be preserved when user settings restore fails"
        );

        // Restoring settings succeeds once writable, and read-only managed_dir removal failure returns Err.
        fs::set_permissions(&managed_dir, fs::Permissions::from_mode(0o555)).unwrap();
        let res2 = restore_local_claude_gateway_config(&env, None, true);
        fs::set_permissions(&managed_dir, fs::Permissions::from_mode(0o700)).unwrap();
        let err2 = match res2 {
            Ok(_) => panic!("unremovable managed settings file must return Err"),
            Err(err) => err,
        };
        assert_eq!(err2.code(), "io_error");
    }

    #[test]
    fn settings_overlay_neutralizes_modern_conflicting_user_settings_env_vars() {
        let env = BTreeMap::new();
        let lease = json!({
            "delivery_mode": "gateway_grant",
            "claude_oauth_token": "pddg_overlay_neutralize_tok",
            "gateway_api_base_url": "https://gw.example.invalid",
        });
        let user_settings = json!({
            "env": {
                "CLAUDE_CODE_USE_MANTLE": "1",
                "CLAUDE_CODE_USE_GATEWAY": "1",
                "CLAUDE_CODE_USE_ANTHROPIC_AWS": "1",
                "CLAUDE_CODE_USE_ANTHROPIC_GOOGLE_CLOUD": "1",
                "ANTHROPIC_UNIX_SOCKET": "/tmp/user.sock",
                "ANTHROPIC_CUSTOM_HEADERS": "X-Foo: bar",
                "CLAUDE_CODE_OAUTH_REFRESH_TOKEN": "rt_user",
                "CLAUDE_CODE_OAUTH_TOKEN_FILE_DESCRIPTOR": "3",
                "CLAUDE_CODE_API_KEY_FILE_DESCRIPTOR": "4",
                "CLAUDE_CODE_HOST_CREDS_FILE": "/tmp/creds.json",
                "CLAUDE_CODE_API_BASE_URL": "https://user-override.invalid",
                "USER_SAFE_CUSTOM_VAR": "preserve-me"
            }
        });
        let built = build_claude_gateway_settings_overlay_with_options(
            &lease,
            &env,
            user_settings.as_object(),
            false,
        )
        .unwrap();
        let overlay_env = built.settings()["env"].as_object().unwrap();
        for key in [
            "CLAUDE_CODE_USE_MANTLE",
            "CLAUDE_CODE_USE_GATEWAY",
            "CLAUDE_CODE_USE_ANTHROPIC_AWS",
            "CLAUDE_CODE_USE_ANTHROPIC_GOOGLE_CLOUD",
        ] {
            assert_eq!(
                overlay_env.get(key).and_then(Value::as_str),
                Some("0"),
                "{key}"
            );
        }
        for key in [
            "ANTHROPIC_UNIX_SOCKET",
            "ANTHROPIC_CUSTOM_HEADERS",
            "CLAUDE_CODE_OAUTH_REFRESH_TOKEN",
            "CLAUDE_CODE_OAUTH_TOKEN_FILE_DESCRIPTOR",
            "CLAUDE_CODE_API_KEY_FILE_DESCRIPTOR",
            "CLAUDE_CODE_HOST_CREDS_FILE",
        ] {
            assert_eq!(
                overlay_env.get(key).and_then(Value::as_str),
                Some(""),
                "{key}"
            );
        }
        assert_eq!(
            overlay_env
                .get("CLAUDE_CODE_API_BASE_URL")
                .and_then(Value::as_str),
            Some("https://gw.example.invalid")
        );
        assert_eq!(
            overlay_env
                .get("USER_SAFE_CUSTOM_VAR")
                .and_then(Value::as_str),
            Some("preserve-me")
        );
    }

    #[test]
    fn is_stripped_claude_env_key_handles_multibyte_utf8_without_panicking() {
        assert!(!is_stripped_claude_env_key("a🔥"));
        assert!(!is_stripped_claude_env_key("🔥pdd_x"));
        assert!(!is_stripped_claude_env_key("ééx"));
        assert!(!is_stripped_claude_env_key("é"));
        assert!(!is_stripped_claude_env_key("SAFE_USER_FLAG"));
        assert!(is_stripped_claude_env_key("PDD_TOKEN"));
        assert!(is_stripped_claude_env_key("pdd_custom_🔥"));
        assert!(is_stripped_claude_env_key("ANTHROPIC_BASE_URL"));
        assert!(is_stripped_claude_env_key("http_proxy"));
        assert!(is_stripped_claude_env_key("NODE_EXTRA_CA_CERTS"));
        assert!(is_stripped_claude_env_key("CLAUDE_CODE_USE_MANTLE"));
    }
}

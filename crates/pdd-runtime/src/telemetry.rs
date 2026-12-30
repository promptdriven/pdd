// Prompt: prompts/cli/telemetry.prompt.md

//! Persisted coding-agent timing telemetry opt-out (`~/.pdd/telemetry.json`) and
//! PDD Cloud preference sync (`GET`/`PUT /v2/runtime/telemetry-preferences`).

use pdd_infra::fs_safe::{
    open_options_mode, open_options_nofollow, read_bounded_utf8, write_atomic_private,
};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs::{self, DirBuilder, File, OpenOptions, TryLockError};
use std::path::{Path, PathBuf};
use std::thread;
use std::time::{Duration, Instant};
use url::Url;

pub const DEFAULT_ACCOUNTS_URL: &str = "https://accounts.promptdriven.ai";
pub const PRIVACY_SUMMARY: &str =
    "Only active time numbers are shared — never code, prompt text, or file names.";
pub const TELEMETRY_FILE_NAME: &str = "telemetry.json";
pub const TELEMETRY_LOCK_FILE_NAME: &str = "telemetry.json.lock";
const CLOUD_TIMEOUT: Duration = Duration::from_secs(5);
const LOCK_WAIT: Duration = Duration::from_secs(5);
const LOCK_POLL: Duration = Duration::from_millis(25);

/// The PDD Cloud accounts endpoint: `https://` only, or plain `http://` to a
/// loopback host (`127.0.0.1`, `localhost`, `[::1]`), with no user name,
/// password, query or fragment. `None` means the setting is not safe and
/// nothing is sent (the GitHub token never goes over plain HTTP to another host).
pub fn accounts_endpoint(env: &BTreeMap<String, String>) -> Option<String> {
    let raw = env
        .get("PDD_ACCOUNTS_URL")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .or_else(|| {
            env.get("PDD_BYOK_API_URL")
                .map(|s| s.trim())
                .filter(|s| !s.is_empty())
        })
        .unwrap_or(DEFAULT_ACCOUNTS_URL)
        .trim_end_matches('/');
    let parsed = Url::parse(raw).ok()?;
    if !parsed.username().is_empty()
        || parsed.password().is_some()
        || parsed.query().is_some()
        || parsed.fragment().is_some()
    {
        return None;
    }
    let host = parsed.host_str().unwrap_or("").to_ascii_lowercase();
    let loopback = matches!(host.as_str(), "127.0.0.1" | "localhost" | "[::1]" | "::1");
    let ok = parsed.scheme() == "https" || (parsed.scheme() == "http" && loopback);
    (ok && !host.is_empty()).then(|| raw.to_string())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TelemetrySource {
    Env,
    File,
    Default,
}

impl TelemetrySource {
    pub const fn as_str(self) -> &'static str {
        match self {
            TelemetrySource::Env => "env",
            TelemetrySource::File => "file",
            TelemetrySource::Default => "default",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TelemetrySetting {
    pub enabled: bool,
    pub source: TelemetrySource,
    pub file_enabled: Option<bool>,
    pub env_override: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TelemetryAction {
    Status,
    On,
    Off,
}

impl TelemetryAction {
    pub const fn as_str(self) -> &'static str {
        match self {
            TelemetryAction::Status => "status",
            TelemetryAction::On => "on",
            TelemetryAction::Off => "off",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CloudTelemetryStatus {
    pub status: String,
    pub agent_timing_opt_out: Option<bool>,
    pub updated_at: Option<String>,
}

impl CloudTelemetryStatus {
    fn to_json(&self) -> Value {
        let mut obj = serde_json::Map::new();
        obj.insert("status".to_string(), Value::String(self.status.clone()));
        if let Some(opt_out) = self.agent_timing_opt_out {
            obj.insert("agent_timing_opt_out".to_string(), Value::Bool(opt_out));
            obj.insert(
                "updated_at".to_string(),
                match &self.updated_at {
                    Some(ts) => Value::String(ts.clone()),
                    None => Value::Null,
                },
            );
        }
        Value::Object(obj)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TelemetryCommandOutput {
    pub exit_code: i32,
    pub stdout: String,
    pub stderr: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AppliedTelemetryPreference {
    pub preserved_existing: bool,
    pub local_enabled: bool,
    pub resolved: TelemetrySetting,
    pub cloud: CloudTelemetryStatus,
}

pub fn telemetry_file_path(home: &Path) -> PathBuf {
    home.join(".pdd").join(TELEMETRY_FILE_NAME)
}

pub fn telemetry_lock_path(home: &Path) -> PathBuf {
    home.join(".pdd").join(TELEMETRY_LOCK_FILE_NAME)
}

fn parse_env_override(env: &BTreeMap<String, String>) -> Option<bool> {
    let raw = env.get("PDD_TELEMETRY")?.trim().to_ascii_lowercase();
    match raw.as_str() {
        "0" | "false" | "off" | "no" => Some(false),
        "1" | "true" | "on" | "yes" => Some(true),
        _ => None,
    }
}

fn parse_file_enabled(file_text: Option<&str>, file_is_symlink: bool) -> Option<bool> {
    if file_is_symlink {
        return None;
    }
    let text = file_text?;
    let val: Value = serde_json::from_str(text).ok()?;
    val.as_object()?.get("enabled")?.as_bool()
}

/// Pure precedence resolver matching `prompts/cli/telemetry.prompt.md`:
/// 1. Explicit `PDD_TELEMETRY` env override (`0|false|off|no` or `1|true|on|yes`).
/// 2. Persisted `~/.pdd/telemetry.json` boolean `"enabled"` (ignoring symlinks/malformed JSON).
/// 3. Default enabled (`true`).
pub fn resolve_telemetry_setting(
    env: &BTreeMap<String, String>,
    file_text: Option<&str>,
    file_is_symlink: bool,
) -> TelemetrySetting {
    let file_enabled = parse_file_enabled(file_text, file_is_symlink);
    if let Some(env_val) = parse_env_override(env) {
        return TelemetrySetting {
            enabled: env_val,
            source: TelemetrySource::Env,
            file_enabled,
            env_override: true,
        };
    }
    if let Some(file_val) = file_enabled {
        return TelemetrySetting {
            enabled: file_val,
            source: TelemetrySource::File,
            file_enabled: Some(file_val),
            env_override: false,
        };
    }
    TelemetrySetting {
        enabled: true,
        source: TelemetrySource::Default,
        file_enabled: None,
        env_override: false,
    }
}

/// Reads `~/.pdd/telemetry.json` safely (never following symlinks) and resolves precedence.
pub fn resolve_telemetry_setting_in_home(
    env: &BTreeMap<String, String>,
    home: &Path,
) -> TelemetrySetting {
    let dot_pdd = home.join(".pdd");
    let file = telemetry_file_path(home);
    let dir_is_symlink = fs::symlink_metadata(&dot_pdd)
        .map(|m| m.file_type().is_symlink())
        .unwrap_or(false);
    let file_meta = fs::symlink_metadata(&file).ok();
    let file_is_symlink = dir_is_symlink
        || file_meta
            .as_ref()
            .is_some_and(|m| m.file_type().is_symlink());
    let file_text = if file_is_symlink {
        None
    } else if file_meta.as_ref().is_some_and(|m| m.is_file()) {
        read_bounded_utf8(&file, 64 * 1024, true).ok()
    } else {
        None
    };
    resolve_telemetry_setting(env, file_text.as_deref(), file_is_symlink)
}

pub fn is_telemetry_enabled(env: &BTreeMap<String, String>, home: &Path) -> bool {
    resolve_telemetry_setting_in_home(env, home).enabled
}

fn validate_telemetry_targets(home: &Path) -> Result<(PathBuf, PathBuf), String> {
    let dot_pdd = home.join(".pdd");
    if let Ok(meta) = fs::symlink_metadata(&dot_pdd) {
        if meta.file_type().is_symlink() {
            return Err("Refusing to write telemetry preference through symlinked ~/.pdd.".into());
        }
        if !meta.is_dir() {
            return Err("Cannot write telemetry preference: ~/.pdd is not a directory.".into());
        }
    }
    let file = telemetry_file_path(home);
    if let Ok(meta) = fs::symlink_metadata(&file) {
        if meta.file_type().is_symlink() {
            return Err(
                "Refusing to write telemetry preference through symlinked ~/.pdd/telemetry.json."
                    .into(),
            );
        }
        if meta.is_dir() {
            return Err(
                "Cannot write telemetry preference: ~/.pdd/telemetry.json is a directory.".into(),
            );
        }
    }
    Ok((dot_pdd, file))
}

struct TelemetryLock(File);

impl Drop for TelemetryLock {
    fn drop(&mut self) {
        let _ = self.0.unlock();
    }
}

fn acquire_telemetry_lock(home: &Path) -> Result<TelemetryLock, String> {
    let (dot_pdd, _) = validate_telemetry_targets(home)?;
    if !dot_pdd.exists() {
        let mut builder = DirBuilder::new();
        builder.recursive(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        builder
            .create(&dot_pdd)
            .map_err(|e| format!("Failed to create ~/.pdd for telemetry preference: {e}"))?;
        validate_telemetry_targets(home)?;
    }
    let lock_path = telemetry_lock_path(home);
    if let Ok(meta) = fs::symlink_metadata(&lock_path) {
        if meta.file_type().is_symlink() {
            return Err(
                "Refusing to lock telemetry preference through symlinked ~/.pdd/telemetry.json.lock."
                    .into(),
            );
        }
        if meta.is_dir() {
            return Err(
                "Cannot lock telemetry preference: ~/.pdd/telemetry.json.lock is a directory."
                    .into(),
            );
        }
    }
    let mut open = OpenOptions::new();
    open.read(true).write(true).create(true).truncate(false);
    open_options_mode(&mut open, 0o600);
    open_options_nofollow(&mut open);
    let lock_file = open
        .open(&lock_path)
        .map_err(|e| format!("Failed to open ~/.pdd/telemetry.json.lock: {e}"))?;
    let start = Instant::now();
    loop {
        match lock_file.try_lock() {
            Ok(()) => return Ok(TelemetryLock(lock_file)),
            Err(TryLockError::WouldBlock) => {
                let elapsed = start.elapsed();
                if elapsed >= LOCK_WAIT {
                    return Err(
                        "Timed out waiting for ~/.pdd/telemetry.json.lock (another pdd process is updating telemetry)."
                            .into(),
                    );
                }
                thread::sleep(LOCK_POLL.min(LOCK_WAIT - elapsed));
            }
            Err(TryLockError::Error(err)) => {
                return Err(format!(
                    "Failed to acquire ~/.pdd/telemetry.json.lock: {err}"
                ));
            }
        }
    }
}

fn write_local_telemetry_locked(home: &Path, enabled: bool) -> Result<String, String> {
    let (_, file) = validate_telemetry_targets(home)?;
    let body = format!("{}\n", json!({ "enabled": enabled }));
    write_atomic_private(&file, body.as_bytes(), 0o700, 0o600)
        .map_err(|e| format!("Failed to write ~/.pdd/telemetry.json: {e}"))?;
    Ok(body)
}

/// Persists `{"enabled":true|false}\n` to `<home>/.pdd/telemetry.json` with mode `0600`,
/// serialized via `~/.pdd/telemetry.json.lock` and refusing symlinks fail-closed.
pub fn write_local_telemetry(home: &Path, enabled: bool) -> Result<(), String> {
    let _lock = acquire_telemetry_lock(home)?;
    let _ = write_local_telemetry_locked(home, enabled)?;
    Ok(())
}

fn telemetry_http_client() -> Option<reqwest::blocking::Client> {
    reqwest::blocking::Client::builder()
        .redirect(reqwest::redirect::Policy::none())
        .timeout(CLOUD_TIMEOUT)
        .build()
        .ok()
}

fn parse_cloud_preference_body(body: &Value) -> Option<(bool, Option<String>)> {
    let obj = body.as_object()?;
    let opt_out = obj.get("agent_timing_opt_out")?.as_bool()?;
    let updated_at = match obj.get("updated_at") {
        None | Some(Value::Null) => None,
        Some(Value::String(s)) => Some(s.clone()),
        Some(_) => return None,
    };
    Some((opt_out, updated_at))
}

fn sync_cloud_preference(
    action: TelemetryAction,
    env: &BTreeMap<String, String>,
    token: Option<&str>,
) -> CloudTelemetryStatus {
    let Some(token) = token.map(str::trim).filter(|t| !t.is_empty()) else {
        return CloudTelemetryStatus {
            status: "signed_out".to_string(),
            agent_timing_opt_out: None,
            updated_at: None,
        };
    };
    let Some(endpoint) = accounts_endpoint(env) else {
        return CloudTelemetryStatus {
            status: "unsafe_endpoint".to_string(),
            agent_timing_opt_out: None,
            updated_at: None,
        };
    };
    let Some(client) = telemetry_http_client() else {
        return CloudTelemetryStatus {
            status: "unavailable".to_string(),
            agent_timing_opt_out: None,
            updated_at: None,
        };
    };
    let url = format!("{endpoint}/v2/runtime/telemetry-preferences");
    let response = match action {
        TelemetryAction::Status => client.get(&url).bearer_auth(token).send(),
        TelemetryAction::Off => client
            .put(&url)
            .bearer_auth(token)
            .json(&json!({ "agent_timing_opt_out": true }))
            .send(),
        TelemetryAction::On => client
            .put(&url)
            .bearer_auth(token)
            .json(&json!({ "agent_timing_opt_out": false }))
            .send(),
    };
    let Ok(resp) = response else {
        return CloudTelemetryStatus {
            status: "unavailable".to_string(),
            agent_timing_opt_out: None,
            updated_at: None,
        };
    };
    if resp.status().as_u16() != 200 {
        return CloudTelemetryStatus {
            status: "unavailable".to_string(),
            agent_timing_opt_out: None,
            updated_at: None,
        };
    }
    let Ok(parsed) = resp.json::<Value>() else {
        return CloudTelemetryStatus {
            status: "unavailable".to_string(),
            agent_timing_opt_out: None,
            updated_at: None,
        };
    };
    let Some((opt_out, updated_at)) = parse_cloud_preference_body(&parsed) else {
        return CloudTelemetryStatus {
            status: "unavailable".to_string(),
            agent_timing_opt_out: None,
            updated_at: None,
        };
    };
    let status = match action {
        TelemetryAction::Status => {
            if opt_out {
                "off"
            } else {
                "on"
            }
        }
        TelemetryAction::On | TelemetryAction::Off => "synced",
    };
    CloudTelemetryStatus {
        status: status.to_string(),
        agent_timing_opt_out: Some(opt_out),
        updated_at,
    }
}

/// Persists `{"enabled":true|false}\n` to `<home>/.pdd/telemetry.json` (mode `0600`,
/// serialized via `~/.pdd/telemetry.json.lock`, refusing symlinks fail-closed), resolves
/// effective precedence against `PDD_TELEMETRY`, and optionally syncs `agent_timing_opt_out`
/// to PDD Cloud when signed in (fail-open on cloud errors).
///
/// When `only_if_unset` is `true`, re-reads `<home>/.pdd/telemetry.json` while holding the
/// exclusive lock: if a valid boolean preference already appeared (e.g. from a concurrent
/// `pdd telemetry off`), preserves that file untouched and skips cloud sync.
/// When `sync_cloud` is `false`, makes zero PDD Cloud requests (used by first-time `pdd setup`
/// Enter/`y` so a second machine never undoes an account-wide opt-out).
pub fn apply_telemetry_preference_with_options(
    enabled: bool,
    env: &BTreeMap<String, String>,
    home: &Path,
    token: Option<&str>,
    only_if_unset: bool,
    sync_cloud: bool,
) -> Result<AppliedTelemetryPreference, String> {
    let written_text = {
        let _lock = acquire_telemetry_lock(home)?;
        if only_if_unset {
            let existing = resolve_telemetry_setting_in_home(env, home);
            if let Some(existing_enabled) = existing.file_enabled {
                return Ok(AppliedTelemetryPreference {
                    preserved_existing: true,
                    local_enabled: existing_enabled,
                    resolved: existing,
                    cloud: CloudTelemetryStatus {
                        status: "skipped".to_string(),
                        agent_timing_opt_out: None,
                        updated_at: None,
                    },
                });
            }
        }
        write_local_telemetry_locked(home, enabled)?
    };
    let resolved = resolve_telemetry_setting(env, Some(&written_text), false);
    let cloud = if sync_cloud {
        let action = if enabled {
            TelemetryAction::On
        } else {
            TelemetryAction::Off
        };
        sync_cloud_preference(action, env, token)
    } else {
        CloudTelemetryStatus {
            status: "skipped".to_string(),
            agent_timing_opt_out: None,
            updated_at: None,
        }
    };
    Ok(AppliedTelemetryPreference {
        preserved_existing: false,
        local_enabled: enabled,
        resolved,
        cloud,
    })
}

/// Persists `{"enabled":true|false}\n` unconditionally and syncs to PDD Cloud when signed in.
pub fn apply_telemetry_preference(
    enabled: bool,
    env: &BTreeMap<String, String>,
    home: &Path,
    token: Option<&str>,
) -> Result<AppliedTelemetryPreference, String> {
    apply_telemetry_preference_with_options(enabled, env, home, token, false, true)
}

pub fn run_telemetry_command(
    action: TelemetryAction,
    json_mode: bool,
    env: &BTreeMap<String, String>,
    home: &Path,
    token: Option<&str>,
) -> TelemetryCommandOutput {
    match action {
        TelemetryAction::Off | TelemetryAction::On => {
            let desired_enabled = matches!(action, TelemetryAction::On);
            let applied = match apply_telemetry_preference(desired_enabled, env, home, token) {
                Ok(applied) => applied,
                Err(err) => {
                    return TelemetryCommandOutput {
                        exit_code: 1,
                        stdout: String::new(),
                        stderr: format!("{err}\n"),
                    };
                }
            };
            let resolved = applied.resolved;
            let cloud = applied.cloud;
            if json_mode {
                let payload = json!({
                    "ok": true,
                    "action": action.as_str(),
                    "enabled": resolved.enabled,
                    "local_enabled": desired_enabled,
                    "source": resolved.source.as_str(),
                    "env_override": resolved.env_override,
                    "cloud": cloud.to_json(),
                    "privacy_summary": PRIVACY_SUMMARY,
                });
                return TelemetryCommandOutput {
                    exit_code: 0,
                    stdout: format!("{payload}\n"),
                    stderr: String::new(),
                };
            }
            let mut lines = vec![format!(
                "Coding-agent timing sync: {}",
                if desired_enabled { "on" } else { "off" }
            )];
            if resolved.env_override && resolved.enabled != desired_enabled {
                lines.push(format!(
                    "Note: PDD_TELEMETRY env var currently overrides this setting to {} for this shell.",
                    if resolved.enabled { "on" } else { "off" }
                ));
            }
            lines.push("Saved locally in ~/.pdd/telemetry.json.".to_string());
            let cloud_line = match (action, cloud.status.as_str()) {
                (TelemetryAction::Off, "synced") => {
                    "Synced to PDD Cloud (account opt-out saved)."
                }
                (TelemetryAction::On, "synced") => {
                    "Synced to PDD Cloud (account timing sync enabled)."
                }
                (TelemetryAction::Off, "signed_out") => {
                    "PDD Cloud: signed out (local opt-out saved; run gh auth login to sync across machines)."
                }
                (TelemetryAction::On, "signed_out") => {
                    "PDD Cloud: signed out (local setting saved; run gh auth login to sync across machines)."
                }
                (TelemetryAction::Off, _) => {
                    "PDD Cloud: unavailable (local opt-out saved; retry later or toggle on the website)."
                }
                (TelemetryAction::On, _) => {
                    "PDD Cloud: unavailable (local setting saved; retry later or toggle on the website)."
                }
                (TelemetryAction::Status, _) => unreachable!(),
            };
            lines.push(cloud_line.to_string());
            lines.push(PRIVACY_SUMMARY.to_string());
            TelemetryCommandOutput {
                exit_code: 0,
                stdout: format!("{}\n", lines.join("\n")),
                stderr: String::new(),
            }
        }
        TelemetryAction::Status => {
            let resolved = resolve_telemetry_setting_in_home(env, home);
            let cloud = sync_cloud_preference(TelemetryAction::Status, env, token);
            let local_enabled = resolved.file_enabled.unwrap_or(true);
            let effective_enabled = resolved.enabled && cloud.status != "off";
            if json_mode {
                let payload = json!({
                    "ok": true,
                    "action": "status",
                    "enabled": effective_enabled,
                    "local_enabled": local_enabled,
                    "source": resolved.source.as_str(),
                    "env_override": resolved.env_override,
                    "cloud": cloud.to_json(),
                    "privacy_summary": PRIVACY_SUMMARY,
                });
                return TelemetryCommandOutput {
                    exit_code: 0,
                    stdout: format!("{payload}\n"),
                    stderr: String::new(),
                };
            }
            let local_label = match resolved.source {
                TelemetrySource::Default => "default",
                TelemetrySource::File => "~/.pdd/telemetry.json",
                TelemetrySource::Env => "overridden by PDD_TELEMETRY env var",
            };
            let cloud_label = match cloud.status.as_str() {
                "on" => "on",
                "off" => "off (opted out on PDD Cloud)",
                "signed_out" => "signed out",
                _ => "unavailable",
            };
            let stdout = format!(
                "Coding-agent timing sync: {}\n  Local: {} ({})\n  Cloud: {}\n{}\n",
                if effective_enabled { "on" } else { "off" },
                if resolved.enabled { "on" } else { "off" },
                local_label,
                cloud_label,
                PRIVACY_SUMMARY
            );
            TelemetryCommandOutput {
                exit_code: 0,
                stdout,
                stderr: String::new(),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::{Read, Write};
    use std::net::TcpListener;
    use std::sync::{Arc, Mutex};
    use tempfile::tempdir;

    fn env_of(pairs: &[(&str, &str)]) -> BTreeMap<String, String> {
        pairs
            .iter()
            .map(|(k, v)| (k.to_string(), v.to_string()))
            .collect()
    }

    #[test]
    fn precedence_resolves_env_over_file_over_default() {
        let def = resolve_telemetry_setting(&env_of(&[]), None, false);
        assert_eq!(
            def,
            TelemetrySetting {
                enabled: true,
                source: TelemetrySource::Default,
                file_enabled: None,
                env_override: false,
            }
        );

        let file_off = resolve_telemetry_setting(&env_of(&[]), Some(r#"{"enabled":false}"#), false);
        assert_eq!(
            file_off,
            TelemetrySetting {
                enabled: false,
                source: TelemetrySource::File,
                file_enabled: Some(false),
                env_override: false,
            }
        );

        let env_on = resolve_telemetry_setting(
            &env_of(&[("PDD_TELEMETRY", "1")]),
            Some(r#"{"enabled":false}"#),
            false,
        );
        assert_eq!(
            env_on,
            TelemetrySetting {
                enabled: true,
                source: TelemetrySource::Env,
                file_enabled: Some(false),
                env_override: true,
            }
        );

        let env_off = resolve_telemetry_setting(
            &env_of(&[("PDD_TELEMETRY", "OFF")]),
            Some(r#"{"enabled":true}"#),
            false,
        );
        assert_eq!(
            env_off,
            TelemetrySetting {
                enabled: false,
                source: TelemetrySource::Env,
                file_enabled: Some(true),
                env_override: true,
            }
        );

        // Symlinked or malformed files fall back cleanly to default ON.
        let sym = resolve_telemetry_setting(&env_of(&[]), Some(r#"{"enabled":false}"#), true);
        assert!(sym.enabled && sym.source == TelemetrySource::Default);
        let bad = resolve_telemetry_setting(&env_of(&[]), Some(r#"{"enabled":"false"}"#), false);
        assert!(bad.enabled && bad.source == TelemetrySource::Default);
    }

    #[test]
    fn write_local_telemetry_sets_0600_and_refuses_symlinks() {
        let tmp = tempdir().unwrap();
        write_local_telemetry(tmp.path(), false).unwrap();
        let path = telemetry_file_path(tmp.path());
        assert_eq!(fs::read_to_string(&path).unwrap(), "{\"enabled\":false}\n");
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = fs::metadata(&path).unwrap().permissions().mode() & 0o777;
            assert_eq!(mode, 0o600);
        }

        #[cfg(unix)]
        {
            let target = tmp.path().join("outside.txt");
            fs::write(&target, "untouched").unwrap();
            fs::remove_file(&path).unwrap();
            std::os::unix::fs::symlink(&target, &path).unwrap();
            let err = write_local_telemetry(tmp.path(), true).unwrap_err();
            assert!(err.contains("symlink"), "{err}");
            assert_eq!(fs::read_to_string(&target).unwrap(), "untouched");
        }
    }

    #[test]
    fn off_and_on_sync_cloud_and_stay_fail_open_offline() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let seen = Arc::new(Mutex::new(Vec::<(String, String)>::new()));
        let seen_srv = Arc::clone(&seen);
        let handle = std::thread::spawn(move || {
            for response_body in [
                r#"{"agent_timing_opt_out":true,"updated_at":"2026-12-19T19:00:00Z"}"#,
                r#"{"agent_timing_opt_out":false,"updated_at":"2026-12-19T19:05:00Z"}"#,
            ] {
                let (mut stream, _) = listener.accept().unwrap();
                let mut buf = [0u8; 4096];
                let n = stream.read(&mut buf).unwrap();
                let raw = String::from_utf8_lossy(&buf[..n]).into_owned();
                let first_line = raw.lines().next().unwrap_or("").to_string();
                let body = raw.split("\r\n\r\n").nth(1).unwrap_or("").to_string();
                seen_srv.lock().unwrap().push((first_line, body));
                let reply = format!(
                    "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                    response_body.len(),
                    response_body
                );
                let _ = stream.write_all(reply.as_bytes());
            }
        });

        let home = tempdir().unwrap();
        let env = env_of(&[("PDD_ACCOUNTS_URL", &format!("http://{addr}"))]);
        let off = run_telemetry_command(
            TelemetryAction::Off,
            true,
            &env,
            home.path(),
            Some("gho_secret_tok"),
        );
        assert_eq!(off.exit_code, 0, "stderr={}", off.stderr);
        let off_json: Value = serde_json::from_str(&off.stdout).unwrap();
        assert_eq!(off_json["enabled"], false);
        assert_eq!(off_json["cloud"]["status"], "synced");
        assert_eq!(off_json["cloud"]["agent_timing_opt_out"], true);

        let on = run_telemetry_command(
            TelemetryAction::On,
            true,
            &env,
            home.path(),
            Some("gho_secret_tok"),
        );
        assert_eq!(on.exit_code, 0, "stderr={}", on.stderr);
        let on_json: Value = serde_json::from_str(&on.stdout).unwrap();
        assert_eq!(on_json["enabled"], true);
        assert_eq!(on_json["cloud"]["status"], "synced");
        assert_eq!(on_json["cloud"]["agent_timing_opt_out"], false);

        handle.join().unwrap();
        let calls = seen.lock().unwrap();
        assert_eq!(calls.len(), 2);
        assert!(calls[0]
            .0
            .starts_with("PUT /v2/runtime/telemetry-preferences "));
        assert!(calls[0].1.contains("\"agent_timing_opt_out\":true"));
        assert!(calls[1]
            .0
            .starts_with("PUT /v2/runtime/telemetry-preferences "));
        assert!(calls[1].1.contains("\"agent_timing_opt_out\":false"));

        // Signed out keeps local opt-out with exit 0 and zero network calls.
        let offline_off =
            run_telemetry_command(TelemetryAction::Off, false, &env, home.path(), None);
        assert_eq!(offline_off.exit_code, 0);
        assert!(offline_off.stdout.contains("PDD Cloud: signed out"));
        assert!(!is_telemetry_enabled(&env_of(&[]), home.path()));
    }

    #[test]
    fn unsafe_endpoint_redirect_500_and_symlinked_dot_pdd_dir_fail_safely() {
        let home = tempdir().unwrap();
        // 1. Unsafe plain-HTTP non-loopback endpoint never leaks token or makes requests.
        let unsafe_env = env_of(&[("PDD_ACCOUNTS_URL", "http://accounts.example.com")]);
        let res = run_telemetry_command(
            TelemetryAction::Off,
            true,
            &unsafe_env,
            home.path(),
            Some("gho_super_secret"),
        );
        assert_eq!(res.exit_code, 0);
        assert!(!res.stdout.contains("gho_super_secret"));
        assert!(!res.stderr.contains("gho_super_secret"));
        let j: Value = serde_json::from_str(&res.stdout).unwrap();
        assert_eq!(j["cloud"]["status"], "unsafe_endpoint");

        // 2. HTTP 307 redirect and HTTP 500 fail open with exit 0 and never follow redirects.
        let target_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let target_addr = target_listener.local_addr().unwrap();
        target_listener.set_nonblocking(true).unwrap();

        let srv_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let srv_addr = srv_listener.local_addr().unwrap();
        let srv_handle = std::thread::spawn(move || {
            for reply in [
                format!(
                    "HTTP/1.1 307 Temporary Redirect\r\nLocation: http://{target_addr}/v2/runtime/telemetry-preferences\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
                ),
                "HTTP/1.1 500 Internal Server Error\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
                    .to_string(),
            ] {
                let (mut stream, _) = srv_listener.accept().unwrap();
                let mut buf = [0u8; 2048];
                let _ = stream.read(&mut buf);
                let _ = stream.write_all(reply.as_bytes());
            }
        });
        let srv_env = env_of(&[("PDD_ACCOUNTS_URL", &format!("http://{srv_addr}"))]);
        let r307 = run_telemetry_command(
            TelemetryAction::Off,
            true,
            &srv_env,
            home.path(),
            Some("gho_super_secret"),
        );
        assert_eq!(r307.exit_code, 0);
        assert!(!r307.stdout.contains("gho_super_secret"));
        assert_eq!(
            serde_json::from_str::<Value>(&r307.stdout).unwrap()["cloud"]["status"],
            "unavailable"
        );
        let r500 = run_telemetry_command(
            TelemetryAction::On,
            true,
            &srv_env,
            home.path(),
            Some("gho_super_secret"),
        );
        assert_eq!(r500.exit_code, 0);
        assert!(!r500.stdout.contains("gho_super_secret"));
        assert_eq!(
            serde_json::from_str::<Value>(&r500.stdout).unwrap()["cloud"]["status"],
            "unavailable"
        );
        srv_handle.join().unwrap();
        assert!(
            matches!(
                target_listener.accept(),
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock
            ),
            "bearer token must never follow redirects"
        );

        // 3. Symlinked ~/.pdd directory is ignored on read and refused on write.
        #[cfg(unix)]
        {
            let sym_home = tempdir().unwrap();
            let real_dir = tempdir().unwrap();
            fs::write(
                real_dir.path().join("telemetry.json"),
                "{\"enabled\":false}\n",
            )
            .unwrap();
            std::os::unix::fs::symlink(real_dir.path(), sym_home.path().join(".pdd")).unwrap();
            let read_res = resolve_telemetry_setting_in_home(&env_of(&[]), sym_home.path());
            assert!(read_res.enabled && read_res.source == TelemetrySource::Default);
            let write_err = write_local_telemetry(sym_home.path(), true).unwrap_err();
            assert!(write_err.contains("symlink"), "{write_err}");
        }
    }

    #[test]
    fn only_if_unset_serializes_under_lock_preserves_concurrent_opt_out_and_refuses_symlink_lock() {
        let home = tempdir().unwrap();
        // 1. Hold the telemetry lock in the main thread while a background thread attempts
        //    only_if_unset=true, enabled=true. Write {"enabled":false} before releasing the lock
        //    so the waiter must observe the concurrent opt-out and preserve it untouched.
        let lock = acquire_telemetry_lock(home.path()).unwrap();
        let home_path = home.path().to_path_buf();
        let waiter = std::thread::spawn(move || {
            apply_telemetry_preference_with_options(
                true,
                &env_of(&[]),
                &home_path,
                Some("gho_tok"),
                true,
                false,
            )
        });
        std::thread::sleep(Duration::from_millis(60));
        write_local_telemetry_locked(home.path(), false).unwrap();
        drop(lock);

        let res = waiter.join().unwrap().unwrap();
        assert!(res.preserved_existing);
        assert!(!res.local_enabled);
        assert!(!res.resolved.enabled);
        assert_eq!(res.cloud.status, "skipped");
        assert_eq!(
            fs::read_to_string(telemetry_file_path(home.path())).unwrap(),
            "{\"enabled\":false}\n"
        );

        // 2. sync_cloud=false skips cloud sync even with a token and safe endpoint.
        let fresh = tempdir().unwrap();
        let local_only = apply_telemetry_preference_with_options(
            true,
            &env_of(&[("PDD_ACCOUNTS_URL", "http://127.0.0.1:1")]),
            fresh.path(),
            Some("gho_tok"),
            true,
            false,
        )
        .unwrap();
        assert!(!local_only.preserved_existing);
        assert!(local_only.local_enabled);
        assert_eq!(local_only.cloud.status, "skipped");

        // 3. Symlinked telemetry.json.lock fails closed without touching target.
        #[cfg(unix)]
        {
            let sym_home = tempdir().unwrap();
            let outside = sym_home.path().join("outside-lock.txt");
            fs::write(&outside, "keep").unwrap();
            fs::create_dir_all(sym_home.path().join(".pdd")).unwrap();
            std::os::unix::fs::symlink(&outside, telemetry_lock_path(sym_home.path())).unwrap();
            let err = apply_telemetry_preference_with_options(
                false,
                &env_of(&[]),
                sym_home.path(),
                None,
                true,
                false,
            )
            .unwrap_err();
            assert!(err.contains("symlink"), "{err}");
            assert_eq!(fs::read_to_string(&outside).unwrap(), "keep");
        }
    }
}

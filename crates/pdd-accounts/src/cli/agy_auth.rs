// Prompt: prompts/cli/accounts-cli.prompt.md

use crate::cloud::client::remember_agy_bundle_secrets;
use crate::cloud::state::resolve_home_dir_opt;
use crate::core::types::CloudAccountsError;
use crate::wrappers::agy_profile::{isolated_agy_env, TOKEN_PATH};
use crate::wrappers::session::{assert_safe_runtime_dir, spawn_session_binary, WrapperSignalGuard};
use crate::wrappers::session::{default_is_pid_alive, signal_to_exit_code};
use base64::{engine::general_purpose::STANDARD, Engine};
use pdd_infra::fs_safe::{
    create_private_dir_atomic, open_options_nofollow, resolve_absolute, resolve_pdd_state_base,
};
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs::{self, OpenOptions};
use std::io::{self, Read, Write};
use std::path::Path;
use uuid::Uuid;

pub fn validate_agy_bundle(bundle: &Value) -> Result<(), CloudAccountsError> {
    remember_agy_bundle_secrets(bundle);
    if bundle["auth_method"] != "consumer"
        || !bundle
            .pointer("/token/refresh_token")
            .and_then(Value::as_str)
            .is_some_and(|token| !token.trim().is_empty())
    {
        return Err(CloudAccountsError::new(
            "Expected an agy consumer login with a refresh token.",
            "invalid_local_login",
        ));
    }
    Ok(())
}

pub fn decode_agy_bundle(raw: &[u8]) -> Result<Value, CloudAccountsError> {
    let invalid = || CloudAccountsError::new("Invalid agy token JSON.", "invalid_local_login");
    let raw = raw.trim_ascii();
    let decoded;
    let json = if let Some(encoded) = raw.strip_prefix(b"go-keyring-base64:") {
        decoded = STANDARD
            .decode(encoded.trim_ascii())
            .map_err(|_| invalid())?;
        decoded.as_slice()
    } else {
        raw
    };
    let bundle = serde_json::from_slice(json).map_err(|_| invalid())?;
    validate_agy_bundle(&bundle)?;
    Ok(bundle)
}

fn read_token(path: &Path) -> io::Result<Vec<u8>> {
    if path
        .components()
        .any(|part| part == std::path::Component::ParentDir)
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "unsafe agy token path",
        ));
    }
    // Allow system aliases such as macOS /var but refuse a symlink at the file or
    // its profile directory, as well as special files.
    if path
        .parent()
        .is_some_and(|dir| fs::symlink_metadata(dir).is_ok_and(|m| m.is_symlink()))
        || !fs::symlink_metadata(path)?.is_file()
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "expected a regular agy token file",
        ));
    }
    let mut options = OpenOptions::new();
    open_options_nofollow(options.read(true));
    let mut bytes = Vec::new();
    options.open(path)?.read_to_end(&mut bytes)?;
    Ok(bytes)
}

pub(super) fn import_agy_bundle(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    from: Option<&str>,
) -> Result<Value, CloudAccountsError> {
    let source = if let Some(from) = from.filter(|source| !source.trim().is_empty()) {
        let source = resolve_absolute(&cwd.join(from));
        if fs::symlink_metadata(&source).is_ok_and(|meta| meta.is_dir()) {
            source.join("antigravity-oauth-token")
        } else {
            source
        }
    } else {
        let home = resolve_home_dir_opt(env).ok_or_else(|| {
            CloudAccountsError::new(
                "Cannot locate your Antigravity home.",
                "missing_local_login",
            )
        })?;
        home.join(TOKEN_PATH)
    };
    match read_token(&source) {
        Ok(bytes) => decode_agy_bundle(&bytes),
        #[cfg(target_os = "macos")]
        Err(error) if error.kind() == io::ErrorKind::NotFound && from.is_none() => {
            let mut sec_cmd = std::process::Command::new("/usr/bin/security");
            sec_cmd.args([
                "find-generic-password",
                "-s",
                "gemini",
                "-a",
                "antigravity",
                "-w",
            ]);
            for key in crate::core::types::HERDR_PANE_ENV_KEYS {
                sec_cmd.env_remove(key);
            }
            let output = sec_cmd
                .output()
                .ok()
                .filter(|result| result.status.success())
                .ok_or_else(|| {
                    CloudAccountsError::new(
                        "No agy login found in the macOS Keychain.",
                        "missing_local_login",
                    )
                })?;
            decode_agy_bundle(&output.stdout)
        }
        Err(error) => Err(CloudAccountsError::new(
            format!("Cannot read agy token file {}: {error}", source.display()),
            "missing_local_login",
        )),
    }
}

pub(super) fn login_agy(
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<Result<Value, i32>, CloudAccountsError> {
    let root = resolve_pdd_state_base(env).join("agy-enrollment");
    let root = assert_safe_runtime_dir(&root, true, None, "agy enrollment")?;
    let suffix = Uuid::new_v4().simple().to_string();
    let home = root.join(format!("login-{}-{}", std::process::id(), &suffix[..16]));
    create_private_dir_atomic(&home, false)
        .map_err(|error| CloudAccountsError::new(error.to_string(), "io_error"))?;
    let result = sign_in(cwd, env, &home);
    let _ = fs::remove_dir_all(&home);
    result
}

pub(super) fn sweep_agy_login_directories(env: &BTreeMap<String, String>) {
    let root = resolve_pdd_state_base(env).join("agy-enrollment");
    match fs::symlink_metadata(&root) {
        Ok(_) => (),
        Err(error) if error.kind() == io::ErrorKind::NotFound => return,
        Err(error) => return warn_sweep_error(error),
    }
    let root = match assert_safe_runtime_dir(&root, true, None, "agy enrollment") {
        Ok(root) => root,
        Err(error) => return warn_sweep_error(error),
    };
    if let Err(error) = sweep_abandoned_logins(&root) {
        warn_sweep_error(error);
    }
}

fn warn_sweep_error(error: impl std::fmt::Display) {
    let _ = writeln!(
        io::stderr().lock(),
        "pdd accounts add: agy enrollment cleanup failed: {error}"
    );
}

fn sweep_abandoned_logins(root: &Path) -> io::Result<()> {
    for entry in fs::read_dir(root)? {
        let entry = match entry {
            Ok(entry) => entry,
            Err(error) => {
                warn_sweep_error(error);
                continue;
            }
        };
        let name = entry.file_name();
        let Some((pid, suffix)) = name
            .to_str()
            .and_then(|name| name.strip_prefix("login-"))
            .and_then(|name| name.split_once('-'))
        else {
            continue;
        };
        let Ok(pid) = pid.parse::<u32>() else {
            continue;
        };
        if suffix.len() == 16
            && suffix.bytes().all(|b| b.is_ascii_hexdigit())
            && !default_is_pid_alive(pid)
        {
            let result = entry.file_type().and_then(|kind| {
                if kind.is_dir() {
                    fs::remove_dir_all(entry.path())
                } else {
                    Ok(())
                }
            });
            if let Err(error) = result {
                if error.kind() != io::ErrorKind::NotFound {
                    warn_sweep_error(error);
                }
            }
        }
    }
    Ok(())
}

fn sign_in(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    home: &Path,
) -> Result<Result<Value, i32>, CloudAccountsError> {
    let mut child_env = isolated_agy_env(env, home, true);
    crate::wrappers::session::remove_herdr_pane_env(&mut child_env);
    let command = env
        .get("PDD_AGY_BIN")
        .map(String::as_str)
        .filter(|s| !s.is_empty())
        .unwrap_or("agy");
    let signals = WrapperSignalGuard::install();
    let result = spawn_session_binary(command, &["acp".into(), "--login".into()], cwd, &child_env);
    if let Some(signal) = signals.received_signal_name() {
        return Ok(Err(signal_to_exit_code(signal)));
    }
    if result.exit_code() != 0 {
        return Ok(Err(result.exit_code()));
    }
    let bytes = read_token(&home.join(TOKEN_PATH)).map_err(|_| {
        CloudAccountsError::new(
            "agy sign-in did not create a token file.",
            "missing_local_login",
        )
    })?;
    decode_agy_bundle(&bytes).map(Ok)
}

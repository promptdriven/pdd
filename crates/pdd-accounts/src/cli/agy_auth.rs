// Prompt: prompts/cli/accounts-cli.prompt.md

use crate::core::types::CloudAccountsError;
use crate::wrappers::agy_profile::{isolated_agy_env, TOKEN_PATH};
use crate::wrappers::session::{spawn_wrapped_binary, WrapperSignalGuard};
use base64::{engine::general_purpose::STANDARD, Engine};
use pdd_infra::fs_safe::{open_options_nofollow, resolve_absolute};
use pdd_infra::redact::remember_secrets_from_json;
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs::{self, OpenOptions};
use std::io::{self, Read};
use std::path::{Path, PathBuf};

pub fn validate_agy_bundle(bundle: &Value) -> Result<(), CloudAccountsError> {
    remember_secrets_from_json(&bundle["token"]);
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
        let home = env
            .get("HOME")
            .map(PathBuf::from)
            .or_else(dirs::home_dir)
            .ok_or_else(|| {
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
            let output = std::process::Command::new("/usr/bin/security")
                .args([
                    "find-generic-password",
                    "-s",
                    "gemini",
                    "-a",
                    "antigravity",
                    "-w",
                ])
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
    let home = tempfile::Builder::new()
        .prefix("pdd-agy-login-")
        .tempdir()
        .map_err(|error| CloudAccountsError::new(error.to_string(), "io_error"))?;
    let child_env = isolated_agy_env(env, home.path());
    let command = env
        .get("PDD_AGY_BIN")
        .map(String::as_str)
        .filter(|s| !s.is_empty())
        .unwrap_or("agy");
    let signals = WrapperSignalGuard::install();
    let result = spawn_wrapped_binary(command, &["acp".into(), "--login".into()], cwd, &child_env);
    if let Some(signal) = signals.received_signal_name() {
        return Ok(Err(pdd_infra::subprocess::signal_to_exit_code(signal)));
    }
    if result.exit_code() != 0 {
        return Ok(Err(result.exit_code()));
    }
    let bytes = read_token(&home.path().join(TOKEN_PATH)).map_err(|_| {
        CloudAccountsError::new(
            "agy sign-in did not create a token file.",
            "missing_local_login",
        )
    })?;
    decode_agy_bundle(&bytes).map(Ok)
}

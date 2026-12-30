// Prompt: prompts/cli/accounts-cli.prompt.md

//! Interactive provider login, temp private dir management, local lease materialization,
//! upload conflict/retry resolution, and single/loop enrollment orchestration.

pub mod replace_hint;

use super::agy_auth::{import_agy_bundle, login_agy, sweep_agy_login_directories};
use super::enroll_upload::{
    ask_prompt_raw, upload_account_with_conflict_and_retry, UploadOutcome, UploadParams,
};
use super::format::{
    account_display_state, default_account_label, derive_email_base_label, detect_codex_plan,
    extract_account_response_email, extract_agy_email, extract_codex_email,
    format_enrolled_email_suffix, next_disambiguated_label, resolve_enrolled_email, sanitize_label,
    sanitize_status_text,
};
use super::import_auth::{
    assert_non_symlink_import_file, detect_import_provider, parse_claude_credential_bundle_text,
    read_claude_credential_bundle_from_path, read_codex_full_auth_bundle,
    read_local_claude_credential_bundle, resolve_codex_import_source,
    scrub_imported_codex_source_refresh_token, ClaudeCredentialBundle,
};
use super::share::{
    apply_share_payloads_to_accounts, fetch_accounts_list, format_share_suffix,
    merge_share_payloads, parse_with_targets, resolve_share_payloads, SharePayload,
};
use crate::cloud::classify::is_reauth_required_account;
use crate::cloud::client::report_cloud_account_usage;
use crate::cloud::codex_limits::read_codex_usage_windows;
use crate::cloud::state::{
    claude_token_fingerprint, managed_claude_settings_path, managed_codex_auth_path,
    managed_codex_config_path, mark_local_account_reauth_required, pdd_managed_codex_home,
    read_cloud_accounts_state, record_account_sign_in, save_active_lease_metadata,
    write_cloud_accounts_state, SaveLeaseMetadataOptions, StateUpdate,
};
use crate::config::claude_gateway::materialize_local_claude_auth;
use crate::config::codex_gateway::{materialize_local_codex_auth, stop_codex_app_server_daemon};
use crate::core::types::{iso_from_epoch_ms, now_epoch_ms, CloudAccountsError};
use crate::leases::{lease_cloud_account, LeaseRequest};
use pdd_infra::fs_safe::{
    create_private_dir_atomic, resolve_absolute, resolve_pdd_state_base, write_atomic_private,
};
use pdd_infra::redact::{redact_secrets, remember_secret};
use pdd_infra::subprocess::run_direct_command;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, Read, Write};
#[cfg(unix)]
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};
use uuid::Uuid;
use zeroize::{Zeroize, Zeroizing};

fn exit_status_is_sigint(status: &std::process::ExitStatus) -> bool {
    #[cfg(unix)]
    {
        status.signal() == Some(libc::SIGINT)
    }
    #[cfg(not(unix))]
    {
        let _ = status;
        false
    }
}

fn terminate_child_pid(pid: u32) {
    #[cfg(unix)]
    {
        if pid > 0 && pid <= i32::MAX as u32 {
            unsafe {
                let _ = libc::kill(pid as libc::pid_t, libc::SIGTERM);
            }
        }
    }
    #[cfg(not(unix))]
    let _ = pid;
}

pub fn create_temp_private_dir(
    prefix: &str,
    tmp_root: Option<&Path>,
    env: &BTreeMap<String, String>,
) -> Result<PathBuf, CloudAccountsError> {
    let root_dir = tmp_root
        .map(Path::to_path_buf)
        .or_else(|| {
            env.get("PDD_CODEX_RUNTIME_ROOT")
                .map(|s| s.trim())
                .filter(|s| !s.is_empty())
                .map(PathBuf::from)
        })
        .unwrap_or_else(|| resolve_pdd_state_base(env).join("codex-runtime"));

    if !root_dir.exists() {
        create_private_dir_atomic(&root_dir, true).map_err(|e| {
            CloudAccountsError::new(format!("mkdir {}: {e}", root_dir.display()), "io_error")
        })?;
    }

    let unique = &Uuid::new_v4().simple().to_string()[..16];
    let dir = root_dir.join(format!("{prefix}{unique}"));
    create_private_dir_atomic(&dir, false).map_err(|e| {
        CloudAccountsError::new(format!("mkdir {}: {e}", dir.display()), "io_error")
    })?;
    Ok(dir)
}

pub fn remove_temp_private_dir(dir: Option<&Path>) {
    if let Some(d) = dir {
        let _ = fs::remove_dir_all(d);
    }
}

pub fn has_local_materialized_file(provider: &str, env: &BTreeMap<String, String>) -> bool {
    if provider == "claude" {
        fs::metadata(managed_claude_settings_path(env)).is_ok_and(|m| m.file_type().is_file())
    } else {
        fs::metadata(managed_codex_auth_path(env)).is_ok_and(|m| m.file_type().is_file())
            && fs::metadata(managed_codex_config_path(env)).is_ok_and(|m| m.file_type().is_file())
    }
}

struct LoginRunResult {
    code: i32,
    aborted: bool,
    stdout: Zeroizing<String>,
    stderr: Zeroizing<String>,
}

fn strip_ansi_csi(text: &str) -> Zeroizing<String> {
    let mut out = Zeroizing::new(String::with_capacity(text.len()));
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '\x1b' && chars.peek() == Some(&'[') {
            chars.next();
            for ch in chars.by_ref() {
                if ('@'..='~').contains(&ch) {
                    break;
                }
            }
            continue;
        }
        out.push(c);
    }
    out
}

fn emit_redacted_relay_lines<W: Write>(
    segment: &str,
    in_wrapped_token: &mut bool,
    prev_ended_cr: &mut bool,
    writer: &mut W,
) {
    let mut rest = segment;
    if *prev_ended_cr && !rest.is_empty() {
        *prev_ended_cr = false;
        if let Some(after_lf) = rest.strip_prefix('\n') {
            let _ = writer.write_all(b"\n");
            rest = after_lf;
        }
    }
    let bytes = rest.as_bytes();
    let mut pos = 0usize;
    while pos < bytes.len() {
        let start = pos;
        while pos < bytes.len() && bytes[pos] != b'\n' && bytes[pos] != b'\r' {
            pos += 1;
        }
        let body = &rest[start..pos];
        let eol_start = pos;
        if pos < bytes.len() {
            if bytes[pos] == b'\r' {
                pos += 1;
                if pos < bytes.len() && bytes[pos] == b'\n' {
                    pos += 1;
                } else if pos == bytes.len() {
                    *prev_ended_cr = true;
                }
            } else {
                pos += 1;
            }
        }
        let eol = &rest[eol_start..pos];
        let plain = strip_ansi_csi(body);
        let trimmed = plain.trim();
        let redacted = if plain.contains("sk-ant-oat") || plain.contains("sk-ant-") {
            *in_wrapped_token = true;
            redact_secrets(&plain, &[])
        } else if *in_wrapped_token
            && !trimmed.is_empty()
            && trimmed
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
        {
            "[redacted]".to_string()
        } else {
            *in_wrapped_token = false;
            let redacted_plain = redact_secrets(&plain, &[]);
            if redacted_plain != *plain {
                redacted_plain
            } else {
                redact_secrets(body, &[])
            }
        };
        let _ = writer.write_all(redacted.as_bytes());
        let _ = writer.write_all(eol.as_bytes());
    }
    let _ = writer.flush();
}

/// Relay a child stream line-by-line with secret redaction so partial chunks never
/// split a token across terminal writes, while returning the full raw output inside
/// a `Zeroizing<String>` for internal token extraction and immediate scrubbing.
pub(crate) fn relay_and_collect_redacted_stream<R: Read, W: Write>(
    reader: &mut R,
    writer: &mut W,
) -> Zeroizing<String> {
    let mut collected = Zeroizing::new(String::new());
    let mut pending_line = Zeroizing::new(String::new());
    let mut utf8_carry = Zeroizing::new(Vec::<u8>::new());
    let mut in_wrapped_token = false;
    let mut prev_ended_cr = false;
    let mut buf = Zeroizing::new([0u8; 4096]);

    while let Ok(n) = reader.read(&mut *buf) {
        if n == 0 {
            break;
        }
        utf8_carry.extend_from_slice(&buf[..n]);
        let decoded = Zeroizing::new(match std::str::from_utf8(&utf8_carry) {
            Ok(valid) => {
                let s = valid.to_string();
                utf8_carry.zeroize();
                utf8_carry.clear();
                s
            }
            Err(err) => {
                let valid_len = err.valid_up_to();
                let mut s = std::str::from_utf8(&utf8_carry[..valid_len])
                    .unwrap_or_default()
                    .to_string();
                let consume = if let Some(invalid_len) = err.error_len() {
                    s.push('\u{FFFD}');
                    valid_len + invalid_len
                } else {
                    valid_len
                };
                let rest = Zeroizing::new(utf8_carry[consume..].to_vec());
                utf8_carry.zeroize();
                utf8_carry = rest;
                s
            }
        });
        if !decoded.is_empty() {
            collected.push_str(&decoded);
            pending_line.push_str(&decoded);
            if let Some(last_break) = pending_line.rfind(['\n', '\r']) {
                emit_redacted_relay_lines(
                    &pending_line[..=last_break],
                    &mut in_wrapped_token,
                    &mut prev_ended_cr,
                    writer,
                );
                let tail = Zeroizing::new(pending_line[last_break + 1..].to_string());
                pending_line.zeroize();
                pending_line.push_str(&tail);
            }
        }
    }
    buf.zeroize();

    if !utf8_carry.is_empty() {
        let trailing = Zeroizing::new(String::from_utf8_lossy(&utf8_carry).into_owned());
        utf8_carry.zeroize();
        utf8_carry.clear();
        collected.push_str(&trailing);
        pending_line.push_str(&trailing);
    }
    if !pending_line.is_empty() {
        emit_redacted_relay_lines(
            &pending_line,
            &mut in_wrapped_token,
            &mut prev_ended_cr,
            writer,
        );
        pending_line.zeroize();
    }

    collected
}

fn run_interactive_claude_setup_token(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    timeout_ms: u64,
) -> Result<LoginRunResult, CloudAccountsError> {
    let bin = env
        .get("PDD_CLAUDE_BIN")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .unwrap_or("claude");
    let mut child_env = env.clone();
    crate::wrappers::session::remove_herdr_pane_env(&mut child_env);
    child_env
        .entry("COLUMNS".to_string())
        .or_insert_with(|| "500".to_string());

    let mut child = Command::new(bin)
        .arg("setup-token")
        .current_dir(cwd)
        .env_clear()
        .envs(&child_env)
        .stdin(Stdio::inherit())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| {
            CloudAccountsError::new(
                format!("Failed to launch {bin} setup-token: {e}"),
                "io_error",
            )
        })?;

    let mut out_pipe = child.stdout.take();
    let mut err_pipe = child.stderr.take();

    let out_handle = thread::spawn(move || {
        if let Some(ref mut r) = out_pipe {
            let mut stdout = io::stdout();
            relay_and_collect_redacted_stream(r, &mut stdout)
        } else {
            Zeroizing::new(String::new())
        }
    });
    let err_handle = thread::spawn(move || {
        if let Some(ref mut r) = err_pipe {
            let mut stderr = io::stderr();
            relay_and_collect_redacted_stream(r, &mut stderr)
        } else {
            Zeroizing::new(String::new())
        }
    });

    let deadline = Instant::now() + Duration::from_millis(timeout_ms);
    let mut timed_out = false;
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break Some(st),
            Ok(None) => {
                if Instant::now() >= deadline {
                    timed_out = true;
                    terminate_child_pid(child.id());
                    let kill_dl = Instant::now() + Duration::from_millis(500);
                    while Instant::now() < kill_dl {
                        if let Ok(Some(_)) = child.try_wait() {
                            break;
                        }
                        thread::sleep(Duration::from_millis(20));
                    }
                    let _ = child.kill();
                    let _ = child.wait();
                    break None;
                }
                thread::sleep(Duration::from_millis(25));
            }
            Err(_) => break None,
        }
    };

    let stdout_str = out_handle
        .join()
        .unwrap_or_else(|_| Zeroizing::new(String::new()));
    let stderr_str = err_handle
        .join()
        .unwrap_or_else(|_| Zeroizing::new(String::new()));

    if timed_out {
        return Err(CloudAccountsError::new(
            "claude setup-token timed out waiting for browser OAuth completion.",
            "timeout",
        ));
    }

    let (code, aborted) = match status {
        Some(st) => {
            if exit_status_is_sigint(&st) {
                (130, true)
            } else {
                let c = st.code().unwrap_or(1);
                (c, c == 130)
            }
        }
        None => (1, false),
    };

    Ok(LoginRunResult {
        code,
        aborted,
        stdout: stdout_str,
        stderr: stderr_str,
    })
}

fn run_provider_login(
    provider: &str,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    device_auth: bool,
    stdin_is_tty: bool,
    stdout_is_tty: bool,
) -> Result<LoginRunResult, CloudAccountsError> {
    if provider == "claude" {
        if !stdin_is_tty || !stdout_is_tty {
            return Err(CloudAccountsError::new(
                "claude setup-token requires an interactive terminal (TTY) to paste the OAuth authorization code. Run \"pdd accounts add --provider claude\" in an interactive terminal, pipe a token to stdin, or run \"pdd accounts import --provider claude\".",
                "non_interactive_claude_login",
            )
            .with_exit_code(1));
        }
        return run_interactive_claude_setup_token(cwd, env, 300_000);
    }

    let mut sanitized_env = env.clone();
    crate::wrappers::session::remove_herdr_pane_env(&mut sanitized_env);
    let bin = sanitized_env
        .get("PDD_CODEX_BIN")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .unwrap_or("codex");
    let mut args = vec![
        "login".to_string(),
        "-c".to_string(),
        "cli_auth_credentials_store=\"file\"".to_string(),
    ];
    if device_auth {
        args.push("--device-auth".to_string());
    }

    if stdin_is_tty && stdout_is_tty {
        let status = Command::new(bin)
            .args(&args)
            .current_dir(cwd)
            .env_clear()
            .envs(&sanitized_env)
            .stdin(Stdio::inherit())
            .stdout(Stdio::inherit())
            .stderr(Stdio::inherit())
            .status();
        return match status {
            Ok(st) => {
                if exit_status_is_sigint(&st) {
                    Ok(LoginRunResult {
                        code: 130,
                        aborted: true,
                        stdout: Zeroizing::new(String::new()),
                        stderr: Zeroizing::new(String::new()),
                    })
                } else {
                    let c = st.code().unwrap_or(1);
                    Ok(LoginRunResult {
                        code: c,
                        aborted: c == 130,
                        stdout: Zeroizing::new(String::new()),
                        stderr: Zeroizing::new(String::new()),
                    })
                }
            }
            Err(_) => Ok(LoginRunResult {
                code: 1,
                aborted: false,
                stdout: Zeroizing::new(String::new()),
                stderr: Zeroizing::new(String::new()),
            }),
        };
    }

    let res = run_direct_command(bin, &args, cwd, &sanitized_env, 120_000);
    let code = if res.signal() == Some("SIGINT") {
        130
    } else {
        res.exit_code().unwrap_or(1)
    };
    Ok(LoginRunResult {
        code,
        aborted: code == 130 || res.signal() == Some("SIGINT"),
        stdout: Zeroizing::new(res.stdout().to_string()),
        stderr: Zeroizing::new(res.stderr().to_string()),
    })
}

pub fn apply_materialized_lease(
    lease_reply: &Value,
    env: &BTreeMap<String, String>,
    now_ms: Option<i64>,
) -> Result<(), CloudAccountsError> {
    apply_materialized_lease_with_selection(
        lease_reply,
        env,
        now_ms,
        &SaveLeaseMetadataOptions::default(),
    )
}

/// Materialize a lease while carrying validated selection context into
/// `accounts-state.json`: the resolved seat state (used only when the reply
/// omits it) and an explicit cooling-selection or `--pin` intent from `pdd accounts use`.
pub fn apply_materialized_lease_with_selection(
    lease_reply: &Value,
    env: &BTreeMap<String, String>,
    now_ms: Option<i64>,
    selection: &SaveLeaseMetadataOptions,
) -> Result<(), CloudAccountsError> {
    fn save(
        lease_reply: &Value,
        env: &BTreeMap<String, String>,
        selection: &SaveLeaseMetadataOptions,
        mut opts: SaveLeaseMetadataOptions,
    ) {
        opts.selection_state = selection.selection_state.clone();
        opts.cooling_pin = selection.cooling_pin;
        opts.explicit_pin = selection.explicit_pin;
        save_active_lease_metadata(lease_reply, env, &opts);
    }
    let saved = read_cloud_accounts_state(env);
    let provider = lease_reply
        .pointer("/account/provider")
        .and_then(Value::as_str)
        .unwrap_or("");
    if provider == "agy" {
        let reply_cow: std::borrow::Cow<'_, Value> = if lease_reply
            .get("lease")
            .and_then(Value::as_object)
            .is_some()
        {
            std::borrow::Cow::Borrowed(lease_reply)
        } else {
            let mut synthetic = lease_reply.clone();
            if let Some(obj) = synthetic.as_object_mut() {
                obj.insert("lease".to_string(), json!({}));
            }
            std::borrow::Cow::Owned(synthetic)
        };
        save(
            reply_cow.as_ref(),
            env,
            selection,
            SaveLeaseMetadataOptions {
                materialized_local: Some(false),
                now_ms,
                ..Default::default()
            },
        );
        return Ok(());
    }
    let Some(lease) = lease_reply.get("lease") else {
        return Ok(());
    };

    if provider == "codex" {
        let prev_codex = saved.active_for("codex");
        let prev_managed_gw = prev_codex
            .and_then(|c| c.get("managed_codex_gateway").and_then(Value::as_bool))
            .unwrap_or(false);
        let prev_model_provider = prev_codex
            .and_then(|c| {
                c.get("previous_codex_model_provider")
                    .and_then(Value::as_str)
            })
            .map(String::from);

        if lease.get("delivery_mode").and_then(Value::as_str) == Some("gateway_grant") {
            let mut lease_input = lease.clone();
            if lease_input.get("plan_type").is_none() {
                if let Some(pt) = lease_reply
                    .pointer("/account/plan_type")
                    .or_else(|| lease_reply.pointer("/account/plan"))
                    .and_then(Value::as_str)
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                {
                    if let Some(obj) = lease_input.as_object_mut() {
                        obj.insert("plan_type".to_string(), Value::String(pt.to_string()));
                    }
                }
            }
            let mat = materialize_local_codex_auth(
                &lease_input,
                env,
                prev_managed_gw,
                prev_model_provider.as_deref(),
                now_ms,
            )?;
            stop_codex_app_server_daemon(mat.codex_home(), env, None);
            save(
                lease_reply,
                env,
                selection,
                SaveLeaseMetadataOptions {
                    materialized_local: Some(true),
                    managed_codex_gateway: Some(mat.managed_codex_gateway()),
                    codex_gateway_url: Some(mat.codex_gateway_url().map(String::from)),
                    previous_codex_model_provider: Some(
                        mat.previous_codex_model_provider().map(String::from),
                    ),
                    now_ms,
                    ..Default::default()
                },
            );
            return Ok(());
        }
        if let Some(codex_auth) = lease.get("codex_auth_json").filter(|v| v.is_object()) {
            let mat = materialize_local_codex_auth(
                codex_auth,
                env,
                prev_managed_gw,
                prev_model_provider.as_deref(),
                now_ms,
            )?;
            stop_codex_app_server_daemon(mat.codex_home(), env, None);
            save(
                lease_reply,
                env,
                selection,
                SaveLeaseMetadataOptions {
                    materialized_local: Some(true),
                    managed_codex_gateway: Some(false),
                    codex_gateway_url: Some(None),
                    previous_codex_model_provider: Some(None),
                    now_ms,
                    ..Default::default()
                },
            );
            return Ok(());
        }
    }

    if provider == "claude" {
        let mat = materialize_local_claude_auth(lease, env)?;
        save(
            lease_reply,
            env,
            selection,
            SaveLeaseMetadataOptions {
                materialized_local: Some(true),
                managed_base_url: Some(mat.managed_base_url()),
                now_ms,
                ..Default::default()
            },
        );
    }
    Ok(())
}

fn probe_initial_codex_usage_if_unpopulated(
    acc: Value,
    auth_json: &Value,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Value {
    let Some(acc_id) = acc
        .get("account_id")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
    else {
        return acc;
    };
    let five_zero = acc
        .get("five_hour_used_percent")
        .and_then(Value::as_f64)
        .unwrap_or(0.0)
        == 0.0;
    let week_zero = acc
        .get("weekly_used_percent")
        .and_then(Value::as_f64)
        .unwrap_or(0.0)
        == 0.0;
    if !five_zero
        || !week_zero
        || acc
            .get("five_hour_reset_at")
            .is_some_and(|v| !v.is_null() && v.as_str().is_none_or(|s| !s.is_empty()))
        || acc
            .get("weekly_reset_at")
            .is_some_and(|v| !v.is_null() && v.as_str().is_none_or(|s| !s.is_empty()))
    {
        return acc;
    }

    let Ok(temp_dir) = create_temp_private_dir("pdd-cx-probe-", None, env) else {
        return acc;
    };
    let mut probe_auth = auth_json.clone();
    if let Some(tokens) = probe_auth.get_mut("tokens").and_then(Value::as_object_mut) {
        tokens.insert("refresh_token".to_string(), Value::String(String::new()));
    }
    let text = format!(
        "{}\n",
        serde_json::to_string_pretty(&probe_auth).unwrap_or_else(|_| "{}".to_string())
    );
    let wrote = write_atomic_private(&temp_dir.join("auth.json"), text.as_bytes(), 0o700, 0o600);
    if wrote.is_err() {
        remove_temp_private_dir(Some(&temp_dir));
        return acc;
    }

    let mut probe_env = env.clone();
    crate::wrappers::session::remove_herdr_pane_env(&mut probe_env);
    probe_env.insert(
        "CODEX_HOME".to_string(),
        temp_dir.to_string_lossy().into_owned(),
    );
    let codex_bin = env
        .get("PDD_CODEX_BIN")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .unwrap_or("codex");
    let windows = read_codex_usage_windows(codex_bin, cwd, &probe_env, Some(100.0), 3000);
    remove_temp_private_dir(Some(&temp_dir));

    let has_five = windows.five_hour_used_percent().is_some_and(f64::is_finite);
    let has_week = windows.weekly_used_percent().is_some_and(f64::is_finite);
    if has_five || has_week {
        let five_h = windows.five_hour_used_percent().unwrap_or(0.0);
        let seven_d = windows.weekly_used_percent().unwrap_or(0.0);
        let payload = json!({
            "five_hour_used_percent": five_h,
            "five_hour_reset_at": windows.five_hour_reset_at(),
            "weekly_used_percent": seven_d,
            "weekly_reset_at": windows.weekly_reset_at(),
            "limit_reached": windows.limit_reached() || five_h >= 100.0 || seven_d >= 100.0,
        });
        if let Ok(Some(reported)) = report_cloud_account_usage(acc_id, &payload, cwd, env, 3500) {
            if let Some(updated_acc) = reported.get("account").filter(|v| v.is_object()) {
                return updated_acc.clone();
            }
        }
    }
    acc
}

fn stop_imported_codex_daemon(source: &Path, env: &BTreeMap<String, String>) {
    let Some(source_home) = source
        .parent()
        .filter(|_| source.file_name().is_some_and(|name| name == "auth.json"))
    else {
        return;
    };
    let managed_home = pdd_managed_codex_home(env);
    let same_home = resolve_absolute(source_home) == resolve_absolute(&managed_home)
        || fs::canonicalize(source_home)
            .ok()
            .zip(fs::canonicalize(&managed_home).ok())
            .is_some_and(|(source, managed)| source == managed);
    if !same_home {
        stop_codex_app_server_daemon(source_home, env, None);
    }
}

fn lease_and_sync_after_enroll(
    provider: &str,
    acc: &Value,
    fallback_label: &str,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    now_ms: i64,
) -> bool {
    let mut req = LeaseRequest::for_provider(provider);
    req.preferred_label = acc.get("label").and_then(Value::as_str);
    req.holder_id = "local-cli";
    req.update_state = false;
    req.now_ms = Some(now_ms);

    match lease_cloud_account(&req, cwd, env) {
        Ok(mut leased) => {
            if let Some(email) = acc.get("provider_email").filter(|email| email.is_string()) {
                if acc["account_id"].is_string()
                    && leased["account"]["account_id"] == acc["account_id"]
                    && leased["account"].get("provider_email").is_none()
                {
                    leased["account"]["provider_email"] = email.clone();
                }
            }
            let st = leased.get("state").and_then(Value::as_str);
            let leased_acc = leased.get("account");
            if st == Some("leased")
                && !leased_acc.is_some_and(is_reauth_required_account)
                && apply_materialized_lease(&leased, env, Some(now_ms)).is_ok()
            {
                return has_local_materialized_file(provider, env);
            }
            if st == Some("leased") && leased_acc.is_some_and(is_reauth_required_account) {
                let target_id = leased_acc
                    .and_then(|a| a.get("account_id").and_then(Value::as_str))
                    .or_else(|| acc.get("account_id").and_then(Value::as_str))
                    .unwrap_or("");
                mark_local_account_reauth_required(target_id, env, Some(now_ms));
                return false;
            }
            let current = read_cloud_accounts_state(env);
            let mut providers = current.providers().to_vec();
            if !providers.iter().any(|p| p == provider) {
                providers.push(provider.to_string());
            }
            let mut cooling = current.cooling().clone();
            if st == Some("all_cooling") {
                cooling.insert(
                    provider.to_string(),
                    json!({ "wake_at": leased.get("wake_at").and_then(Value::as_str) }),
                );
            }
            let _ = write_cloud_accounts_state(
                &StateUpdate {
                    enrolled: true,
                    providers,
                    active: current.active().clone(),
                    cooling,
                    reauth: None,
                    managed_claude_token_hashes: None,
                },
                env,
                Some(now_ms),
            );
            false
        }
        Err(_) => {
            let current = read_cloud_accounts_state(env);
            let mut providers = current.providers().to_vec();
            if !providers.iter().any(|p| p == provider) {
                providers.push(provider.to_string());
            }
            let mut active = current.active().clone();
            let now_iso = iso_from_epoch_ms(now_ms);
            let mut pending = json!({
                "account_id": acc.get("account_id").and_then(Value::as_str),
                "label": acc.get("label").and_then(Value::as_str).unwrap_or(fallback_label),
                "provider": provider,
                "provider_email": super::format::account_email_metadata(acc),
                "state": account_display_state(acc, None, None),
                "lease_id": Value::Null,
                "leased_at": now_iso,
                "expires_at": iso_from_epoch_ms(now_ms + 5 * 60 * 1000),
                "last_refresh_at": acc.get("last_refresh_at").and_then(Value::as_str).unwrap_or(&now_iso),
                "materialized_local": false,
                "delivery_mode": "gateway_grant",
                "five_hour_used_percent": acc.get("five_hour_used_percent").filter(|v| v.is_number()),
                "five_hour_reset_at": acc.get("five_hour_reset_at").and_then(Value::as_str),
                "weekly_used_percent": acc.get("weekly_used_percent").filter(|v| v.is_number()),
                "weekly_reset_at": acc.get("weekly_reset_at").and_then(Value::as_str),
            });
            if let Some(previous) = current.active_for(provider).filter(|previous| {
                previous["account_id"] == acc["account_id"]
                    && acc["state"]
                        .as_str()
                        .is_none_or(|state| state.trim() == "cooling")
                    && previous["pinned_while_cooling"] == true
            }) {
                pending["auto_rotate"] = previous["auto_rotate"].clone();
                pending["pinned_while_cooling"] = Value::Bool(true);
            }
            active.insert(provider.to_string(), pending);
            let _ = write_cloud_accounts_state(
                &StateUpdate {
                    enrolled: true,
                    providers,
                    active,
                    cooling: current.cooling().clone(),
                    reauth: None,
                    managed_claude_token_hashes: None,
                },
                env,
                Some(now_ms),
            );
            false
        }
    }
}

pub fn extract_isolated_claude_setup_token(
    temp_claude_dir: Option<&Path>,
    login_output: &str,
    now_ms: i64,
) -> Result<String, CloudAccountsError> {
    extract_isolated_claude_setup_bundle(temp_claude_dir, login_output, now_ms)
        .map(|bundle| bundle.oauth_token)
}

pub fn extract_isolated_claude_setup_bundle(
    temp_claude_dir: Option<&Path>,
    login_output: &str,
    now_ms: i64,
) -> Result<ClaudeCredentialBundle, CloudAccountsError> {
    if let Some(dir) = temp_claude_dir {
        match read_claude_credential_bundle_from_path(dir, Some(now_ms)) {
            Ok(bundle) => return Ok(bundle),
            Err(err) if err.code() == "expired_local_login" => return Err(err),
            Err(_) => {}
        }
    }
    if !login_output.trim().is_empty() {
        if let Some(bundle) = parse_claude_credential_bundle_text(
            login_output,
            "claude setup-token output",
            now_ms,
            false,
        )? {
            return Ok(bundle);
        }
    }
    Err(CloudAccountsError::new(
        "No Claude OAuth token found in claude setup-token output. Run \"pdd accounts add --provider claude\" in an interactive terminal and complete the browser sign-in.",
        "missing_local_login",
    ))
}

fn ask_loop_continue(question: &str) -> bool {
    let Some(ans) = ask_prompt_raw(question) else {
        return false;
    };
    let norm = ans.trim().to_ascii_lowercase();
    norm.is_empty() || norm == "y" || norm == "yes"
}

struct LoopState {
    has_explicit_prefix: bool,
    prefix: String,
    replace: bool,
    counter: usize,
    known_accounts: Vec<Value>,
    known_pending_invites: Vec<Value>,
    used_labels: BTreeSet<String>,
    session_enrolled_labels: BTreeSet<String>,
    by_subject_id: BTreeMap<String, String>,
    seen_account_ids: BTreeSet<String>,
    shared_keys: BTreeSet<String>,
    skipped_shares: BTreeMap<(String, String), Vec<SharePayload>>,
}

impl LoopState {
    fn remember_skipped_recreation(
        &mut self,
        provider: &str,
        label: &str,
        deleted_existing_id: Option<&str>,
        inherited_shares: Vec<SharePayload>,
    ) {
        self.forget_deleted_account(deleted_existing_id);
        if deleted_existing_id.is_some() && !inherited_shares.is_empty() {
            let saved = self
                .skipped_shares
                .entry((provider.to_owned(), label.to_ascii_lowercase()))
                .or_default();
            *saved = merge_share_payloads(saved, &inherited_shares);
        }
    }

    fn recover_skipped_shares(
        &mut self,
        provider: &str,
        label: &str,
        shares: &mut Vec<SharePayload>,
    ) -> bool {
        let Some(saved) = self
            .skipped_shares
            .remove(&(provider.to_owned(), label.to_ascii_lowercase()))
        else {
            return false;
        };
        *shares = merge_share_payloads(&saved, shares);
        true
    }

    fn forget_deleted_account(&mut self, deleted_existing_id: Option<&str>) {
        if let Some(id) = deleted_existing_id {
            self.known_accounts
                .retain(|seat| seat["account_id"].as_str() != Some(id));
            self.known_pending_invites
                .retain(|invite| invite["account_id"].as_str() != Some(id));
            self.seen_account_ids.remove(id);
            let share_prefix = format!("{id}:");
            self.shared_keys
                .retain(|key| !key.starts_with(&share_prefix));
        }
    }

    fn remember_uploaded_account(&mut self, account: &Value, deleted_existing_id: Option<&str>) {
        self.forget_deleted_account(deleted_existing_id);
        let Some(id) = account["account_id"].as_str().filter(|id| !id.is_empty()) else {
            return;
        };
        if let Some(known) = self
            .known_accounts
            .iter_mut()
            .find(|seat| seat["account_id"].as_str() == Some(id))
        {
            *known = account.clone();
        } else {
            self.known_accounts.push(account.clone());
        }
        self.seen_account_ids.insert(id.to_owned());
    }

    fn refresh_after_legacy_recreation(
        &mut self,
        account_id: &str,
        confirmed_shares: &[SharePayload],
        cwd: &Path,
        env: &BTreeMap<String, String>,
    ) {
        if let Ok(listed) = fetch_accounts_list(cwd, env, false) {
            (self.known_accounts, self.known_pending_invites) = listed.into_parts();
        } else if !confirmed_shares.is_empty() {
            if let Some(row) = self
                .known_accounts
                .iter_mut()
                .find(|row| row["account_id"].as_str() == Some(account_id))
            {
                if !row["shares"].is_array() {
                    row["shares"] = json!([]);
                }
                if let Some(shares) = row["shares"].as_array_mut() {
                    shares.extend(confirmed_shares.iter().map(|share| share.body().clone()));
                }
            }
        }
    }

    fn peek_next_numbered_label(&mut self) -> String {
        while !self.replace
            && self
                .used_labels
                .contains(&format!("{}-{}", self.prefix, self.counter).to_ascii_lowercase())
        {
            self.counter += 1;
        }
        format!("{}-{}", self.prefix, self.counter)
    }

    fn commit_candidate_label(&mut self, candidate: &str, actual: &str, advance_counter: bool) {
        self.used_labels.insert(candidate.to_ascii_lowercase());
        self.session_enrolled_labels
            .insert(candidate.to_ascii_lowercase());
        if !actual.is_empty() {
            self.used_labels.insert(actual.to_ascii_lowercase());
            self.session_enrolled_labels
                .insert(actual.to_ascii_lowercase());
        }
        if advance_counter {
            self.counter += 1;
        }
    }

    fn commit_iteration_label(
        &mut self,
        candidate: &str,
        actual: &str,
        advance_counter: bool,
        duplicate: bool,
        replaced_in_place: bool,
    ) {
        let first_replacement = replaced_in_place
            && !self
                .session_enrolled_labels
                .contains(&candidate.to_ascii_lowercase())
            && !self
                .session_enrolled_labels
                .contains(&actual.to_ascii_lowercase());
        if !duplicate || first_replacement {
            self.commit_candidate_label(candidate, actual, advance_counter);
        }
    }
}

struct IterationOutcome {
    exit_code: i32,
    aborted: bool,
    skipped: bool,
    duplicate: bool,
    label: String,
    message: String,
}

pub struct EnrollCommandInput<'a> {
    pub mode: &'a str,
    pub provider: Option<&'a str>,
    pub label: Option<&'a str>,
    pub replace: bool,
    pub from_option: Option<&'a str>,
    pub loop_mode: bool,
    pub device_auth: bool,
    pub no_interpreter: bool,
    pub with_targets: Option<&'a str>,
    pub cwd: &'a Path,
    pub env: &'a BTreeMap<String, String>,
    pub stdin_is_tty: bool,
    pub stdout_is_tty: bool,
    pub piped_stdin: &'a str,
}

#[allow(clippy::too_many_arguments)]
fn enroll_single_iteration(
    mode: &str,
    provider: &str,
    requested_label: Option<&str>,
    replace: bool,
    from_option: Option<&str>,
    device_auth: bool,
    no_interpreter: bool,
    share_payloads: &[SharePayload],
    mut loop_state: Option<&mut LoopState>,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    stdin_is_tty: bool,
    stdout_is_tty: bool,
    piped_stdin: &str,
) -> Result<IterationOutcome, CloudAccountsError> {
    let interactive = loop_state.is_some() || (stdin_is_tty && stdout_is_tty);
    let now_ms = now_epoch_ms();
    let pre_login_target_label = if mode == "add" && replace {
        if let Some(ls) = loop_state.as_deref_mut() {
            ls.has_explicit_prefix
                .then(|| ls.peek_next_numbered_label())
                .filter(|label| !label.is_empty())
        } else {
            requested_label
                .map(|raw| sanitize_label(raw, ""))
                .filter(|label| !label.is_empty())
        }
    } else {
        None
    };

    if provider == "codex" {
        let mut temp_login_dir: Option<PathBuf> = None;
        let run_res = (|| -> Result<IterationOutcome, CloudAccountsError> {
            let mut preloaded_accounts: Option<(Vec<Value>, Vec<Value>)> = None;
            let (codex_bundle, import_source_path) = if mode == "add" {
                if let Some(ref target) = pre_login_target_label {
                    let hint = replace_hint::prepare_replace_email_hint(
                        "codex",
                        target,
                        loop_state.as_deref().map(|ls| ls.known_accounts.as_slice()),
                        cwd,
                        env,
                        stdin_is_tty,
                        stdout_is_tty,
                    );
                    preloaded_accounts = hint.preloaded_accounts;
                    if let Some(line) = hint.line {
                        replace_hint::emit_replace_hint_line(&line);
                    }
                }
                let dir = create_temp_private_dir("pdd-codex-login-", None, env)?;
                temp_login_dir = Some(dir.clone());
                let mut login_env = env.clone();
                crate::wrappers::session::remove_herdr_pane_env(&mut login_env);
                login_env.insert("CODEX_HOME".to_string(), dir.to_string_lossy().into_owned());
                let login_res = run_provider_login(
                    "codex",
                    cwd,
                    &login_env,
                    device_auth,
                    stdin_is_tty,
                    stdout_is_tty,
                )?;
                if login_res.code != 0 {
                    return Ok(IterationOutcome {
                        exit_code: 1,
                        aborted: login_res.aborted,
                        skipped: false,
                        duplicate: false,
                        label: String::new(),
                        message: "codex login did not complete.".to_string(),
                    });
                }
                let b = read_codex_full_auth_bundle(&login_env, Some(&dir.join("auth.json")))?;
                (b, None)
            } else {
                let src = resolve_codex_import_source(cwd, env, from_option)?;
                let checked = assert_non_symlink_import_file(src.auth_path(), env)?;
                let b = read_codex_full_auth_bundle(env, Some(&checked))?;
                (b, Some(src.auth_path().to_path_buf()))
            };

            let auth_json = codex_bundle.auth_json();
            let bundle = codex_bundle.bundle();
            let email = extract_codex_email(auth_json);
            let email_base = derive_email_base_label(auth_json);
            let subject_acc_id = bundle
                .pointer("/auth_json/tokens/account_id")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string();

            let seen_label = loop_state
                .as_deref()
                .and_then(|ls| ls.by_subject_id.get(&subject_acc_id).cloned());
            let label_was_explicit = requested_label.is_some_and(|s| !s.trim().is_empty())
                || loop_state
                    .as_deref()
                    .is_some_and(|ls| ls.has_explicit_prefix);

            let (preloaded_list, preloaded_invites) = match preloaded_accounts {
                Some((accs, invs)) => (Some(accs), invs),
                None => (None, Vec::new()),
            };
            let mut known_accounts = loop_state
                .as_deref()
                .map(|ls| ls.known_accounts.clone())
                .or(preloaded_list);
            let mut known_invites = loop_state
                .as_deref()
                .map(|ls| ls.known_pending_invites.clone())
                .unwrap_or(preloaded_invites);
            let mut used_labels = loop_state
                .as_deref()
                .map(|ls| ls.used_labels.clone())
                .unwrap_or_default();

            let (base_label, mut candidate_label) = if let Some(ref mut ls) = loop_state {
                if let Some(ref sl) = seen_label {
                    (sl.clone(), sl.clone())
                } else if ls.has_explicit_prefix {
                    let cand = ls.peek_next_numbered_label();
                    (cand.clone(), cand)
                } else if !email_base.is_empty() {
                    let cand = if replace {
                        next_disambiguated_label(&email_base, &ls.session_enrolled_labels, 2)
                    } else {
                        next_disambiguated_label(&email_base, &ls.used_labels, 2)
                    };
                    (email_base.clone(), cand)
                } else {
                    let cand = ls.peek_next_numbered_label();
                    (cand.clone(), cand)
                }
            } else if let Some(req_lbl) = requested_label.filter(|s| !s.trim().is_empty()) {
                let s = sanitize_label(req_lbl, "");
                (s.clone(), s)
            } else {
                let def = default_account_label("codex", Some(auth_json));
                if !replace && !email_base.is_empty() {
                    if let Ok(listed) = fetch_accounts_list(cwd, env, false) {
                        let (accs, invs) = listed.into_parts();
                        for item in &accs {
                            if item.get("revoked").and_then(Value::as_bool) != Some(true)
                                && item.get("provider").and_then(Value::as_str) == Some("codex")
                            {
                                if let Some(l) = item.get("label").and_then(Value::as_str) {
                                    used_labels.insert(l.to_ascii_lowercase());
                                }
                            }
                        }
                        known_accounts = Some(accs);
                        known_invites = invs;
                        let cand = next_disambiguated_label(&email_base, &used_labels, 2);
                        (def, cand)
                    } else {
                        (def.clone(), def)
                    }
                } else {
                    (def.clone(), def)
                }
            };

            if candidate_label.is_empty() {
                return Ok(IterationOutcome {
                    exit_code: 2,
                    aborted: false,
                    skipped: false,
                    duplicate: false,
                    label: String::new(),
                    message: "Provide a valid --label NAME.".to_string(),
                });
            }

            let plan = detect_codex_plan(auth_json);
            let upload = upload_account_with_conflict_and_retry(UploadParams {
                provider: "codex",
                initial_label: &candidate_label,
                base_label: &base_label,
                label_was_explicit,
                replace,
                plan: &plan,
                interpreter_enabled: no_interpreter.then_some(false),
                bundle,
                share_payloads,
                source_hint: import_source_path.as_deref(),
                known_accounts,
                known_pending_invites: known_invites,
                used_labels,
                interactive,
                cwd,
                env,
            })?;

            let (created, replaced_in_place, deleted_existing_id, mut eff_shares, upload_invites) =
                match upload {
                    UploadOutcome::Skipped {
                        candidate_label: cl,
                        message,
                        deleted_existing_id,
                        inherited_shares,
                    } => {
                        if let Some(ls) = loop_state {
                            ls.remember_skipped_recreation(
                                provider,
                                &cl,
                                deleted_existing_id.as_deref(),
                                inherited_shares,
                            );
                        }
                        return Ok(IterationOutcome {
                            exit_code: 0,
                            aborted: false,
                            skipped: true,
                            duplicate: false,
                            label: cl,
                            message,
                        });
                    }
                    UploadOutcome::Created {
                        created,
                        replaced_in_place,
                        deleted_existing_id,
                        candidate_label: cl,
                        effective_share_payloads,
                        pending_invites,
                    } => {
                        candidate_label = cl;
                        (
                            created,
                            replaced_in_place,
                            deleted_existing_id,
                            effective_share_payloads,
                            pending_invites,
                        )
                    }
                };

            let (import_note, scrub_warning) = import_source_path
                .as_deref()
                .map(|source| {
                    // Stop any daemon holding the source credentials before rewriting them.
                    stop_imported_codex_daemon(source, env);
                    let uploaded_refresh_token = bundle
                        .pointer("/auth_json/tokens/refresh_token")
                        .and_then(Value::as_str)
                        .unwrap_or_default();
                    let path = source.display();
                    match scrub_imported_codex_source_refresh_token(source, uploaded_refresh_token, env) {
                        Ok(true) => (
                            format!(" (scrubbed single-use refresh_token from {path} so local codex cannot invalidate Cloud refresh.)"),
                            String::new(),
                        ),
                        Ok(false) => (String::new(), String::new()),
                        Err(_) => (
                            String::new(),
                            format!("\nWarning: Could not clear refresh_token from {path}. Stock codex may sign this seat out if it refreshes the token."),
                        ),
                    }
                })
                .unwrap_or_default();

            let mut acc = created.get("account").cloned().unwrap_or_else(|| {
                json!({
                    "account_id": created.get("account_id").and_then(Value::as_str).unwrap_or(&candidate_label),
                    "label": candidate_label,
                    "provider": "codex",
                })
            });
            if acc
                .get("provider_email")
                .and_then(Value::as_str)
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .is_none()
                && !email.is_empty()
            {
                acc["provider_email"] = Value::String(email.clone());
            }
            let acc_id_str = acc
                .get("account_id")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string();
            let is_duplicate = replaced_in_place
                || created.get("already_enrolled").and_then(Value::as_bool) == Some(true)
                || seen_label.is_some()
                || loop_state.as_deref().is_some_and(|ls| {
                    !acc_id_str.is_empty() && ls.seen_account_ids.contains(&acc_id_str)
                });

            if let Some(ref mut ls) = loop_state {
                ls.remember_uploaded_account(&acc, deleted_existing_id.as_deref());
            }
            acc = probe_initial_codex_usage_if_unpopulated(acc, auth_json, cwd, env);
            remove_temp_private_dir(temp_login_dir.as_deref());
            temp_login_dir = None;

            if !replaced_in_place {
                record_account_sign_in(&acc, env, now_ms);
            }
            let lease_materialized =
                lease_and_sync_after_enroll("codex", &acc, &candidate_label, cwd, env, now_ms);

            let final_label = acc
                .get("label")
                .and_then(Value::as_str)
                .unwrap_or(&candidate_label)
                .to_string();

            if let Some(ref mut ls) = loop_state {
                if !subject_acc_id.is_empty() {
                    ls.by_subject_id.insert(subject_acc_id, final_label.clone());
                }
                let advance = ls.has_explicit_prefix || email_base.is_empty();
                ls.commit_iteration_label(
                    &candidate_label,
                    &final_label,
                    advance,
                    is_duplicate,
                    replaced_in_place,
                );
            }

            let recovered_shares = loop_state.as_deref_mut().is_some_and(|ls| {
                ls.recover_skipped_shares(provider, &final_label, &mut eff_shares)
            });
            let share_notes = if eff_shares.is_empty() {
                Vec::new()
            } else {
                apply_share_payloads_to_accounts(
                    std::slice::from_ref(&acc),
                    &eff_shares,
                    cwd,
                    env,
                    &upload_invites,
                    loop_state.as_deref_mut().map(|ls| &mut ls.shared_keys),
                )
                .map_err(|err| {
                    if scrub_warning.is_empty() {
                        return err;
                    }
                    CloudAccountsError::new(format!("{}{scrub_warning}", err.message()), err.code())
                        .with_status(err.status())
                        .with_payload(err.payload().cloned())
                        .with_exit_code(err.exit_code())
                })?
            };
            if let Some(ls) =
                loop_state.filter(|_| deleted_existing_id.is_some() || recovered_shares)
            {
                ls.refresh_after_legacy_recreation(&acc_id_str, &eff_shares, cwd, env);
            }
            let share_suffix = format_share_suffix(&share_notes);
            let effective_interpreter = acc
                .get("interpreter_enabled")
                .and_then(Value::as_bool)
                .unwrap_or(!no_interpreter);
            let display_label = sanitize_status_text(Some(&final_label));
            let interpreter_notice = if effective_interpreter {
                format!(
                    "Prompt Interpreter: ON — PDD can use this subscription for Interpreter runs. Turn off anytime: pdd accounts interpreter off {display_label}"
                )
            } else {
                format!(
                    "Prompt Interpreter: OFF. Turn on anytime: pdd accounts interpreter on {display_label}"
                )
            };

            let display_email =
                resolve_enrolled_email((!email.is_empty()).then_some(email.as_str()), &acc);
            let email_suffix = format_enrolled_email_suffix(&final_label, display_email.as_deref());

            if is_duplicate {
                return Ok(IterationOutcome {
                    exit_code: 0,
                    aborted: false,
                    skipped: false,
                    duplicate: true,
                    label: final_label.clone(),
                    message: format!(
                        "Already enrolled as {final_label}{email_suffix} — refreshed credentials. Existing shares remain active.{share_suffix}\n{interpreter_notice}{scrub_warning}"
                    ),
                });
            }

            let identity_note = match display_email.as_deref() {
                Some(e) => format!("{e} -> \"{final_label}\", "),
                None => String::new(),
            };
            let managed_disp = pdd_managed_codex_home(env).display().to_string();
            let mat_note = if lease_materialized {
                format!("materialized in {managed_disp}")
            } else {
                format!("lease pending for {managed_disp}")
            };
            Ok(IterationOutcome {
                exit_code: 0,
                aborted: false,
                skipped: false,
                duplicate: false,
                label: final_label.clone(),
                message: format!(
                    "Enrolled Codex account \"{final_label}\" in PDD Cloud ({identity_note}{mat_note}).{share_suffix}{import_note}\n{interpreter_notice}{scrub_warning}"
                ),
            })
        })();
        remove_temp_private_dir(temp_login_dir.as_deref());
        return run_res;
    }

    let mut preloaded_accounts: Option<(Vec<Value>, Vec<Value>)> = None;
    let agy_bundle = if provider != "agy" {
        None
    } else if mode == "import" {
        Some(import_agy_bundle(cwd, env, from_option)?)
    } else {
        if let Some(ref target) = pre_login_target_label {
            let hint = replace_hint::prepare_replace_email_hint(
                "agy",
                target,
                loop_state.as_deref().map(|ls| ls.known_accounts.as_slice()),
                cwd,
                env,
                stdin_is_tty,
                stdout_is_tty,
            );
            preloaded_accounts = hint.preloaded_accounts;
            if let Some(line) = hint.line {
                replace_hint::emit_replace_hint_line(&line);
            }
        }
        match login_agy(cwd, env)? {
            Ok(bundle) => Some(bundle),
            Err(exit_code) => {
                return Ok(IterationOutcome {
                    exit_code,
                    aborted: exit_code == 130,
                    skipped: false,
                    duplicate: false,
                    label: String::new(),
                    message: "agy sign-in did not complete.".into(),
                })
            }
        }
    };

    let mut temp_claude_dir: Option<PathBuf> = None;
    let claude_bundle_res = (|| -> Result<Option<ClaudeCredentialBundle>, CloudAccountsError> {
        if agy_bundle.is_some() {
            return Ok(None);
        }
        if mode == "add" {
            if loop_state.is_none() && !piped_stdin.trim().is_empty() {
                let cred = extract_isolated_claude_setup_bundle(None, piped_stdin, now_ms)?;
                remember_secret(&cred.oauth_token);
                if let Some(ref rt) = cred.refresh_token {
                    remember_secret(rt);
                }
                return Ok(Some(cred));
            }
            if stdin_is_tty && stdout_is_tty {
                if let Some(ref target) = pre_login_target_label {
                    let hint = replace_hint::prepare_replace_email_hint(
                        "claude",
                        target,
                        loop_state.as_deref().map(|ls| ls.known_accounts.as_slice()),
                        cwd,
                        env,
                        stdin_is_tty,
                        stdout_is_tty,
                    );
                    preloaded_accounts = hint.preloaded_accounts;
                    if let Some(line) = hint.line {
                        replace_hint::emit_replace_hint_line(&line);
                    }
                }
            }
            let dir = create_temp_private_dir("pdd-claude-login-", None, env)?;
            temp_claude_dir = Some(dir.clone());
            let mut claude_env = env.clone();
            crate::wrappers::session::remove_herdr_pane_env(&mut claude_env);
            claude_env.insert(
                "CLAUDE_CONFIG_DIR".to_string(),
                dir.to_string_lossy().into_owned(),
            );
            claude_env
                .entry("COLUMNS".to_string())
                .or_insert_with(|| "500".to_string());
            claude_env.remove("CLAUDE_CODE_OAUTH_TOKEN");
            let mut login_res = run_provider_login(
                "claude",
                cwd,
                &claude_env,
                false,
                stdin_is_tty,
                stdout_is_tty,
            )?;
            if login_res.code != 0 {
                login_res.stdout.zeroize();
                login_res.stderr.zeroize();
                return Ok(None);
            }
            let mut combined =
                Zeroizing::new(format!("{}\n{}", *login_res.stdout, *login_res.stderr));
            login_res.stdout.zeroize();
            login_res.stderr.zeroize();
            let cred = extract_isolated_claude_setup_bundle(Some(&dir), &combined, now_ms)?;
            combined.zeroize();
            remember_secret(&cred.oauth_token);
            if let Some(ref rt) = cred.refresh_token {
                remember_secret(rt);
            }
            remove_temp_private_dir(temp_claude_dir.as_deref());
            temp_claude_dir = None;
            Ok(Some(cred))
        } else if let Some(from_str) = from_option.map(str::trim).filter(|s| !s.is_empty()) {
            let path = resolve_absolute(&cwd.join(from_str));
            if fs::symlink_metadata(&path).is_ok_and(|st| st.file_type().is_symlink()) {
                return Err(CloudAccountsError::new(
                    format!(
                        "Refusing to import symlinked Claude credential path: {}",
                        path.display()
                    ),
                    "symlink_refused",
                ));
            }
            let checked = assert_non_symlink_import_file(&path, env)?;
            Ok(Some(read_claude_credential_bundle_from_path(
                &checked,
                Some(now_ms),
            )?))
        } else {
            Ok(Some(read_local_claude_credential_bundle(
                env,
                piped_stdin,
                Some(now_ms),
            )?))
        }
    })();
    remove_temp_private_dir(temp_claude_dir.as_deref());

    let bundle = if let Some(bundle) = agy_bundle {
        bundle
    } else if let Some(claude_bundle) = claude_bundle_res? {
        claude_bundle.to_upload_json()
    } else {
        return Ok(IterationOutcome {
            exit_code: 1,
            aborted: false,
            skipped: false,
            duplicate: false,
            label: String::new(),
            message: "claude setup-token did not complete.".to_string(),
        });
    };

    let label_was_explicit = requested_label.is_some_and(|s| !s.trim().is_empty())
        || loop_state
            .as_deref()
            .is_some_and(|ls| ls.has_explicit_prefix);
    let login_key = loop_state.as_deref().filter(|ls| ls.replace).and_then(|_| {
        if provider == "agy" {
            bundle["id_token_email"]
                .as_str()
                .map(str::trim)
                .filter(|email| !email.is_empty())
                .map(str::to_ascii_lowercase)
                .or_else(|| {
                    bundle
                        .pointer("/token/refresh_token")
                        .and_then(Value::as_str)
                        .map(claude_token_fingerprint)
                })
        } else {
            bundle["oauth_token"].as_str().map(claude_token_fingerprint)
        }
    });
    let seen_label = login_key.as_ref().and_then(|key| {
        loop_state
            .as_deref()
            .and_then(|ls| ls.by_subject_id.get(key))
            .cloned()
    });
    let candidate_label = if let Some(label) = seen_label.as_ref() {
        label.clone()
    } else if let Some(ref mut ls) = loop_state {
        ls.peek_next_numbered_label()
    } else if let Some(req_lbl) = requested_label.filter(|s| !s.trim().is_empty()) {
        sanitize_label(req_lbl, "")
    } else {
        let fallback = default_account_label(provider, None);
        bundle["id_token_email"]
            .as_str()
            .filter(|email| !email.trim().is_empty())
            .unwrap_or(&fallback)
            .to_owned()
    };
    if candidate_label.is_empty() {
        return Ok(IterationOutcome {
            exit_code: 2,
            aborted: false,
            skipped: false,
            duplicate: false,
            label: String::new(),
            message: "Provide a valid --label NAME.".to_string(),
        });
    }

    let (preloaded_list, preloaded_invites) = match preloaded_accounts {
        Some((accs, invs)) => (Some(accs), invs),
        None => (None, Vec::new()),
    };
    let upload = upload_account_with_conflict_and_retry(UploadParams {
        provider,
        initial_label: &candidate_label,
        base_label: &candidate_label,
        label_was_explicit,
        replace,
        plan: if provider == "agy" { "unknown" } else { "max" },
        interpreter_enabled: None,
        bundle: &bundle,
        share_payloads,
        source_hint: None,
        known_accounts: loop_state
            .as_deref()
            .map(|ls| ls.known_accounts.clone())
            .or(preloaded_list),
        known_pending_invites: loop_state
            .as_deref()
            .map(|ls| ls.known_pending_invites.clone())
            .unwrap_or(preloaded_invites),
        used_labels: loop_state
            .as_deref()
            .map(|ls| ls.used_labels.clone())
            .unwrap_or_default(),
        interactive,
        cwd,
        env,
    })?;

    let (
        created,
        replaced_in_place,
        deleted_existing_id,
        resolved_label,
        mut eff_shares,
        upload_invites,
    ) = match upload {
        UploadOutcome::Skipped {
            candidate_label: cl,
            message,
            deleted_existing_id,
            inherited_shares,
        } => {
            if let Some(ls) = loop_state {
                ls.remember_skipped_recreation(
                    provider,
                    &cl,
                    deleted_existing_id.as_deref(),
                    inherited_shares,
                );
            }
            return Ok(IterationOutcome {
                exit_code: 0,
                aborted: false,
                skipped: true,
                duplicate: false,
                label: cl,
                message,
            });
        }
        UploadOutcome::Created {
            created,
            replaced_in_place,
            deleted_existing_id,
            candidate_label: cl,
            effective_share_payloads,
            pending_invites,
        } => (
            created,
            replaced_in_place,
            deleted_existing_id,
            cl,
            effective_share_payloads,
            pending_invites,
        ),
    };

    let local_email = if provider == "agy" {
        extract_agy_email(&bundle)
    } else {
        extract_account_response_email(&bundle)
    };
    let mut acc = created.get("account").cloned().unwrap_or_else(|| {
        json!({
            "account_id": created.get("account_id").and_then(Value::as_str).unwrap_or(&resolved_label),
            "label": resolved_label,
            "provider": provider,
        })
    });
    if acc
        .get("provider_email")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .is_none()
    {
        if let Some(ref email) = local_email {
            acc["provider_email"] = Value::String(email.clone());
        }
    }
    let acc_id_str = acc
        .get("account_id")
        .and_then(Value::as_str)
        .unwrap_or("")
        .to_string();
    let is_duplicate = replaced_in_place
        || seen_label.is_some()
        || created.get("already_enrolled").and_then(Value::as_bool) == Some(true)
        || loop_state
            .as_deref()
            .is_some_and(|ls| !acc_id_str.is_empty() && ls.seen_account_ids.contains(&acc_id_str));

    if !replaced_in_place {
        record_account_sign_in(&acc, env, now_ms);
    }
    if provider == "claude" {
        let _ = lease_and_sync_after_enroll(provider, &acc, &resolved_label, cwd, env, now_ms);
    }
    let final_label = acc
        .get("label")
        .and_then(Value::as_str)
        .unwrap_or(&resolved_label)
        .to_string();

    if let Some(ref mut ls) = loop_state {
        if let Some(key) = login_key {
            ls.by_subject_id.insert(key, final_label.clone());
        }
        ls.remember_uploaded_account(&acc, deleted_existing_id.as_deref());
        ls.commit_iteration_label(
            &resolved_label,
            &final_label,
            true,
            is_duplicate,
            replaced_in_place,
        );
    }

    let recovered_shares = loop_state
        .as_deref_mut()
        .is_some_and(|ls| ls.recover_skipped_shares(provider, &final_label, &mut eff_shares));
    let share_notes = if eff_shares.is_empty() {
        Vec::new()
    } else {
        apply_share_payloads_to_accounts(
            std::slice::from_ref(&acc),
            &eff_shares,
            cwd,
            env,
            &upload_invites,
            loop_state.as_deref_mut().map(|ls| &mut ls.shared_keys),
        )?
    };
    if let Some(ls) = loop_state.filter(|_| deleted_existing_id.is_some() || recovered_shares) {
        ls.refresh_after_legacy_recreation(&acc_id_str, &eff_shares, cwd, env);
    }
    let share_suffix = format_share_suffix(&share_notes);

    let display_email = resolve_enrolled_email(local_email.as_deref(), &acc);
    let email_suffix = format_enrolled_email_suffix(&final_label, display_email.as_deref());
    let message = if is_duplicate {
        format!(
            "Already enrolled as {final_label}{email_suffix} — refreshed credentials. Existing shares remain active.{share_suffix}"
        )
    } else {
        let name = if provider == "agy" { "agy" } else { "Claude" };
        format!(
            "Enrolled {name} account \"{final_label}\"{email_suffix} in PDD Cloud.{share_suffix}"
        )
    };

    Ok(IterationOutcome {
        exit_code: 0,
        aborted: false,
        skipped: false,
        duplicate: is_duplicate,
        label: final_label,
        message,
    })
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnrollRunOutcome {
    pub exit_code: i32,
    pub aborted: bool,
    pub message: String,
}

enum PreparedEnroll<'a> {
    Ready {
        provider: &'a str,
        share_payloads: Vec<SharePayload>,
    },
    EarlyExit(EnrollRunOutcome),
}

fn prepare_enroll_command<'a>(
    input: &EnrollCommandInput<'a>,
) -> Result<PreparedEnroll<'a>, CloudAccountsError> {
    if input.mode == "add" {
        sweep_agy_login_directories(input.env);
    }
    let provider: &'a str = match input.provider.filter(|s| !s.trim().is_empty()) {
        Some(p) => p,
        None => {
            if input.mode == "import" {
                detect_import_provider(input.cwd, input.env, input.from_option, None)?
            } else {
                "codex"
            }
        }
    };
    if input.device_auth && provider != "codex" {
        return Ok(PreparedEnroll::EarlyExit(EnrollRunOutcome {
            exit_code: 2,
            aborted: false,
            message: "--device-auth is only supported for Codex accounts.".to_string(),
        }));
    }
    if input.no_interpreter && provider != "codex" {
        return Ok(PreparedEnroll::EarlyExit(EnrollRunOutcome {
            exit_code: 2,
            aborted: false,
            message: "--no-interpreter is only supported for Codex accounts.".to_string(),
        }));
    }

    let mut share_payloads = Vec::new();
    if let Some(raw_with) = input.with_targets.filter(|s| !s.trim().is_empty()) {
        let targets = match parse_with_targets(raw_with) {
            Ok(t) => t,
            Err(msg) => {
                return Ok(PreparedEnroll::EarlyExit(EnrollRunOutcome {
                    exit_code: 2,
                    aborted: false,
                    message: msg,
                }))
            }
        };
        if targets.is_empty() {
            return Ok(PreparedEnroll::EarlyExit(EnrollRunOutcome {
                exit_code: 2,
                aborted: false,
                message: "Pass at least one target to --with USER|ORG/TEAM[,...].".to_string(),
            }));
        }
        share_payloads = resolve_share_payloads(&targets, input.cwd, input.env)?;
    }

    Ok(PreparedEnroll::Ready {
        provider,
        share_payloads,
    })
}

pub fn enroll_or_import_account_detailed(
    input: &EnrollCommandInput<'_>,
) -> Result<EnrollRunOutcome, CloudAccountsError> {
    if input.loop_mode {
        let (exit_code, message) = enroll_or_import_account(input)?;
        return Ok(EnrollRunOutcome {
            exit_code,
            aborted: false,
            message,
        });
    }
    let (provider, share_payloads) = match prepare_enroll_command(input)? {
        PreparedEnroll::Ready {
            provider,
            share_payloads,
        } => (provider, share_payloads),
        PreparedEnroll::EarlyExit(outcome) => return Ok(outcome),
    };

    let single = enroll_single_iteration(
        input.mode,
        provider,
        input.label,
        input.replace,
        input.from_option,
        input.device_auth,
        input.no_interpreter,
        &share_payloads,
        None,
        input.cwd,
        input.env,
        input.stdin_is_tty,
        input.stdout_is_tty,
        input.piped_stdin,
    )?;
    Ok(EnrollRunOutcome {
        exit_code: single.exit_code,
        aborted: single.aborted,
        message: single.message,
    })
}

pub fn enroll_or_import_account(
    input: &EnrollCommandInput<'_>,
) -> Result<(i32, String), CloudAccountsError> {
    if !input.loop_mode {
        let outcome = enroll_or_import_account_detailed(input)?;
        return Ok((outcome.exit_code, outcome.message));
    }
    let (provider, share_payloads) = match prepare_enroll_command(input)? {
        PreparedEnroll::Ready {
            provider,
            share_payloads,
        } => (provider, share_payloads),
        PreparedEnroll::EarlyExit(outcome) => return Ok((outcome.exit_code, outcome.message)),
    };

    if !(input.stdin_is_tty && input.stdout_is_tty) {
        return Ok((
            2,
            "--loop requires an interactive terminal (TTY).".to_string(),
        ));
    }

    let has_explicit_prefix = input.label.is_some_and(|s| !s.trim().is_empty());
    let prefix = sanitize_label(input.label.unwrap_or(provider), provider);
    let (initial_accounts, initial_invites) =
        fetch_accounts_list(input.cwd, input.env, false)?.into_parts();
    let mut used_labels = BTreeSet::new();
    let mut seen_account_ids = BTreeSet::new();
    for existing in &initial_accounts {
        if existing.get("revoked").and_then(Value::as_bool) == Some(true) {
            continue;
        }
        if existing.get("provider").and_then(Value::as_str) == Some(provider) {
            if let Some(l) = existing.get("label").and_then(Value::as_str) {
                used_labels.insert(l.to_ascii_lowercase());
            }
        }
        if let Some(aid) = existing.get("account_id").and_then(Value::as_str) {
            seen_account_ids.insert(aid.to_string());
        }
    }

    let mut loop_state = LoopState {
        has_explicit_prefix,
        prefix: prefix.clone(),
        replace: input.replace,
        counter: 1,
        known_accounts: initial_accounts,
        known_pending_invites: initial_invites,
        used_labels,
        session_enrolled_labels: BTreeSet::new(),
        by_subject_id: BTreeMap::new(),
        seen_account_ids,
        shared_keys: BTreeSet::new(),
        skipped_shares: BTreeMap::new(),
    };

    let mut enrolled_labels: Vec<String> = Vec::new();
    let mut refreshed_labels: Vec<String> = Vec::new();
    let mut stdout = io::stdout();

    for iteration in 0usize.. {
        let mode_desc = if has_explicit_prefix {
            format!("prefix \"{prefix}\"")
        } else {
            "auto-label from account".to_string()
        };
        let banner = format!(
            "--- Account #{} ({provider}, {mode_desc}, {} enrolled so far) ---",
            iteration + 1,
            enrolled_labels.len()
        );
        let _ = writeln!(stdout, "\n{banner}");
        let _ = stdout.flush();

        let step = enroll_single_iteration(
            "add",
            provider,
            None,
            input.replace,
            None,
            input.device_auth,
            input.no_interpreter,
            &share_payloads,
            Some(&mut loop_state),
            input.cwd,
            input.env,
            input.stdin_is_tty,
            input.stdout_is_tty,
            "",
        )?;
        if step.exit_code != 0 {
            if step.aborted {
                break;
            }
            if iteration == 0 {
                return Ok((step.exit_code, step.message));
            }
            let _ = writeln!(stdout, "{}", redact_secrets(&step.message, &[]));
            break;
        }
        if !step.skipped {
            if step.duplicate {
                if !refreshed_labels.contains(&step.label) && !enrolled_labels.contains(&step.label)
                {
                    refreshed_labels.push(step.label.clone());
                }
            } else if !enrolled_labels.contains(&step.label) {
                enrolled_labels.push(step.label.clone());
            }
        }
        let _ = writeln!(stdout, "{}", redact_secrets(&step.message, &[]));
        let _ = stdout.flush();
        if !ask_loop_continue(&format!("Enroll another {provider} account? [Y/n] ")) {
            break;
        }
    }

    let share_summary = if share_payloads.is_empty() {
        String::new()
    } else {
        let displays: Vec<&str> = share_payloads.iter().map(SharePayload::display).collect();
        format!(", shared with {}", displays.join(", "))
    };
    let mut parts = Vec::new();
    if !enrolled_labels.is_empty() {
        let plural = if enrolled_labels.len() == 1 { "" } else { "s" };
        parts.push(format!(
            "enrolled {} {provider} account{plural} ({})",
            enrolled_labels.len(),
            enrolled_labels.join(", ")
        ));
    }
    if !refreshed_labels.is_empty() {
        parts.push(format!(
            "refreshed {} existing ({})",
            refreshed_labels.len(),
            refreshed_labels.join(", ")
        ));
    }
    let summary = if parts.is_empty() {
        format!("Loop finished with 0 {provider} accounts enrolled.")
    } else {
        format!("Loop summary: {}{share_summary}.", parts.join("; "))
    };
    Ok((0, redact_secrets(&summary, &[])))
}

#[cfg(test)]
mod tests {
    use super::relay_and_collect_redacted_stream;
    use std::io::{self, Read};

    struct ChunkedReader<'a>(&'a [&'a [u8]], usize);
    impl Read for ChunkedReader<'_> {
        fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
            let Some(chunk) = self.0.get(self.1) else {
                return Ok(0);
            };
            let n = chunk.len().min(buf.len());
            buf[..n].copy_from_slice(&chunk[..n]);
            self.1 += 1;
            Ok(n)
        }
    }

    fn relay_chunks(chunks: &[&[u8]]) -> (String, String) {
        let mut reader = ChunkedReader(chunks, 0);
        let mut terminal = Vec::new();
        let collected = relay_and_collect_redacted_stream(&mut reader, &mut terminal);
        (String::from_utf8(terminal).unwrap(), (*collected).clone())
    }

    #[test]
    fn relay_redacts_chunks_crlf_and_embedded_ansi_tokens() {
        let (printed, collected) = relay_chunks(&[
            b"Signing in...\n  \x1b[1msk-ant-",
            b"oat01-ChunkSplitSecretToken1234567890\x1b[0m\n  \x1b[1mWrappedContinuationHalfZz9988\x1b[0m\nStore this token safely.\n",
            b"Trailing sk-ant-oat01-EofSecret98765",
        ]);
        assert!(printed.contains("Signing in...") && printed.contains("Store this token safely."));
        assert!(printed.contains("[redacted]"), "{printed}");
        for secret in [
            "ChunkSplitSecretToken1234567890",
            "WrappedContinuationHalfZz9988",
            "EofSecret98765",
            "sk-ant-oat01",
        ] {
            assert!(!printed.contains(secret), "{printed}");
        }
        assert!(collected.contains("sk-ant-oat01-ChunkSplitSecretToken1234567890"));
        assert!(collected.contains("WrappedContinuationHalfZz9988"));
        assert!(collected.contains("sk-ant-oat01-EofSecret98765"));

        // Same-chunk CRLF wrapped token.
        let (same_crlf, _) =
            relay_chunks(&[b"sk-ant-oat01-FirstHalf\r\nSecondHalfSecret\r\nStore safely.\r\n"]);
        assert!(
            !same_crlf.contains("FirstHalf") && !same_crlf.contains("SecondHalfSecret"),
            "{same_crlf}"
        );
        assert!(same_crlf.contains("Store safely."), "{same_crlf}");

        // Cross-chunk CRLF split (`\r` at end of chunk 1, `\n` at start of chunk 2).
        let (split_crlf, _) = relay_chunks(&[
            b"sk-ant-oat01-FirstHalf\r",
            b"\nSecondHalfSecret\r\nStore safely.\r\n",
        ]);
        assert!(
            !split_crlf.contains("FirstHalf") && !split_crlf.contains("SecondHalfSecret"),
            "{split_crlf}"
        );
        assert!(split_crlf.contains("Store safely."), "{split_crlf}");

        // Embedded ANSI escapes inside tokens (including split prefix & Bearer).
        let (ansi_mid, _) = relay_chunks(&[
            b"sk-ant-oat01-\x1b[1mSecretTail\x1b[0m\n",
            b"sk-\x1b[0mant-oat01-SecretTail\n",
            b"Authorization: Bearer ghp_\x1b[1mAnsiEmbeddedToken1234567890\x1b[0m\n",
        ]);
        for secret in ["SecretTail", "sk-ant-oat", "AnsiEmbeddedToken1234567890"] {
            assert!(!ansi_mid.contains(secret), "{ansi_mid}");
        }
    }
}

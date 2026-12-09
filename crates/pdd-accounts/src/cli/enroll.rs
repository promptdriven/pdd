//! Interactive provider login, temp private dir management, local lease materialization,
//! upload conflict/retry resolution, and single/loop enrollment orchestration
//! matching `src/accounts/enroll-{login,upload,iteration}.mjs`.

use super::agy_auth::{
    import_agy_bundle, login_agy, sweep_agy_login_directories, validate_agy_bundle,
};
use super::format::{
    account_display_state, default_account_label, derive_email_base_label, detect_codex_plan,
    extract_codex_email, next_disambiguated_label, sanitize_label, sanitize_status_text,
};
use super::import_auth::{
    assert_non_symlink_import_file, detect_import_provider, parse_claude_token_text,
    read_claude_token_from_path, read_codex_full_auth_bundle, read_local_claude_token,
    resolve_codex_import_source, scrub_imported_codex_source_refresh_token,
};
use super::share::{
    apply_share_payloads_to_accounts, extract_share_payloads_from_account, fetch_accounts_list,
    format_share_suffix, is_owned_account, merge_share_payloads, parse_with_targets,
    resolve_share_payloads, SharePayload,
};
use crate::cloud::classify::is_reauth_required_account;
use crate::cloud::client::{
    cloud_accounts_request, encode_path_segment, report_cloud_account_usage, CloudRequestOptions,
};
use crate::cloud::codex_limits::read_codex_usage_windows;
use crate::cloud::state::{
    managed_claude_settings_path, managed_codex_auth_path, managed_codex_config_path,
    mark_local_account_reauth_required, pdd_managed_codex_home, read_cloud_accounts_state,
    save_active_lease_metadata, write_cloud_accounts_state, SaveLeaseMetadataOptions, StateUpdate,
};
use crate::config::claude_gateway::materialize_local_claude_auth;
use crate::config::codex_gateway::{materialize_local_codex_auth, stop_codex_app_server_daemon};
use crate::core::types::{iso_from_epoch_ms, now_epoch_ms, CloudAccountsError};
use crate::leases::{lease_cloud_account, LeaseRequest};
use crate::wrappers::agy::invalidate_shared_agy_lease_if_agy;
use pdd_infra::fs_safe::{
    create_private_dir_atomic, resolve_absolute, resolve_pdd_state_base, write_atomic_private,
};
use pdd_infra::redact::redact_secrets;
use pdd_infra::subprocess::run_direct_command;
use pdd_infra::subprocess::{exit_status_is_sigint, terminate_child_pid};
use regex::Regex;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, BufRead, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::OnceLock;
use std::thread;
use std::time::{Duration, Instant};
use uuid::Uuid;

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
    stdout: String,
    stderr: String,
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
        let mut collected = String::new();
        if let Some(ref mut r) = out_pipe {
            let mut buf = [0u8; 4096];
            let mut stdout = io::stdout();
            while let Ok(n) = r.read(&mut buf) {
                if n == 0 {
                    break;
                }
                let _ = stdout.write_all(&buf[..n]);
                let _ = stdout.flush();
                collected.push_str(&String::from_utf8_lossy(&buf[..n]));
            }
        }
        collected
    });
    let err_handle = thread::spawn(move || {
        let mut collected = String::new();
        if let Some(ref mut r) = err_pipe {
            let mut buf = [0u8; 4096];
            let mut stderr = io::stderr();
            while let Ok(n) = r.read(&mut buf) {
                if n == 0 {
                    break;
                }
                let _ = stderr.write_all(&buf[..n]);
                let _ = stderr.flush();
                collected.push_str(&String::from_utf8_lossy(&buf[..n]));
            }
        }
        collected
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

    let stdout_str = out_handle.join().unwrap_or_default();
    let stderr_str = err_handle.join().unwrap_or_default();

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

    let bin = env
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
            .envs(env)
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
                        stdout: String::new(),
                        stderr: String::new(),
                    })
                } else {
                    let c = st.code().unwrap_or(1);
                    Ok(LoginRunResult {
                        code: c,
                        aborted: c == 130,
                        stdout: String::new(),
                        stderr: String::new(),
                    })
                }
            }
            Err(_) => Ok(LoginRunResult {
                code: 1,
                aborted: false,
                stdout: String::new(),
                stderr: String::new(),
            }),
        };
    }

    let res = run_direct_command(bin, &args, cwd, env, 120_000);
    let code = if res.signal() == Some("SIGINT") {
        130
    } else {
        res.exit_code().unwrap_or(1)
    };
    Ok(LoginRunResult {
        code,
        aborted: code == 130 || res.signal() == Some("SIGINT"),
        stdout: res.stdout().to_string(),
        stderr: res.stderr().to_string(),
    })
}

pub fn apply_materialized_lease(
    lease_reply: &Value,
    env: &BTreeMap<String, String>,
    now_ms: Option<i64>,
) -> Result<(), CloudAccountsError> {
    let saved = read_cloud_accounts_state(env);
    let provider = lease_reply
        .pointer("/account/provider")
        .and_then(Value::as_str)
        .unwrap_or("");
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
            save_active_lease_metadata(
                lease_reply,
                env,
                &SaveLeaseMetadataOptions {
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
            save_active_lease_metadata(
                lease_reply,
                env,
                &SaveLeaseMetadataOptions {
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
        save_active_lease_metadata(
            lease_reply,
            env,
            &SaveLeaseMetadataOptions {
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

fn lease_and_sync_after_enroll(
    provider: &str,
    acc: &Value,
    fallback_label: &str,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    now_ms: i64,
) -> bool {
    crate::cloud::state::record_account_sign_in(acc, env, now_ms);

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
            active.insert(
                provider.to_string(),
                json!({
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
                }),
            );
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
    if !login_output.trim().is_empty() {
        if let Some(tok) =
            parse_claude_token_text(login_output, "claude setup-token output", now_ms, false)?
        {
            return Ok(tok);
        }
    }
    if let Some(dir) = temp_claude_dir {
        match read_claude_token_from_path(dir, Some(now_ms)) {
            Ok(tok) => return Ok(tok),
            Err(err) if err.code() == "expired_local_login" => return Err(err),
            Err(_) => {}
        }
    }
    Err(CloudAccountsError::new(
        "No Claude OAuth token found in claude setup-token output. Run \"pdd accounts add --provider claude\" in an interactive terminal and complete the browser sign-in.",
        "missing_local_login",
    ))
}

fn ask_prompt_raw(question: &str) -> Option<String> {
    let mut stdout = io::stdout();
    let _ = write!(stdout, "{question}");
    let _ = stdout.flush();
    let mut line = String::new();
    match io::stdin().lock().read_line(&mut line) {
        Ok(0) | Err(_) => None,
        Ok(_) => Some(line.trim_end_matches(&['\r', '\n'][..]).to_string()),
    }
}

fn ask_loop_continue(question: &str) -> bool {
    let Some(ans) = ask_prompt_raw(question) else {
        return false;
    };
    let norm = ans.trim().to_ascii_lowercase();
    norm.is_empty() || norm == "y" || norm == "yes"
}

fn is_duplicate_label_conflict_error(err: &CloudAccountsError) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    if err.status() == 409 {
        return true;
    }
    let re = RE.get_or_init(|| {
        Regex::new(r"(?i)duplicate[_ ]label|label.*already exists|already exists.*label")
            .expect("re")
    });
    re.is_match(&format!("{} {}", err.code(), err.message()))
}

fn is_transient_upload_error(err: &CloudAccountsError) -> bool {
    err.code() == "timeout"
        || err.code() == "network_error"
        || err.status() == 429
        || err.status() >= 500
}

fn assert_valid_upload_bundle(provider: &str, bundle: &Value) -> Result<(), CloudAccountsError> {
    if provider == "codex" {
        let tokens = bundle
            .pointer("/auth_json/tokens")
            .and_then(Value::as_object);
        for key in ["access_token", "refresh_token", "id_token", "account_id"] {
            let valid = tokens
                .and_then(|t| t.get(key))
                .and_then(Value::as_str)
                .is_some_and(|s| !s.trim().is_empty());
            if !valid {
                return Err(CloudAccountsError::new(
                    format!("Invalid local Codex credential bundle: missing {key}."),
                    "invalid_local_login",
                ));
            }
        }
        return Ok(());
    }
    if provider == "agy" {
        return validate_agy_bundle(bundle);
    }
    if !bundle
        .get("oauth_token")
        .and_then(Value::as_str)
        .is_some_and(|s| !s.trim().is_empty())
    {
        return Err(CloudAccountsError::new(
            "Invalid local Claude OAuth token.",
            "invalid_local_login",
        ));
    }
    Ok(())
}

struct DeletedBackup {
    account_id: String,
    label: String,
    shares: Vec<String>,
}

fn format_deleted_recovery(
    backup: Option<&DeletedBackup>,
    provider: &str,
    source_hint: Option<&Path>,
) -> String {
    let Some(b) = backup else {
        return String::new();
    };
    let share_note = if b.shares.is_empty() {
        String::new()
    } else {
        format!(" (preserved shares: --with {})", b.shares.join(","))
    };
    let source_note = source_hint
        .map(|s| {
            format!(
                " Local credential file \"{}\" was left unscrubbed.",
                s.display()
            )
        })
        .unwrap_or_default();
    format!(
        " Previous {provider} account \"{}\" ({}) was removed before the replacement upload failed{share_note}.{source_note} Re-run enroll/import to restore \"{}\".",
        b.label, b.account_id, b.label
    )
}

enum UploadOutcome {
    Skipped {
        candidate_label: String,
        message: String,
    },
    Created {
        created: Value,
        candidate_label: String,
        effective_share_payloads: Vec<SharePayload>,
        pending_invites: Vec<Value>,
    },
}

struct UploadParams<'a> {
    provider: &'a str,
    initial_label: &'a str,
    base_label: &'a str,
    label_was_explicit: bool,
    replace: bool,
    plan: &'a str,
    interpreter_enabled: Option<bool>,
    bundle: &'a Value,
    share_payloads: &'a [SharePayload],
    source_hint: Option<&'a Path>,
    known_accounts: Option<Vec<Value>>,
    known_pending_invites: Vec<Value>,
    used_labels: BTreeSet<String>,
    interactive: bool,
    cwd: &'a Path,
    env: &'a BTreeMap<String, String>,
}

fn upload_account_with_conflict_and_retry(
    mut p: UploadParams<'_>,
) -> Result<UploadOutcome, CloudAccountsError> {
    assert_valid_upload_bundle(p.provider, p.bundle)?;
    let mut candidate_label = p.initial_label.to_string();
    let mut inherited_shares: Vec<SharePayload> = Vec::new();
    let mut deleted_existing_id: Option<String> = None;
    let mut deleted_backup: Option<DeletedBackup> = None;

    let find_existing =
        |accounts: &Option<Vec<Value>>, provider: &str, label: &str| -> Option<Value> {
            let lower = label.to_ascii_lowercase();
            accounts
                .as_ref()?
                .iter()
                .find(|a| {
                    is_owned_account(a)
                        && a.get("provider").and_then(Value::as_str) == Some(provider)
                        && a.get("label")
                            .and_then(Value::as_str)
                            .is_some_and(|l| l.to_ascii_lowercase() == lower)
                })
                .cloned()
        };

    if p.replace {
        if let Some(prior) = find_existing(&p.known_accounts, p.provider, &candidate_label) {
            inherited_shares =
                extract_share_payloads_from_account(&prior, &p.known_pending_invites);
        }
    }

    let mut setup_approval = false;
    let mut setup_offered = false;
    for _attempt in 0..12 {
        let mut body = json!({
            "label": candidate_label,
            "provider": p.provider,
            "plan": p.plan,
            "bundle": p.bundle,
        });
        if let Some(enabled) = p.interpreter_enabled {
            body["interpreter_enabled"] = json!(enabled);
        }
        if p.provider == "agy"
            && !p.label_was_explicit
            && p.bundle["id_token_email"].as_str() == Some(candidate_label.as_str())
        {
            body.as_object_mut()
                .expect("enrollment request object")
                .remove("label");
        }
        let approve_setup = std::mem::take(&mut setup_approval);
        if approve_setup {
            body["approve_agy_setup"] = json!(true);
        }
        let req_res = cloud_accounts_request(
            "POST",
            "/v1/accounts",
            &CloudRequestOptions {
                body: Some(&body),
                cwd: p.cwd,
                env: p.env,
                timeout_ms: 20_000,
                max_retries: approve_setup.then_some(0),
                deadline_ms: None,
            },
        );
        match req_res {
            Ok(created) => {
                if p.replace
                    && created.get("already_enrolled").and_then(Value::as_bool) != Some(true)
                {
                    if p.known_accounts.is_none() {
                        if let Ok(fetched) = fetch_accounts_list(p.cwd, p.env, false) {
                            let (accs, invs) = fetched.into_parts();
                            p.known_accounts = Some(accs);
                            p.known_pending_invites = invs;
                        } else {
                            p.known_accounts = Some(Vec::new());
                        }
                    }
                    if let Some(prior) =
                        find_existing(&p.known_accounts, p.provider, &candidate_label)
                    {
                        let prior_id = prior
                            .get("account_id")
                            .and_then(Value::as_str)
                            .unwrap_or("");
                        let created_id = created
                            .pointer("/account/account_id")
                            .or_else(|| created.get("account_id"))
                            .and_then(Value::as_str);
                        if !prior_id.is_empty()
                            && deleted_existing_id.as_deref() != Some(prior_id)
                            && created_id != Some(prior_id)
                        {
                            inherited_shares = merge_share_payloads(
                                &inherited_shares,
                                &extract_share_payloads_from_account(
                                    &prior,
                                    &p.known_pending_invites,
                                ),
                            );
                            let _ = cloud_accounts_request(
                                "DELETE",
                                &format!("/v1/accounts/{}", encode_path_segment(prior_id)),
                                &CloudRequestOptions {
                                    body: None,
                                    cwd: p.cwd,
                                    env: p.env,
                                    timeout_ms: 20_000,
                                    max_retries: None,
                                    deadline_ms: None,
                                },
                            );
                            if let Some(ref mut accs) = p.known_accounts {
                                accs.retain(|a| {
                                    a.get("account_id").and_then(Value::as_str) != Some(prior_id)
                                });
                            }
                        }
                    }
                }
                invalidate_shared_agy_lease_if_agy(p.provider, p.env);
                return Ok(UploadOutcome::Created {
                    created,
                    candidate_label,
                    effective_share_payloads: merge_share_payloads(
                        &inherited_shares,
                        p.share_payloads,
                    ),
                    pending_invites: p.known_pending_invites,
                });
            }
            Err(err) => {
                if p.provider == "agy" && err.code() == "agy_setup_required" {
                    if !p.interactive || setup_offered {
                        return Err(err);
                    }
                    setup_offered = true;
                    let answer = ask_prompt_raw(
                        "Let Google finish setting up Antigravity for this account? [y/N] ",
                    );
                    if answer.is_some_and(|line| {
                        matches!(line.trim().to_ascii_lowercase().as_str(), "y" | "yes")
                    }) {
                        setup_approval = true;
                        continue;
                    }
                    return Ok(UploadOutcome::Skipped {
                        candidate_label,
                        message: "Skipped Antigravity account setup.".to_string(),
                    });
                }
                if approve_setup && err.code() == "agy_setup_pending" {
                    return Err(err);
                }
                if is_duplicate_label_conflict_error(&err) {
                    if p.known_accounts.is_none() {
                        if let Ok(fetched) = fetch_accounts_list(p.cwd, p.env, false) {
                            let (accs, invs) = fetched.into_parts();
                            p.known_accounts = Some(accs);
                            p.known_pending_invites = invs;
                        } else {
                            p.known_accounts = Some(Vec::new());
                        }
                    }
                    if let Some(ref accs) = p.known_accounts {
                        for item in accs {
                            if item.get("revoked").and_then(Value::as_bool) != Some(true)
                                && item.get("provider").and_then(Value::as_str) == Some(p.provider)
                            {
                                if let Some(lbl) = item.get("label").and_then(Value::as_str) {
                                    p.used_labels.insert(lbl.to_ascii_lowercase());
                                }
                            }
                        }
                    }
                    p.used_labels.insert(candidate_label.to_ascii_lowercase());
                    let existing_owned =
                        find_existing(&p.known_accounts, p.provider, &candidate_label);

                    let delete_existing = |existing: &Value,
                                           inherited: &mut Vec<SharePayload>,
                                           del_id: &mut Option<String>,
                                           backup: &mut Option<DeletedBackup>,
                                           accs: &mut Option<Vec<Value>>|
                     -> Result<(), CloudAccountsError> {
                        let aid = existing
                            .get("account_id")
                            .and_then(Value::as_str)
                            .unwrap_or("");
                        *inherited = merge_share_payloads(
                            inherited,
                            &extract_share_payloads_from_account(
                                existing,
                                &p.known_pending_invites,
                            ),
                        );
                        cloud_accounts_request(
                            "DELETE",
                            &format!("/v1/accounts/{}", encode_path_segment(aid)),
                            &CloudRequestOptions {
                                body: None,
                                cwd: p.cwd,
                                env: p.env,
                                timeout_ms: 20_000,
                                max_retries: None,
                                deadline_ms: None,
                            },
                        )?;
                        invalidate_shared_agy_lease_if_agy(p.provider, p.env);
                        *del_id = Some(aid.to_string());
                        *backup = Some(DeletedBackup {
                            account_id: aid.to_string(),
                            label: existing
                                .get("label")
                                .and_then(Value::as_str)
                                .unwrap_or(&candidate_label)
                                .to_string(),
                            shares: inherited.iter().map(|s| s.display().to_string()).collect(),
                        });
                        if let Some(ref mut list) = accs {
                            list.retain(|a| {
                                a.get("account_id").and_then(Value::as_str) != Some(aid)
                            });
                        }
                        Ok(())
                    };

                    if p.replace {
                        if let Some(ref ex) = existing_owned {
                            let aid = ex.get("account_id").and_then(Value::as_str);
                            if aid != deleted_existing_id.as_deref() {
                                delete_existing(
                                    ex,
                                    &mut inherited_shares,
                                    &mut deleted_existing_id,
                                    &mut deleted_backup,
                                    &mut p.known_accounts,
                                )?;
                                continue;
                            }
                        }
                    }

                    if !p.label_was_explicit {
                        let base = if p.base_label.is_empty() {
                            &candidate_label
                        } else {
                            p.base_label
                        };
                        candidate_label = next_disambiguated_label(base, &p.used_labels, 2);
                        continue;
                    }

                    if p.interactive {
                        let base = if p.base_label.is_empty() {
                            &candidate_label
                        } else {
                            p.base_label
                        };
                        let disambig = next_disambiguated_label(base, &p.used_labels, 2);
                        let prompt = format!(
                            "Account label \"{candidate_label}\" already exists for {}. [r]eplace existing, save as \"{disambig}\", or [s]kip? [r/2/s] ",
                            p.provider
                        );
                        let choice = ask_prompt_raw(&prompt);
                        let norm = choice
                            .as_deref()
                            .map(|s| s.trim().to_ascii_lowercase())
                            .unwrap_or_else(|| "s".to_string());
                        if norm == "r" || norm == "replace" {
                            if let Some(ref ex) = existing_owned {
                                if ex.get("account_id").and_then(Value::as_str)
                                    != deleted_existing_id.as_deref()
                                {
                                    delete_existing(
                                        ex,
                                        &mut inherited_shares,
                                        &mut deleted_existing_id,
                                        &mut deleted_backup,
                                        &mut p.known_accounts,
                                    )?;
                                    continue;
                                }
                            }
                        }
                        if matches!(norm.as_str(), "2" | "d" | "n" | "new" | "y" | "yes" | "") {
                            candidate_label = disambig;
                            continue;
                        }
                        if norm == "s" || norm == "skip" {
                            return Ok(UploadOutcome::Skipped {
                                message: format!(
                                    "Skipped enrolling {} account \"{candidate_label}\".",
                                    p.provider
                                ),
                                candidate_label,
                            });
                        }
                        let custom = sanitize_label(&norm, "");
                        candidate_label = if !custom.is_empty()
                            && !p.used_labels.contains(&custom.to_ascii_lowercase())
                        {
                            custom
                        } else {
                            disambig
                        };
                        continue;
                    }

                    let hint = if err.message().contains("--replace") {
                        ""
                    } else {
                        " Pass --replace to replace the existing account."
                    };
                    let mut out_err = CloudAccountsError::new(
                        format!("{}{hint}", err.message()),
                        if err.code().is_empty() {
                            "duplicate_label"
                        } else {
                            err.code()
                        },
                    )
                    .with_status(if err.status() != 0 {
                        err.status()
                    } else {
                        409
                    });
                    if let Some(pl) = err.payload() {
                        out_err = out_err.with_payload(Some(pl.clone()));
                    }
                    return Err(out_err);
                }

                if p.interactive && is_transient_upload_error(&err) {
                    let prompt = format!(
                        "Upload failed ({}). [R]etry upload without signing in again, or [s]kip? [R/s] ",
                        err.message()
                    );
                    let ans = ask_prompt_raw(&prompt);
                    let norm = ans
                        .as_deref()
                        .map(|s| s.trim().to_ascii_lowercase())
                        .unwrap_or_else(|| "s".to_string());
                    if matches!(norm.as_str(), "s" | "skip" | "n" | "no") {
                        return Ok(UploadOutcome::Skipped {
                            message: format!(
                                "Skipped {} account \"{candidate_label}\" after upload failure.{}",
                                p.provider,
                                format_deleted_recovery(
                                    deleted_backup.as_ref(),
                                    p.provider,
                                    p.source_hint
                                )
                            ),
                            candidate_label,
                        });
                    }
                    continue;
                }

                if deleted_backup.is_some() {
                    let mut out_err = CloudAccountsError::new(
                        format!(
                            "{}{}",
                            err.message(),
                            format_deleted_recovery(
                                deleted_backup.as_ref(),
                                p.provider,
                                p.source_hint
                            )
                        ),
                        err.code(),
                    )
                    .with_status(err.status())
                    .with_exit_code(err.exit_code());
                    if let Some(pl) = err.payload() {
                        out_err = out_err.with_payload(Some(pl.clone()));
                    }
                    return Err(out_err);
                }
                return Err(err);
            }
        }
    }

    Err(CloudAccountsError::new(
        format!(
            "Unable to enroll {} account \"{candidate_label}\" after multiple attempts.{}",
            p.provider,
            format_deleted_recovery(deleted_backup.as_ref(), p.provider, p.source_hint)
        ),
        "enroll_failed",
    ))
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
}

impl LoopState {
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

    if provider == "codex" {
        let mut temp_login_dir: Option<PathBuf> = None;
        let run_res = (|| -> Result<IterationOutcome, CloudAccountsError> {
            let (codex_bundle, import_source_path) = if mode == "add" {
                let dir = create_temp_private_dir("pdd-codex-login-", None, env)?;
                temp_login_dir = Some(dir.clone());
                let mut login_env = env.clone();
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

            let mut known_accounts = loop_state.as_deref().map(|ls| ls.known_accounts.clone());
            let mut known_invites = loop_state
                .as_deref()
                .map(|ls| ls.known_pending_invites.clone())
                .unwrap_or_default();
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
                interpreter_enabled: Some(!no_interpreter),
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

            let (created, eff_shares, upload_invites) = match upload {
                UploadOutcome::Skipped {
                    candidate_label: cl,
                    message,
                } => {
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
                    candidate_label: cl,
                    effective_share_payloads,
                    pending_invites,
                } => {
                    candidate_label = cl;
                    (created, effective_share_payloads, pending_invites)
                }
            };

            let mut acc = created.get("account").cloned().unwrap_or_else(|| {
                json!({
                    "account_id": created.get("account_id").and_then(Value::as_str).unwrap_or(&candidate_label),
                    "label": candidate_label,
                    "provider": "codex",
                })
            });
            if acc.get("provider_email").is_none() && !email.is_empty() {
                acc["provider_email"] = Value::String(email.clone());
            }
            let acc_id_str = acc
                .get("account_id")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string();
            let is_duplicate = created.get("already_enrolled").and_then(Value::as_bool)
                == Some(true)
                || seen_label.is_some()
                || loop_state.as_deref().is_some_and(|ls| {
                    !acc_id_str.is_empty() && ls.seen_account_ids.contains(&acc_id_str)
                });

            acc = probe_initial_codex_usage_if_unpopulated(acc, auth_json, cwd, env);
            remove_temp_private_dir(temp_login_dir.as_deref());
            temp_login_dir = None;

            let lease_materialized =
                lease_and_sync_after_enroll("codex", &acc, &candidate_label, cwd, env, now_ms);

            let scrubbed_source = if mode == "import" && lease_materialized {
                if let Some(ref src_path) = import_source_path {
                    scrub_imported_codex_source_refresh_token(src_path, env).unwrap_or(false)
                } else {
                    false
                }
            } else {
                false
            };

            if scrubbed_source {
                if let Some(ref src_path) = import_source_path {
                    if let Some(src_home) = src_path.parent() {
                        let managed_home = pdd_managed_codex_home(env);
                        let mut same_home =
                            resolve_absolute(src_home) == resolve_absolute(&managed_home);
                        if !same_home {
                            if let (Ok(rs), Ok(rm)) =
                                (fs::canonicalize(src_home), fs::canonicalize(&managed_home))
                            {
                                same_home = rs == rm;
                            }
                        }
                        if !same_home {
                            stop_codex_app_server_daemon(src_home, env, None);
                        }
                    }
                }
            }

            let final_label = acc
                .get("label")
                .and_then(Value::as_str)
                .unwrap_or(&candidate_label)
                .to_string();

            if let Some(ref mut ls) = loop_state {
                if !subject_acc_id.is_empty() {
                    ls.by_subject_id.insert(subject_acc_id, final_label.clone());
                }
                if !acc_id_str.is_empty() {
                    ls.seen_account_ids.insert(acc_id_str);
                }
                if !is_duplicate {
                    let advance = ls.has_explicit_prefix || email_base.is_empty();
                    ls.commit_candidate_label(&candidate_label, &final_label, advance);
                }
            }

            let share_notes = if eff_shares.is_empty() {
                Vec::new()
            } else {
                apply_share_payloads_to_accounts(
                    std::slice::from_ref(&acc),
                    &eff_shares,
                    cwd,
                    env,
                    &upload_invites,
                    loop_state.map(|ls| &mut ls.shared_keys),
                )?
            };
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

            if is_duplicate {
                return Ok(IterationOutcome {
                    exit_code: 0,
                    aborted: false,
                    skipped: false,
                    duplicate: true,
                    label: final_label.clone(),
                    message: format!(
                        "Already enrolled as {final_label} — refreshed credentials. Existing shares remain active.{share_suffix}\n{interpreter_notice}"
                    ),
                });
            }

            let identity_note = if email.is_empty() {
                String::new()
            } else {
                format!("{email} -> \"{final_label}\", ")
            };
            let managed_disp = pdd_managed_codex_home(env).display().to_string();
            let mat_note = if lease_materialized {
                format!("materialized in {managed_disp}")
            } else {
                format!("lease pending for {managed_disp}")
            };
            let import_note = if scrubbed_source {
                format!(
                    " (scrubbed single-use refresh_token from {} so local codex cannot invalidate Cloud refresh.)",
                    import_source_path
                        .as_ref()
                        .map(|p| p.display().to_string())
                        .unwrap_or_default()
                )
            } else if mode == "import" && import_source_path.is_some() && !lease_materialized {
                format!(
                    " (left {} unscrubbed because local lease materialization did not complete.)",
                    import_source_path
                        .as_ref()
                        .map(|p| p.display().to_string())
                        .unwrap_or_default()
                )
            } else {
                String::new()
            };

            Ok(IterationOutcome {
                exit_code: 0,
                aborted: false,
                skipped: false,
                duplicate: false,
                label: final_label.clone(),
                message: format!(
                    "Enrolled Codex account \"{final_label}\" in PDD Cloud ({identity_note}{mat_note}).{share_suffix}{import_note}\n{interpreter_notice}"
                ),
            })
        })();
        remove_temp_private_dir(temp_login_dir.as_deref());
        return run_res;
    }

    let agy_bundle = if provider != "agy" {
        None
    } else if mode == "import" {
        Some(import_agy_bundle(cwd, env, from_option)?)
    } else {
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
    let oauth_token_res = (|| -> Result<Option<String>, CloudAccountsError> {
        if agy_bundle.is_some() {
            return Ok(None);
        }
        if mode == "add" {
            if loop_state.is_none() && !piped_stdin.trim().is_empty() {
                return Ok(Some(extract_isolated_claude_setup_token(
                    None,
                    piped_stdin,
                    now_ms,
                )?));
            }
            let dir = create_temp_private_dir("pdd-claude-login-", None, env)?;
            temp_claude_dir = Some(dir.clone());
            let mut claude_env = env.clone();
            claude_env.insert(
                "CLAUDE_CONFIG_DIR".to_string(),
                dir.to_string_lossy().into_owned(),
            );
            claude_env
                .entry("COLUMNS".to_string())
                .or_insert_with(|| "500".to_string());
            claude_env.remove("CLAUDE_CODE_OAUTH_TOKEN");
            let login_res = run_provider_login(
                "claude",
                cwd,
                &claude_env,
                false,
                stdin_is_tty,
                stdout_is_tty,
            )?;
            if login_res.code != 0 {
                return Ok(None);
            }
            let combined = format!("{}\n{}", login_res.stdout, login_res.stderr);
            let tok = extract_isolated_claude_setup_token(Some(&dir), &combined, now_ms)?;
            remove_temp_private_dir(temp_claude_dir.as_deref());
            temp_claude_dir = None;
            Ok(Some(tok))
        } else if let Some(from_str) = from_option.map(str::trim).filter(|s| !s.is_empty()) {
            let path = resolve_absolute(&cwd.join(from_str));
            Ok(Some(read_claude_token_from_path(&path, Some(now_ms))?))
        } else {
            Ok(Some(read_local_claude_token(
                env,
                piped_stdin,
                Some(now_ms),
            )?))
        }
    })();
    remove_temp_private_dir(temp_claude_dir.as_deref());

    let bundle = if let Some(bundle) = agy_bundle {
        bundle
    } else if let Some(oauth_token) = oauth_token_res? {
        json!({ "oauth_token": oauth_token })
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
    let candidate_label = if let Some(ref mut ls) = loop_state {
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
        known_accounts: loop_state.as_deref().map(|ls| ls.known_accounts.clone()),
        known_pending_invites: loop_state
            .as_deref()
            .map(|ls| ls.known_pending_invites.clone())
            .unwrap_or_default(),
        used_labels: loop_state
            .as_deref()
            .map(|ls| ls.used_labels.clone())
            .unwrap_or_default(),
        interactive,
        cwd,
        env,
    })?;

    let (created, resolved_label, eff_shares, upload_invites) = match upload {
        UploadOutcome::Skipped {
            candidate_label: cl,
            message,
        } => {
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
            candidate_label: cl,
            effective_share_payloads,
            pending_invites,
        } => (created, cl, effective_share_payloads, pending_invites),
    };

    let acc = created.get("account").cloned().unwrap_or_else(|| {
        json!({
            "account_id": created.get("account_id").and_then(Value::as_str).unwrap_or(&resolved_label),
            "label": resolved_label,
            "provider": provider,
        })
    });
    let acc_id_str = acc
        .get("account_id")
        .and_then(Value::as_str)
        .unwrap_or("")
        .to_string();
    let is_duplicate = created.get("already_enrolled").and_then(Value::as_bool) == Some(true)
        || loop_state
            .as_deref()
            .is_some_and(|ls| !acc_id_str.is_empty() && ls.seen_account_ids.contains(&acc_id_str));

    if provider == "claude" {
        let _ = lease_and_sync_after_enroll(provider, &acc, &resolved_label, cwd, env, now_ms);
    }
    let final_label = acc
        .get("label")
        .and_then(Value::as_str)
        .unwrap_or(&resolved_label)
        .to_string();

    if let Some(ref mut ls) = loop_state {
        if !acc_id_str.is_empty() {
            ls.seen_account_ids.insert(acc_id_str);
        }
        if !is_duplicate {
            ls.commit_candidate_label(&resolved_label, &final_label, true);
        }
    }

    let share_notes = if eff_shares.is_empty() {
        Vec::new()
    } else {
        apply_share_payloads_to_accounts(
            std::slice::from_ref(&acc),
            &eff_shares,
            cwd,
            env,
            &upload_invites,
            loop_state.map(|ls| &mut ls.shared_keys),
        )?
    };
    let share_suffix = format_share_suffix(&share_notes);

    let message = if is_duplicate {
        format!(
            "Already enrolled as {final_label} — refreshed credentials. Existing shares remain active.{share_suffix}"
        )
    } else {
        let name = if provider == "agy" { "agy" } else { "Claude" };
        format!("Enrolled {name} account \"{final_label}\" in PDD Cloud.{share_suffix}")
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

pub fn enroll_or_import_account(
    input: &EnrollCommandInput<'_>,
) -> Result<(i32, String), CloudAccountsError> {
    if input.mode == "add" {
        sweep_agy_login_directories(input.env);
    }
    let provider: &str = match input.provider.filter(|s| !s.trim().is_empty()) {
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
        return Ok((
            2,
            "--device-auth is only supported for Codex accounts.".to_string(),
        ));
    }
    if input.no_interpreter && provider != "codex" {
        return Ok((
            2,
            "--no-interpreter is only supported for Codex accounts.".to_string(),
        ));
    }

    let mut share_payloads = Vec::new();
    if let Some(raw_with) = input.with_targets.filter(|s| !s.trim().is_empty()) {
        let targets = match parse_with_targets(raw_with) {
            Ok(t) => t,
            Err(msg) => return Ok((2, msg)),
        };
        if targets.is_empty() {
            return Ok((
                2,
                "Pass at least one target to --with USER|ORG/TEAM[,...].".to_string(),
            ));
        }
        share_payloads = resolve_share_payloads(&targets, input.cwd, input.env)?;
    }

    if !input.loop_mode {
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
        return Ok((single.exit_code, single.message));
    }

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

// Prompt: prompts/cli/pdd-codex.prompt.md

//! Non-interactive `pdd codex exec` / `pdd-codex exec` failure classification,
//! immediate stale-lease eviction, cloud depletion reporting, bounded failover
//! rotation, stdin replay, and structured `pdd-codex: [<code>]` stderr errors.

use super::codex_session::{
    acquire_shared_codex_session_with_options, build_clean_codex_child_env_with_refresh,
    evict_shared_codex_lease, normalize_writeback_under_lock, release_pinned_codex_session,
    release_shared_codex_session_for_lease, release_shared_codex_session_pid,
    repair_and_sweep_codex_panes, resolve_codex_runtime_root, start_codex_heartbeat,
    CodexRuntimeSession,
};
use super::session::{
    is_auto_fail_open_lease_error, spawn_wrapped_binary_tee, write_misplaced_wrapper_flag_hint,
    CapturedStdinState, TeeStdinMode, WrapperSignalGuard,
};
use crate::cloud::classify::{
    extract_rate_limit_report, CodexExecFailureKind, CodexExecFailureMatch,
};
use crate::cloud::client::report_cloud_account_usage;
use crate::cloud::state::mark_local_account_reauth_required;
use crate::codex_proxy::{
    ensure_loopback_no_proxy, is_codex_catalog_cache_enabled, resolve_codex_analytics_flag,
    CodexCatalogProxy, CodexCatalogProxyConfig,
};
use crate::config::codex_gateway::{
    build_codex_gateway_cli_args, codex_refresh_url_for_scope,
    resolve_effective_codex_analytics_enabled, strip_codex_cli_env_exclude_args,
    validate_codex_config_overrides, CodexGatewayCliArgsInput,
};
use crate::config::codex_rollout_repair::{resolve_codex_sqlite_home_dir, CodexHistory};
use crate::config::wrapper_native_parity::{resolve_codex_launch_policy, CodexLaunchPolicyInput};
use crate::core::types::{now_epoch_ms, CloudAccountsError};
use crate::wrappers::session::signal_to_exit_code;
use pdd_infra::fs_safe::resolve_absolute;
use pdd_infra::redact::redact_secrets;
use std::collections::BTreeMap;
use std::fs;
use std::io::{IsTerminal, Write};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, SystemTime};

pub const MAX_CODEX_EXEC_ROTATIONS: usize = 3;

const EXEC_VALUE_FLAGS: &[&str] = &[
    "-c",
    "--config",
    "--enable",
    "--disable",
    "--remote",
    "--remote-auth-token-env",
    "-i",
    "--image",
    "-m",
    "--model",
    "--local-provider",
    "-p",
    "--profile",
    "-s",
    "--sandbox",
    "-C",
    "--cd",
    "--add-dir",
    "-a",
    "--ask-for-approval",
    "--color",
    "-o",
    "--output-last-message",
    "--output-schema",
];

pub fn is_codex_exec_subcommand(subcommand: &str) -> bool {
    matches!(subcommand, "exec" | "e" | "review")
}

fn has_codex_color_flag(codex_args: &[String]) -> bool {
    codex_args
        .iter()
        .take_while(|a| a.as_str() != "--")
        .any(|a| a == "--color" || a.starts_with("--color="))
}

fn has_codex_json_flag(codex_args: &[String]) -> bool {
    codex_args
        .iter()
        .take_while(|a| a.as_str() != "--")
        .any(|a| a == "--json" || a == "--experimental-json")
}

use crate::config::wrapper_native_parity::CODEX_POLICY_GLOBAL_VALUE_FLAGS;

fn inject_exec_color_always(forwarded: &[String]) -> Vec<String> {
    let mut out = Vec::with_capacity(forwarded.len() + 2);
    let mut i = 0usize;
    let mut found_subcommand = false;
    while i < forwarded.len() {
        let tok = &forwarded[i];
        if found_subcommand {
            out.push(tok.clone());
            i += 1;
            continue;
        }
        if tok == "--" {
            out.extend_from_slice(&forwarded[i..]);
            break;
        }
        if CODEX_POLICY_GLOBAL_VALUE_FLAGS.contains(&tok.as_str()) {
            out.push(tok.clone());
            if let Some(val) = forwarded.get(i + 1) {
                out.push(val.clone());
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        if tok.starts_with('-') {
            out.push(tok.clone());
            i += 1;
            continue;
        }
        out.push(tok.clone());
        found_subcommand = true;
        if matches!(tok.as_str(), "exec" | "e") {
            out.push("--color".to_string());
            out.push("always".to_string());
        }
        i += 1;
    }
    out
}

pub fn resolve_codex_exec_output_file(codex_args: &[String], base_cwd: &Path) -> Option<PathBuf> {
    let mut cd_override: Option<String> = None;
    let mut out_path: Option<String> = None;
    let mut i = 0usize;
    while i < codex_args.len() {
        let token = &codex_args[i];
        if token == "--" {
            break;
        }
        if let Some(val) = token
            .strip_prefix("--cd=")
            .or_else(|| token.strip_prefix("-C="))
        {
            if !val.is_empty() {
                cd_override = Some(val.to_string());
            }
            i += 1;
            continue;
        }
        if let Some(val) = token
            .strip_prefix("--output-last-message=")
            .or_else(|| token.strip_prefix("-o="))
        {
            if !val.is_empty() {
                out_path = Some(val.to_string());
            }
            i += 1;
            continue;
        }
        if token == "-C" || token == "--cd" {
            if let Some(val) = codex_args.get(i + 1) {
                cd_override = Some(val.clone());
            }
            i += 2;
            continue;
        }
        if token == "-o" || token == "--output-last-message" {
            if let Some(val) = codex_args.get(i + 1) {
                out_path = Some(val.clone());
            }
            i += 2;
            continue;
        }
        if EXEC_VALUE_FLAGS.contains(&token.as_str()) {
            i += 2;
            continue;
        }
        i += 1;
    }

    let raw_out = out_path?.trim().to_string();
    if raw_out.is_empty() || raw_out == "-" {
        return None;
    }
    let effective_cwd = match cd_override {
        Some(cd) => resolve_absolute(&base_cwd.join(cd)),
        None => resolve_absolute(base_cwd),
    };
    let candidate = PathBuf::from(&raw_out);
    if candidate.is_absolute() {
        Some(candidate)
    } else {
        Some(resolve_absolute(&effective_cwd.join(candidate)))
    }
}

pub fn exec_expects_stdin(codex_args: &[String]) -> bool {
    let mut seen_exec = false;
    let mut seen_dash_dash = false;
    let mut positionals: Vec<&str> = Vec::new();
    let mut i = 0usize;
    while i < codex_args.len() {
        let token = &codex_args[i];
        if seen_dash_dash {
            positionals.push(token.as_str());
            i += 1;
            continue;
        }
        if token == "--" {
            seen_dash_dash = true;
            i += 1;
            continue;
        }
        if let Some(eq_idx) = token.find('=') {
            let flag = &token[..eq_idx];
            if eq_idx > 0 && EXEC_VALUE_FLAGS.contains(&flag) {
                i += 1;
                continue;
            }
        }
        if EXEC_VALUE_FLAGS.contains(&token.as_str()) {
            i += 2;
            continue;
        }
        if token == "-" {
            if seen_exec {
                positionals.push("-");
            }
            i += 1;
            continue;
        }
        if token.starts_with('-') {
            i += 1;
            continue;
        }
        if !seen_exec {
            if is_codex_exec_subcommand(token) {
                seen_exec = true;
            }
            i += 1;
            continue;
        }
        positionals.push(token.as_str());
        i += 1;
    }
    positionals.is_empty() || positionals.contains(&"-")
}

#[derive(Debug, Clone)]
pub struct OutputFileSnapshot {
    path: Option<PathBuf>,
    existed: bool,
    len: u64,
    modified: Option<SystemTime>,
}

impl OutputFileSnapshot {
    pub fn capture(path: Option<PathBuf>) -> Self {
        let Some(p) = path else {
            return Self {
                path: None,
                existed: false,
                len: 0,
                modified: None,
            };
        };
        match fs::metadata(&p) {
            Ok(meta) if meta.is_file() => Self {
                path: Some(p),
                existed: true,
                len: meta.len(),
                modified: meta.modified().ok(),
            },
            _ => Self {
                path: Some(p),
                existed: false,
                len: 0,
                modified: None,
            },
        }
    }

    pub fn was_written_non_empty(&self) -> bool {
        let Some(ref p) = self.path else {
            return false;
        };
        let Ok(meta) = fs::metadata(p) else {
            return false;
        };
        if !meta.is_file() || meta.len() == 0 {
            return false;
        }
        if !self.existed || self.len == 0 {
            return true;
        }
        meta.len() != self.len || meta.modified().ok() != self.modified
    }
}

pub fn format_codex_lease_error(err: &CloudAccountsError) -> String {
    let code = normalize_structured_code(err.code());
    format!(
        "pdd-codex: [{}] {}",
        redact_secrets(code, &[]),
        err.redacted_message()
    )
}

fn normalize_structured_code(raw: &str) -> &str {
    match raw.trim() {
        "" => "codex_error",
        "no_account_available" => "no_ready_account",
        other => other,
    }
}

fn seat_display_label(session: &CodexRuntimeSession) -> String {
    session
        .label()
        .or_else(|| session.account_id())
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or("unknown")
        .to_string()
}

fn short_failure_summary(failure: &CodexExecFailureMatch) -> String {
    let trimmed = failure.matched_line.trim();
    if trimmed.chars().count() <= 160 {
        trimmed.to_string()
    } else {
        let mut s: String = trimmed.chars().take(157).collect();
        s.push_str("...");
        s
    }
}

fn report_codex_exec_failure(
    session: &CodexRuntimeSession,
    failure: &CodexExecFailureMatch,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) {
    let Some(acc_id) = session.account_id().filter(|s| !s.is_empty()) else {
        return;
    };
    if failure.kind.should_report_usage() {
        let report = extract_rate_limit_report(&failure.matched_line, None, now_epoch_ms());
        let _ = report_cloud_account_usage(acc_id, &report, cwd, env, 3500);
    } else if failure.kind == CodexExecFailureKind::AuthFailure && failure.is_explicit_reauth {
        mark_local_account_reauth_required(acc_id, env, None);
    }
}

fn wait_for_captured_stdin(
    shared: &Arc<(Mutex<CapturedStdinState>, Condvar)>,
    expects_stdin: bool,
) -> (bool, Vec<u8>) {
    let (lock, cvar) = &**shared;
    let Ok(mut guard) = lock.lock() else {
        return (false, Vec::new());
    };
    if !guard.eof && !guard.overflow {
        let _ = expects_stdin;
        let wait_ms = 250;
        if let Ok((g, _)) = cvar.wait_timeout_while(guard, Duration::from_millis(wait_ms), |s| {
            !s.eof && !s.overflow
        }) {
            guard = g;
        } else {
            return (false, Vec::new());
        }
    }
    if guard.overflow {
        return (true, Vec::new());
    }
    (false, guard.bytes.clone())
}

pub(super) struct CodexExecRunContext<'a> {
    pub codex_bin: &'a str,
    pub codex_args: &'a [String],
    pub subcommand: &'a str,
    pub misplaced_flag: Option<&'static str>,
    pub cwd: &'a Path,
    pub env: &'a BTreeMap<String, String>,
    pub passthrough_env: &'a BTreeMap<String, String>,
    pub auto_fail_open: bool,
    pub allow_paid_credits: Option<bool>,
    pub is_output_tty: bool,
    pub sig_guard: &'a WrapperSignalGuard,
}

pub(super) fn run_codex_exec_with_failover(
    initial_session: CodexRuntimeSession,
    ctx: &CodexExecRunContext<'_>,
    stderr: &mut impl Write,
) -> i32 {
    if let Err(err) = validate_codex_config_overrides(ctx.codex_args) {
        release_session(&initial_session, ctx.cwd, ctx.env, ctx.codex_bin);
        let _ = writeln!(stderr, "{}", redact_secrets(err.message(), &[]));
        return err.exit_code();
    }
    let stdin_is_tty = std::io::stdin().is_terminal();
    let expects_stdin = !stdin_is_tty && exec_expects_stdin(ctx.codex_args);
    let captured_stdin = (!stdin_is_tty)
        .then(|| Arc::new((Mutex::new(CapturedStdinState::default()), Condvar::new())));
    let output_file = resolve_codex_exec_output_file(ctx.codex_args, ctx.cwd);

    let mut session = initial_session;
    let mut skip_account_ids: Vec<String> = Vec::new();

    for attempt in 0..=MAX_CODEX_EXEC_ROTATIONS {
        if let Some(sig) = ctx.sig_guard.received_signal_name() {
            release_session(&session, ctx.cwd, ctx.env, ctx.codex_bin);
            return signal_to_exit_code(sig);
        }

        let output_snapshot = OutputFileSnapshot::capture(output_file.clone());
        let owner_solo_mode = session.is_owner() == Some(true) && !session.auto_rotate();
        let catalog_proxy = if is_codex_catalog_cache_enabled(ctx.env) {
            CodexCatalogProxy::start(
                CodexCatalogProxyConfig {
                    upstream_backend_api_url: session.backend_api_url().to_string(),
                    lease_id: session.lease_id().map(str::to_string),
                    account_id: session.account_id().map(str::to_string),
                    plan_type: session.plan_type().map(str::to_string),
                    owner_solo_mode,
                    grant_token: session.grant_token().to_string(),
                    runtime_dir: Some(session.runtime_dir().to_path_buf()),
                    env: ctx.env.clone(),
                },
                stderr,
            )
            .ok()
        } else {
            None
        };
        let proxy_invalidate_hook = catalog_proxy
            .as_ref()
            .map(CodexCatalogProxy::invalidate_lease_hook);
        let mut hb = start_codex_heartbeat(
            &session,
            ctx.cwd,
            ctx.env,
            ctx.codex_bin,
            proxy_invalidate_hook,
        );
        let user_cfg_text = fs::read_to_string(session.user_config_path()).unwrap_or_default();
        let is_json_output = has_codex_json_flag(ctx.codex_args);
        let has_user_color_flag = has_codex_color_flag(ctx.codex_args);
        let launch_policy = resolve_codex_launch_policy(&CodexLaunchPolicyInput {
            argv: ctx.codex_args.to_vec(),
            is_owner: session.is_owner() == Some(true),
            auto_rotate: session.auto_rotate(),
            is_tty: ctx.is_output_tty,
            has_user_color_flag,
            is_json_output,
            gateway_base_url: session.gateway_base_url(),
            lease_id: session.lease_id().unwrap_or_default().to_string(),
        });
        let effective_backend_api_url = catalog_proxy
            .as_ref()
            .map_or(session.backend_api_url(), |p| p.local_backend_api_url());
        let cli_flags = build_codex_gateway_cli_args(&CodexGatewayCliArgsInput {
            backend_api_url: effective_backend_api_url,
            user_codex_home: Some(session.user_codex_home()),
            runtime_codex_home: Some(session.runtime_dir()),
            empty_subshell_codex_home: None,
            user_config_text: Some(&user_cfg_text),
            native_backend_api: session.native_backend_api(),
            features_apps: launch_policy.features_apps,
            codex_args: ctx.codex_args,
            cwd: Some(ctx.cwd),
            env: ctx.env,
        });
        let config_analytics_enabled = resolve_effective_codex_analytics_enabled(
            Some(&user_cfg_text),
            Some(session.user_codex_home()),
            ctx.codex_args,
            Some(ctx.cwd),
        );
        let analytics = resolve_codex_analytics_flag(
            ctx.codex_args,
            ctx.env.get("PDD_CODEX_ANALYTICS").map(String::as_str),
            config_analytics_enabled,
        );
        let no_color_set = ctx.env.get("NO_COLOR").is_some_and(|v| !v.is_empty());
        let mut forwarded = strip_codex_cli_env_exclude_args(ctx.codex_args);
        if launch_policy.color_mode == "always"
            && !no_color_set
            && matches!(ctx.subcommand, "exec" | "e")
        {
            forwarded = inject_exec_color_always(&forwarded);
        }
        let mut full_args = cli_flags;
        if let Some(cli_override) = analytics.cli_override {
            full_args.push("-c".to_string());
            full_args.push(cli_override);
        }
        full_args.extend(forwarded);
        let refresh_url = launch_policy
            .refresh_token_url_override
            .as_deref()
            .map(|url| {
                codex_refresh_url_for_scope(
                    url,
                    !session.auto_rotate() && session.seat_scoped_ids(),
                )
            });
        let mut child_env = build_clean_codex_child_env_with_refresh(
            ctx.env,
            session.runtime_dir(),
            Some(session.grant_token()),
            refresh_url.as_deref(),
        );
        super::session::remove_herdr_reporting_env(&mut child_env);
        if let Some(proxy) = catalog_proxy.as_ref() {
            ensure_loopback_no_proxy(&mut child_env);
            if let Some(ca_path) = proxy.ca_cert_path() {
                child_env.insert(
                    "CODEX_CA_CERTIFICATE".to_string(),
                    ca_path.to_string_lossy().into_owned(),
                );
            }
        }
        if launch_policy.color_mode == "always"
            && ctx.subcommand == "review"
            && !no_color_set
            && !child_env.contains_key("CLICOLOR_FORCE")
        {
            child_env.insert("CLICOLOR_FORCE".to_string(), "1".to_string());
        }

        let stdin_mode = if stdin_is_tty {
            TeeStdinMode::Inherit
        } else if attempt == 0 {
            TeeStdinMode::CaptureAndForward(Arc::clone(
                captured_stdin.as_ref().expect("non-tty capture"),
            ))
        } else {
            let (overflow, bytes) = wait_for_captured_stdin(
                captured_stdin.as_ref().expect("non-tty capture"),
                expects_stdin,
            );
            if overflow || bytes.is_empty() {
                TeeStdinMode::Null
            } else {
                TeeStdinMode::Replay(bytes)
            }
        };

        let root = resolve_absolute(&resolve_codex_runtime_root(ctx.env, None));
        let active_runtime_dirs = [session.runtime_dir().to_path_buf()];
        let history = CodexHistory {
            user_home: session.user_codex_home(),
            runtime_root: &root,
            sqlite_home: resolve_codex_sqlite_home_dir(
                session.user_codex_home(),
                Some(&user_cfg_text),
                ctx.codex_args,
                ctx.cwd,
                ctx.env,
            ),
        };
        repair_and_sweep_codex_panes(&history, &active_runtime_dirs, None, ctx.env, ctx.codex_bin);
        let res =
            spawn_wrapped_binary_tee(ctx.codex_bin, &full_args, ctx.cwd, &child_env, stdin_mode);
        normalize_writeback_under_lock(
            session.user_codex_home(),
            session.runtime_dir(),
            session.user_config_path(),
            Some(&user_cfg_text),
            ctx.env,
        );
        history.repair(&active_runtime_dirs);
        hb.stop();
        drop(catalog_proxy);

        if let Some(err) = res.spawn_error() {
            let _ = writeln!(
                stderr,
                "Failed to start \"{}\": {}",
                ctx.codex_bin,
                redact_secrets(err, &[])
            );
            release_session(&session, ctx.cwd, ctx.env, ctx.codex_bin);
            return res.exit_code();
        }

        if res.exit_code() == 0 || ctx.sig_guard.received_signal_name().is_some() {
            release_session(&session, ctx.cwd, ctx.env, ctx.codex_bin);
            return res.exit_code();
        }

        let Some(failure) = res.classified_failure().cloned() else {
            release_session(&session, ctx.cwd, ctx.env, ctx.codex_bin);
            write_misplaced_wrapper_flag_hint(
                stderr,
                "codex",
                ctx.misplaced_flag,
                res.exit_code(),
                res.spawn_error(),
                ctx.sig_guard.received_signal_name(),
            );
            return res.exit_code();
        };

        let failed_label = seat_display_label(&session);
        let failure_code = failure.code();
        let summary = short_failure_summary(&failure);

        report_codex_exec_failure(&session, &failure, ctx.cwd, ctx.env);

        if let Some(aid) = session.account_id().filter(|s| !s.is_empty()) {
            if !skip_account_ids.iter().any(|s| s == aid) {
                skip_account_ids.push(aid.to_string());
            }
        }

        if session.pinned() {
            release_pinned_codex_session(&session, ctx.cwd, ctx.env);
            let msg = redact_secrets(
                &format!(
                    "pdd-codex: [{failure_code}] Pinned Codex account \"{failed_label}\" failed ({summary}); not rotating because --account is pinned."
                ),
                &[],
            );
            let _ = writeln!(stderr, "{msg}");
            write_misplaced_wrapper_flag_hint(
                stderr,
                "codex",
                ctx.misplaced_flag,
                res.exit_code(),
                res.spawn_error(),
                ctx.sig_guard.received_signal_name(),
            );
            return res.exit_code();
        }

        evict_shared_codex_lease(&session, ctx.cwd, ctx.env, Some(ctx.codex_bin));

        let produced_stdout = if is_json_output {
            res.has_non_preamble_json_output()
        } else {
            res.stdout_bytes() > 0
        };
        let produced_output = produced_stdout || output_snapshot.was_written_non_empty();
        let (stdin_overflow, replay_bytes) = if let Some(ref shared) = captured_stdin {
            wait_for_captured_stdin(shared, expects_stdin)
        } else {
            (false, Vec::new())
        };

        if produced_output {
            release_shared_codex_session_pid(
                session.runtime_dir(),
                Some(session.user_codex_home()),
                session.pid(),
            );
            let msg = redact_secrets(
                &format!(
                    "pdd-codex: [{failure_code}] Codex seat \"{failed_label}\" failed after producing output ({summary}); evicted cached lease without re-running."
                ),
                &[],
            );
            let _ = writeln!(stderr, "{msg}");
            write_misplaced_wrapper_flag_hint(
                stderr,
                "codex",
                ctx.misplaced_flag,
                res.exit_code(),
                res.spawn_error(),
                ctx.sig_guard.received_signal_name(),
            );
            return res.exit_code();
        }

        if stdin_overflow {
            release_shared_codex_session_pid(
                session.runtime_dir(),
                Some(session.user_codex_home()),
                session.pid(),
            );
            let msg = redact_secrets(
                &format!(
                    "pdd-codex: [{failure_code}] Codex seat \"{failed_label}\" failed ({summary}); evicted cached lease without re-running because piped stdin exceeded replay buffer."
                ),
                &[],
            );
            let _ = writeln!(stderr, "{msg}");
            write_misplaced_wrapper_flag_hint(
                stderr,
                "codex",
                ctx.misplaced_flag,
                res.exit_code(),
                res.spawn_error(),
                ctx.sig_guard.received_signal_name(),
            );
            return res.exit_code();
        }

        if attempt >= MAX_CODEX_EXEC_ROTATIONS {
            release_shared_codex_session_pid(
                session.runtime_dir(),
                Some(session.user_codex_home()),
                session.pid(),
            );
            let total_attempts = attempt + 1;
            let msg = redact_secrets(
                &format!(
                    "pdd-codex: [{failure_code}] Codex seat failover exhausted after {total_attempts} attempts ({summary})."
                ),
                &[],
            );
            let _ = writeln!(stderr, "{msg}");
            write_misplaced_wrapper_flag_hint(
                stderr,
                "codex",
                ctx.misplaced_flag,
                res.exit_code(),
                res.spawn_error(),
                ctx.sig_guard.received_signal_name(),
            );
            return res.exit_code();
        }

        match acquire_shared_codex_session_with_options(
            ctx.cwd,
            ctx.env,
            Some(ctx.codex_bin),
            &skip_account_ids,
            true,
            ctx.allow_paid_credits,
        ) {
            Ok(next_session) => {
                let next_label = seat_display_label(&next_session);
                let notice = redact_secrets(
                    &format!(
                        "pdd-codex: [{failure_code}] Seat \"{failed_label}\" failed; evicted cached lease and rotating to \"{next_label}\"."
                    ),
                    &[],
                );
                let _ = writeln!(stderr, "{notice}");
                if next_session.is_paid_credits() {
                    let paid_notice = crate::leases::format_paid_credits_launch_notice(
                        next_session.label().or(next_session.account_id()),
                    );
                    let _ = writeln!(stderr, "{paid_notice}");
                }
                let _ = stderr.flush();
                session = next_session;
            }
            Err(lease_err) => {
                if let Some(sig) = ctx.sig_guard.received_signal_name() {
                    return signal_to_exit_code(sig);
                }
                if ctx.auto_fail_open && is_auto_fail_open_lease_error(&lease_err) {
                    let fb_stdin = if stdin_is_tty {
                        TeeStdinMode::Inherit
                    } else if replay_bytes.is_empty() {
                        TeeStdinMode::Null
                    } else {
                        TeeStdinMode::Replay(replay_bytes)
                    };
                    let fb = spawn_wrapped_binary_tee(
                        ctx.codex_bin,
                        ctx.codex_args,
                        ctx.cwd,
                        ctx.passthrough_env,
                        fb_stdin,
                    );
                    if let Some(se) = fb.spawn_error() {
                        let _ = writeln!(
                            stderr,
                            "Failed to start \"{}\": {}",
                            ctx.codex_bin,
                            redact_secrets(se, &[])
                        );
                    }
                    write_misplaced_wrapper_flag_hint(
                        stderr,
                        "codex",
                        ctx.misplaced_flag,
                        fb.exit_code(),
                        fb.spawn_error(),
                        ctx.sig_guard.received_signal_name(),
                    );
                    return fb.exit_code();
                }
                let err_code = redact_secrets(normalize_structured_code(lease_err.code()), &[]);
                let base_msg = lease_err.redacted_message();
                let base_msg = base_msg.trim_end_matches('.');
                let safe_failure = redact_secrets(failure_code, &[]);
                let msg =
                    format!("pdd-codex: [{err_code}] {base_msg} (last failure: {safe_failure}).");
                let _ = writeln!(stderr, "{msg}");
                return 1;
            }
        }
    }

    1
}

fn release_session(
    session: &CodexRuntimeSession,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    codex_bin: &str,
) {
    if session.pinned() {
        release_pinned_codex_session(session, cwd, env);
    } else {
        let _ = release_shared_codex_session_for_lease(
            session.runtime_dir(),
            Some(session.user_codex_home()),
            session.pid(),
            session.lease_id(),
            cwd,
            env,
            Some(codex_bin),
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inject_exec_color_always_skips_global_value_flags_and_double_dash() {
        let args = |parts: &[&str]| parts.iter().map(|s| s.to_string()).collect::<Vec<_>>();

        // `-C e` must NOT confuse the directory name `e` for the `e` subcommand!
        assert_eq!(
            inject_exec_color_always(&args(&["-C", "e", "exec", "hi"])),
            args(&["-C", "e", "exec", "--color", "always", "hi"])
        );
        // `--model e` followed by `e` subcommand injects after subcommand `e`
        assert_eq!(
            inject_exec_color_always(&args(&["--model", "e", "e", "hi"])),
            args(&["--model", "e", "e", "--color", "always", "hi"])
        );
        // `-c` value flag followed by `exec`
        assert_eq!(
            inject_exec_color_always(&args(&["-c", "foo=e", "exec", "hi"])),
            args(&["-c", "foo=e", "exec", "--color", "always", "hi"])
        );
        // `--remote`, `--remote-auth-token-env`, and `--color` values must not be mistaken for `e`
        assert_eq!(
            inject_exec_color_always(&args(&["--remote", "e", "exec", "hi"])),
            args(&["--remote", "e", "exec", "--color", "always", "hi"])
        );
        assert_eq!(
            inject_exec_color_always(&args(&["--remote-auth-token-env", "e", "exec", "hi"])),
            args(&[
                "--remote-auth-token-env",
                "e",
                "exec",
                "--color",
                "always",
                "hi"
            ])
        );
        assert_eq!(
            inject_exec_color_always(&args(&["--color", "e", "exec", "hi"])),
            args(&["--color", "e", "exec", "--color", "always", "hi"])
        );
        // Never inject after `--`
        assert_eq!(
            inject_exec_color_always(&args(&["--", "exec", "hi"])),
            args(&["--", "exec", "hi"])
        );
    }
}

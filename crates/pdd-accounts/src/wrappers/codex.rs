// Prompt: prompts/cli/pdd-codex.prompt.md

//! Dedicated PDD Codex launcher (`pdd-codex`).
//!
//! Shares one `~/.codex` home + one PID-refcounted runtime dir per machine, passes gateway
//! routing via `-c` flags, and cleans up `auth.json` + lease on last exit without touching
//! personal `~/.codex/auth.json`.

use super::codex_exec::{
    format_codex_lease_error, is_codex_exec_subcommand, run_codex_exec_with_failover,
    CodexExecRunContext,
};
pub use super::codex_session::{
    acquire_pinned_codex_session, acquire_shared_codex_session, apply_codex_heartbeat_refresh,
    apply_pinned_codex_heartbeat_refresh, apply_pinned_codex_heartbeat_refresh_at,
    build_clean_codex_child_env, gc_abandoned_codex_runtime_dirs, parse_pdd_codex_args,
    plan_codex_runtime_home_hygiene, prepare_runtime_codex_home, release_shared_codex_session,
    resolve_codex_runtime_root, resolve_codex_warm_lease_grace_secs, shared_codex_runtime_dir_path,
    AbandonedDirSnapshot, CodexRuntimeSession, ParsedCodexArgs, PlanCodexRuntimeHomeHygieneInput,
    PlanCodexRuntimeHomeHygieneOutput, RuntimeEntrySnapshot, DEFAULT_CODEX_WARM_LEASE_GRACE_SECS,
    PDD_CODEX_HELP_TEXT,
};
use super::codex_session::{
    acquire_pinned_codex_session_with_options, acquire_shared_codex_session_with_options,
    activate_stable_herdr_hooks, build_clean_codex_child_env_with_refresh,
    deactivate_stable_herdr_hooks, inspect_codex_invocation, normalize_writeback_under_lock,
    parse_codex_args, record_codex_herdr_pane, release_pinned_codex_session,
    release_shared_codex_session_for_lease, repair_and_sweep_codex_panes, run_pdd_codex_logout,
    start_codex_heartbeat, LOCAL_MCP_SUBCOMMANDS, LOCAL_OFFLINE_SUBCOMMANDS, NO_LEASE_SUBCOMMANDS,
};
use super::seat_visibility::{
    is_non_interactive_codex_subcommand, resolve_codex_seat_notice, CodexSeatMeta,
    CodexSeatNoticeInput,
};
use super::session::resolve_launch_pin;
use super::session::{
    assert_safe_runtime_dir, is_auto_fail_open_lease_error, spawn_wrapped_binary, strip_pdd_env,
    write_misplaced_wrapper_flag_hint, WrapperInvocation, WrapperSignalGuard,
};
#[cfg(test)]
use super::session::{launch_pin_label, pinned_cooling_label_from_active};
use crate::cloud::state::{is_cloud_accounts_active, local_codex_home};
use crate::codex_proxy::{
    ensure_loopback_no_proxy, is_codex_catalog_cache_enabled, resolve_codex_analytics_flag,
    CodexCatalogProxy, CodexCatalogProxyConfig,
};
use crate::config::codex_gateway::{
    build_codex_gateway_cli_args, codex_refresh_url_for_scope,
    resolve_effective_codex_analytics_enabled, resolve_effective_sqlite_home,
    strip_codex_cli_env_exclude_args, validate_codex_config_overrides, CodexGatewayCliArgsInput,
};
use crate::config::codex_mirror::{
    build_codex_home_mirror_cli_args, write_back_new_codex_runtime_entries,
};
use crate::config::codex_rollout_repair::{resolve_codex_sqlite_home_dir, CodexHistory};
use crate::config::wrapper_native_parity::{resolve_codex_launch_policy, CodexLaunchPolicyInput};
use crate::leases::{
    format_paid_credits_launch_notice, format_preferred_unavailable_fallback_notice,
};
use crate::wrappers::session::signal_to_exit_code;
use pdd_infra::fs_safe::{create_private_dir_atomic, current_uid, resolve_absolute};
use pdd_infra::redact::redact_secrets;
#[cfg(test)]
use serde_json::{Map, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::path::Path;
use uuid::Uuid;

fn repair_personal_codex_history(
    args: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    codex_bin: &str,
) {
    let home = resolve_absolute(&local_codex_home(env));
    let config = match fs::read_to_string(home.join("config.toml")) {
        Ok(config) => Some(config),
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => None,
        Err(_) => return,
    };
    let root = resolve_absolute(&resolve_codex_runtime_root(env, None));
    let history = CodexHistory {
        user_home: &home,
        runtime_root: &root,
        sqlite_home: resolve_codex_sqlite_home_dir(&home, config.as_deref(), args, cwd, env),
    };
    repair_and_sweep_codex_panes(&history, &[], None, env, codex_bin);
}

fn stdio_is_interactive_tty() -> bool {
    std::io::IsTerminal::is_terminal(&std::io::stdin())
        && std::io::IsTerminal::is_terminal(&std::io::stdout())
}

fn stdio_output_is_tty() -> bool {
    std::io::IsTerminal::is_terminal(&std::io::stdout())
        || std::io::IsTerminal::is_terminal(&std::io::stderr())
}

/// Main entrypoint for the `pdd-codex` native binary.
pub fn run_pdd_codex_cli<WOut: Write, WErr: Write>(
    argv: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> i32 {
    run_codex(
        argv,
        cwd,
        env,
        stdout,
        stderr,
        stdio_is_interactive_tty(),
        stdio_output_is_tty(),
        WrapperInvocation::Standalone,
    )
}

/// Testable entrypoint for `pdd-codex` with explicit interactive TTY flag.
pub fn run_pdd_codex_cli_with_tty<WOut: Write, WErr: Write>(
    argv: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    stdout: &mut WOut,
    stderr: &mut WErr,
    is_interactive_tty: bool,
) -> i32 {
    run_codex(
        argv,
        cwd,
        env,
        stdout,
        stderr,
        is_interactive_tty,
        is_interactive_tty,
        WrapperInvocation::Standalone,
    )
}

pub fn run_pdd_codex_subcommand(
    argv: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    stdout: &mut impl Write,
    stderr: &mut impl Write,
) -> i32 {
    run_codex(
        argv,
        cwd,
        env,
        stdout,
        stderr,
        stdio_is_interactive_tty(),
        stdio_output_is_tty(),
        WrapperInvocation::Subcommand,
    )
}

#[allow(clippy::too_many_arguments)]
fn run_codex(
    argv: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    stdout: &mut impl Write,
    stderr: &mut impl Write,
    is_interactive_tty: bool,
    exec_output_is_tty: bool,
    wrapper_invocation: WrapperInvocation,
) -> i32 {
    if super::herdr_socket::handle_hook(argv, env, "codex") {
        return 0;
    }
    let codex_bin = env
        .get("PDD_CODEX_BIN")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .unwrap_or("codex");

    let parsed = match parse_codex_args(argv, wrapper_invocation) {
        Ok(p) => p,
        Err(err) => {
            let _ = writeln!(stderr, "{}", err.redacted_message());
            return err.exit_code();
        }
    };

    if parsed.show_pdd_help() {
        let _ = write!(stdout, "{PDD_CODEX_HELP_TEXT}");
        return 0;
    }

    let sig_guard = WrapperSignalGuard::install();
    let codex_args = parsed.codex_args();
    if let Err(err) = validate_codex_config_overrides(codex_args) {
        let _ = writeln!(stderr, "{}", redact_secrets(err.message(), &[]));
        return err.exit_code();
    }
    let misplaced_flag = parsed.misplaced_wrapper_flag();
    let auto_fail_open = env.get("PDD_CODEX_AUTO_FAIL_OPEN").map(String::as_str) == Some("1")
        && parsed.preferred_account().is_none();
    let mut passthrough_env = strip_pdd_env(env);
    let invocation = inspect_codex_invocation(codex_args);
    let allow_herdr_session = !invocation.has_help_or_version()
        && !is_non_interactive_codex_subcommand(invocation.subcommand());
    if !allow_herdr_session {
        super::session::remove_herdr_reporting_env(&mut passthrough_env);
    }
    let mcp_sub = if invocation.subcommand() == "mcp" {
        inspect_codex_invocation(invocation.sub_args())
            .subcommand()
            .to_string()
    } else {
        String::new()
    };
    let login_sub = if invocation.subcommand() == "login" {
        inspect_codex_invocation(invocation.sub_args())
            .subcommand()
            .to_string()
    } else {
        String::new()
    };

    let is_mcp_help = invocation.subcommand() == "mcp" && (mcp_sub.is_empty() || mcp_sub == "help");
    if invocation.has_help_or_version()
        || NO_LEASE_SUBCOMMANDS.contains(&invocation.subcommand())
        || is_mcp_help
    {
        if let Some(sig) = sig_guard.received_signal_name() {
            return signal_to_exit_code(sig);
        }
        if !invocation.has_help_or_version() && invocation.subcommand() == "app" {
            repair_personal_codex_history(codex_args, cwd, env, codex_bin);
        }
        let res = spawn_wrapped_binary(codex_bin, codex_args, cwd, &passthrough_env);
        if let Some(err) = res.spawn_error() {
            let _ = writeln!(
                stderr,
                "Failed to start \"{codex_bin}\": {}",
                redact_secrets(err, &[])
            );
        }
        write_misplaced_wrapper_flag_hint(
            stderr,
            "codex",
            misplaced_flag,
            res.exit_code(),
            res.spawn_error(),
            sig_guard.received_signal_name(),
        );
        return res.exit_code();
    }

    if auto_fail_open
        && (invocation.subcommand() == "logout"
            || (invocation.subcommand() == "login" && login_sub != "status"))
    {
        if let Some(sig) = sig_guard.received_signal_name() {
            return signal_to_exit_code(sig);
        }
        let res = spawn_wrapped_binary(codex_bin, codex_args, cwd, &passthrough_env);
        if let Some(err) = res.spawn_error() {
            let _ = writeln!(
                stderr,
                "Failed to start \"{codex_bin}\": {}",
                redact_secrets(err, &[])
            );
        }
        write_misplaced_wrapper_flag_hint(
            stderr,
            "codex",
            misplaced_flag,
            res.exit_code(),
            res.spawn_error(),
            sig_guard.received_signal_name(),
        );
        return res.exit_code();
    }

    if invocation.subcommand() == "logout" {
        return match run_pdd_codex_logout(cwd, env, codex_bin, stdout) {
            Ok(code) => code,
            Err(err) => {
                let _ = writeln!(stderr, "pdd-codex: {}", err.redacted_message());
                1
            }
        };
    }

    if invocation.subcommand() == "login" && login_sub != "status" {
        let _ = write!(
            stdout,
            "pdd-codex uses PDD Cloud shared accounts and never touches your personal ~/.codex/auth.json.\n\
Run `pdd accounts add --provider codex` to enroll an account, or run `codex login` for your personal account.\n"
        );
        return 0;
    }

    if auto_fail_open && !is_cloud_accounts_active(env, None, Some("codex")) {
        if let Some(sig) = sig_guard.received_signal_name() {
            return signal_to_exit_code(sig);
        }
        repair_personal_codex_history(codex_args, cwd, env, codex_bin);
        let res = spawn_wrapped_binary(codex_bin, codex_args, cwd, &passthrough_env);
        if let Some(err) = res.spawn_error() {
            let _ = writeln!(
                stderr,
                "Failed to start \"{codex_bin}\": {}",
                redact_secrets(err, &[])
            );
        }
        write_misplaced_wrapper_flag_hint(
            stderr,
            "codex",
            misplaced_flag,
            res.exit_code(),
            res.spawn_error(),
            sig_guard.received_signal_name(),
        );
        return res.exit_code();
    }

    let plugin_sub = if invocation.subcommand() == "plugin" {
        inspect_codex_invocation(invocation.sub_args())
            .subcommand()
            .to_string()
    } else {
        String::new()
    };
    let is_local_mcp =
        invocation.subcommand() == "mcp" && LOCAL_MCP_SUBCOMMANDS.contains(&mcp_sub.as_str());
    let is_plugin_marketplace = invocation.subcommand() == "plugin" && plugin_sub == "marketplace";
    if is_local_mcp
        || is_plugin_marketplace
        || LOCAL_OFFLINE_SUBCOMMANDS.contains(&invocation.subcommand())
    {
        let uid = current_uid();
        let root = resolve_absolute(&resolve_codex_runtime_root(env, None));
        if let Err(err) = assert_safe_runtime_dir(&root, true, Some(uid), "PDD Codex runtime root")
        {
            let _ = writeln!(stderr, "pdd-codex: {}", err.redacted_message());
            return 1;
        }
        let unique = &Uuid::new_v4().simple().to_string()[..12];
        let local_dir = root.join(format!("pdd-codex-mcp-{unique}"));
        if let Err(err) = create_private_dir_atomic(&local_dir, false) {
            let _ = writeln!(
                stderr,
                "pdd-codex: {}",
                redact_secrets(&err.to_string(), &[])
            );
            return 1;
        }

        let code = if let Some(sig) = sig_guard.received_signal_name() {
            signal_to_exit_code(sig)
        } else {
            match prepare_runtime_codex_home(&local_codex_home(env), &local_dir) {
                Ok((u_home, u_cfg)) => {
                    if let Some(sig) = sig_guard.received_signal_name() {
                        signal_to_exit_code(sig)
                    } else {
                        let user_cfg_text = fs::read_to_string(&u_cfg).unwrap_or_default();
                        let mut local_flags = Vec::new();
                        if let Some(sq) = resolve_effective_sqlite_home(
                            Some(&u_home),
                            Some(&user_cfg_text),
                            None,
                            env,
                        ) {
                            let q =
                                serde_json::to_string(&sq).unwrap_or_else(|_| "\"\"".to_string());
                            local_flags.push("-c".to_string());
                            local_flags.push(format!("sqlite_home={q}"));
                        }
                        local_flags.extend(build_codex_home_mirror_cli_args(
                            Some(&u_home),
                            Some(&local_dir),
                            Some(&user_cfg_text),
                            env,
                        ));
                        let mut all_args = local_flags;
                        all_args.extend_from_slice(codex_args);
                        let mut child_env = build_clean_codex_child_env(env, &local_dir, None);
                        if !allow_herdr_session {
                            super::session::remove_herdr_reporting_env(&mut child_env);
                        }
                        let local_active = [local_dir.clone()];
                        let history = CodexHistory {
                            user_home: &u_home,
                            runtime_root: &root,
                            sqlite_home: resolve_codex_sqlite_home_dir(
                                &u_home,
                                Some(&user_cfg_text),
                                codex_args,
                                cwd,
                                env,
                            ),
                        };
                        repair_and_sweep_codex_panes(&history, &local_active, None, env, codex_bin);
                        let res = spawn_wrapped_binary(codex_bin, &all_args, cwd, &child_env);
                        normalize_writeback_under_lock(
                            &u_home,
                            &local_dir,
                            &u_cfg,
                            Some(&user_cfg_text),
                            env,
                        );
                        let _ = write_back_new_codex_runtime_entries(&u_home, &local_dir);
                        history.repair(&local_active);
                        if let Some(err) = res.spawn_error() {
                            let _ = writeln!(
                                stderr,
                                "Failed to start \"{codex_bin}\": {}",
                                redact_secrets(err, &[])
                            );
                        }
                        write_misplaced_wrapper_flag_hint(
                            stderr,
                            "codex",
                            misplaced_flag,
                            res.exit_code(),
                            res.spawn_error(),
                            sig_guard.received_signal_name(),
                        );
                        res.exit_code()
                    }
                }
                Err(err) => {
                    let _ = writeln!(stderr, "pdd-codex: {}", err.redacted_message());
                    1
                }
            }
        };
        let _ = fs::remove_dir_all(&local_dir);
        return code;
    }

    let effective_pinned_label = resolve_launch_pin("codex", parsed.preferred_account(), env);
    let allow_paid_credits = parsed.allow_paid_credits();
    let session = match effective_pinned_label {
        Some(label) => {
            acquire_pinned_codex_session_with_options(&label, cwd, env, allow_paid_credits)
        }
        None => acquire_shared_codex_session_with_options(
            cwd,
            env,
            Some(codex_bin),
            &[],
            false,
            allow_paid_credits,
        ),
    };

    let session = match session {
        Ok(s) => s,
        Err(err) => {
            if let Some(sig) = sig_guard.received_signal_name() {
                return signal_to_exit_code(sig);
            }
            if auto_fail_open && is_auto_fail_open_lease_error(&err) {
                repair_personal_codex_history(codex_args, cwd, env, codex_bin);
                let res = spawn_wrapped_binary(codex_bin, codex_args, cwd, &passthrough_env);
                if let Some(se) = res.spawn_error() {
                    let _ = writeln!(
                        stderr,
                        "Failed to start \"{codex_bin}\": {}",
                        redact_secrets(se, &[])
                    );
                }
                write_misplaced_wrapper_flag_hint(
                    stderr,
                    "codex",
                    misplaced_flag,
                    res.exit_code(),
                    res.spawn_error(),
                    sig_guard.received_signal_name(),
                );
                return res.exit_code();
            }
            let _ = writeln!(stderr, "{}", format_codex_lease_error(&err));
            return 1;
        }
    };

    if let Some(fallback) = session.preferred_unavailable_fallback() {
        let notice = format_preferred_unavailable_fallback_notice(
            fallback,
            session.label().or(session.account_id()),
        );
        let _ = writeln!(stderr, "{notice}");
        let _ = stderr.flush();
    }
    if session.is_paid_credits() {
        let notice = format_paid_credits_launch_notice(session.label().or(session.account_id()));
        let _ = writeln!(stderr, "{notice}");
        let _ = stderr.flush();
    }

    if is_codex_exec_subcommand(invocation.subcommand()) {
        return run_codex_exec_with_failover(
            session,
            &CodexExecRunContext {
                codex_bin,
                codex_args,
                subcommand: invocation.subcommand(),
                misplaced_flag,
                cwd,
                env,
                passthrough_env: &passthrough_env,
                auto_fail_open,
                allow_paid_credits,
                is_output_tty: exec_output_is_tty,
                sig_guard: &sig_guard,
            },
            stderr,
        );
    }

    let (code, spawn_failed) = if let Some(sig) = sig_guard.received_signal_name() {
        (signal_to_exit_code(sig), false)
    } else {
        let owner_solo_mode = session.is_owner() == Some(true) && !session.auto_rotate();
        let catalog_proxy = if is_codex_catalog_cache_enabled(env) {
            CodexCatalogProxy::start(
                CodexCatalogProxyConfig {
                    upstream_backend_api_url: session.backend_api_url().to_string(),
                    lease_id: session.lease_id().map(str::to_string),
                    account_id: session.account_id().map(str::to_string),
                    plan_type: session.plan_type().map(str::to_string),
                    owner_solo_mode,
                    grant_token: session.grant_token().to_string(),
                    runtime_dir: Some(session.runtime_dir().to_path_buf()),
                    env: env.clone(),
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
        let mut hb = start_codex_heartbeat(&session, cwd, env, codex_bin, proxy_invalidate_hook);
        let user_cfg_text = fs::read_to_string(session.user_config_path()).unwrap_or_default();
        let root = resolve_absolute(&resolve_codex_runtime_root(env, None));
        let history = CodexHistory {
            user_home: session.user_codex_home(),
            runtime_root: &root,
            sqlite_home: resolve_codex_sqlite_home_dir(
                session.user_codex_home(),
                Some(&user_cfg_text),
                codex_args,
                cwd,
                env,
            ),
        };
        let env_pane_id = allow_herdr_session
            .then(|| {
                super::session::get_env_key(env, "HERDR_PANE_ID")
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
            })
            .flatten();
        #[cfg(unix)]
        let herdr_active = if allow_herdr_session {
            if let Some(pane) = super::herdr::Pane::from_env(env) {
                activate_stable_herdr_hooks(&session, Some(pane.id))
            } else {
                if let Some(pane_id) = env_pane_id {
                    record_codex_herdr_pane(&session, pane_id);
                }
                false
            }
        } else {
            false
        };
        #[cfg(not(unix))]
        let herdr_active = {
            if let Some(pane_id) = env_pane_id {
                record_codex_herdr_pane(&session, pane_id);
            }
            false
        };
        let home = session.runtime_dir();
        let launch_policy = resolve_codex_launch_policy(&CodexLaunchPolicyInput {
            argv: codex_args.to_vec(),
            is_owner: session.is_owner() == Some(true),
            auto_rotate: session.auto_rotate(),
            is_tty: is_interactive_tty,
            has_user_color_flag: codex_args
                .iter()
                .take_while(|a| a.as_str() != "--")
                .any(|a| a == "--color" || a.starts_with("--color=")),
            is_json_output: codex_args
                .iter()
                .take_while(|a| a.as_str() != "--")
                .any(|a| a == "--json" || a == "--experimental-json"),
            gateway_base_url: session.gateway_base_url(),
            lease_id: session.lease_id().unwrap_or_default().to_string(),
        });
        let effective_backend_api_url = catalog_proxy
            .as_ref()
            .map_or(session.backend_api_url(), |p| p.local_backend_api_url());
        let cli_flags = build_codex_gateway_cli_args(&CodexGatewayCliArgsInput {
            backend_api_url: effective_backend_api_url,
            user_codex_home: Some(session.user_codex_home()),
            runtime_codex_home: Some(home),
            empty_subshell_codex_home: None,
            user_config_text: Some(&user_cfg_text),
            native_backend_api: session.native_backend_api(),
            features_apps: launch_policy.features_apps,
            codex_args,
            cwd: Some(cwd),
            env,
        });
        let config_analytics_enabled = resolve_effective_codex_analytics_enabled(
            Some(&user_cfg_text),
            Some(session.user_codex_home()),
            codex_args,
            Some(cwd),
        );
        let analytics = resolve_codex_analytics_flag(
            codex_args,
            env.get("PDD_CODEX_ANALYTICS").map(String::as_str),
            config_analytics_enabled,
        );
        let forwarded = strip_codex_cli_env_exclude_args(codex_args);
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
            env,
            home,
            Some(session.grant_token()),
            refresh_url.as_deref(),
        );
        if !allow_herdr_session {
            super::session::remove_herdr_reporting_env(&mut child_env);
        }
        if let Some(proxy) = catalog_proxy.as_ref() {
            ensure_loopback_no_proxy(&mut child_env);
            if let Some(ca_path) = proxy.ca_cert_path() {
                child_env.insert(
                    "CODEX_CA_CERTIFICATE".to_string(),
                    ca_path.to_string_lossy().into_owned(),
                );
            }
        }
        let seat_meta = CodexSeatMeta {
            label: session.label().map(str::to_string),
            account_id: session.account_id().map(str::to_string),
            pinned: session.pinned(),
            auto_rotate: Some(session.auto_rotate()),
            is_owner: session.is_owner(),
            shared: None,
            access_type: None,
            owner_login: session.owner_login().map(str::to_string),
        };
        let seat_notice = resolve_codex_seat_notice(&CodexSeatNoticeInput {
            codex_args,
            is_interactive_tty,
            seat: Some(&seat_meta),
        });
        if seat_notice.should_print() && !launch_policy.suppress_seat_notice {
            let mut printed_notice = false;
            if let Some(notice) = seat_notice.notice() {
                let _ = writeln!(stderr, "{}", redact_secrets(notice, &[]));
                printed_notice = true;
            }
            if let Some(apps_notice) = launch_policy.apps_disabled_notice.as_deref() {
                let _ = writeln!(stderr, "{}", redact_secrets(apps_notice, &[]));
                printed_notice = true;
            }
            if printed_notice {
                let _ = stderr.flush();
            }
        }
        if herdr_active {
            child_env.insert("HERDR_PDD_WRAPPER".into(), "codex".into());
            child_env.insert(
                "HERDR_PDD_WRAPPER_PID".into(),
                std::process::id().to_string(),
            );
        }
        if allow_herdr_session {
            if let Some(id) = invocation.resume_id() {
                super::herdr_socket::report_resume(env, "codex", id);
            }
        }
        let active_runtime_dirs = vec![session.runtime_dir().to_path_buf()];
        repair_and_sweep_codex_panes(&history, &active_runtime_dirs, None, env, codex_bin);
        let res = spawn_wrapped_binary(codex_bin, &full_args, cwd, &child_env);
        normalize_writeback_under_lock(
            session.user_codex_home(),
            home,
            session.user_config_path(),
            Some(&user_cfg_text),
            env,
        );
        history.repair(&active_runtime_dirs);
        // Restore the stable hooks link only after writeback has stripped the
        // injected hook approval and history has been checked.
        if herdr_active {
            deactivate_stable_herdr_hooks(&session);
        }
        hb.stop();
        drop(catalog_proxy);
        let spawn_failed = if let Some(err) = res.spawn_error() {
            let _ = writeln!(
                stderr,
                "Failed to start \"{codex_bin}\": {}",
                redact_secrets(err, &[])
            );
            true
        } else {
            false
        };
        (res.exit_code(), spawn_failed)
    };

    if session.pinned() {
        release_pinned_codex_session(&session, cwd, env);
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
    write_misplaced_wrapper_flag_hint(
        stderr,
        "codex",
        misplaced_flag,
        code,
        spawn_failed.then_some("spawn_error"),
        sig_guard.received_signal_name(),
    );
    code
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn active(value: Value) -> Map<String, Value> {
        value.as_object().cloned().unwrap()
    }

    #[test]
    fn cooling_seat_selected_while_ready_is_not_a_pin() {
        let entry = active(json!({
            "account_id": "cool-1", "label": "cool-1",
            "state": "cooling", "auto_rotate": false
        }));
        assert_eq!(pinned_cooling_label_from_active(Some(&entry)), None);
    }

    #[test]
    fn explicit_cooling_pin_is_kept() {
        let entry = active(json!({
            "account_id": "cool-1", "label": "cool-1",
            "state": "cooling", "auto_rotate": false, "pinned_while_cooling": true
        }));
        assert_eq!(
            pinned_cooling_label_from_active(Some(&entry)),
            Some("cool-1".to_string())
        );
    }

    #[test]
    fn ready_or_rotating_or_unlabeled_entries_are_not_pins() {
        let ready = active(json!({
            "account_id": "a", "label": "a", "state": "ready",
            "auto_rotate": false, "pinned_while_cooling": true
        }));
        assert_eq!(pinned_cooling_label_from_active(Some(&ready)), None);

        let rotating = active(json!({
            "account_id": "a", "label": "a", "state": "cooling",
            "auto_rotate": true, "pinned_while_cooling": true
        }));
        assert_eq!(pinned_cooling_label_from_active(Some(&rotating)), None);

        let unlabeled = active(json!({
            "account_id": "a", "state": "cooling",
            "auto_rotate": false, "pinned_while_cooling": true
        }));
        assert_eq!(pinned_cooling_label_from_active(Some(&unlabeled)), None);
        assert_eq!(pinned_cooling_label_from_active(None), None);
    }

    #[test]
    fn malformed_or_incomplete_markers_are_never_pins() {
        for marker in [json!("true"), json!(1), json!(null), json!(false)] {
            let entry = active(json!({
                "account_id": "a", "label": "a", "state": "cooling",
                "auto_rotate": false, "pinned_while_cooling": marker
            }));
            assert_eq!(pinned_cooling_label_from_active(Some(&entry)), None);
        }
        let no_state = active(json!({
            "account_id": "a", "label": "a",
            "auto_rotate": false, "pinned_while_cooling": true
        }));
        assert_eq!(pinned_cooling_label_from_active(Some(&no_state)), None);
        let no_rotation = active(json!({
            "account_id": "a", "label": "a", "state": "cooling",
            "pinned_while_cooling": true
        }));
        assert_eq!(pinned_cooling_label_from_active(Some(&no_rotation)), None);
    }

    #[test]
    fn launch_decision_matrix() {
        let inherited_cooling = active(json!({
            "account_id": "cool-1", "label": "cool-1",
            "state": "cooling", "auto_rotate": false
        }));
        assert_eq!(
            launch_pin_label(None, Some(&inherited_cooling)),
            None,
            "a seat selected while ready and later cooled must not pin"
        );

        let deliberate_pin = active(json!({
            "account_id": "cool-1", "label": "cool-1",
            "state": "cooling", "auto_rotate": false, "pinned_while_cooling": true
        }));
        assert_eq!(
            launch_pin_label(None, Some(&deliberate_pin)),
            Some("cool-1".to_string()),
            "an explicit cooling pin stays selected"
        );

        assert_eq!(
            launch_pin_label(Some("other-2"), Some(&deliberate_pin)),
            Some("other-2".to_string())
        );
    }
}

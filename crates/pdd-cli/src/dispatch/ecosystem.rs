//! Dispatch handlers for setup, init, doctor, update, version, product, contracts,
//! issue graph, jobs, and stdio MCP.

use crate::dispatch::RunCliOptions;
use crate::parser::{OptionValue, ParsedPlan};
use pdd_accounts::cli::{run_accounts_cli, AccountsCliInput, AccountsOptionValue};
use pdd_accounts::config::claude_gateway::restore_local_claude_gateway_config;
use pdd_infra::fs_safe::read_json_object_quiet;
use pdd_infra::git::git_context;
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use pdd_product::cli::{run_product, ProductCommandInput};
use pdd_product::tracker::github_state::NativeProductPorts;
use pdd_runtime::manager::{
    refresh_managed_runtime_client, resolve_runtime_client, RefreshOutcome, ResolveOptions,
    RUNTIME_CLIENT_NO_INSTALL_ENV,
};
use pdd_runtime::{read_saved_story_evidence, run_jobs, run_mcp, SavedStoryEvidenceInput};
use pdd_setup::doctor::{run_doctor, DoctorOptions};
use pdd_setup::install::kind::python_update_command;
use pdd_setup::install::update::{check_cli_update, run_cli_update, CliUpdateOptions};
use pdd_setup::project::{init_project_with_env, preview_repository_setup, InstructionChange};
use pdd_setup::release::{
    check_release_notice, run_detailed_version_with_options, DetailedVersionPorts,
    ReleaseNoticeOptions,
};
use pdd_setup::skills::{
    complete_legacy_update_skill_handoff, find_skills, parse_abs_env_path, SyncSkillsOptions,
};
use pdd_setup::uninstall::{run_uninstall, UninstallOptions};
use pdd_setup::{
    format_retired_line, format_stale_line, run_setup_with_hooks, RunSetupOptions, SetupHooks,
};
use std::collections::BTreeMap;
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};

fn has_flag(options: &BTreeMap<String, OptionValue>, key: &str) -> bool {
    options.get(key).is_some_and(OptionValue::is_flag)
}

fn opt_str<'a>(options: &'a BTreeMap<String, OptionValue>, key: &str) -> Option<&'a str> {
    options.get(key).and_then(OptionValue::as_str)
}

pub(crate) fn current_version(package_root: Option<&Path>) -> String {
    package_root
        .and_then(|r| read_json_object_quiet(&r.join("package.json")))
        .and_then(|o| o.get("version").and_then(|v| v.as_str()).map(String::from))
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| env!("CARGO_PKG_VERSION").to_string())
}

fn resolve_home(env: &BTreeMap<String, String>) -> PathBuf {
    env.get("HOME")
        .filter(|s| !s.trim().is_empty())
        .map(PathBuf::from)
        .or_else(dirs::home_dir)
        .unwrap_or_default()
}

pub(crate) fn dispatch_version(detailed: bool, plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let version = current_version(opts.package_root);
    if detailed {
        let ports = DetailedVersionPorts {
            read_token: None,
            get_metadata: None,
        };
        let verbose = has_flag(&plan.options, "--verbose");
        let json = has_flag(&plan.options, "--json");
        let res = run_detailed_version_with_options(&version, opts.env, verbose, json, &ports);
        let _ = write_stdout_epipe_safe(&res.stdout);
        if !res.stderr.is_empty() {
            write_stderr_safe(&res.stderr);
        }
        return res.exit_code;
    }

    let _ = write_stdout_epipe_safe(&format!("{version}\n"));

    let home = resolve_home(opts.env);
    let claude_config_dir = parse_abs_env_path(opts.env, "CLAUDE_CONFIG_DIR");
    let codex_home = parse_abs_env_path(opts.env, "CODEX_HOME");
    let state_root = opts
        .env
        .get("PDD_STATE_DIR")
        .filter(|s| !s.is_empty())
        .map(PathBuf::from);
    if !home.as_os_str().is_empty() {
        let _ = complete_legacy_update_skill_handoff(&SyncSkillsOptions {
            package_root: opts.package_root,
            home: &home,
            claude_config_dir: claude_config_dir.as_deref(),
            codex_home: codex_home.as_deref(),
            state_root: state_root.as_deref(),
            env: opts.env,
            force: false,
        });
    }
    if let Ok(rows) = find_skills(
        opts.package_root,
        opts.cwd,
        &home,
        claude_config_dir.as_deref(),
        codex_home.as_deref(),
    ) {
        for row in rows {
            if let Some(ref found) = row.found {
                let has_older = row.stale.as_deref() == Some("older")
                    || row.stale_skills.iter().any(|s| s.state == "older");
                if has_older {
                    let msg = format_stale_line(
                        found,
                        row.scope.as_deref(),
                        row.stale.as_deref().unwrap_or("older"),
                        &row.stale_skills,
                        &version,
                        opts.cwd,
                        &home,
                    );
                    write_stderr_safe(&format!("{msg}\n"));
                }
            }
            if !row.retired_skills.is_empty() {
                if let Some(folder) = row.found.as_deref().or(row.root.as_deref()) {
                    let msg = format_retired_line(
                        folder,
                        row.scope.as_deref(),
                        &row.retired_skills,
                        &version,
                        opts.cwd,
                        &home,
                    );
                    write_stderr_safe(&format!("{msg}\n"));
                }
            }
        }
    }

    let update_command = python_update_command(opts.package_root, opts.env);
    let notice_opts = ReleaseNoticeOptions {
        current_version: &version,
        is_version_command: true,
        interactive: opts.stderr_is_tty,
        env: opts.env,
        state_home: None,
        now_ms: None,
        fetch_override: None,
        update_command: update_command.as_deref(),
    };
    if let Some(notice) = check_release_notice(&notice_opts) {
        let trimmed = notice.trim();
        if !trimmed.is_empty() {
            write_stderr_safe(&format!("{trimmed}\n"));
        }
    }
    0
}

pub(crate) fn dispatch_setup(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let interactive = opts.stdin_is_tty && opts.stdout_is_tty;
    let yes = has_flag(&plan.options, "--yes");
    let update = has_flag(&plan.options, "--update");
    let skip_repo = has_flag(&plan.options, "--skip-repo");
    let setup_opts = RunSetupOptions {
        package_root: opts.package_root,
        current_bin: opts.current_bin,
        cwd: opts.cwd,
        env: opts.env,
        yes,
        update,
        interactive,
        skills_dir: opt_str(&plan.options, "--skills-dir"),
        skip_host_warnings: false,
    };

    let exe_fallback = std::env::current_exe().ok();
    let effective_bin = opts.current_bin.or(exe_fallback.as_deref());

    let mut cloud_access_hook = |stdin: &mut io::StdinLock<'_>, stdout: &mut io::StdoutLock<'_>| {
        super::request_access::offer_from_setup_io(opts, interactive, yes, stdin, stdout);
    };

    let mut stage_rc_hook = |node_supported: bool, stdout: &mut io::StdoutLock<'_>| -> bool {
        let resolve_opts = ResolveOptions {
            env: opts.env,
            cwd: opts.cwd,
            package_root: opts.package_root,
            current_exe: effective_bin,
            allow_first_run_install: false,
        };
        if let Ok(resolved) = resolve_runtime_client(&resolve_opts) {
            let _ = writeln!(
                stdout,
                "  ✓ Runtime client ready (@promptdriven/runtime-client@{} [{}]).",
                resolved.version,
                resolved.source.as_str()
            );
            return true;
        }
        let no_install = opts
            .env
            .get(RUNTIME_CLIENT_NO_INSTALL_ENV)
            .is_some_and(|v| v == "1" || v.eq_ignore_ascii_case("true"));
        if no_install {
            return true;
        }
        if !node_supported {
            let _ = writeln!(
                stdout,
                "  • Runtime client will be staged automatically once Node.js >= 22.16.0 is installed."
            );
            return false;
        }
        match refresh_managed_runtime_client(opts.env, opts.package_root, effective_bin, None) {
            RefreshOutcome::Updated { version, .. } => {
                let _ = writeln!(
                    stdout,
                    "  ✓ Pre-staged @promptdriven/runtime-client@{version} (managed)."
                );
                true
            }
            RefreshOutcome::SkippedLockBusy { .. } => {
                let _ = writeln!(
                    stdout,
                    "  • Runtime client staging already in progress in another process."
                );
                true
            }
            RefreshOutcome::Failed { reason, .. } => {
                let _ = writeln!(
                    stdout,
                    "  ⚠ Could not pre-stage @promptdriven/runtime-client ({reason}). Retry with `pdd setup` or `pdd update`."
                );
                false
            }
        }
    };

    let mut accounts_hook = |gh_connected: bool,
                             detected_agents: &[&str],
                             stdin: &mut io::StdinLock<'_>,
                             stdout: &mut io::StdoutLock<'_>| {
        if !interactive || yes || !gh_connected {
            let _ = writeln!(
                    stdout,
                    "  • Hook up PDD Cloud accounts anytime with `pdd accounts add --provider <claude|codex|agy>` or `pdd accounts accept <CODE>`."
                );
            return;
        }
        let _ = write!(
                stdout,
                "  Connect or view PDD Cloud accounts now? [a=add / c=accept share / l=list / Enter=skip] "
            );
        let _ = stdout.flush();
        let mut reply = String::new();
        let Ok(n) = stdin.read_line(&mut reply) else {
            return;
        };
        if n == 0 {
            return;
        }
        let choice = reply.trim().to_ascii_lowercase();
        match choice.as_str() {
            "" | "s" | "skip" | "n" | "no" => {
                let _ = writeln!(
                        stdout,
                        "  • Skipped. Connect accounts anytime with `pdd accounts add --provider <claude|codex|agy>` or `pdd accounts accept <CODE>`."
                    );
            }
            "l" | "list" => {
                let res = run_accounts_cli(&AccountsCliInput {
                    command_id: "accounts.list",
                    operands: &[],
                    options: &BTreeMap::new(),
                    cwd: opts.cwd,
                    env: opts.env,
                    stdin_is_tty: opts.stdin_is_tty,
                    stdout_is_tty: opts.stdout_is_tty,
                    stdin_text: None,
                });
                let msg = res.message().trim_end_matches('\n');
                if !msg.is_empty() {
                    let _ = writeln!(stdout, "{msg}");
                }
            }
            "a" | "add" => {
                let default_provider = detected_agents
                    .iter()
                    .copied()
                    .find(|a| matches!(*a, "claude" | "codex" | "agy"))
                    .unwrap_or("claude");
                let _ = write!(
                    stdout,
                    "  Provider to add [claude/codex/agy] ({default_provider}): "
                );
                let _ = stdout.flush();
                let mut p_reply = String::new();
                if stdin.read_line(&mut p_reply).ok().unwrap_or(0) == 0 {
                    return;
                }
                let provider = {
                    let t = p_reply.trim().to_ascii_lowercase();
                    if t.is_empty() {
                        default_provider.to_string()
                    } else {
                        t
                    }
                };
                if !matches!(provider.as_str(), "claude" | "codex" | "agy") {
                    let _ = writeln!(
                        stdout,
                        "  • Skipped. Run `pdd accounts add --provider <claude|codex|agy>` anytime."
                    );
                    return;
                }
                let mut add_opts = BTreeMap::new();
                add_opts.insert(
                    "--provider".to_string(),
                    AccountsOptionValue::Text(provider),
                );
                let res = run_accounts_cli(&AccountsCliInput {
                    command_id: "accounts.add",
                    operands: &[],
                    options: &add_opts,
                    cwd: opts.cwd,
                    env: opts.env,
                    stdin_is_tty: opts.stdin_is_tty,
                    stdout_is_tty: opts.stdout_is_tty,
                    stdin_text: None,
                });
                let msg = res.message().trim_end_matches('\n');
                if !msg.is_empty() {
                    let _ = writeln!(stdout, "{msg}");
                }
            }
            "c" | "accept" => {
                let _ = write!(stdout, "  Enter share code: ");
                let _ = stdout.flush();
                let mut code_reply = String::new();
                if stdin.read_line(&mut code_reply).ok().unwrap_or(0) == 0 {
                    return;
                }
                let share_code = code_reply.trim().to_string();
                if share_code.is_empty() {
                    let _ = writeln!(
                        stdout,
                        "  • Skipped. Run `pdd accounts accept <CODE>` anytime."
                    );
                    return;
                }
                let res = run_accounts_cli(&AccountsCliInput {
                    command_id: "accounts.accept",
                    operands: &[share_code],
                    options: &BTreeMap::new(),
                    cwd: opts.cwd,
                    env: opts.env,
                    stdin_is_tty: opts.stdin_is_tty,
                    stdout_is_tty: opts.stdout_is_tty,
                    stdin_text: None,
                });
                let msg = res.message().trim_end_matches('\n');
                if !msg.is_empty() {
                    let _ = writeln!(stdout, "{msg}");
                }
            }
            _ => {
                let _ = writeln!(
                    stdout,
                    "  • Skipped. Connect accounts anytime with `pdd accounts`."
                );
            }
        }
    };

    let want_repo_offer = interactive
        && !update
        && !skip_repo
        && !opts.env.get("CI").is_some_and(|value| !value.is_empty());
    let mut repo_hook = |stdin: &mut io::StdinLock<'_>, stdout: &mut io::StdoutLock<'_>| {
        offer_repository_setup(opts, stdin, stdout)
    };

    let hooks = SetupHooks {
        check_cloud_access: Some(&mut cloud_access_hook),
        stage_runtime_client: Some(&mut stage_rc_hook),
        setup_accounts: Some(&mut accounts_hook),
        offer_repo_setup: want_repo_offer.then_some(&mut repo_hook as &mut _),
    };

    let stdin = io::stdin().lock();
    let mut stdout = io::stdout().lock();
    let mut stderr = io::stderr().lock();
    run_setup_with_hooks(&setup_opts, hooks, stdin, &mut stdout, &mut stderr)
}

pub(crate) fn dispatch_uninstall(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let uninstall_opts = UninstallOptions {
        env: opts.env,
        yes: has_flag(&plan.options, "--yes"),
        dry_run: has_flag(&plan.options, "--dry-run"),
        interactive: opts.stdin_is_tty && opts.stdout_is_tty,
    };
    let mut restore_claude = || -> Result<(), String> {
        restore_local_claude_gateway_config(opts.env, None, true)
            .map(|_| ())
            .map_err(|e| e.to_string())
    };
    let stdin = io::stdin().lock();
    let mut stdout = io::stdout().lock();
    let mut stderr = io::stderr().lock();
    run_uninstall(
        &uninstall_opts,
        Some(&mut restore_claude),
        stdin,
        &mut stdout,
        &mut stderr,
    )
}

fn offer_repository_setup(
    opts: &RunCliOptions<'_>,
    stdin: &mut impl BufRead,
    stdout: &mut impl Write,
) -> Result<(), String> {
    let Some(preview) = preview_repository_setup(opts.cwd, opts.env)? else {
        return Ok(());
    };
    let mut changes = preview.changes().peekable();
    if changes.peek().is_none() {
        return Ok(());
    }
    let output_error = |err| format!("cannot show repository setup preview: {err}");
    writeln!(stdout, "Repository setup in {}:", preview.root().display()).map_err(output_error)?;
    for (change, path) in changes {
        let label = match change {
            InstructionChange::Create => "Create",
            InstructionChange::Update => "Update",
        };
        writeln!(stdout, "  {label} {}", path.display()).map_err(output_error)?;
    }
    write!(stdout, "Apply repository setup? [Y/n] ").map_err(output_error)?;
    stdout.flush().map_err(output_error)?;

    let mut reply = String::new();
    let read = stdin
        .read_line(&mut reply)
        .map_err(|err| format!("cannot read repository setup confirmation: {err}"))?;
    if read != 0 && matches!(reply.trim().to_ascii_lowercase().as_str(), "" | "y" | "yes") {
        let root = preview.root().to_path_buf();
        let applied = preview.apply(opts.cwd, opts.env)?;
        for path in applied.updated_files {
            let shown = path.strip_prefix(&root).unwrap_or(&path).display();
            writeln!(stdout, "Wrote the PDD block in {shown}.")
                .map_err(|err| format!("cannot report repository setup result: {err}"))?;
        }
    }
    Ok(())
}

fn format_init_rel(file_path: &Path, base_dir: &Path, home: &Path) -> String {
    let real_base = std::fs::canonicalize(base_dir).unwrap_or_else(|_| base_dir.to_path_buf());
    let real_file = std::fs::canonicalize(file_path).unwrap_or_else(|_| file_path.to_path_buf());
    if let Ok(rel) = real_file.strip_prefix(&real_base) {
        let s = rel.to_string_lossy().replace('\\', "/");
        if !s.is_empty() && !s.starts_with("..") {
            return s;
        }
    }
    if let Ok(rel) = file_path.strip_prefix(base_dir) {
        let s = rel.to_string_lossy().replace('\\', "/");
        if !s.is_empty() && !s.starts_with("..") {
            return s;
        }
    }
    pdd_infra::path::display_path(&file_path.to_string_lossy(), Some(&home.to_string_lossy()))
}

pub(crate) fn dispatch_init(opts: &RunCliOptions<'_>) -> i32 {
    let home = resolve_home(opts.env);
    match init_project_with_env(opts.cwd, opts.env) {
        Ok(res) => {
            let files = if !res.files.is_empty() {
                &res.files
            } else {
                std::slice::from_ref(&res.file)
            };
            let target_list = if res.changed && !res.updated_files.is_empty() {
                &res.updated_files
            } else {
                files
            };
            let shown = target_list
                .iter()
                .map(|f| format_init_rel(f, &res.root, &home))
                .collect::<Vec<_>>()
                .join(", ");
            let msg = if res.changed {
                format!("Wrote the PDD block in {shown}.\n")
            } else {
                let verb = if target_list.len() == 1 {
                    "has"
                } else {
                    "have"
                };
                format!("{shown} already {verb} this PDD block. No change.\n")
            };
            let _ = write_stdout_epipe_safe(&msg);
            if !res.in_git {
                let _ = write_stdout_epipe_safe(
                    "Note: this folder is not a Git repository. Run `git init` before using other pdd commands.\n",
                );
            }
            let mut details = Vec::new();
            if let Some(ref lang) = res.language {
                details.push(lang.clone());
            }
            if let Some(ref tc) = res.test_command {
                details.push(format!("test: {tc}"));
            }
            if !details.is_empty() {
                let _ = write_stdout_epipe_safe(&format!(
                    "Detected project: {}.\n",
                    details.join(" · ")
                ));
            }
            let _ = write_stdout_epipe_safe(
                "Next: type /pdd (Claude Code, Antigravity, or Gemini) or $pdd (Codex), or run `pdd status`.\n",
            );
            0
        }
        Err(msg) => {
            write_stderr_safe(&format!("pdd init: {msg}\n"));
            1
        }
    }
}

pub(crate) fn dispatch_doctor(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let home = resolve_home(opts.env);
    let doc_opts = DoctorOptions {
        package_root: opts.package_root,
        current_bin: opts.current_bin,
        cwd: opts.cwd,
        env: opts.env,
        home: (!home.as_os_str().is_empty()).then_some(home.as_path()),
        json: has_flag(&plan.options, "--json"),
        check_login_shells: true,
        probe_timeout_ms: None,
        node_version: None,
        system_roots: None,
        login_shells: None,
        uid_override: None,
        spawn_override: None,
    };
    let mut stdout = io::stdout().lock();
    run_doctor(&doc_opts, &mut stdout).exit_code
}

/// The one-line answer for `pdd update --main`: main has no prebuilt package, so build it.
const UPDATE_MAIN_HINT: &str = "pdd update --main is no longer available. To run the latest main, build it with Rust: cargo install --locked --git https://github.com/promptdriven/pdd pdd-cli pdd-accounts";

pub(crate) fn dispatch_update(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    if has_flag(&plan.options, "--main") {
        write_stderr_safe(&format!("{UPDATE_MAIN_HINT}\n"));
        return 2;
    }
    let home = resolve_home(opts.env);
    let exe_fallback = std::env::current_exe().ok();
    let effective_bin = opts.current_bin.or(exe_fallback.as_deref());
    let fallback_root = effective_bin.and_then(|p| p.parent()).unwrap_or(opts.cwd);
    let pkg_root = opts.package_root.unwrap_or(fallback_root);
    let up_opts = CliUpdateOptions {
        env: opts.env,
        package_root: pkg_root,
        current_bin: effective_bin,
        home: (!home.as_os_str().is_empty()).then_some(home.as_path()),
        cwd: opts.cwd,
        state_home: None,
        uid_override: None,
        fetch_override: None,
        spawn_override: None,
        skip_host_warnings: false,
        skip_delegated_setup: false,
    };
    let mut stdout = io::stdout().lock();
    let mut stderr = io::stderr().lock();
    if has_flag(&plan.options, "--check") {
        check_cli_update(&up_opts, &mut stdout, &mut stderr).exit_code
    } else {
        let code = run_cli_update(&up_opts, &mut stdout, &mut stderr).exit_code;
        if opts
            .env
            .get("PDD_RUNTIME_CLIENT_NO_INSTALL")
            .map(String::as_str)
            != Some("1")
        {
            match refresh_managed_runtime_client(opts.env, opts.package_root, effective_bin, None) {
                RefreshOutcome::Updated { version, .. } => {
                    let _ = writeln!(
                        stdout,
                        "Runtime client: @promptdriven/runtime-client@{version} (managed)"
                    );
                }
                RefreshOutcome::SkippedLockBusy { active } => {
                    if let Some(a) = active {
                        let _ = writeln!(
                            stderr,
                            "Note: runtime client refresh already in progress; keeping @promptdriven/runtime-client@{} ({}).",
                            a.version,
                            a.source.as_str()
                        );
                    }
                }
                RefreshOutcome::Failed { reason, active } => {
                    if let Some(a) = active {
                        let _ = writeln!(
                            stderr,
                            "Note: could not refresh @promptdriven/runtime-client ({reason}); keeping @{} ({}).",
                            a.version,
                            a.source.as_str()
                        );
                    } else {
                        let _ = writeln!(
                            stderr,
                            "Note: could not refresh @promptdriven/runtime-client ({reason})."
                        );
                    }
                }
            }
        }
        code
    }
}

pub(crate) fn dispatch_product(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let Some(ctx) = git_context(opts.cwd) else {
        write_stderr_safe("The product command failed. Reason: No product repository was found.\n");
        return 1;
    };
    let subcmd = plan.local.strip_prefix("product-").unwrap_or("status");
    let input = ProductCommandInput {
        command: subcmd,
        run: plan.operands.first().map(String::as_str),
        no_run: has_flag(&plan.options, "--no-run"),
        agent: opt_str(&plan.options, "--agent").unwrap_or("codex"),
        through: opt_str(&plan.options, "--through"),
        base: opt_str(&plan.options, "--base"),
        json: has_flag(&plan.options, "--json"),
        cwd: &ctx.toplevel,
    };
    let ports = NativeProductPorts::new(opts.env.clone()).with_saved_evidence_reader(Box::new(
        |root, comparison_root, env| {
            let reply = read_saved_story_evidence(
                &SavedStoryEvidenceInput {
                    root,
                    comparison_root,
                    any_root: false,
                    limit: None,
                },
                env,
            );
            Ok(
                pdd_product::tracker::github_state::SavedStoryEvidenceReply {
                    stories: reply
                        .stories
                        .into_iter()
                        .map(
                            |row| pdd_product::tracker::github_state::SavedStoryEvidenceRow {
                                story: row.story,
                                pass: row.pass,
                                current: row.current,
                                remote: false,
                                result: row.result,
                                at: row.at,
                            },
                        )
                        .collect(),
                    warnings: reply.warnings,
                },
            )
        },
    ));
    let res = run_product(&input, &ports);
    let msg = res.message.trim_end_matches('\n');
    if res.exit_code == 0 {
        let _ = write_stdout_epipe_safe(&format!("{msg}\n"));
    } else {
        write_stderr_safe(&format!("{msg}\n"));
    }
    res.exit_code
}

pub(crate) fn dispatch_jobs(opts: &RunCliOptions<'_>) -> i32 {
    run_jobs(opts.env)
}

pub(crate) fn dispatch_mcp(opts: &RunCliOptions<'_>) -> i32 {
    if opts.stdin_is_tty && opts.stdout_is_tty {
        write_stderr_safe(
            "pdd mcp speaks JSON-RPC over stdio for coding agents (Claude Code, Codex, Gemini, Antigravity).
",
        );
        write_stderr_safe(
            "Run `pdd setup` to register it automatically. (Not meant for interactive terminals.)
",
        );
        return 2;
    }
    run_mcp(opts.cwd, opts.env)
}

pub(crate) fn dispatch_accounts(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let mut mapped_opts = BTreeMap::new();
    for (k, v) in &plan.options {
        let converted = match v {
            OptionValue::Flag => AccountsOptionValue::Flag(true),
            OptionValue::Text(s) => AccountsOptionValue::Text(s.clone()),
            OptionValue::List(items) => AccountsOptionValue::Text(items.join(",")),
        };
        mapped_opts.insert(k.clone(), converted);
    }
    let res = run_accounts_cli(&AccountsCliInput {
        command_id: &plan.command_id,
        operands: &plan.operands,
        options: &mapped_opts,
        cwd: opts.cwd,
        env: opts.env,
        stdin_is_tty: opts.stdin_is_tty,
        stdout_is_tty: opts.stdout_is_tty,
        stdin_text: None,
    });
    let msg = res.message().trim_end_matches('\n');
    if !msg.is_empty() {
        if res.exit_code() == 0 {
            let _ = write_stdout_epipe_safe(&format!("{msg}\n"));
        } else {
            write_stderr_safe(&format!("{msg}\n"));
        }
    }
    res.exit_code()
}

// Prompt: prompts/cli/interpreter-version.prompt.md

//! Dispatch handlers for setup, init, doctor, update, version, contracts,
//! issue graph, jobs, and stdio MCP.

use crate::dispatch::RunCliOptions;
use crate::parser::{OptionValue, ParsedPlan};
use pdd_accounts::cli::share::fetch_saved_accounts_list;
use pdd_accounts::cli::{run_accounts_cli, AccountsCliInput, AccountsOptionValue};
use pdd_accounts::cloud::state::{
    read_cloud_accounts_state, write_cloud_accounts_state, StateUpdate,
};
use pdd_accounts::config::claude_gateway::{
    has_local_claude_gateway_config, restore_local_claude_gateway_config,
};
use pdd_infra::fs_safe::read_json_object_quiet;
use pdd_infra::project_ignore::{IgnoreUpgrade, CUSTOM_PROJECT_IGNORE_WARNING};
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use pdd_runtime::manager::{
    refresh_managed_runtime_client, resolve_runtime_client, update_managed_runtime_client,
    RefreshOutcome, ResolveOptions, RUNTIME_CLIENT_NO_INSTALL_ENV,
};
use pdd_runtime::run_jobs;
use pdd_setup::doctor::{run_doctor, DoctorOptions};
use pdd_setup::install::kind::python_update_command;
use pdd_setup::install::tool::{run_install_tool_with_stdin, InstallToolOptions};
use pdd_setup::install::update::{preview_cli_update, run_cli_update, CliUpdateOptions};
use pdd_setup::project::{
    init_project_with_env, inspect_global_pdd_blocks, preview_repository_setup,
    InspectedBlockStatus, InstructionChange,
};
use pdd_setup::release::{
    check_release_notice, run_detailed_version_with_options, DetailedVersionPorts,
    ReleaseNoticeOptions,
};
use pdd_setup::skills::{
    complete_legacy_update_skill_handoff, find_skills, parse_abs_env_path, SyncSkillsOptions,
};
use pdd_setup::uninstall::{run_uninstall_with_skills_dirs, UninstallOptions};
use pdd_setup::{
    format_retired_line, format_stale_line, parse_agent_option, run_setup_with_cloud_status,
    RunSetupOptions, SetupHooks,
};
use serde_json::Value;
use std::collections::BTreeMap;
use std::io::{self, BufRead, Read, Write};
use std::path::{Path, PathBuf};

/// `BufRead` adapter over `io::stdin()` that acquires and drops `io::stdin().lock()`
/// per read instead of holding the global non-reentrant `StdinLock` across setup hooks.
/// This prevents self-deadlocks when Step 5 `accounts_hook` calls `accounts.add` on
/// the same thread and `enroll_upload` locks `io::stdin()`.
struct LineLockingStdin {
    buf: Vec<u8>,
    pos: usize,
}

impl LineLockingStdin {
    fn new() -> Self {
        Self {
            buf: Vec::new(),
            pos: 0,
        }
    }
}

impl Read for LineLockingStdin {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        let avail = self.fill_buf()?;
        let n = avail.len().min(out.len());
        out[..n].copy_from_slice(&avail[..n]);
        self.consume(n);
        Ok(n)
    }
}

impl BufRead for LineLockingStdin {
    fn fill_buf(&mut self) -> io::Result<&[u8]> {
        if self.pos >= self.buf.len() {
            self.buf.clear();
            self.pos = 0;
            let mut guard = io::stdin().lock();
            guard.read_until(b'\n', &mut self.buf)?;
        }
        Ok(&self.buf[self.pos..])
    }

    fn consume(&mut self, amt: usize) {
        self.pos = (self.pos + amt).min(self.buf.len());
    }

    fn read_line(&mut self, out: &mut String) -> io::Result<usize> {
        if self.pos < self.buf.len() {
            let mut tmp = Vec::new();
            let n = self.read_until(b'\n', &mut tmp)?;
            let text = String::from_utf8(tmp)
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
            out.push_str(&text);
            return Ok(n);
        }
        let mut guard = io::stdin().lock();
        guard.read_line(out)
    }
}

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

fn provider_display_name(provider: &str) -> &'static str {
    match provider {
        "codex" => "Codex",
        "claude" => "Claude Code",
        "agy" => "Antigravity",
        _ => "Cloud",
    }
}

fn ensure_provider_auto_rotate_on(provider: &str, env: &BTreeMap<String, String>) {
    let saved = read_cloud_accounts_state(env);
    let mut next_active = saved.active().clone();
    let Some(entry) = next_active.get_mut(provider).and_then(Value::as_object_mut) else {
        return;
    };
    if entry.get("auto_rotate").and_then(Value::as_bool) == Some(false) {
        entry.insert("auto_rotate".to_string(), Value::Bool(true));
        let _ = write_cloud_accounts_state(
            &StateUpdate {
                enrolled: saved.enrolled(),
                providers: saved.providers().to_vec(),
                active: next_active,
                cooling: saved.cooling().clone(),
                reauth: Some(saved.reauth().clone()),
                managed_claude_token_hashes: Some(saved.managed_claude_token_hashes().to_vec()),
            },
            env,
            None,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn run_setup_accounts_step<R, WOut>(
    interactive: bool,
    yes: bool,
    is_ci: bool,
    installed_providers: &[&str],
    stdin: &mut R,
    stdout: &mut WOut,
    mut count_for_provider: impl FnMut(&str) -> usize,
    mut add_for_provider: impl FnMut(&str) -> String,
    mut accept_share: impl FnMut(&str) -> String,
    mut ensure_auto_rotate: impl FnMut(&str),
) -> Vec<String>
where
    R: BufRead,
    WOut: Write,
{
    let providers: Vec<&str> = ["codex", "claude", "agy"]
        .into_iter()
        .filter(|p| installed_providers.contains(p))
        .collect();
    if providers.is_empty() {
        return Vec::new();
    }
    if !interactive || yes || is_ci {
        let mut without_account = Vec::new();
        for provider in &providers {
            let label = provider_display_name(provider);
            let count = count_for_provider(provider);
            if count > 0 {
                ensure_auto_rotate(provider);
                let _ = writeln!(
                    stdout,
                    "  ✓ {label}: {count} account(s) connected (auto-rotate: on)"
                );
            } else {
                without_account.push((*provider).to_string());
                let _ = writeln!(
                    stdout,
                    "  • {label}: connect an account anytime with `pdd accounts add --provider {provider}` or `pdd accounts accept <CODE>`."
                );
            }
        }
        return without_account;
    }

    // Providers that have an account, or where the person just added or accepted one.
    let mut handled: Vec<&str> = Vec::new();
    for provider in &providers {
        let label = provider_display_name(provider);
        let count = count_for_provider(provider);
        if count > 0 {
            handled.push(provider);
            ensure_auto_rotate(provider);
            let _ = writeln!(
                stdout,
                "  ✓ {label}: {count} account(s) connected (auto-rotate: on)"
            );
            let _ = write!(stdout, "  Add another {label} account? [y/N] ");
            let _ = stdout.flush();
            let mut reply = String::new();
            let wants_add = stdin.read_line(&mut reply).ok().is_some_and(|n| {
                n > 0 && matches!(reply.trim().to_ascii_lowercase().as_str(), "y" | "yes")
            });
            if wants_add {
                let msg = add_for_provider(provider);
                let trimmed = msg.trim_end_matches('\n');
                if !trimmed.is_empty() {
                    let _ = writeln!(stdout, "{trimmed}");
                }
                ensure_auto_rotate(provider);
            }
            continue;
        }

        let _ = writeln!(stdout, "  {label} PDD Cloud accounts:");
        let _ = writeln!(stdout, "    1) Add my {label} account now");
        let _ = writeln!(stdout, "    2) Accept a team share code");
        let _ = writeln!(stdout, "    3) Skip for now");
        let _ = write!(stdout, "  Choose [1-3]: ");
        let _ = stdout.flush();
        let mut reply = String::new();
        let Ok(n) = stdin.read_line(&mut reply) else {
            break;
        };
        if n == 0 {
            break;
        }
        match reply.trim().to_ascii_lowercase().as_str() {
            "1" | "add" => {
                handled.push(provider);
                let msg = add_for_provider(provider);
                let trimmed = msg.trim_end_matches('\n');
                if !trimmed.is_empty() {
                    let _ = writeln!(stdout, "{trimmed}");
                }
                ensure_auto_rotate(provider);
            }
            "2" | "accept" => {
                let _ = write!(stdout, "  Enter share code: ");
                let _ = stdout.flush();
                let mut code_reply = String::new();
                if stdin.read_line(&mut code_reply).ok().unwrap_or(0) == 0 {
                    break;
                }
                let share_code = code_reply.trim().to_string();
                if share_code.is_empty() {
                    let _ = writeln!(stdout, "  • Skipped {label} accounts for now.");
                    continue;
                }
                handled.push(provider);
                let msg = accept_share(&share_code);
                let trimmed = msg.trim_end_matches('\n');
                if !trimmed.is_empty() {
                    let _ = writeln!(stdout, "{trimmed}");
                }
                ensure_auto_rotate(provider);
            }
            _ => {
                let _ = writeln!(stdout, "  • Skipped {label} accounts for now.");
            }
        }
    }
    providers
        .into_iter()
        .filter(|p| !handled.contains(p))
        .map(str::to_string)
        .collect()
}

pub(crate) fn dispatch_setup(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let agent_values: Vec<String> = match plan.options.get("--agent") {
        Some(OptionValue::List(items)) => items.clone(),
        Some(OptionValue::Text(text)) => vec![text.clone()],
        _ => Vec::new(),
    };
    let agents = match parse_agent_option(&agent_values) {
        Ok(agents) => agents,
        Err(message) => {
            write_stderr_safe(&format!("{message}\n"));
            return 2;
        }
    };
    let interactive = opts.stdin_is_tty && opts.stdout_is_tty;
    let yes = has_flag(&plan.options, "--yes");
    let update = has_flag(&plan.options, "--update");
    let skip_repo = has_flag(&plan.options, "--skip-repo");
    let is_ci = opts
        .env
        .get("CI")
        .is_some_and(|value| !value.trim().is_empty());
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
        agents: &agents,
        prompt_space: has_flag(&plan.options, "--prompt-space"),
    };

    let exe_fallback = std::env::current_exe().ok();
    let effective_bin = opts.current_bin.or(exe_fallback.as_deref());

    let mut cloud_access_hook = |stdin: &mut LineLockingStdin, stdout: &mut io::Stdout| {
        super::request_access::offer_from_setup_io(opts, interactive && !is_ci, yes, stdin, stdout)
    };

    let mut stage_rc_hook = |node_supported: bool, stdout: &mut io::Stdout| -> bool {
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

    let mut accounts_hook = |cloud_access_active: bool,
                             installed_providers: &[&str],
                             stdin: &mut LineLockingStdin,
                             stdout: &mut io::Stdout|
     -> Vec<String> {
        if !cloud_access_active {
            return installed_providers
                .iter()
                .map(|p| (*p).to_string())
                .collect();
        }
        let listed = fetch_saved_accounts_list(opts.cwd, opts.env).ok();
        let local_state = read_cloud_accounts_state(opts.env);
        let count_for_provider = |provider: &str| -> usize {
            if let Some(ref l) = listed {
                l.accounts()
                    .iter()
                    .filter(|a| {
                        a.get("revoked").and_then(Value::as_bool) != Some(true)
                            && a.get("provider").and_then(Value::as_str) == Some(provider)
                    })
                    .count()
            } else if local_state.active_for(provider).is_some()
                || local_state.providers().iter().any(|p| p == provider)
            {
                1
            } else {
                0
            }
        };
        let add_for_provider = |provider: &str| -> String {
            let mut add_opts = BTreeMap::new();
            add_opts.insert(
                "--provider".to_string(),
                AccountsOptionValue::Text(provider.to_string()),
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
            res.message().to_string()
        };
        let accept_share = |share_code: &str| -> String {
            let res = run_accounts_cli(&AccountsCliInput {
                command_id: "accounts.accept",
                operands: &[share_code.to_string()],
                options: &BTreeMap::new(),
                cwd: opts.cwd,
                env: opts.env,
                stdin_is_tty: opts.stdin_is_tty,
                stdout_is_tty: opts.stdout_is_tty,
                stdin_text: None,
            });
            res.message().to_string()
        };
        run_setup_accounts_step(
            interactive,
            yes,
            is_ci,
            installed_providers,
            stdin,
            stdout,
            count_for_provider,
            add_for_provider,
            accept_share,
            |provider| ensure_provider_auto_rotate_on(provider, opts.env),
        )
    };

    let want_repo_offer = interactive && !update && !skip_repo && !is_ci;
    let mut repo_hook = |stdin: &mut LineLockingStdin, stdout: &mut io::Stdout| {
        offer_repository_setup(opts, stdin, stdout)
    };

    let hooks = SetupHooks {
        check_cloud_access: None,
        stage_runtime_client: Some(&mut stage_rc_hook),
        setup_accounts: Some(&mut accounts_hook),
        offer_repo_setup: want_repo_offer.then_some(&mut repo_hook as &mut _),
        run_command: None,
        privilege: None,
    };

    let stdin = LineLockingStdin::new();
    let mut stdout = io::stdout();
    let mut stderr = io::stderr();
    run_setup_with_cloud_status(
        &setup_opts,
        hooks,
        Some(&mut cloud_access_hook),
        stdin,
        &mut stdout,
        &mut stderr,
    )
}

pub(crate) fn dispatch_uninstall(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let uninstall_opts = UninstallOptions {
        env: opts.env,
        yes: has_flag(&plan.options, "--yes"),
        dry_run: has_flag(&plan.options, "--dry-run"),
        interactive: opts.stdin_is_tty && opts.stdout_is_tty,
        verbose: has_flag(&plan.options, "--verbose"),
    };
    let extra_skills_dirs: Vec<PathBuf> = opt_str(&plan.options, "--skills-dir")
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(|raw| {
            let p = PathBuf::from(raw);
            if p.is_absolute() {
                p
            } else {
                opts.cwd.join(p)
            }
        })
        .into_iter()
        .collect();
    let has_claude_gateway = has_local_claude_gateway_config(opts.env);
    let mut restore_claude = || -> Result<(), String> {
        restore_local_claude_gateway_config(opts.env, None, true)
            .map(|_| ())
            .map_err(|e| e.to_string())
    };
    let stdin = LineLockingStdin::new();
    let mut stdout = io::stdout();
    let mut stderr = io::stderr();
    run_uninstall_with_skills_dirs(
        &uninstall_opts,
        &extra_skills_dirs,
        has_claude_gateway.then_some(&mut restore_claude as &mut _),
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
            let msg = if !res.updated_files.is_empty() {
                format!("Wrote the PDD block in {shown}.\n")
            } else {
                let verb = if target_list.len() == 1 {
                    "has"
                } else {
                    "have"
                };
                if res.changed {
                    format!("{shown} already {verb} this PDD block.\n")
                } else {
                    format!("{shown} already {verb} this PDD block. No change.\n")
                }
            };
            let _ = write_stdout_epipe_safe(&msg);
            if res.gitattributes_changed {
                let _ = write_stdout_epipe_safe(
                    "Updated .gitattributes with generated prompt-card rules.\n",
                );
            }
            match res.project_ignore {
                IgnoreUpgrade::Updated => {
                    let _ = write_stdout_epipe_safe(
                        "Updated .pdd/.gitignore with generated project rules.\n",
                    );
                }
                IgnoreUpgrade::Custom => {
                    write_stderr_safe(&format!("{CUSTOM_PROJECT_IGNORE_WARNING}\n"));
                }
                IgnoreUpgrade::Unchanged => {}
            }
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
                "Next: type /pdd (Claude Code or Antigravity) or $pdd (Codex), or run `pdd status`, `pdd draw`, or `pdd .`.\n",
            );
            let home_str = home.to_string_lossy();
            for item in inspect_global_pdd_blocks(&home, opts.env) {
                let shown = pdd_infra::path::display_path(
                    &item.path.to_string_lossy(),
                    (!home_str.is_empty()).then_some(home_str.as_ref()),
                );
                match item.status {
                    InspectedBlockStatus::Stale => {
                        let detail = if item.deprecated_refs.is_empty() {
                            "does not match current PDD instructions".to_string()
                        } else {
                            format!("references retired: {}", item.deprecated_refs.join(", "))
                        };
                        write_stderr_safe(&format!(
                            "Warning: stale PDD instruction block in {shown} ({detail}). Run `pdd setup` to refresh.\n"
                        ));
                    }
                    InspectedBlockStatus::Malformed => {
                        write_stderr_safe(&format!(
                            "Warning: malformed PDD instruction markers in {shown}. Repair the markers and run `pdd setup`.\n"
                        ));
                    }
                    InspectedBlockStatus::Ok => {}
                }
            }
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
        hosts_override_path: None,
        cloud_probe_override: None,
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
    let json = has_flag(&plan.options, "--json");
    if json || has_flag(&plan.options, "--dry-run") {
        preview_cli_update(&up_opts, json, &mut stdout, &mut stderr)
    } else {
        let code = run_cli_update(&up_opts, &mut stdout, &mut stderr).exit_code;
        if opts
            .env
            .get(RUNTIME_CLIENT_NO_INSTALL_ENV)
            .map(String::as_str)
            != Some("1")
        {
            match update_managed_runtime_client(
                opts.env,
                opts.cwd,
                opts.package_root,
                effective_bin,
            ) {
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

pub(crate) fn dispatch_install(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let home = resolve_home(opts.env);
    let install_opts = InstallToolOptions {
        tool: plan.operands.first().map(String::as_str),
        dry_run: has_flag(&plan.options, "--dry-run"),
        json: has_flag(&plan.options, "--json"),
        yes: has_flag(&plan.options, "--yes"),
        interactive: opts.stdin_is_tty && opts.stdout_is_tty,
        cwd: opts.cwd,
        env: opts.env,
        home: (!home.as_os_str().is_empty()).then_some(home.as_path()),
        platform_override: None,
        spawn_override: None,
    };
    let mut stdin = LineLockingStdin::new();
    let mut stdout = io::stdout();
    let mut stderr = io::stderr();
    run_install_tool_with_stdin(&install_opts, &mut stdin, &mut stdout, &mut stderr).exit_code
}

pub(crate) fn dispatch_jobs(opts: &RunCliOptions<'_>) -> i32 {
    run_jobs(opts.env)
}

pub(crate) fn dispatch_mcp(opts: &RunCliOptions<'_>) -> i32 {
    if opts.stdin_is_tty && opts.stdout_is_tty {
        write_stderr_safe(
            "pdd mcp speaks JSON-RPC over stdio for coding agents (Claude Code, Codex, Antigravity).
",
        );
        write_stderr_safe(
            "Run `pdd setup` to register it automatically. (Not meant for interactive terminals.)
",
        );
        return 2;
    }
    let version = current_version(opts.package_root);
    crate::mcp_mux::run_mcp_multiplexer(opts, &version)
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
        if res.goes_to_stdout() {
            let _ = write_stdout_epipe_safe(&format!("{msg}\n"));
        } else {
            write_stderr_safe(&format!("{msg}\n"));
        }
    }
    res.exit_code()
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::mpsc;
    use std::time::Duration;

    /// P0-1 regression: Step 5 `setup_accounts` hook calls `accounts.add` on the
    /// same thread, which locks `io::stdin()` via `ask_prompt_raw`. Because
    /// `dispatch_setup` passes `LineLockingStdin` and unlocked `io::stdout()` /
    /// `io::stderr()`, re-acquiring `io::stdin().lock()` and `io::stdout().lock()`
    /// inside Step 5 must never self-deadlock.
    #[test]
    fn setup_step5_accounts_hook_can_reacquire_stdin_lock_without_deadlocking() {
        let (tx, rx) = mpsc::channel();
        std::thread::spawn(move || {
            let tmp = tempfile::tempdir().expect("tempdir");
            let home = tmp.path().join("home");
            let proj = tmp.path().join("proj");
            let empty_bin = tmp.path().join("bin");
            std::fs::create_dir_all(&home).unwrap();
            std::fs::create_dir_all(&proj).unwrap();
            std::fs::create_dir_all(&empty_bin).unwrap();

            let fake_codex = empty_bin.join("codex");
            #[cfg(unix)]
            crate::test_executable::write_executable(&fake_codex, "#!/bin/sh\nexit 0\n", 0o755);
            #[cfg(not(unix))]
            std::fs::write(&fake_codex, "#!/bin/sh\nexit 0\n").unwrap();

            let mut env = BTreeMap::new();
            env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
            env.insert("PATH".to_string(), empty_bin.to_string_lossy().into_owned());
            env.insert("GH_TOKEN".to_string(), "gho_test_token".to_string());
            env.insert("PDD_NO_UPDATE_CHECK".to_string(), "1".to_string());
            env.insert("PDD_RUNTIME_CLIENT_NO_INSTALL".to_string(), "1".to_string());

            let setup_opts = RunSetupOptions {
                package_root: None,
                current_bin: None,
                cwd: &proj,
                env: &env,
                yes: true,
                update: false,
                interactive: false,
                skills_dir: None,
                skip_host_warnings: true,
                agents: &[],
                prompt_space: false,
            };

            let mut hook_called = false;
            let mut accounts_hook = |_cloud_active: bool,
                                     _detected: &[&str],
                                     _stdin: &mut LineLockingStdin,
                                     _stdout: &mut io::Stdout| {
                hook_called = true;
                // Re-acquire the exact global locks taken by `enroll_upload::ask_prompt_raw`
                // on the same thread while `run_setup_with_cloud_status` owns `LineLockingStdin`.
                let stdin_guard = io::stdin().lock();
                let stdout_guard = io::stdout().lock();
                let stderr_guard = io::stderr().lock();
                drop(stderr_guard);
                drop(stdout_guard);
                drop(stdin_guard);
                Vec::new()
            };
            let mut approved_hook = |_stdin: &mut LineLockingStdin, _stdout: &mut io::Stdout| {
                pdd_setup::CloudAccessStatus::Approved
            };
            let hooks = SetupHooks {
                check_cloud_access: None,
                stage_runtime_client: None,
                setup_accounts: Some(&mut accounts_hook),
                offer_repo_setup: None,
                run_command: None,
                privilege: None,
            };

            let stdin = LineLockingStdin::new();
            let mut stdout = io::stdout();
            let mut stderr = io::stderr();
            let code = run_setup_with_cloud_status(
                &setup_opts,
                hooks,
                Some(&mut approved_hook),
                stdin,
                &mut stdout,
                &mut stderr,
            );
            let _ = tx.send((code, hook_called));
        });

        let (code, hook_called) = rx
            .recv_timeout(Duration::from_secs(10))
            .expect("Step 4 setup_accounts hook deadlocked re-acquiring io::stdin().lock()");
        assert_eq!(code, 0);
        assert!(hook_called, "Step 4 setup_accounts hook must be invoked");
    }

    #[test]
    fn step4_accounts_prompts_strictly_installed_providers_and_enables_auto_rotate() {
        let mut out = Vec::new();
        let mut added = Vec::new();
        let mut accepted = Vec::new();
        let mut rotated = Vec::new();
        // Installed: codex (2 existing accounts -> answer 'n' to add another), claude (0 -> choose 2 + code), agy NOT installed.
        let mut stdin = std::io::Cursor::new(b"n\n2\nTEAM-123\n".to_vec());
        let without_account = run_setup_accounts_step(
            true,
            false,
            false,
            &["codex", "claude"],
            &mut stdin,
            &mut out,
            |p| if p == "codex" { 2 } else { 0 },
            |p| {
                added.push(p.to_string());
                format!("Added {p}")
            },
            |code| {
                accepted.push(code.to_string());
                format!("Accepted {code}")
            },
            |p| rotated.push(p.to_string()),
        );
        let text = String::from_utf8_lossy(&out);
        assert!(
            text.contains("✓ Codex: 2 account(s) connected (auto-rotate: on)"),
            "{text}"
        );
        assert!(text.contains("Add another Codex account? [y/N]"), "{text}");
        assert!(text.contains("1) Add my Claude Code account now"), "{text}");
        assert!(text.contains("2) Accept a team share code"), "{text}");
        assert!(text.contains("3) Skip for now"), "{text}");
        assert!(
            !text.contains("Antigravity"),
            "uninstalled provider must never be prompted: {text}"
        );
        assert!(added.is_empty());
        assert_eq!(accepted, vec!["TEAM-123"]);
        // Codex has accounts and Claude just accepted a share code: nothing is left.
        assert!(without_account.is_empty(), "{without_account:?}");
        assert_eq!(rotated, vec!["codex", "claude"]);
    }
}

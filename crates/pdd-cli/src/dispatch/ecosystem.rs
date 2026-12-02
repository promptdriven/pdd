//! Dispatch handlers for setup, init, doctor, upgrade, version, product, contracts,
//! issue graph, jobs, and stdio MCP.

use crate::dispatch::RunCliOptions;
use crate::parser::{OptionValue, ParsedPlan};
use pdd_accounts::cli::{run_accounts_cli, AccountsCliInput, AccountsOptionValue};
use pdd_graph::cli::{run_issue_graph, NativeGraphCliPorts, RunGraphInput};
use pdd_infra::fs_safe::read_json_object_quiet;
use pdd_infra::git::git_context;
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use pdd_product::cli::{run_product, ProductCommandInput};
use pdd_product::contracts::run_contracts;
use pdd_product::tracker::github_state::NativeProductPorts;
use pdd_runtime::{run_jobs, run_mcp};
use pdd_setup::doctor::{run_doctor, DoctorOptions};
use pdd_setup::install::upgrade::{check_cli_upgrade, run_cli_upgrade, CliUpgradeOptions};
use pdd_setup::project::init_project;
use pdd_setup::release::{
    check_release_notice, run_detailed_version, DetailedVersionPorts, ReleaseNoticeOptions,
};
use pdd_setup::skills::find_skills;
use pdd_setup::{format_retired_line, format_stale_line, run_setup, RunSetupOptions};
use std::collections::BTreeMap;
use std::io::{self, BufReader};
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

pub(crate) fn dispatch_version(detailed: bool, opts: &RunCliOptions<'_>) -> i32 {
    let version = current_version(opts.package_root);
    if detailed {
        let ports = DetailedVersionPorts {
            read_token: None,
            get_metadata: None,
        };
        let res = run_detailed_version(&version, opts.env, &ports);
        let _ = write_stdout_epipe_safe(&res.stdout);
        if !res.stderr.is_empty() {
            write_stderr_safe(&res.stderr);
        }
        return res.exit_code;
    }

    let _ = write_stdout_epipe_safe(&format!("{version}\n"));

    let home = resolve_home(opts.env);
    let claude_config_dir = opts
        .env
        .get("CLAUDE_CONFIG_DIR")
        .filter(|s| !s.is_empty())
        .map(PathBuf::from);
    let codex_home = opts
        .env
        .get("CODEX_HOME")
        .filter(|s| !s.is_empty())
        .map(PathBuf::from);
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

    let notice_opts = ReleaseNoticeOptions {
        current_version: &version,
        is_version_command: true,
        interactive: opts.stderr_is_tty,
        env: opts.env,
        state_home: None,
        now_ms: None,
        fetch_override: None,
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
    let setup_opts = RunSetupOptions {
        package_root: opts.package_root,
        current_bin: opts.current_bin,
        cwd: opts.cwd,
        env: opts.env,
        yes: has_flag(&plan.options, "--yes"),
        upgrade: has_flag(&plan.options, "--upgrade"),
        interactive: opts.stdin_is_tty && opts.stdout_is_tty,
        skills_dir: opt_str(&plan.options, "--skills-dir"),
        skip_host_warnings: false,
    };
    let stdin = io::stdin();
    let mut stdout = io::stdout().lock();
    let mut stderr = io::stderr().lock();
    run_setup(
        &setup_opts,
        BufReader::new(stdin.lock()),
        &mut stdout,
        &mut stderr,
    )
}

pub(crate) fn dispatch_init(opts: &RunCliOptions<'_>) -> i32 {
    match init_project(opts.cwd) {
        Ok(res) => {
            let msg = if res.changed {
                format!("Wrote the PDD block in {}.\n", res.file.display())
            } else {
                format!(
                    "{} already has this PDD block. No change.\n",
                    res.file.display()
                )
            };
            let _ = write_stdout_epipe_safe(&msg);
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
                "Next: invoke /pdd (or $pdd) in your coding agent, or run `pdd status`.\n",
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

pub(crate) fn dispatch_upgrade(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let home = resolve_home(opts.env);
    let exe_fallback = std::env::current_exe().ok();
    let effective_bin = opts.current_bin.or(exe_fallback.as_deref());
    let fallback_root = effective_bin.and_then(|p| p.parent()).unwrap_or(opts.cwd);
    let pkg_root = opts.package_root.unwrap_or(fallback_root);
    let up_opts = CliUpgradeOptions {
        env: opts.env,
        main: has_flag(&plan.options, "--main"),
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
        check_cli_upgrade(&up_opts, &mut stdout, &mut stderr).exit_code
    } else {
        run_cli_upgrade(&up_opts, &mut stdout, &mut stderr).exit_code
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
            let reply = pdd_runtime::client::saved_evidence::read_saved_story_evidence(
                &pdd_runtime::client::saved_evidence::SavedStoryEvidenceInput {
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

pub(crate) fn dispatch_contracts(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let sync = plan.local == "contracts-sync";
    let write = has_flag(&plan.options, "--write");
    let root = git_context(opts.cwd)
        .map(|c| c.toplevel)
        .unwrap_or_else(|| opts.cwd.to_path_buf());
    let mut stdout = io::stdout().lock();
    let mut stderr = io::stderr().lock();
    run_contracts(&root, sync, write, &mut stdout, &mut stderr)
}

pub(crate) fn dispatch_graph(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let input = RunGraphInput {
        cwd: opts.cwd,
        repository: opt_str(&plan.options, "--repo"),
        issue: opt_str(&plan.options, "--issue"),
        open: has_flag(&plan.options, "--open"),
    };
    let ports = NativeGraphCliPorts::new(opts.env.clone());
    let res = run_issue_graph(&input, &ports);
    if res.exit_code == 0 {
        let _ = write_stdout_epipe_safe(&res.message);
    } else {
        write_stderr_safe(&res.message);
    }
    res.exit_code
}

pub(crate) fn dispatch_jobs(opts: &RunCliOptions<'_>) -> i32 {
    run_jobs(opts.env)
}

pub(crate) fn dispatch_mcp(opts: &RunCliOptions<'_>) -> i32 {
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

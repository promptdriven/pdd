// Prompt: prompts/cli/pdd-cli.prompt.md

//! CLI dispatch bridge connecting `pdd test`, `pdd prove`, `pdd .`,
//! `pdd connect`, `pdd auto-approve`, `pdd approvals`, and `--agent-sandbox`
//! to the native live-local controller.

use super::access::{run_approvals, run_auto_approve, run_connect};
use super::agent_sandbox::run_sandboxed_agent;
use super::manifest::load_command_manifest;
use super::mutations::run_mutation_check_cli;
use super::prompt_bridge::PromptSpaceBridgeConfig;
use super::runner::{
    evaluate_prior_live_state_with_hashes, execute_live_local, LiveLocalRunRequest,
    LiveLocalRunResult, LiveLocalTrigger,
};
use crate::catalog::NAME_TEST;
use crate::parser::{OptionValue, ParsedPlan};
use pdd_core::discovery::discover_project;
use pdd_core::live_local::{
    detect_repo_trust, load_repo_live_local_declarations, parse_live_local_declarations,
    LiveLocalDeclarations, NeedSpec, PriorLiveState, RepoTrust, LIVE_LOCAL_HINT,
};
use pdd_infra::git::{git_exec, git_root, merge_base, resolve_commit, resolve_default_base_ref};
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use pdd_prove::{LiveLocalProveHook, LiveLocalProveOutcome};
use pdd_runtime::LiveLocalOptions;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

const LIVE_LOCAL_INCOMPATIBLE_TEST_FLAGS: &[&str] = &[
    "--target",
    "--ports",
    "--blind-build",
    "--builds",
    "--agent",
    "--resume",
    "--read",
    "--retry",
    "--retry-unresolved",
    "--reconcile",
    "--reconcile-stale",
    "--files",
    "--explain-bindings",
    "--screen",
    "--drawing",
    "--look",
    "--full-page",
    "--affected",
    "--journeys",
    "--lf",
    "--cache-clear",
    "--request",
    "--step",
];

const LIVE_LOCAL_INCOMPATIBLE_TRY_FLAGS: &[&str] = &[
    "--product",
    "--parts",
    "--journey",
    "--stop",
    "--save-last",
    "--no-wait",
    "--cli",
    "--shell",
    "--serve",
    "--allow-origins",
    "--trust-proxy",
    "--serve-token",
    "--serve-header",
    "--data",
    "--show-data",
    "--quiet",
    "-q",
];

fn has_flag(options: &BTreeMap<String, OptionValue>, key: &str) -> bool {
    options.get(key).is_some_and(OptionValue::is_flag)
}

fn opt_str<'a>(options: &'a BTreeMap<String, OptionValue>, key: &str) -> Option<&'a str> {
    options.get(key).and_then(OptionValue::as_str)
}

fn opt_list(options: &BTreeMap<String, OptionValue>, key: &str) -> Vec<String> {
    match options.get(key) {
        Some(OptionValue::List(items)) => items.clone(),
        Some(OptionValue::Text(item)) => vec![item.clone()],
        _ => Vec::new(),
    }
}

fn is_standalone_program_target(word: &str) -> bool {
    word.to_ascii_lowercase().ends_with(".prompt.md")
}

/// Resolve a `--command-manifest` path relative to `cwd` when not absolute.
pub fn resolve_manifest_path(cwd: &Path, raw: &str) -> PathBuf {
    let p = Path::new(raw);
    if p.is_absolute() {
        p.to_path_buf()
    } else {
        cwd.join(p)
    }
}

const EXPLICIT_LOCAL_PROOF_FLAGS: &[&str] = &[
    "--command-manifest",
    "--allow-live-writes",
    "--dangerously-skip-permissions",
    "--real",
    "--sandbox",
    "--agent-sandbox",
];

fn has_explicit_local_proof_flags(options: &BTreeMap<String, OptionValue>) -> bool {
    EXPLICIT_LOCAL_PROOF_FLAGS
        .iter()
        .any(|f| options.contains_key(*f))
}

fn decl_requires_local_execution(decl: &LiveLocalDeclarations) -> bool {
    !decl.is_valid() || decl.has_live_clauses() || !decl.needs().is_empty()
}

/// Validate `--mock`, default real local execution, optional `--command-manifest`,
/// `--allow-live-writes`, `--unsafe-no-sandbox`, `--dangerously-skip-permissions`,
/// `--real`, `--sandbox`, and `--agent-sandbox` before dispatch.
pub fn validate_live_local_plan(
    plan: &ParsedPlan,
    cwd: &Path,
    is_check: bool,
) -> Result<LiveLocalOptions, i32> {
    let mock = has_flag(&plan.options, "--mock");
    let manifest = opt_str(&plan.options, "--command-manifest").map(String::from);
    let allow_live_writes = has_flag(&plan.options, "--allow-live-writes");
    let unsafe_no_sandbox = has_flag(&plan.options, "--unsafe-no-sandbox");
    let has_explicit_local = has_explicit_local_proof_flags(&plan.options);

    if unsafe_no_sandbox {
        write_stderr_safe(
            "--unsafe-no-sandbox is forbidden; local proof requires verified sandbox isolation.\n",
        );
        return Err(2);
    }

    if mock {
        if has_explicit_local {
            let help_cmd = if is_check {
                format!("pdd {NAME_TEST} --help")
            } else {
                "pdd . --help".to_string()
            };
            write_stderr_safe(&format!(
                "--mock cannot be combined with local proof options (--sandbox, --real, --command-manifest, --allow-live-writes, --dangerously-skip-permissions, --agent-sandbox). Run {help_cmd}.\n"
            ));
            return Err(2);
        }
        return Ok(LiveLocalOptions::default());
    }

    let incompatible = if is_check {
        LIVE_LOCAL_INCOMPATIBLE_TEST_FLAGS
    } else {
        LIVE_LOCAL_INCOMPATIBLE_TRY_FLAGS
    };
    let has_incompatible = incompatible.iter().any(|f| plan.options.contains_key(*f))
        || (is_check
            && (plan.options.contains_key("--jit")
                || plan.options.contains_key("--scenario-only")));

    let repo_root = git_root(cwd).unwrap_or_else(|| cwd.to_path_buf());
    let enabled = if has_explicit_local {
        true
    } else if has_incompatible
        || (!is_check
            && plan
                .operands
                .iter()
                .any(|w| is_standalone_program_target(w)))
    {
        false
    } else {
        let decl = load_repo_live_local_declarations(&repo_root);
        decl_requires_local_execution(&decl)
    };

    if !enabled {
        return Ok(LiveLocalOptions::default());
    }

    if let Some(mode) = opt_str(&plan.options, "--sandbox") {
        if mode != "os" && mode != "vm" {
            write_stderr_safe("Invalid --sandbox value; expected os or vm.\n");
            return Err(2);
        }
    }

    if let Some(ref m) = manifest {
        if m.trim().is_empty() {
            write_stderr_safe("live-local-manifest-invalid: --command-manifest cannot be blank.\n");
            return Err(2);
        }
    }
    if has_incompatible {
        if is_check {
            write_stderr_safe(&format!(
                "This option combination is unavailable with local proof. Run pdd {NAME_TEST} --help.\n"
            ));
        } else {
            write_stderr_safe(
                "This option combination is unavailable with local proof. Live Prompt Interpreter sessions must stay in the foreground.\n",
            );
        }
        return Err(2);
    }
    if !is_check {
        let standalone_arg = plan
            .operands
            .iter()
            .any(|w| is_standalone_program_target(w));
        let solo_no_stories = has_explicit_local
            && plan.operands.is_empty()
            && git_root(cwd).is_some_and(|r| {
                discover_project(&r, false).is_ok_and(|proj| proj.tests().is_empty())
            });
        if standalone_arg || solo_no_stories {
            write_stderr_safe(
                "Local proof applies to Story runs, not standalone .prompt.md targets.\n",
            );
            return Err(2);
        }
    }
    if let Some(ref mpath) = manifest {
        let resolved = resolve_manifest_path(cwd, mpath);
        if let Err(err) = load_command_manifest(&resolved) {
            write_stderr_safe(&format!("{err}\n"));
            return Err(2);
        }
    }
    Ok(LiveLocalOptions {
        enabled: true,
        command_manifest: manifest,
        allow_live_writes,
    })
}

/// Validate local-proof and `--mock` flags on `pdd prove` BEFORE running ordinary prove phases
/// (even when the repository has no live-local clauses!).
pub fn validate_prove_live_local_flags(
    plan: &ParsedPlan,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<(), i32> {
    if has_flag(&plan.options, "--unsafe-no-sandbox") {
        write_stderr_safe(
            "--unsafe-no-sandbox is forbidden; local proof requires verified sandbox isolation.\n",
        );
        return Err(2);
    }
    if has_flag(&plan.options, "--mock") {
        let has_conflicting = has_explicit_local_proof_flags(&plan.options)
            || has_flag(&plan.options, "--check-mutations")
            || plan.command_id == "prove.contrast"
            || plan.options.contains_key("--test")
            || plan.options.contains_key("--expect");
        if has_conflicting {
            write_stderr_safe(
                "--mock cannot be combined with local proof options (--sandbox, --real, --dangerously-skip-permissions, --agent-sandbox, --check-mutations) or contrast mode. Run pdd prove --help.\n",
            );
            return Err(2);
        }
        return Ok(());
    }
    if let Some(mode) = opt_str(&plan.options, "--sandbox") {
        if mode != "os" && mode != "vm" {
            write_stderr_safe("Invalid --sandbox value; expected os or vm.\n");
            return Err(2);
        }
        if mode == "os" && detect_repo_trust(env) == RepoTrust::Untrusted {
            write_stderr_safe("Untrusted repos require VM isolation; --sandbox os is forbidden.\n");
            return Err(2);
        }
    }
    let real_needs = opt_list(&plan.options, "--real");
    if !real_needs.is_empty() {
        let repo_root = git_root(cwd).unwrap_or_else(|| cwd.to_path_buf());
        let trust_base = !has_flag(&plan.options, "--trust-worktree");
        let decl = if trust_base {
            let base_ref = opt_str(&plan.options, "--base")
                .map(String::from)
                .or_else(|| resolve_default_base_ref(&repo_root));
            let head_sha = resolve_commit(&repo_root, "HEAD");
            let base_commit = base_ref
                .as_deref()
                .and_then(|r| resolve_commit(&repo_root, r));
            let base_sha = match (head_sha.as_deref(), base_commit.as_deref()) {
                (Some(h), Some(b)) => merge_base(&repo_root, h, b),
                _ => base_commit,
            };
            match base_sha {
                Some(sha) => {
                    let show = git_exec(&repo_root, &["show", &format!("{sha}:pdd.json")]);
                    if show.ok() {
                        parse_live_local_declarations(&show.stdout_utf8())
                    } else {
                        LiveLocalDeclarations::default()
                    }
                }
                None => {
                    // Defer to pdd-prove base-unavailable handling rather than trusting worktree pdd.json.
                    return Ok(());
                }
            }
        } else {
            load_repo_live_local_declarations(&repo_root)
        };
        if !decl.is_valid() {
            for err in decl.errors() {
                write_stderr_safe(&format!("{}\n", err.message()));
            }
            return Err(2);
        }
        for id in &real_needs {
            match decl.needs().get(id) {
                Some(NeedSpec::Real { .. } | NeedSpec::Unknown { .. }) => {}
                _ => {
                    write_stderr_safe(&format!("--real {id} must name a declared real need.\n"));
                    return Err(2);
                }
            }
        }
    }
    Ok(())
}

/// Emit JSON or plain-text coverage output for a live-local CLI invocation.
pub fn emit_live_local_cli_output(res: &LiveLocalRunResult, json: bool) {
    if res.exit_code == 2 || (res.interactive_try && !json && res.exit_code == 0) {
        return;
    }
    if json {
        let envelope = serde_json::json!({
            "exit_code": res.exit_code,
            "live_local": res.report,
        });
        let _ = write_stdout_epipe_safe(&format!("{envelope}\n"));
    } else {
        let _ = write_stdout_epipe_safe(&res.report.format_plain());
    }
}

/// Returns true when a parsed plan activates real local sandboxed execution
/// (via explicit local-proof flags or `pdd.json` `needs` / `Live-local` clauses,
/// when `--mock` is not set and no incompatible mode flag is present).
pub fn plan_selects_local_proof(plan: &ParsedPlan, cwd: &Path, is_check: bool) -> bool {
    if has_flag(&plan.options, "--mock") {
        return false;
    }
    if has_explicit_local_proof_flags(&plan.options) {
        return true;
    }
    let incompatible = if is_check {
        LIVE_LOCAL_INCOMPATIBLE_TEST_FLAGS
    } else {
        LIVE_LOCAL_INCOMPATIBLE_TRY_FLAGS
    };
    let has_incompatible = incompatible.iter().any(|f| plan.options.contains_key(*f))
        || (is_check
            && (plan.options.contains_key("--jit")
                || plan.options.contains_key("--scenario-only")));
    if has_incompatible
        || (!is_check
            && plan
                .operands
                .iter()
                .any(|w| is_standalone_program_target(w)))
    {
        return false;
    }
    let repo_root = git_root(cwd).unwrap_or_else(|| cwd.to_path_buf());
    let decl = load_repo_live_local_declarations(&repo_root);
    decl_requires_local_execution(&decl)
}

/// Run `pdd test` or `pdd <STORY|.>` through the native controller.
pub fn run_live_local_cli_invocation(
    plan: &ParsedPlan,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    live_local: &LiveLocalOptions,
    timeout_ms: Option<u64>,
) -> i32 {
    run_live_local_cli_invocation_with_prompt_bridge(plan, cwd, env, live_local, timeout_ms, None)
}

/// Run `pdd test` or `pdd <STORY|.>` through the native controller,
/// optionally bridging Prompt Space Stories to the Hosted Prompt Interpreter inside the sandbox.
pub fn run_live_local_cli_invocation_with_prompt_bridge(
    plan: &ParsedPlan,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    live_local: &LiveLocalOptions,
    timeout_ms: Option<u64>,
    prompt_space_bridge: Option<PromptSpaceBridgeConfig<'_>>,
) -> i32 {
    let repo_root = git_root(cwd).unwrap_or_else(|| cwd.to_path_buf());
    let manifest_path = live_local
        .command_manifest
        .as_deref()
        .map(|m| resolve_manifest_path(cwd, m));
    let json = has_flag(&plan.options, "--json");
    let real_needs = opt_list(&plan.options, "--real");
    let sandbox_mode = opt_str(&plan.options, "--sandbox");
    let res = execute_live_local(&LiveLocalRunRequest {
        repo_root: &repo_root,
        trigger: LiveLocalTrigger::ExplicitTest,
        command_manifest: manifest_path.as_deref(),
        allow_live_writes: live_local.allow_live_writes,
        unsafe_no_sandbox: has_flag(&plan.options, "--unsafe-no-sandbox"),
        skip_prompts: false,
        dangerously_skip_permissions: has_flag(&plan.options, "--dangerously-skip-permissions"),
        real_needs: &real_needs,
        sandbox_mode,
        agent_sandbox: has_flag(&plan.options, "--agent-sandbox"),
        json,
        git_ref_override: None,
        simulated_evidence: Vec::new(),
        env,
        timeout_ms,
        prompt_space_bridge,
    });
    emit_live_local_cli_output(&res, json);
    res.exit_code
}

/// Print `Run pdd test for local proof.` after a passing `--mock` `pdd test` when
/// declared live-local clauses have missing or stale proof receipts (including offline hash drift).
pub fn maybe_emit_stage1_live_hint(cwd: &Path, env: &BTreeMap<String, String>) {
    if let Some(root) = git_root(cwd) {
        let decl = load_repo_live_local_declarations(&root);
        if decl.is_declared() && decl.is_valid() && decl.has_live_clauses() {
            let (prior, stale) = evaluate_prior_live_state_with_hashes(&root, &decl, env);
            if prior != PriorLiveState::Current {
                if !stale.is_empty() {
                    let _ = write_stdout_epipe_safe(&format!(
                        "Stale proof hashes: {}\n",
                        stale.join(", ")
                    ));
                }
                let _ = write_stdout_epipe_safe(&format!("{LIVE_LOCAL_HINT}\n"));
            }
        }
    }
}

/// Build the `pdd prove` live-local execution hook carrying CLI flags (`--dangerously-skip-permissions`,
/// `--real`, `--sandbox`, `--agent-sandbox`, `--unsafe-no-sandbox`).
pub fn build_prove_live_local_hook_for_plan(plan: &ParsedPlan) -> LiveLocalProveHook {
    let dangerously_skip_permissions = has_flag(&plan.options, "--dangerously-skip-permissions");
    let real_needs = opt_list(&plan.options, "--real");
    let sandbox_mode = opt_str(&plan.options, "--sandbox").map(String::from);
    let agent_sandbox = has_flag(&plan.options, "--agent-sandbox");
    let unsafe_no_sandbox = has_flag(&plan.options, "--unsafe-no-sandbox");

    LiveLocalProveHook::new(move |repo_root, git_ref, env| {
        let res = execute_live_local(&LiveLocalRunRequest {
            repo_root,
            trigger: LiveLocalTrigger::AutoProve,
            command_manifest: None,
            allow_live_writes: false,
            unsafe_no_sandbox,
            skip_prompts: true,
            dangerously_skip_permissions,
            real_needs: &real_needs,
            sandbox_mode: sandbox_mode.as_deref(),
            agent_sandbox,
            json: true,
            git_ref_override: git_ref,
            simulated_evidence: Vec::new(),
            env,
            timeout_ms: None,
            prompt_space_bridge: None,
        });
        LiveLocalProveOutcome {
            exit_code: res.exit_code,
            report: res.report,
        }
    })
}

/// Run `pdd prove --check-mutations` when requested on a `prove` plan.
/// Returns `Some(exit_code)` if `--check-mutations` handled the command, else `None`.
pub fn maybe_run_prove_mutation_check(
    plan: &ParsedPlan,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Option<i32> {
    if !has_flag(&plan.options, "--check-mutations") {
        return None;
    }
    let repo_root = git_root(cwd).unwrap_or_else(|| cwd.to_path_buf());
    let trust_base = !has_flag(&plan.options, "--trust-worktree");
    let base_ref = opt_str(&plan.options, "--base");
    let sandbox_mode = opt_str(&plan.options, "--sandbox");
    let json = has_flag(&plan.options, "--json");
    Some(run_mutation_check_cli(
        &repo_root,
        trust_base,
        base_ref,
        sandbox_mode,
        json,
        env,
    ))
}

/// Dispatch `pdd connect`, `pdd auto-approve`, and `pdd approvals`.
pub fn dispatch_live_local_access(
    plan: &ParsedPlan,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> i32 {
    match plan.local.as_str() {
        "live-local-connect" => run_connect(&plan.operands, &plan.options, cwd, env),
        "live-local-auto-approve" => run_auto_approve(&plan.operands, &plan.options, cwd, env),
        "live-local-approvals" => run_approvals(&plan.options, cwd, env),
        _ => 2,
    }
}

/// Dispatch `pdd codex|claude|agy --agent-sandbox ...` inside PDD's throwaway sandbox.
pub fn dispatch_sandboxed_agent_tool(
    plan: &ParsedPlan,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> i32 {
    let sandbox_mode = opt_str(&plan.options, "--sandbox");
    let account = opt_str(&plan.options, "--account");
    let unsafe_no_sandbox = has_flag(&plan.options, "--unsafe-no-sandbox");
    run_sandboxed_agent(
        &plan.command_id,
        &plan.operands,
        sandbox_mode,
        account,
        unsafe_no_sandbox,
        cwd,
        env,
    )
}

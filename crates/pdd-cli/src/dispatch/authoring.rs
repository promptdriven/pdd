// Prompt: prompts/cli/pdd-cli.prompt.md

//! Dispatch handlers for core authoring, lint, prove, test, and direct prompt execution commands.

use super::affected_test::{
    collect_changed_files, collect_changed_files_from_base, explicit_affected_anchor,
    is_unborn_head, plan_code_affected_scope, refuse_missing_index, select_tests_affected_by_paths,
};
use super::ai_lint::dispatch_adaptive_ai_lint;
use super::check_options::{
    build_lint_remote_check_options, build_test_check_options, has_flag, opt_minutes_to_secs,
    opt_str, opt_u64,
};
use crate::catalog::{NAME_LINT, NAME_TEST};
use crate::dispatch::RunCliOptions;
use crate::live_local::cli_bridge::{
    build_prove_live_local_hook_for_plan, build_selected_simulated_report,
    emit_selected_stage1_live_hint, has_explicit_prove_local_proof_flags,
    maybe_run_prove_mutation_check, merge_live_local_into_json_stdout,
    run_live_local_cli_invocation_with_prompt_bridge, should_fallback_auto_try_to_mocked,
    validate_live_local_plan, validate_prove_live_local_flags,
};
use crate::live_local::prompt_bridge::{
    PromptBridgeRunOutput, PromptSpaceBridgeConfig, PromptSpaceLiveKind,
};
use crate::parser::{OptionValue, ParsedPlan};
use pdd_core::discovery::scenario_cmds::normalize_selection_words;
use pdd_core::discovery::{
    discover_project, discover_project_with_runtime_policy, select_tests, AffectedCiMode,
};
use pdd_core::ownership::run_owner;
use pdd_core::runtime_scope::{
    ensure_no_allowlisted_symlinks, load_runtime_include, load_runtime_upload_policy,
    validate_runtime_include_paths, RuntimeScopeError,
};
use pdd_core::status::{run_status_with_options, StatusRequest};
use pdd_core::verification_records::{
    plan_stale_stories_with_options, StaleCheckScope, StaleSelectionPlan,
};
use pdd_draw::{draw_paths_in, CardStatus, DrawOptions, Theme};
use pdd_infra::git::{git_root, merge_base, resolve_default_base_ref, sparse_scope_note};
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use pdd_lint::runner::{run_local_lint_with_opts, LocalLintOptions, LocalLintRequest};
use pdd_lint::ui::screen_compare::{format_screen_comparison, run_screen_compare_with_options};
use pdd_lint::vector_export::{run_vector_export, VectorExportRequest, DEFAULT_EXPORT_MAX_STEPS};
use pdd_prove::{run_prove_with_options, ProveOptions, ProveRequest};
use pdd_runtime::{
    is_valid_uuid, plan_headless_call, run_blind_build, run_call, run_check, run_check_ext,
    run_check_ext_captured, run_compiled_test_with_options, run_compiled_test_with_verbose,
    run_request_mode, run_target_both, run_try_ext, BlindBuildOptions, CallRequest, CheckOptions,
    CheckOptionsExt, CodeTestOptions, HeadlessCallPlanRequest, LiveLocalOptions, ServeOptions,
    TargetBothOptions, TryOptions, TryOptionsExt, LF_CACHE_RESET_UNSUPPORTED,
    RETRY_UNRESOLVED_UNSUPPORTED, STEP_MODE_UNSUPPORTED, STEP_TARGET_REQUIRED,
};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, Read};
use std::path::Path;

const LINT_FORBIDDEN_TEST_FLAGS: &[&str] = &[
    "--mock",
    "--command-manifest",
    "--allow-live-writes",
    "--unsafe-no-sandbox",
    "--dangerously-skip-permissions",
    "--real",
    "--sandbox",
    "--agent-sandbox",
    "--affected",
    "--stale",
    "--journeys",
    "--lf",
    "--cache-clear",
    "--fresh",
    "--read",
    "--retry",
    "--retry-unresolved",
    "--reconcile",
    "--reconcile-stale",
    "--batch-timeout",
    "--explain-bindings",
    "--files",
    "--screen",
    "--drawing",
    "--look",
    "--full-page",
    "--target",
    "--ports",
    "--blind-build",
    "--builds",
    "--resume",
    "--max-total-calls",
    "--no-restart-replacement",
    "--single-request",
    "--request",
    "--step",
];

/// Build `TryOptions` for direct `pdd <PROMPT.md|STORY|.>` execution.
pub fn build_try_options(plan: &ParsedPlan) -> TryOptions {
    let serve = opt_str(&plan.options, "--serve")
        .and_then(|s| s.parse::<u16>().ok())
        .or_else(|| has_flag(&plan.options, "--serve").then_some(0));

    TryOptions {
        tab: opt_str(&plan.options, "--tab").map(String::from),
        new_session: has_flag(&plan.options, "--new"),
        fresh: has_flag(&plan.options, "--fresh"),
        cli: has_flag(&plan.options, "--cli"),
        shell: has_flag(&plan.options, "--shell"),
        serve,
        page: has_flag(&plan.options, "--page"),
        stop: has_flag(&plan.options, "--stop"),
        save_last: has_flag(&plan.options, "--save-last"),
        product: has_flag(&plan.options, "--product"),
        parts: opt_str(&plan.options, "--parts").map(String::from),
        journey: opt_str(&plan.options, "--journey").map(String::from),
        max_calls: opt_u64(&plan.options, "--max-calls"),
        maintenance_timeout_secs: opt_u64(&plan.options, "--maintenance-timeout"),
        fail_fast: has_flag(&plan.options, "--fail-fast"),
        no_open: has_flag(&plan.options, "--no-open"),
        no_repo_metadata: has_flag(&plan.options, "--no-repo-metadata"),
        direct: has_flag(&plan.options, "--direct"),
        no_wait: has_flag(&plan.options, "--no-wait"),
        interactive: has_flag(&plan.options, "--interactive"),
        wait: has_flag(&plan.options, "--wait"),
        data_file: opt_str(&plan.options, "--data").map(String::from),
        show_data: has_flag(&plan.options, "--show-data"),
        quiet: has_flag(&plan.options, "--quiet") || has_flag(&plan.options, "-q"),
    }
}

pub(crate) fn dispatch_status(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    if has_flag(&plan.options, "--graph") {
        let extra = plan
            .options
            .keys()
            .any(|k| !matches!(k.as_str(), "--graph" | "--json" | "--no-git"));
        if extra || !plan.operands.is_empty() {
            write_stderr_safe(
                "pdd status --graph prints the graph of the whole repository, so it takes no targets. It accepts only --no-git and --json.\n",
            );
            return 2;
        }
        let (code, out, err) =
            pdd_core::graph::run_arch_graph(opts.cwd, has_flag(&plan.options, "--no-git"));
        if !out.is_empty() {
            write_stdout_epipe_safe(&out);
        }
        if !err.is_empty() {
            write_stderr_safe(&err);
        }
        return code;
    }
    if has_flag(&plan.options, "--no-git") {
        write_stderr_safe("Use --no-git with pdd status --graph.\n");
        return 2;
    }
    run_status_with_options(StatusRequest {
        cwd: opts.cwd,
        paths: &plan.operands,
        files: has_flag(&plan.options, "--files"),
        slices: has_flag(&plan.options, "--slices"),
        changed: has_flag(&plan.options, "--changed"),
        from: opt_str(&plan.options, "--from"),
        branch: has_flag(&plan.options, "--branch"),
        all: has_flag(&plan.options, "--all"),
        check: has_flag(&plan.options, "--check"),
        json: has_flag(&plan.options, "--json"),
    })
}

pub(crate) fn dispatch_owner(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    run_owner(opts.cwd, &plan.operands, has_flag(&plan.options, "--json"))
}

pub(crate) fn dispatch_vector_export(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let max_steps = opt_u64(&plan.options, "--max-steps")
        .map(|n| n as usize)
        .unwrap_or(DEFAULT_EXPORT_MAX_STEPS);
    run_vector_export(&VectorExportRequest {
        cwd: opts.cwd,
        input_path: plan.operands.first().map(String::as_str),
        out_path: opt_str(&plan.options, "--out"),
        story_path: opt_str(&plan.options, "--story"),
        entry_path: opt_str(&plan.options, "--entry"),
        op: opt_str(&plan.options, "--op"),
        criterion: opt_str(&plan.options, "--criterion"),
        max_steps,
        split: has_flag(&plan.options, "--split"),
        write: has_flag(&plan.options, "--write"),
        json: has_flag(&plan.options, "--json"),
    })
}

pub(crate) fn dispatch_prove(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    if let Err(code) = validate_prove_live_local_flags(plan, opts.cwd, opts.env) {
        return code;
    }
    if let Some(code) = maybe_run_prove_mutation_check(plan, opts.cwd, opts.env) {
        return code;
    }
    let explicit_timeout_minutes =
        opt_str(&plan.options, "--timeout").and_then(|s| s.parse::<i32>().ok());
    let focused_command = opt_str(&plan.options, "--focused").map(String::from);
    let focused = plan.options.contains_key("--focused");
    let req = ProveRequest {
        cwd: opts.cwd,
        base: opt_str(&plan.options, "--base"),
        test: opt_str(&plan.options, "--test"),
        expect: opt_str(&plan.options, "--expect"),
        overlay: opt_str(&plan.options, "--overlay"),
        setup: opt_str(&plan.options, "--setup"),
        timeout_minutes: explicit_timeout_minutes.unwrap_or(10),
        json: has_flag(&plan.options, "--json"),
        env: opts.env,
    };
    let mock = has_flag(&plan.options, "--mock");
    let explicit_local_proof = !mock && has_explicit_prove_local_proof_flags(&plan.options);
    let prove_opts = ProveOptions {
        contrast: plan.command_id == "prove.contrast",
        isolated: has_flag(&plan.options, "--isolated"),
        focused,
        focused_command,
        include_untracked: has_flag(&plan.options, "--include-untracked"),
        trust_base: has_flag(&plan.options, "--trust-base"),
        trust_worktree: has_flag(&plan.options, "--trust-worktree"),
        require_clean: has_flag(&plan.options, "--require-clean"),
        verbose: has_flag(&plan.options, "--verbose"),
        exact_base: has_flag(&plan.options, "--exact-base"),
        no_overlay: has_flag(&plan.options, "--no-overlay"),
        expect_match: opt_str(&plan.options, "--expect-match").map(String::from),
        explicit_timeout_minutes,
        timeout_ms_override: None,
        mock,
        explicit_local_proof,
        live_local_hook: (!mock).then(|| build_prove_live_local_hook_for_plan(plan)),
    };
    run_prove_with_options(&req, &prove_opts).exit_code
}

pub(crate) fn validate_scenario_only(
    plan: &ParsedPlan,
    cwd: &Path,
    lint: bool,
) -> Result<(), String> {
    if !has_flag(&plan.options, "--scenario-only") {
        return Ok(());
    }
    if lint && !has_flag(&plan.options, "--remote") {
        return Err("--scenario-only requires pdd lint --remote.".into());
    }
    const COMMON_CONFLICTS: &[&str] = &[
        "--affected",
        "--stale",
        "--full",
        "--dry-run",
        "--files",
        "--read",
        "--retry",
        "--reconcile",
        "--reconcile-stale",
        "--request",
        "--explain-bindings",
        "--local",
        "--lf",
        "--step",
        "--journeys",
        "--journey",
        "--parts",
        "--samples",
        "--screen",
        "--drawing",
        "--look",
        "--live",
        "--command-manifest",
        "--allow-live-writes",
        "--unsafe-no-sandbox",
        "--dangerously-skip-permissions",
        "--real",
        "--sandbox",
        "--agent-sandbox",
        "--target",
    ];
    let route_conflicts = if lint {
        &[
            "--ai",
            "--diff",
            "--base",
            "--no-git",
            "--fix",
            "--no-fix",
            "--fail-on-warning",
            "--max-warnings",
        ][..]
    } else {
        &["--offline", "--blind-build", "--jit", "--retry-unresolved"][..]
    };
    if let Some(flag) = COMMON_CONFLICTS
        .iter()
        .chain(route_conflicts)
        .find(|flag| plan.options.contains_key(**flag))
    {
        return Err(format!("--scenario-only cannot be combined with {flag}."));
    }
    if plan.operands.is_empty() {
        return Err("--scenario-only requires explicit Story or scenario targets.".into());
    }
    let root = git_root(cwd);
    if plan.operands.iter().any(|operand| {
        let target = operand.trim();
        matches!(target, "" | "." | "..")
            || target.ends_with(['/', '\\'])
            || cwd.join(target).is_dir()
            || root.as_ref().is_some_and(|root| root.join(target).is_dir())
    }) {
        return Err("--scenario-only requires Story or scenario targets. Directory operands are unsupported.".into());
    }
    Ok(())
}

pub(crate) fn dispatch_lint(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    if let Err(message) = validate_scenario_only(plan, opts.cwd, true) {
        write_stderr_safe(&format!("{message}\n"));
        return 2;
    }
    if has_flag(&plan.options, "--details") && !has_flag(&plan.options, "--scenario-only") {
        write_stderr_safe("Use --details with pdd lint --remote --scenario-only.\n");
        return 2;
    }
    if LINT_FORBIDDEN_TEST_FLAGS
        .iter()
        .any(|f| plan.options.contains_key(*f))
    {
        write_stderr_safe(&format!(
            "This mix of options does not work together. Run pdd {NAME_LINT} --help.\n"
        ));
        return 2;
    }

    let max_warnings = if has_flag(&plan.options, "--fail-on-warning") {
        Some(0)
    } else {
        opt_u64(&plan.options, "--max-warnings")
            .map(|limit| usize::try_from(limit).unwrap_or(usize::MAX))
    };

    let plumbing_count = usize::from(has_flag(&plan.options, "--ai-emit-pack"))
        + usize::from(plan.options.contains_key("--ai-emit-verify"))
        + usize::from(plan.options.contains_key("--ai-apply"));
    if plumbing_count > 1 {
        write_stderr_safe(
            "Use only one of --ai-emit-pack, --ai-emit-verify, or --ai-apply at a time.\n",
        );
        return 2;
    }
    if plan.options.contains_key("--provider") && plan.options.contains_key("--agent") {
        write_stderr_safe(&format!(
            "Use either --provider or --agent with pdd {NAME_LINT} --ai, not both.\n"
        ));
        return 2;
    }
    let has_provider_opt =
        plan.options.contains_key("--provider") || plan.options.contains_key("--agent");
    let is_adaptive_ai = has_flag(&plan.options, "--ai") || plumbing_count > 0;
    if has_provider_opt && !is_adaptive_ai {
        write_stderr_safe(&format!(
            "Use --provider (or --agent) only with pdd {NAME_LINT} --ai [TARGET...] [--diff [BASE]] [--provider NAME] [--json] [--timeout MIN].\n"
        ));
        return 2;
    }
    if plan.options.contains_key("--model") && !is_adaptive_ai {
        write_stderr_safe(&format!(
            "Use --model only with pdd {NAME_LINT} --ai [TARGET...] [--diff [BASE]] [--provider NAME] [--json] [--timeout MIN].\n"
        ));
        return 2;
    }
    if is_adaptive_ai {
        let disallowed = plan.options.keys().any(|k| {
            !matches!(
                k.as_str(),
                "--lint"
                    | "--ai"
                    | "--provider"
                    | "--agent"
                    | "--model"
                    | "--ai-emit-pack"
                    | "--ai-emit-verify"
                    | "--ai-apply"
                    | "--diff"
                    | "--base"
                    | "--json"
                    | "--timeout"
                    | "--fail-on-warning"
                    | "--max-warnings"
            )
        });
        if disallowed {
            write_stderr_safe(&format!(
                "pdd {NAME_LINT} --ai accepts target paths, --diff [BASE], --base REF, --provider NAME (or --agent NAME), --fail-on-warning, --max-warnings <N>, --json, and --timeout MIN.\n"
            ));
            return 2;
        }
        return dispatch_adaptive_ai_lint(plan, opts, max_warnings);
    }

    let is_remote = has_flag(&plan.options, "--remote");
    let is_local = has_flag(&plan.options, "--local");
    if is_remote && is_local {
        write_stderr_safe(&format!(
            "Use either --local or --remote with pdd {NAME_LINT}, not both.\n"
        ));
        return 2;
    }
    if is_remote && (plan.options.contains_key("--diff") || plan.options.contains_key("--base")) {
        write_stderr_safe(&format!(
            "pdd {NAME_LINT} --remote does not support --diff or --base. Run pdd {NAME_LINT} --diff offline instead.\n"
        ));
        return 2;
    }
    if is_remote && has_flag(&plan.options, "--no-git") {
        write_stderr_safe(&format!(
            "pdd {NAME_LINT} --remote does not support --no-git. Run pdd {NAME_LINT} --no-git offline instead.\n"
        ));
        return 2;
    }
    if plan.options.contains_key("--max-calls") && !is_remote {
        write_stderr_safe(&format!(
            "Use --max-calls only with pdd {NAME_LINT} --remote (default pdd {NAME_LINT} runs offline with 0 AI calls).\n"
        ));
        return 2;
    }
    if (plan.options.contains_key("--maintenance-timeout")
        || has_flag(&plan.options, "--fail-fast"))
        && !is_remote
    {
        write_stderr_safe(&format!(
            "Use --maintenance-timeout and --fail-fast only with pdd {NAME_LINT} --remote.\n"
        ));
        return 2;
    }
    if plan.options.contains_key("--timeout") && !is_remote {
        write_stderr_safe(&format!(
            "Use --timeout only with pdd {NAME_LINT} --ai or pdd {NAME_LINT} --remote.\n"
        ));
        return 2;
    }

    let has_fix = has_flag(&plan.options, "--fix");
    let has_no_fix = has_flag(&plan.options, "--no-fix");
    if has_fix && has_no_fix {
        write_stderr_safe(&format!(
            "Use either --fix or --no-fix with pdd {NAME_LINT}, not both.\n"
        ));
        return 2;
    }

    if is_remote {
        if max_warnings.is_some() {
            write_stderr_safe(&format!(
                "pdd {NAME_LINT} --remote does not support --fail-on-warning or --max-warnings. Use offline pdd {NAME_LINT} with these flags.\n"
            ));
            return 2;
        }
        if has_fix {
            write_stderr_safe(&format!(
                "pdd {NAME_LINT} --remote does not support --fix. Use offline pdd {NAME_LINT} --fix instead.\n"
            ));
            return 2;
        }
        if has_no_fix {
            write_stderr_safe(&format!(
                "pdd {NAME_LINT} --remote does not support --no-fix. Use offline pdd {NAME_LINT} --no-fix instead.\n"
            ));
            return 2;
        }
        let check_opts = build_lint_remote_check_options(plan);
        return run_check(opts.cwd, &plan.operands, &check_opts, opts.env);
    }

    // Default `pdd lint` and `pdd lint --local` / `pdd lint --diff`: unified offline 0-AI structural lint.
    let diff_opt = plan.options.get("--diff");
    let diff_ref = diff_opt
        .and_then(OptionValue::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty());
    let base_opt = opt_str(&plan.options, "--base")
        .map(str::trim)
        .filter(|s| !s.is_empty());
    if let (Some(b), Some(d)) = (base_opt, diff_ref) {
        if b != d {
            write_stderr_safe(
                "Pass one base ref: use either --diff BASE or --base BASE, not two different refs.\n",
            );
            return 2;
        }
    }
    if is_local {
        write_stderr_safe("Note: --local is deprecated; plain 'pdd lint' is offline by default.\n");
    }
    let diff = diff_opt
        .map(OptionValue::as_str)
        .or_else(|| plan.options.contains_key("--base").then_some(None));
    let base_ref =
        opt_str(&plan.options, "--base").or_else(|| diff_opt.and_then(OptionValue::as_str));
    let no_git = has_flag(&plan.options, "--no-git");
    let req = LocalLintRequest {
        cwd: opts.cwd,
        words: &plan.operands,
        json: has_flag(&plan.options, "--json"),
        diff,
        base_ref,
        include_svg: true,
    };
    let contracts_only = has_flag(&plan.options, "--contracts");
    let is_ci = ["CI", "GITHUB_ACTIONS"].iter().any(|name| {
        opts.env.get(*name).is_some_and(|v| {
            let trimmed = v.trim();
            !trimmed.is_empty() && trimmed != "0" && !trimmed.eq_ignore_ascii_case("false")
        })
    });
    run_local_lint_with_opts(
        &req,
        LocalLintOptions {
            no_git,
            metrics: has_flag(&plan.options, "--metrics"),
            max_warnings,
            fix: has_fix,
            no_fix: has_no_fix,
            auto_fix_default: !has_no_fix && !contracts_only,
            contracts_only,
            ci: Some(is_ci),
        },
    )
}

pub(crate) fn dispatch_test(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    if plan.options.contains_key("--screen")
        || plan.options.contains_key("--drawing")
        || has_flag(&plan.options, "--look")
        || has_flag(&plan.options, "--full-page")
    {
        return dispatch_test_screen(plan, opts);
    }
    if plan.options.contains_key("--retry-unresolved") {
        write_stderr_safe(RETRY_UNRESOLVED_UNSUPPORTED);
        return 2;
    }
    if has_flag(&plan.options, "--lf")
        && (has_flag(&plan.options, "--fresh") || has_flag(&plan.options, "--cache-clear"))
    {
        write_stderr_safe(LF_CACHE_RESET_UNSUPPORTED);
        return 2;
    }

    if plan.options.contains_key("--step") {
        if [
            "--lf",
            "--fresh",
            "--cache-clear",
            "--affected",
            "--stale",
            "--base",
            "--journeys",
            "--read",
            "--retry",
            "--reconcile",
            "--reconcile-stale",
            "--files",
            "--explain-bindings",
        ]
        .iter()
        .any(|flag| plan.options.contains_key(*flag))
        {
            write_stderr_safe(STEP_MODE_UNSUPPORTED);
            return 2;
        }
        // Only enforce single target after mode-specific guards (--target, --blind-build,
        // --screen, --request, local-proof flags) are ruled out so mode-specific errors stay clear.
        let is_other_mode = plan.options.contains_key("--target")
            || plan.options.contains_key("--blind-build")
            || plan.options.contains_key("--screen")
            || plan.options.contains_key("--drawing")
            || plan.options.contains_key("--look")
            || plan.options.contains_key("--full-page")
            || plan.options.contains_key("--request")
            || plan.options.contains_key("--command-manifest")
            || plan.options.contains_key("--allow-live-writes")
            || plan.options.contains_key("--unsafe-no-sandbox")
            || plan.options.contains_key("--dangerously-skip-permissions")
            || plan.options.contains_key("--real")
            || plan.options.contains_key("--sandbox")
            || plan.options.contains_key("--agent-sandbox");
        if !is_other_mode && plan.operands.len() != 1 {
            write_stderr_safe(STEP_TARGET_REQUIRED);
            return 2;
        }
    }

    let explicit_base = opt_str(&plan.options, "--base");
    if explicit_base.is_some()
        && (!has_flag(&plan.options, "--affected")
            || ["--read", "--retry", "--explain-bindings", "--journeys"]
                .iter()
                .any(|flag| plan.options.contains_key(*flag)))
    {
        write_stderr_safe("Use --base only with a new pdd test --affected selection.\n");
        return 2;
    }

    let live_local = match validate_live_local_plan(plan, opts.cwd, true) {
        Ok(ll) => ll,
        Err(code) => return code,
    };

    if !has_flag(&plan.options, "--blind-build")
        && (plan.options.contains_key("--builds")
            || plan.options.contains_key("--agent")
            || plan.options.contains_key("--resume"))
    {
        write_stderr_safe(&format!(
            "Use pdd {NAME_TEST} --blind-build with --builds, --agent or --resume.\n"
        ));
        return 2;
    }

    if let Some(reconcile_val) = plan.options.get("--reconcile") {
        let extra = !plan.operands.is_empty()
            || plan.options.keys().any(|k| {
                !matches!(
                    k.as_str(),
                    "--reconcile" | "--json" | "--no-jit" | "--interpreter-only"
                )
            });
        if extra {
            write_stderr_safe(
                "Use pdd test --reconcile REQUEST_ID|BATCH [--json] without other options or Stories.\n",
            );
            return 2;
        }
        let check_opts = CheckOptions {
            reconcile: reconcile_val.as_str().map(String::from),
            json: has_flag(&plan.options, "--json"),
            ..CheckOptions::default()
        };
        return run_check(opts.cwd, &[], &check_opts, opts.env);
    }

    if has_flag(&plan.options, "--reconcile-stale") {
        let extra = !plan.operands.is_empty()
            || plan.options.keys().any(|k| {
                !matches!(
                    k.as_str(),
                    "--reconcile-stale" | "--json" | "--no-jit" | "--interpreter-only"
                )
            });
        if extra {
            write_stderr_safe(
                "Use pdd test --reconcile-stale [--json] without other options or Stories.\n",
            );
            return 2;
        }
        let check_opts = CheckOptions {
            reconcile_stale: true,
            json: has_flag(&plan.options, "--json"),
            ..CheckOptions::default()
        };
        return run_check(opts.cwd, &[], &check_opts, opts.env);
    }

    if let Some(request_val) = plan.options.get("--request") {
        let extra = !plan.operands.is_empty()
            || plan.options.keys().any(|k| {
                !matches!(
                    k.as_str(),
                    "--request" | "--json" | "--no-jit" | "--interpreter-only"
                )
            });
        if extra {
            write_stderr_safe(&format!(
                "This mix of options does not work together. Run pdd {NAME_TEST} --help.\n"
            ));
            return 2;
        }
        let Some(req_id) = request_val
            .as_str()
            .map(str::trim)
            .filter(|s| is_valid_uuid(s))
        else {
            write_stderr_safe("The request ID must be a UUID.\n");
            return 2;
        };
        return dispatch_test_request(req_id, has_flag(&plan.options, "--json"), opts);
    }

    // Screen comparison is handled early at the top of `dispatch_test` so all flag/validation
    // errors for `--screen ... --json` route through one structured JSON error writer.

    if has_flag(&plan.options, "--blind-build") {
        let disallowed = plan.options.keys().any(|k| {
            !matches!(
                k.as_str(),
                "--blind-build"
                    | "--builds"
                    | "--agent"
                    | "--timeout"
                    | "--resume"
                    | "--json"
                    | "--target"
                    | "--no-jit"
                    | "--interpreter-only"
            )
        }) || opt_str(&plan.options, "--target").is_some_and(|t| t != "code");
        if disallowed {
            write_stderr_safe(
                "pdd test --blind-build accepts only --builds, --agent, --timeout, --resume, --json, --target code and Story selections.\n",
            );
            return 2;
        }
        if plan.options.contains_key("--resume")
            && (!plan.operands.is_empty()
                || plan.options.contains_key("--builds")
                || plan.options.contains_key("--agent"))
        {
            write_stderr_safe(
                "pdd test --blind-build --resume ID takes no Stories, --builds or --agent.\n",
            );
            return 2;
        }
        if has_flag(&plan.options, "--no-jit") || has_flag(&plan.options, "--interpreter-only") {
            write_stderr_safe("blocked: forced\n");
            return 1;
        }
        let bb_opts = BlindBuildOptions {
            builds: opt_u64(&plan.options, "--builds").unwrap_or(1) as u8,
            agent: opt_str(&plan.options, "--agent").map(String::from),
            timeout_mins: opt_u64(&plan.options, "--timeout").unwrap_or(30),
            resume: opt_str(&plan.options, "--resume").map(String::from),
            json: has_flag(&plan.options, "--json"),
        };
        return run_blind_build(opts.cwd, &plan.operands, &bb_opts, opts.env);
    }

    if has_flag(&plan.options, "--stale") {
        return dispatch_test_stale(plan, opts, live_local);
    }

    if opt_str(&plan.options, "--target") == Some("code") {
        let disallowed = plan.options.keys().any(|k| {
            !matches!(
                k.as_str(),
                "--target"
                    | "--json"
                    | "--verbose"
                    | "--ports"
                    | "--affected"
                    | "--base"
                    | "--no-jit"
                    | "--interpreter-only"
                    | "--ci"
                    | "--approve-workspace"
            )
        });
        if disallowed {
            write_stderr_safe(
                "pdd test --target code accepts only --affected, --base, --json, --verbose and Story selections.\n",
            );
            return 2;
        }
        if has_flag(&plan.options, "--affected") {
            let Some(root) = git_root(opts.cwd) else {
                write_stderr_safe(
                    "pdd test --target code needs a Git repository.\nFix: run it inside your project, or run `git init`.\n",
                );
                return 2;
            };
            let real_root = fs::canonicalize(&root).unwrap_or(root);
            let (changed, unborn_reason) = if let Some(base_ref) = explicit_base {
                let result = explicit_affected_anchor(&real_root, base_ref)
                    .and_then(|anchor| collect_changed_files(&real_root, &anchor));
                match result {
                    Ok(changed) => (changed, None),
                    Err(message) => {
                        write_stderr_safe(&format!("{message}\n"));
                        return 2;
                    }
                }
            } else if is_unborn_head(&real_root) {
                let reason = "No Git commit exists yet (unborn HEAD); falling back to all discovered Stories.".to_string();
                if !has_flag(&plan.options, "--json") {
                    write_stderr_safe(&format!("Note: {reason}\n"));
                }
                (Vec::new(), Some(reason))
            } else {
                let base_ref =
                    resolve_default_base_ref(&real_root).unwrap_or_else(|| "HEAD".to_string());
                match collect_changed_files_from_base(&real_root, &base_ref) {
                    Ok(changed) => (changed, None),
                    Err(message) => {
                        write_stderr_safe(&format!("{message}\n"));
                        return 2;
                    }
                }
            };
            let found = match discover_project(&real_root, true) {
                Ok(f) => f,
                Err(e) => {
                    write_stderr_safe(&format!("{}\n", e.message()));
                    return e.exit_code();
                }
            };
            let ci_plan = plan_code_affected_scope(&real_root, &found, &changed);
            let code_opts = CodeTestOptions {
                ports: opt_str(&plan.options, "--ports").map(String::from),
                affected_mode: Some(ci_plan.mode),
                selected_code_scenarios: Some(ci_plan.selected_code_scenarios.clone()),
                affected_fallback_reason: unborn_reason.or_else(|| ci_plan.fallback_reason.clone()),
                ..CodeTestOptions::default()
            };
            let words: Vec<String> = match ci_plan.mode {
                AffectedCiMode::PromptOnly => Vec::new(),
                AffectedCiMode::CodeAffected => ci_plan.selected_code_scenarios,
                AffectedCiMode::CodeFull => plan.operands.clone(),
            };
            let ci_active = has_flag(&plan.options, "--ci")
                || opts
                    .env
                    .get("CI")
                    .is_some_and(|v| v == "1" || v.eq_ignore_ascii_case("true"));
            if ci_plan.mode == AffectedCiMode::PromptOnly && ci_active {
                let prompt_affected = select_tests_affected_by_paths(
                    &real_root,
                    &found,
                    found.tests(),
                    &changed,
                    None,
                    None,
                );
                if !prompt_affected.is_empty() {
                    if let Some(code) =
                        super::code_jit::check_blockers_for_selection(plan, opts, &prompt_affected)
                    {
                        return code;
                    }
                }
            }
            if ci_plan.mode != AffectedCiMode::PromptOnly
                && !(ci_plan.mode == AffectedCiMode::CodeAffected && words.is_empty())
            {
                let mut scoped = plan.clone();
                scoped.options.remove("--affected");
                scoped.options.remove("--base");
                scoped.operands = words.clone();
                let selected_slice = if ci_plan.mode == AffectedCiMode::CodeAffected {
                    Some(words.as_slice())
                } else {
                    None
                };
                if let Some(code) = super::code_jit::dispatch_with_selection(
                    &scoped,
                    opts,
                    None,
                    selected_slice,
                    true,
                ) {
                    return code;
                }
            }
            if has_flag(&plan.options, "--no-jit") || has_flag(&plan.options, "--interpreter-only")
            {
                if has_flag(&plan.options, "--json") {
                    let envelope = serde_json::json!({
                        "ok": false,
                        "engine": "blocked",
                        "error": {
                            "code": "blocked",
                            "message": "forced",
                        },
                        "prompt_proven": false,
                        "exit_code": 1,
                    });
                    let _ = write_stdout_epipe_safe(&format!("{envelope}\n"));
                }
                write_stderr_safe("blocked: forced\n");
                return 1;
            }
            let run_cwd = match ci_plan.mode {
                AffectedCiMode::CodeAffected => real_root.as_path(),
                AffectedCiMode::PromptOnly | AffectedCiMode::CodeFull => opts.cwd,
            };
            return run_compiled_test_with_options(
                run_cwd,
                &words,
                has_flag(&plan.options, "--json"),
                has_flag(&plan.options, "--verbose"),
                &code_opts,
                opts.env,
            );
        }
        if let Some(code) = super::code_jit::dispatch(plan, opts, None) {
            return code;
        }
        if has_flag(&plan.options, "--no-jit") || has_flag(&plan.options, "--interpreter-only") {
            if has_flag(&plan.options, "--json") {
                let envelope = serde_json::json!({
                    "ok": false,
                    "engine": "blocked",
                    "error": {
                        "code": "blocked",
                        "message": "forced",
                    },
                    "prompt_proven": false,
                    "exit_code": 1,
                });
                let _ = write_stdout_epipe_safe(&format!("{envelope}\n"));
            }
            write_stderr_safe("blocked: forced\n");
            return 1;
        }
        return run_compiled_test_with_verbose(
            opts.cwd,
            &plan.operands,
            has_flag(&plan.options, "--json"),
            has_flag(&plan.options, "--verbose"),
            opt_str(&plan.options, "--ports"),
            opts.env,
        );
    }

    if opt_str(&plan.options, "--target") == Some("both") {
        let disallowed = plan.options.keys().any(|k| {
            !matches!(
                k.as_str(),
                "--target"
                    | "--json"
                    | "--verbose"
                    | "--ports"
                    | "--fresh"
                    | "--max-calls"
                    | "--timeout"
                    | "--no-jit"
                    | "--interpreter-only"
                    | "--ci"
                    | "--approve-workspace"
            )
        });
        if disallowed {
            write_stderr_safe(
                "pdd test --target both accepts only --fresh, --max-calls, --timeout, --json, --verbose and Story selections.\n",
            );
            return 2;
        }
        if let Some(code) = super::code_jit::dispatch(plan, opts, None) {
            return code;
        }
        if has_flag(&plan.options, "--no-jit") || has_flag(&plan.options, "--interpreter-only") {
            if has_flag(&plan.options, "--json") {
                let envelope = serde_json::json!({
                    "ok": false,
                    "engine": "blocked",
                    "error": {
                        "code": "blocked",
                        "message": "forced",
                    },
                    "prompt_proven": false,
                    "exit_code": 1,
                });
                let _ = write_stdout_epipe_safe(&format!("{envelope}\n"));
            }
            write_stderr_safe("blocked: forced\n");
            return 1;
        }
        let tb_opts = TargetBothOptions {
            json: has_flag(&plan.options, "--json"),
            verbose: has_flag(&plan.options, "--verbose"),
            ports: opt_str(&plan.options, "--ports").map(String::from),
            fresh: has_flag(&plan.options, "--fresh"),
            max_calls: opt_u64(&plan.options, "--max-calls"),
            timeout_secs: opt_minutes_to_secs(&plan.options, "--timeout"),
            ..TargetBothOptions::default()
        };
        return run_target_both(opts.cwd, &plan.operands, &tb_opts, opts.env);
    }

    if plan.options.contains_key("--ports") {
        write_stderr_safe("--ports requires --target code or --target both.\n");
        return 2;
    }

    if has_flag(&plan.options, "--single-request") {
        if let Some(conflict) = ["--files", "--read", "--retry", "--explain-bindings"]
            .iter()
            .find(|flag| plan.options.contains_key(**flag))
        {
            write_stderr_safe(&format!(
                "--single-request requires a new Check and cannot be combined with {conflict}.\n"
            ));
            return 2;
        }
    }

    let run_hosted = |anchor, selected_paths: Option<&[String]>, affected_scoped: bool| {
        let mut check_opts = build_test_check_options(plan);
        check_opts.affected_base_sha = anchor;
        if live_local.enabled {
            if let Some(code) = super::code_jit::check_blockers_for_plan(
                plan,
                opts,
                selected_paths,
                affected_scoped,
            ) {
                return code;
            }
            let timeout_ms = check_opts.timeout_secs.map(|s| s.saturating_mul(1000));
            let json_flag = check_opts.json;
            let run_prompt_check = |manifest_path: Option<&Path>,
                                    scoped_operands: &[String],
                                    bridge_env: &BTreeMap<String, String>,
                                    max_total_calls_override: Option<u64>|
             -> PromptBridgeRunOutput {
                let mut base = check_opts.clone();
                if let Some(budget) = max_total_calls_override {
                    base.max_total_calls = Some(budget);
                }
                let ll = match manifest_path {
                    Some(path) => {
                        let mut ll = live_local.clone();
                        ll.command_manifest = Some(path.to_string_lossy().into_owned());
                        ll
                    }
                    None => LiveLocalOptions::default(),
                };
                let ext = CheckOptionsExt {
                    base,
                    retry_unresolved: None,
                    live_local: ll,
                    skip_auto_reconcile: false,
                    suppress_stdout: json_flag,
                    real_code: None,
                    whole_repo_verification: plan.operands.is_empty(),
                };
                let captured = run_check_ext_captured(opts.cwd, scoped_operands, &ext, bridge_env);
                PromptBridgeRunOutput {
                    exit_code: captured.exit_code,
                    stdout_json: captured.stdout,
                    passed_tests: captured.passed_tests,
                    verification: captured.verification,
                }
            };
            return run_live_local_cli_invocation_with_prompt_bridge(
                plan,
                opts.cwd,
                opts.env,
                &live_local,
                timeout_ms,
                Some(PromptSpaceBridgeConfig {
                    kind: PromptSpaceLiveKind::Check,
                    operands: &plan.operands,
                    run_fn: &run_prompt_check,
                }),
            );
        }

        let json_flag = check_opts.json;
        let is_diagnostic = has_flag(&plan.options, "--read")
            || has_flag(&plan.options, "--files")
            || check_opts.explain_bindings
            || check_opts.reconcile.is_some()
            || check_opts.reconcile_stale
            || check_opts.lint_only
            || check_opts.single_request
            || !check_opts.steps.is_empty();
        let skip_simulated_report = is_diagnostic
            || has_flag(&plan.options, "--affected")
            || has_flag(&plan.options, "--lf")
            || check_opts.scenario_only
            || has_flag(&plan.options, "--journeys");
        if let Some(code) = super::code_jit::dispatch_with_selection(
            plan,
            opts,
            None,
            selected_paths,
            affected_scoped,
        ) {
            return code;
        }
        if json_flag && !skip_simulated_report {
            let ext = CheckOptionsExt {
                base: check_opts,
                retry_unresolved: None,
                live_local: live_local.clone(),
                skip_auto_reconcile: false,
                suppress_stdout: true,
                real_code: super::code_jit::real_code_handoff(plan, opts, true),
                whole_repo_verification: plan.operands.is_empty(),
            };
            let mut captured = run_check_ext_captured(opts.cwd, &plan.operands, &ext, opts.env);
            if captured.exit_code == 0 {
                captured.save_prompt_verification();
            } else if captured.exit_code == 1 {
                captured.save_prompt_failure();
            }
            if let Some(ref raw) = captured.stdout {
                if let Some(sim_report) = build_selected_simulated_report(
                    opts.cwd,
                    &plan.operands,
                    opts.env,
                    captured.exit_code,
                ) {
                    let merged = merge_live_local_into_json_stdout(
                        Some(raw.as_str()),
                        &sim_report,
                        captured.exit_code,
                    );
                    let _ = write_stdout_epipe_safe(&merged);
                } else {
                    let _ = write_stdout_epipe_safe(raw);
                }
            }
            return captured.exit_code;
        }
        let ext = CheckOptionsExt {
            base: check_opts,
            retry_unresolved: None,
            live_local: live_local.clone(),
            skip_auto_reconcile: false,
            suppress_stdout: false,
            real_code: if is_diagnostic {
                None
            } else {
                super::code_jit::real_code_handoff(plan, opts, true)
            },
            whole_repo_verification: false,
        };
        let exit_code = run_check_ext(opts.cwd, &plan.operands, &ext, opts.env);
        if exit_code == 0 && !json_flag && !skip_simulated_report {
            emit_selected_stage1_live_hint(opts.cwd, &plan.operands, opts.env);
        }
        exit_code
    };
    if has_flag(&plan.options, "--affected") {
        let preview = has_flag(&plan.options, "--files");
        let Some(root) = git_root(opts.cwd) else {
            if !preview && explicit_base.is_none() {
                return run_hosted(None, None, true);
            }
            write_stderr_safe("No Git project root is available.\n");
            return 2;
        };
        let real_root = fs::canonicalize(&root).unwrap_or(root);
        let (base_anchor, changed, fallback_reason) = if let Some(base_ref) = explicit_base {
            match explicit_affected_anchor(&real_root, base_ref) {
                Ok(anchor) => match collect_changed_files(&real_root, &anchor) {
                    Ok(changed) => (Some(anchor), changed, None),
                    Err(message) => {
                        write_stderr_safe(&format!("{message}\n"));
                        return 2;
                    }
                },
                Err(message) => {
                    write_stderr_safe(&format!("{message}\n"));
                    return 2;
                }
            }
        } else if is_unborn_head(&real_root) {
            (
                None,
                Vec::new(),
                Some(
                    "No Git commit exists yet (unborn HEAD); falling back to all discovered Stories."
                        .to_string(),
                ),
            )
        } else {
            let base_ref =
                resolve_default_base_ref(&real_root).unwrap_or_else(|| "HEAD".to_string());
            match collect_changed_files_from_base(&real_root, &base_ref) {
                Ok(changed) => {
                    let anchor = merge_base(&real_root, "HEAD", &base_ref).unwrap_or(base_ref);
                    (Some(anchor), changed, None)
                }
                Err(message) => {
                    write_stderr_safe(&format!("{message}\n"));
                    return 2;
                }
            }
        };
        let emit_scope_err = |e: &RuntimeScopeError| -> i32 {
            if has_flag(&plan.options, "--json") {
                let payload = serde_json::json!({
                    "repo": real_root.to_string_lossy(),
                    "exit_code": e.exit_code(),
                    "ok": false,
                    "rows": [],
                    "problems": [{
                        "path": "pdd.json",
                        "code": e.code(),
                        "section": "runtime",
                        "message": e.message(),
                    }],
                });
                let _ = write_stdout_epipe_safe(&format!("{payload}\n"));
            } else {
                write_stderr_safe(&format!("{}\n", e.message()));
            }
            e.exit_code()
        };
        let runtime_policy = match load_runtime_upload_policy(&real_root) {
            Ok(p) => p,
            Err(e) => return emit_scope_err(&e),
        };
        let include_res = match load_runtime_include(&real_root, &runtime_policy) {
            Ok(res) => res,
            Err(e) => return emit_scope_err(&e),
        };
        let found = match discover_project_with_runtime_policy(&real_root, true, &runtime_policy) {
            Ok(f) => f,
            Err(e) => {
                write_stderr_safe(&format!("{}\n", e.message()));
                return e.exit_code();
            }
        };
        if let Err(e) = ensure_no_allowlisted_symlinks(
            &real_root,
            found.visible(),
            &runtime_policy,
            Some(found.workspace()),
        ) {
            return emit_scope_err(&e);
        }
        if let Some(ref include_paths) = include_res.include {
            let ws = found
                .workspace()
                .is_configured()
                .then_some(found.workspace());
            if let Err(e) =
                validate_runtime_include_paths(&real_root, &runtime_policy, ws, include_paths)
            {
                return emit_scope_err(&e);
            }
        }
        let selected_paths = if fallback_reason.is_some() {
            found
                .tests()
                .iter()
                .map(|t| t.path().to_string())
                .collect::<Vec<String>>()
        } else {
            select_tests_affected_by_paths(
                &real_root,
                &found,
                found.tests(),
                &changed,
                include_res.include.as_deref(),
                base_anchor.as_deref(),
            )
        };
        // Refused compact documents have no compiled overlay for the hosted planner.
        // Check only the affected paths, leaving unrelated invalid scenarios alone.
        if let Some(code) =
            refuse_missing_index(found.tests(), has_flag(&plan.options, "--json"), |path| {
                selected_paths.iter().any(|selected| selected == path)
            })
        {
            return code;
        }
        if !preview {
            if let Some(ref reason) = fallback_reason {
                if has_flag(&plan.options, "--json") && !live_local.enabled {
                    let mut check_opts = build_test_check_options(plan);
                    check_opts.affected_base_sha = explicit_base.and(base_anchor);
                    let ext = CheckOptionsExt {
                        base: check_opts,
                        retry_unresolved: None,
                        live_local,
                        skip_auto_reconcile: false,
                        suppress_stdout: true,
                        real_code: super::code_jit::real_code_handoff(plan, opts, true),
                        whole_repo_verification: plan.operands.is_empty(),
                    };
                    let mut run = run_check_ext_captured(opts.cwd, &plan.operands, &ext, opts.env);
                    if run.exit_code == 0 {
                        run.save_prompt_verification();
                    } else if run.exit_code == 1 {
                        run.save_prompt_failure();
                    }
                    let extra = serde_json::json!({ "fallback_reason": reason });
                    if let Some(raw) = run.stdout {
                        let merged = merge_json_object(&raw, &extra);
                        let _ = write_stdout_epipe_safe(&format!("{merged}\n"));
                    }
                    return run.exit_code;
                }
                if !has_flag(&plan.options, "--json") {
                    write_stderr_safe(&format!("Note: {reason}\n"));
                }
            }
            return run_hosted(
                explicit_base.and(base_anchor),
                Some(selected_paths.as_slice()),
                true,
            );
        }
        if let Some(ref warning) = include_res.warning {
            write_stderr_safe(&format!("Warning: {warning}\n"));
        }
        let mut affected_stories: Vec<String> = Vec::new();
        let mut seen_stories: BTreeSet<String> = BTreeSet::new();
        let mut target_lines: Vec<String> = Vec::new();
        for tp in &selected_paths {
            if let Some(t) = found.tests().iter().find(|mt| mt.path() == tp) {
                if let Some(sp) = t.story_path() {
                    if seen_stories.insert(sp.to_string()) {
                        affected_stories.push(sp.to_string());
                    }
                    target_lines.push(format!("  target: {sp} ({tp})"));
                } else {
                    target_lines.push(format!("  target: {tp}"));
                }
            }
        }
        let mut preview_warnings: Vec<String> = Vec::new();
        if let Some(ref reason) = fallback_reason {
            preview_warnings.push(reason.clone());
        }
        if has_flag(&plan.options, "--json") {
            let mut payload = serde_json::json!({
                "repo": real_root.to_string_lossy(),
                "exit_code": 0,
                "summary_line": format!("{} affected Story test(s). 0 AI calls.", selected_paths.len()),
                "affected_stories": affected_stories,
                "affected_tests": selected_paths,
                "rows": [],
                "files": selected_paths,
                "warnings": preview_warnings,
            });
            if let Some(ref reason) = fallback_reason {
                payload["fallback_reason"] = serde_json::json!(reason);
            }
            let _ = write_stdout_epipe_safe(&format!("{payload}\n"));
            return 0;
        }
        let mut out = String::from("Affected selection:\n");
        if let Some(ref reason) = fallback_reason {
            out.push_str(&format!("  Note: {reason}\n"));
        }
        if target_lines.is_empty() {
            out.push_str("  No affected Story tests.\n");
        } else {
            for line in target_lines {
                out.push_str(&line);
                out.push('\n');
            }
        }
        let _ = write_stdout_epipe_safe(&out);
        return 0;
    }

    run_hosted(None, None, false)
}

fn merge_json_object(raw_json: &str, extra: &Value) -> String {
    if let (Ok(mut base), Some(extra_map)) =
        (serde_json::from_str::<Value>(raw_json), extra.as_object())
    {
        if let Some(base_map) = base.as_object_mut() {
            for (k, v) in extra_map {
                base_map.entry(k.clone()).or_insert_with(|| v.clone());
            }
            if let Ok(out) = serde_json::to_string(&base) {
                return out;
            }
        }
    }
    raw_json.to_string()
}

/// Sanitize a URL before serializing into a JSON error payload: only echo well-formed
/// `http`/`https` URLs that contain zero embedded credentials (`username` / `password`).
fn sanitize_screen_url(raw: Option<&str>) -> Option<String> {
    let raw = raw?.trim();
    if raw.is_empty() || raw.chars().any(|c| c.is_control() || c.is_whitespace()) {
        return None;
    }
    let rest = raw
        .strip_prefix("http://")
        .or_else(|| raw.strip_prefix("https://"))?;
    let end_auth = rest.find(['/', '?', '#']).unwrap_or(rest.len());
    let authority = &rest[..end_auth];
    if authority.is_empty() || authority.contains('@') {
        return None;
    }
    Some(raw.to_string())
}

/// Scrub any `scheme://userinfo@` credential segments from diagnostic text so rejected URLs
/// with embedded secrets can never leak into JSON stdout.
fn scrub_url_credentials(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(scheme_pos) = rest.find("://") {
        let after_scheme = &rest[scheme_pos + 3..];
        let end_auth = after_scheme
            .find(['/', '?', '#', ' ', '\t', '\n', '\r', '"', '\''])
            .unwrap_or(after_scheme.len());
        let auth = &after_scheme[..end_auth];
        if let Some(at_pos) = auth.rfind('@') {
            out.push_str(&rest[..scheme_pos + 3]);
            out.push_str("[REDACTED]@");
            rest = &after_scheme[at_pos + 1..];
        } else {
            out.push_str(&rest[..scheme_pos + 3]);
            rest = after_scheme;
        }
    }
    out.push_str(rest);
    out
}

pub(crate) fn maybe_emit_screen_json_parse_error(
    argv: &[String],
    exit_code: i32,
    message: &str,
) -> bool {
    let is_test = argv.first().map(String::as_str) == Some(NAME_TEST);
    let has_json = argv.iter().any(|a| a == "--json");
    let has_screen = argv.iter().any(|a| {
        a == "--screen"
            || a.starts_with("--screen=")
            || a == "--drawing"
            || a.starts_with("--drawing=")
            || a == "--look"
            || a == "--full-page"
    });
    if !(is_test && has_json && has_screen) {
        return false;
    }
    let look = argv.iter().any(|a| a == "--look");
    let full_page = argv.iter().any(|a| a == "--full-page");
    emit_screen_compare_json_error(None, None, look, full_page, exit_code, message);
    true
}

fn dispatch_test_screen(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let look = has_flag(&plan.options, "--look");
    let full_page = has_flag(&plan.options, "--full-page");
    let raw_url = opt_str(&plan.options, "--screen");
    let raw_drawing = opt_str(&plan.options, "--drawing");
    let json_consumed_as_url = raw_url == Some("--json");
    let json_consumed_as_drawing = raw_drawing == Some("--json");
    let as_json =
        has_flag(&plan.options, "--json") || json_consumed_as_url || json_consumed_as_drawing;
    if json_consumed_as_url {
        let msg = "--screen requires a URL value.";
        emit_screen_compare_json_error(None, None, look, full_page, 2, msg);
        return 2;
    }
    if json_consumed_as_drawing {
        let msg = "--drawing requires a path value.";
        emit_screen_compare_json_error(None, None, look, full_page, 2, msg);
        return 2;
    }

    let disallowed = !plan.operands.is_empty()
        || plan.options.keys().any(|k| {
            !matches!(
                k.as_str(),
                "--screen"
                    | "--drawing"
                    | "--look"
                    | "--full-page"
                    | "--json"
                    | "--no-jit"
                    | "--interpreter-only"
            )
        });
    if disallowed {
        let msg = "This mix of options does not work together. Run pdd test --help.";
        if as_json {
            emit_screen_compare_json_error(raw_url, raw_drawing, look, full_page, 2, msg);
        } else {
            write_stderr_safe(&format!("{msg}\n"));
        }
        return 2;
    }
    let (Some(url), Some(drawing)) = (raw_url, raw_drawing) else {
        let msg = "Use pdd test --screen URL --drawing PATH [--look] [--full-page] [--json].";
        if as_json {
            emit_screen_compare_json_error(raw_url, raw_drawing, look, full_page, 2, msg);
        } else {
            write_stderr_safe(&format!("{msg}\n"));
        }
        return 2;
    };
    match run_screen_compare_with_options(url, drawing, look, full_page, opts.cwd, opts.env) {
        Ok(report) => {
            let text = if as_json {
                serde_json::to_string_pretty(&report).unwrap_or_else(|_| "{}".to_string())
            } else {
                format_screen_comparison(&report)
            };
            let _ = write_stdout_epipe_safe(&format!("{text}\n"));
            report.exit_code
        }
        Err(err) => {
            if as_json {
                emit_screen_compare_json_error(
                    Some(url),
                    Some(drawing),
                    look,
                    full_page,
                    err.exit_code,
                    &err.message,
                );
            } else {
                write_stderr_safe(&format!("{}\n", err.message));
            }
            err.exit_code
        }
    }
}

fn emit_screen_compare_json_error(
    url: Option<&str>,
    drawing: Option<&str>,
    look: bool,
    full_page: bool,
    exit_code: i32,
    message: &str,
) {
    let safe_url = sanitize_screen_url(url);
    let safe_message = scrub_url_credentials(message);
    let lower = safe_message.to_ascii_lowercase();
    let (code, phase, browser_available): (&str, &str, Option<bool>) = match exit_code {
        2 => ("invalid-screen-input", "validation", None),
        6 => ("screen-not-ready", "readiness", Some(true)),
        5 => {
            if lower.contains("pdd_chrome_path")
                || lower.contains("not found")
                || lower.contains("cannot find the file")
                || lower.contains("os error 2")
                || lower.contains("enoent")
                || lower.contains("install chrome")
                || lower.contains("installed chrome")
                || lower.contains("no chrome")
                || lower.contains("no chromium")
                || lower.contains("no browser")
            {
                ("browser-unavailable", "browser-discovery", Some(false))
            } else if lower.contains("unsupported platform") || lower.contains("not supported on") {
                ("unsupported-platform", "browser-discovery", Some(false))
            } else if lower.contains("timed out") || lower.contains("timeout") {
                ("page-load-timeout", "page-load", Some(true))
            } else if lower.contains("pipe")
                || lower.contains("exited")
                || lower.contains("closed")
                || lower.contains("spawn")
                || lower.contains("launch")
            {
                ("browser-exited", "browser-startup", Some(true))
            } else {
                ("screen-compare-unavailable", "browser-session", None)
            }
        }
        _ => ("screen-compare-failed", "screen-compare", None),
    };
    let mut payload = serde_json::json!({
        "ok": false,
        "passed": false,
        "url": safe_url,
        "drawing_path": drawing,
        "look_checked": look,
        "full_page": full_page,
        "exit_code": exit_code,
        "error": {
            "code": code,
            "phase": phase,
            "message": safe_message,
        }
    });
    if let Some(avail) = browser_available {
        payload["browser_available"] = serde_json::json!(avail);
    }
    let text = serde_json::to_string_pretty(&payload).unwrap_or_else(|_| "{}".to_string());
    let _ = write_stdout_epipe_safe(&format!("{text}\n"));
}

fn emit_stale_error(as_json: bool, code: &str, message: &str, exit_code: i32) -> i32 {
    if as_json {
        let payload = serde_json::json!({
            "ok": false,
            "exit_code": exit_code,
            "error": {
                "code": code,
                "message": message,
            }
        });
        let _ = write_stdout_epipe_safe(&format!("{payload}\n"));
    } else {
        write_stderr_safe(&format!("{message}\n"));
    }
    exit_code
}

fn stale_summary_json(stale_plan: &StaleSelectionPlan) -> Value {
    let story_paths: Vec<&str> = stale_plan
        .stale_stories
        .iter()
        .map(|s| s.story.as_str())
        .collect();
    serde_json::json!({
        "total_stories": stale_plan.total_stories,
        "proved_stories": stale_plan.proved_stories,
        "outstanding_stories": stale_plan.outstanding_stories,
        "stale_stories": stale_plan.stale_stories,
        "stale_story_paths": story_paths,
        "stale_tests": stale_plan.stale_tests,
    })
}

fn dispatch_test_stale(
    plan: &ParsedPlan,
    opts: &RunCliOptions<'_>,
    live_local: pdd_runtime::LiveLocalOptions,
) -> i32 {
    let as_json = has_flag(&plan.options, "--json");
    let preview = has_flag(&plan.options, "--files");
    let target = opt_str(&plan.options, "--target");

    if live_local.enabled {
        return emit_stale_error(
            as_json,
            "incompatible-options",
            "pdd test --stale cannot be combined with local-proof options.",
            2,
        );
    }

    if let Some(conflict) = [
        "--affected",
        "--base",
        "--lf",
        "--read",
        "--retry",
        "--reconcile",
        "--reconcile-stale",
        "--request",
        "--explain-bindings",
        "--journeys",
        "--blind-build",
        "--screen",
        "--drawing",
        "--step",
        "--scenario-only",
        "--command-manifest",
        "--allow-live-writes",
        "--unsafe-no-sandbox",
        "--dangerously-skip-permissions",
        "--real",
        "--sandbox",
        "--agent-sandbox",
    ]
    .iter()
    .find(|flag| plan.options.contains_key(**flag))
    {
        return emit_stale_error(
            as_json,
            "incompatible-options",
            &format!("pdd test --stale cannot be combined with {conflict}."),
            2,
        );
    }

    if target.is_some_and(|t| t != "code" && t != "both") {
        return emit_stale_error(
            as_json,
            "invalid-target",
            "pdd test --stale supports --target code or --target both.",
            2,
        );
    }

    if target == Some("code") {
        let disallowed = plan.options.keys().any(|k| {
            !matches!(
                k.as_str(),
                "--stale"
                    | "--files"
                    | "--target"
                    | "--json"
                    | "--verbose"
                    | "--ports"
                    | "--no-jit"
                    | "--interpreter-only"
                    | "--ci"
                    | "--approve-workspace"
            )
        });
        if disallowed {
            return emit_stale_error(
                as_json,
                "incompatible-options",
                "pdd test --stale --target code accepts only --files, --json, --verbose, --ports, --ci, --approve-workspace, and Story selections.",
                2,
            );
        }
    } else if target == Some("both") {
        let disallowed = plan.options.keys().any(|k| {
            !matches!(
                k.as_str(),
                "--stale"
                    | "--files"
                    | "--target"
                    | "--json"
                    | "--verbose"
                    | "--ports"
                    | "--fresh"
                    | "--max-calls"
                    | "--timeout"
                    | "--no-jit"
                    | "--interpreter-only"
                    | "--ci"
                    | "--approve-workspace"
            )
        });
        if disallowed {
            return emit_stale_error(
                as_json,
                "incompatible-options",
                "pdd test --stale --target both accepts only --files, --json, --verbose, --ports, --fresh, --max-calls, --timeout, and Story selections.",
                2,
            );
        }
    } else if plan.options.contains_key("--ports") {
        return emit_stale_error(
            as_json,
            "incompatible-options",
            "--ports requires --target code or --target both.",
            2,
        );
    }

    // Enforce forced-interpreter refusal on `--target code` and `--target both` BEFORE early exit
    // so `--stale --target code --interpreter-only` / `--no-jit` never bypasses regular guards.
    if matches!(target, Some("code" | "both"))
        && (has_flag(&plan.options, "--no-jit") || has_flag(&plan.options, "--interpreter-only"))
    {
        if as_json {
            let envelope = serde_json::json!({
                "ok": false,
                "engine": "blocked",
                "error": {
                    "code": "blocked",
                    "message": "forced",
                },
                "prompt_proven": false,
                "exit_code": 1,
            });
            let _ = write_stdout_epipe_safe(&format!("{envelope}\n"));
        }
        write_stderr_safe("blocked: forced\n");
        return 1;
    }

    let Some(root) = git_root(opts.cwd) else {
        return emit_stale_error(
            as_json,
            "no-git-root",
            "No Git project root is available.",
            2,
        );
    };
    let real_root = fs::canonicalize(&root).unwrap_or(root);
    let runtime_policy = match load_runtime_upload_policy(&real_root) {
        Ok(p) => p,
        Err(e) => return emit_stale_error(as_json, e.code(), e.message(), e.exit_code()),
    };
    let orig_exclude_fixtures = plan.operands.is_empty();
    let found = match discover_project_with_runtime_policy(
        &real_root,
        orig_exclude_fixtures,
        &runtime_policy,
    ) {
        Ok(f) => f,
        Err(e) => return emit_stale_error(as_json, "discovery-failed", e.message(), e.exit_code()),
    };

    let candidates: Vec<pdd_core::discovery::MatchedTest> = if plan.operands.is_empty() {
        found.tests().to_vec()
    } else {
        let normalized_words =
            normalize_selection_words(&plan.operands, opts.cwd, &real_root, &found);
        let sel = select_tests(&found, &normalized_words);
        if !sel.unknown().is_empty() || !sel.untested().is_empty() {
            let mut errs = Vec::new();
            for u in sel.unknown() {
                errs.push(format!("Unknown story or test: {u}"));
            }
            for u in sel.untested() {
                errs.push(format!("Story has no test: {u}"));
            }
            return emit_stale_error(as_json, "unknown-story-or-test", &errs.join("\n"), 2);
        }
        sel.selected().to_vec()
    };

    let scope = match target {
        Some("code") => StaleCheckScope::CodeOnly,
        Some("both") => StaleCheckScope::Both,
        _ if has_flag(&plan.options, "--no-jit")
            || has_flag(&plan.options, "--interpreter-only") =>
        {
            StaleCheckScope::PromptOnly
        }
        _ => StaleCheckScope::Auto,
    };

    let code_required_prompts = if scope == StaleCheckScope::Auto {
        super::code_jit::local_code_required_prompts(plan, opts)
    } else {
        BTreeSet::new()
    };

    let stale_plan = plan_stale_stories_with_options(
        &found,
        &candidates,
        scope,
        &code_required_prompts,
        orig_exclude_fixtures,
    );

    let root_opts = RunCliOptions {
        cwd: &real_root,
        ..*opts
    };

    // Enforce Code-Space freshness/safety blockers (`--ci`, `ci-stale`, `conflict`,
    // `failed-contract`, and `--target both` build/start incompatibility) BEFORE any
    // early `"all proved"` exit!
    if !preview {
        let mut check_plan = plan.clone();
        check_plan.options.remove("--stale");
        let candidate_paths: Vec<String> =
            candidates.iter().map(|t| t.path().to_string()).collect();
        if let Some(code) = super::code_jit::check_blockers_for_plan(
            &check_plan,
            &root_opts,
            (!candidate_paths.is_empty()).then_some(candidate_paths.as_slice()),
            !orig_exclude_fixtures,
        ) {
            return code;
        }
    }

    let summary_line = if stale_plan.total_stories == 0 {
        "0 Stories discovered; nothing to run. 0 AI calls.".to_string()
    } else if stale_plan.outstanding_stories == 0 {
        format!(
            "All {} of {} Story(s) already proved; 0 outstanding. 0 AI calls.",
            stale_plan.proved_stories, stale_plan.total_stories
        )
    } else {
        format!(
            "{} of {} Story(s) already proved; {} outstanding Story(s) ({} scenario file(s)). 0 AI calls.",
            stale_plan.proved_stories,
            stale_plan.total_stories,
            stale_plan.outstanding_stories,
            stale_plan.stale_tests.len()
        )
    };

    if preview || stale_plan.outstanding_stories == 0 {
        if as_json {
            let story_paths: Vec<&str> = stale_plan
                .stale_stories
                .iter()
                .map(|s| s.story.as_str())
                .collect();
            let payload = serde_json::json!({
                "repo": real_root.to_string_lossy(),
                "exit_code": 0,
                "summary_line": summary_line,
                "total_stories": stale_plan.total_stories,
                "proved_stories": stale_plan.proved_stories,
                "outstanding_stories": stale_plan.outstanding_stories,
                "stale_stories": stale_plan.stale_stories,
                "stale_story_paths": story_paths,
                "stale_tests": stale_plan.stale_tests,
                "files": stale_plan.stale_tests,
                "rows": [],
                "warnings": [],
            });
            let _ = write_stdout_epipe_safe(&format!("{payload}\n"));
            return 0;
        }
        let mut out = format!("{summary_line}\n");
        if preview && !stale_plan.stale_stories.is_empty() {
            for entry in &stale_plan.stale_stories {
                let test_lbl = if entry.tests.is_empty() {
                    "no scenario test".to_string()
                } else {
                    entry.tests.join(", ")
                };
                out.push_str(&format!(
                    "  outstanding: {} ({}) — {}\n",
                    entry.story,
                    test_lbl,
                    entry.reasons.join("; ")
                ));
            }
        }
        let _ = write_stdout_epipe_safe(&out);
        return 0;
    }

    // Fail closed if any outstanding Story lacks a scenario JSON test (e.g. a newly added
    // Story or a Story whose last scenario was deleted).
    let untested_stories: Vec<&str> = stale_plan
        .stale_stories
        .iter()
        .filter(|s| s.tests.is_empty())
        .map(|s| s.story.as_str())
        .collect();
    if !untested_stories.is_empty() {
        let msg = format!(
            "Outstanding Story(s) have no scenario test: {}.",
            untested_stories.join(", ")
        );
        if as_json {
            let mut payload = stale_summary_json(&stale_plan);
            if let Some(obj) = payload.as_object_mut() {
                obj.insert("ok".to_string(), serde_json::json!(false));
                obj.insert("exit_code".to_string(), serde_json::json!(1));
                obj.insert(
                    "error".to_string(),
                    serde_json::json!({
                        "code": "untested-story",
                        "message": msg,
                    }),
                );
            }
            let _ = write_stdout_epipe_safe(&format!("{payload}\n"));
        } else {
            write_stderr_safe(&format!("{msg}\n"));
        }
        return 1;
    }

    if let Some(code) = refuse_missing_index(found.tests(), as_json, |path| {
        stale_plan
            .stale_tests
            .iter()
            .any(|selected| selected == path)
    }) {
        return code;
    }

    if !as_json {
        write_stderr_safe(&format!(
            "{} of {} Story(s) already proved; running {} outstanding Story(s)...\n",
            stale_plan.proved_stories, stale_plan.total_stories, stale_plan.outstanding_stories
        ));
    }

    let stale_meta = stale_summary_json(&stale_plan);
    let mut scoped = plan.clone();
    scoped.options.remove("--stale");
    scoped.operands = stale_plan
        .stale_stories
        .iter()
        .map(|s| s.story.clone())
        .collect();
    let jit_extras = super::code_jit::CodeJitExtras {
        exclude_fixture_projects: Some(orig_exclude_fixtures),
        stale_summary: as_json.then_some(&stale_meta),
    };

    if target == Some("code") {
        if let Some(code) = super::code_jit::dispatch_with_selection_extras(
            &scoped,
            &root_opts,
            None,
            Some(stale_plan.stale_tests.as_slice()),
            false,
            jit_extras,
        ) {
            return code;
        }
        let code_opts = CodeTestOptions {
            ports: opt_str(&scoped.options, "--ports").map(String::from),
            exclude_fixture_projects: Some(orig_exclude_fixtures),
            stale_summary: as_json.then_some(stale_meta),
            ..CodeTestOptions::default()
        };
        return run_compiled_test_with_options(
            &real_root,
            &scoped.operands,
            as_json,
            has_flag(&scoped.options, "--verbose"),
            &code_opts,
            opts.env,
        );
    }

    if target == Some("both") {
        let tb_opts = TargetBothOptions {
            json: as_json,
            verbose: has_flag(&scoped.options, "--verbose"),
            ports: opt_str(&scoped.options, "--ports").map(String::from),
            fresh: has_flag(&scoped.options, "--fresh"),
            max_calls: opt_u64(&scoped.options, "--max-calls"),
            timeout_secs: opt_minutes_to_secs(&scoped.options, "--timeout"),
            exclude_fixture_projects: Some(orig_exclude_fixtures),
            stale_summary: as_json.then_some(stale_meta),
        };
        return run_target_both(&real_root, &scoped.operands, &tb_opts, opts.env);
    }

    if let Some(code) = super::code_jit::dispatch_with_selection_extras(
        &scoped,
        &root_opts,
        None,
        Some(stale_plan.stale_tests.as_slice()),
        false,
        jit_extras,
    ) {
        return code;
    }

    let mut check_opts = build_test_check_options(&scoped);
    check_opts.exclude_fixture_projects = Some(orig_exclude_fixtures);
    let ext = CheckOptionsExt {
        base: check_opts,
        retry_unresolved: None,
        live_local,
        skip_auto_reconcile: false,
        suppress_stdout: as_json,
        real_code: super::code_jit::real_code_handoff(&scoped, &root_opts, true),
        whole_repo_verification: false,
    };
    if as_json {
        let mut run = run_check_ext_captured(&real_root, &scoped.operands, &ext, opts.env);
        if run.exit_code == 0 {
            run.save_prompt_verification();
        } else if run.exit_code == 1 {
            run.save_prompt_failure();
        }
        if let Some(raw) = run.stdout {
            let merged = merge_json_object(&raw, &stale_meta);
            let _ = write_stdout_epipe_safe(&format!("{merged}\n"));
        }
        return run.exit_code;
    }
    let exit_code = run_check_ext(&real_root, &scoped.operands, &ext, opts.env);
    if exit_code == 0 {
        emit_selected_stage1_live_hint(&real_root, &scoped.operands, opts.env);
    }
    exit_code
}

/// Read-only single-request lookup for `pdd test --request <UUID>` (0 AI calls, never submits work).
fn dispatch_test_request(req_id: &str, json: bool, opts: &RunCliOptions<'_>) -> i32 {
    run_request_mode(req_id, json, opts.cwd, opts.env)
}

const CALL_ONLY_TRY_FLAGS: &[&str] = &["--input", "--input-file", "--stdin", "--prompt", "--json"];

const CALL_INCOMPATIBLE_TRY_FLAGS: &[&str] = &[
    "--serve",
    "--host-mode",
    "--surfaces",
    "--allow-origins",
    "--trust-proxy",
    "--serve-token",
    "--serve-header",
    "--stop",
    "--save-last",
    "--page",
    "--cli",
    "--shell",
    "--mock",
    "--command-manifest",
    "--allow-live-writes",
    "--unsafe-no-sandbox",
    "--dangerously-skip-permissions",
    "--real",
    "--sandbox",
    "--agent-sandbox",
    "--product",
    "--parts",
    "--journey",
    "--tab",
    "--maintenance-timeout",
    "--fail-fast",
    "--no-open",
    "--direct",
    "--no-wait",
    "--interactive",
    "--wait",
    "--data",
    "--show-data",
    "--auto-rollover",
];

pub(crate) fn dispatch_try(
    plan: &ParsedPlan,
    opts: &RunCliOptions<'_>,
    jit_shell: Option<&pdd_runtime::JitShellContext>,
) -> i32 {
    if (plan.command_id == "door.check" || plan.options.contains_key("--door-check"))
        && !plan.options.contains_key("--call")
    {
        write_stderr_safe("Door checks require --call OP.\n");
        return 2;
    }
    if plan.options.contains_key("--call") {
        return dispatch_try_call(plan, opts);
    }
    for flag in CALL_ONLY_TRY_FLAGS {
        if plan.options.contains_key(*flag) {
            write_stderr_safe(&format!(
                "{flag} requires --call <operation>. Run pdd . --help.\n"
            ));
            return 2;
        }
    }

    let live_local = match validate_live_local_plan(plan, opts.cwd, false) {
        Ok(ll) => ll,
        Err(code) => return code,
    };

    let try_opts = build_try_options(plan);
    if has_flag(&plan.options, "--auto-rollover") && try_opts.serve.is_none() {
        write_stderr_safe("--auto-rollover requires --serve.\n");
        return 2;
    }
    let host_mode = opt_str(&plan.options, "--host-mode").map(String::from);
    if let Some(ref mode) = host_mode {
        if !matches!(mode.as_str(), "mcp-app" | "web" | "embed") {
            write_stderr_safe(&format!(
                "Invalid value \"{mode}\" for --host-mode. Expected: mcp-app, web, embed. Run pdd . --help.\n"
            ));
            return 2;
        }
        if try_opts.serve.is_none() {
            write_stderr_safe("--host-mode requires --serve.\n");
            return 2;
        }
    }
    let surfaces = match opt_str(&plan.options, "--surfaces") {
        Some(raw) => {
            if try_opts.serve.is_none() {
                write_stderr_safe("--surfaces requires --serve.\n");
                return 2;
            }
            let mut items = Vec::new();
            for part in raw.split(',') {
                let trimmed = part.trim();
                let valid_surface_id = !trimmed.is_empty()
                    && trimmed.len() <= 128
                    && trimmed.as_bytes()[0].is_ascii_alphanumeric()
                    && trimmed
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'));
                if !valid_surface_id {
                    write_stderr_safe(
                        "Invalid value for --surfaces. Expected a non-empty comma-separated list of valid surface identifiers with no empty items. Run pdd . --help.\n",
                    );
                    return 2;
                }
                if !items.iter().any(|existing: &String| existing == trimmed) {
                    items.push(trimmed.to_string());
                }
            }
            if items.is_empty() {
                write_stderr_safe(
                    "Invalid value for --surfaces. Expected a non-empty comma-separated list of valid surface identifiers with no empty items. Run pdd . --help.\n",
                );
                return 2;
            }
            Some(items.join(","))
        }
        None => None,
    };
    if host_mode.is_some() || surfaces.is_some() {
        for flag in [
            "--stop",
            "--no-wait",
            "--cli",
            "--shell",
            "--save-last",
            "--page",
            "--tab",
            "--direct",
            "--product",
            "--data",
            "--show-data",
            "--quiet",
            "-q",
            "--sandbox",
            "--real",
            "--agent-sandbox",
            "--command-manifest",
            "--allow-live-writes",
            "--dangerously-skip-permissions",
            "--unsafe-no-sandbox",
            "--agent",
            "--ports",
        ] {
            if plan.options.contains_key(flag) {
                let which = if host_mode.is_some() {
                    "--host-mode"
                } else {
                    "--surfaces"
                };
                write_stderr_safe(&format!("{which} cannot be combined with {flag}.\n"));
                return 2;
            }
        }
        if host_mode.as_deref() == Some("mcp-app")
            && (has_flag(&plan.options, "--trust-proxy")
                || plan.options.contains_key("--allow-origins")
                || plan.options.contains_key("--serve-token")
                || plan.options.contains_key("--serve-header"))
        {
            write_stderr_safe(
                "--host-mode mcp-app requires an isolated listener (omit --trust-proxy, --allow-origins, --serve-token, and --serve-header).\n",
            );
            return 2;
        }
    }
    let serve_options = ServeOptions {
        allow_origins: opt_str(&plan.options, "--allow-origins").map(String::from),
        trust_proxy: has_flag(&plan.options, "--trust-proxy"),
        serve_token: opt_str(&plan.options, "--serve-token").map(String::from),
        serve_header: opt_str(&plan.options, "--serve-header").map(String::from),
        explicit_port: opt_str(&plan.options, "--serve").is_some(),
        auto_rollover: has_flag(&plan.options, "--auto-rollover"),
        host_mode,
        surfaces,
    };

    if live_local.enabled {
        if let Some(note) = should_fallback_auto_try_to_mocked(
            plan,
            opts.cwd,
            opts.env,
            opts.stdin_is_tty,
            try_opts.no_open,
        ) {
            if !try_opts.quiet {
                write_stderr_safe(&format!("{note}\n"));
            }
            let ext = TryOptionsExt {
                base: try_opts,
                serve_options,
                live_local: LiveLocalOptions::default(),
                real_code: None,
                allow_unverified_real_code: false,
                jit_shell: jit_shell.cloned(),
            };
            let exit_code = run_try_ext(opts.cwd, &plan.operands, &ext, opts.env);
            if exit_code == 0
                && !ext.base.quiet
                && !ext.base.stop
                && !ext.base.save_last
                && !plan
                    .operands
                    .iter()
                    .any(|w| w.to_ascii_lowercase().ends_with(".prompt.md"))
            {
                emit_selected_stage1_live_hint(opts.cwd, &plan.operands, opts.env);
            }
            return exit_code;
        }
        let run_prompt_try = |manifest_path: Option<&Path>,
                              scoped_operands: &[String],
                              bridge_env: &BTreeMap<String, String>,
                              _max_total_calls_override: Option<u64>|
         -> PromptBridgeRunOutput {
            let ll = match manifest_path {
                Some(path) => {
                    let mut ll = live_local.clone();
                    ll.command_manifest = Some(path.to_string_lossy().into_owned());
                    ll
                }
                None => LiveLocalOptions::default(),
            };
            let ext = TryOptionsExt {
                base: try_opts.clone(),
                serve_options: serve_options.clone(),
                live_local: ll,
                real_code: None,
                allow_unverified_real_code: false,
                jit_shell: jit_shell.map(|c| pdd_runtime::JitShellContext {
                    enabled: false,
                    door_marker_path: c.door_marker_path.clone(),
                    ..Default::default()
                }),
            };
            PromptBridgeRunOutput::from_exit(run_try_ext(
                opts.cwd,
                scoped_operands,
                &ext,
                bridge_env,
            ))
        };
        return run_live_local_cli_invocation_with_prompt_bridge(
            plan,
            opts.cwd,
            opts.env,
            &live_local,
            None,
            Some(PromptSpaceBridgeConfig {
                kind: PromptSpaceLiveKind::Try,
                operands: &plan.operands,
                run_fn: &run_prompt_try,
            }),
        );
    }

    if let Some(code) = super::code_jit::dispatch(plan, opts, None) {
        return code;
    }
    let is_standalone_prompt = plan
        .operands
        .iter()
        .any(|w| w.to_ascii_lowercase().ends_with(".prompt.md"));
    let quiet_try = try_opts.quiet
        || try_opts.stop
        || try_opts.save_last
        || try_opts.cli
        || try_opts.shell
        || try_opts.page
        || try_opts.serve.is_some()
        || plan.options.contains_key("--data")
        || plan.options.contains_key("--show-data");
    let ext = TryOptionsExt {
        base: try_opts,
        serve_options,
        live_local,
        real_code: super::code_jit::real_code_handoff(plan, opts, false),
        allow_unverified_real_code: false,
        jit_shell: jit_shell.cloned(),
    };
    let exit_code = run_try_ext(opts.cwd, &plan.operands, &ext, opts.env);
    if exit_code == 0 && !quiet_try && !is_standalone_prompt {
        emit_selected_stage1_live_hint(opts.cwd, &plan.operands, opts.env);
    }
    exit_code
}

fn emit_call_input_error(json: bool, code: &str, message: &str) -> i32 {
    if json {
        let envelope = serde_json::json!({
            "ok": false,
            "error": {
                "code": code,
                "message": message,
            }
        });
        let _ = write_stdout_epipe_safe(&format!("{envelope}\n"));
    } else {
        write_stderr_safe(&format!("{message}\n"));
    }
    2
}

fn dispatch_try_call(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let json = has_flag(&plan.options, "--json");
    let quiet = has_flag(&plan.options, "--quiet") || has_flag(&plan.options, "-q");
    for flag in CALL_INCOMPATIBLE_TRY_FLAGS {
        if plan.options.contains_key(*flag) {
            return emit_call_input_error(
                json,
                "incompatible_options",
                &format!("{flag} cannot be combined with --call. Run pdd . --help."),
            );
        }
    }
    if plan.operands.len() > 1 {
        return emit_call_input_error(
            json,
            "unexpected_arguments",
            "pdd --call accepts one <STORY|PROMPT.md> target (pass arguments via --input, --input-file, or --stdin).",
        );
    }
    let target = plan.operands.first().map(String::as_str).unwrap_or("");
    let operation = opt_str(&plan.options, "--call").unwrap_or("");
    let input_json = opt_str(&plan.options, "--input");
    let input_file = opt_str(&plan.options, "--input-file");
    let stdin_flag = has_flag(&plan.options, "--stdin");
    let prompt_opt = opt_str(&plan.options, "--prompt");
    let fresh = has_flag(&plan.options, "--fresh");
    let new_session = has_flag(&plan.options, "--new");
    let max_calls = opt_u64(&plan.options, "--max-calls");

    let checked = plan_headless_call(&HeadlessCallPlanRequest {
        target,
        operation,
        input_json,
        input_file,
        stdin: stdin_flag,
        prompt: prompt_opt,
        fresh,
        new_session,
        max_calls: max_calls.map(|n| n as i64),
        json,
        quiet,
    });
    if !checked.ok {
        let code = checked.error_code.as_deref().unwrap_or("invalid_input");
        let message = match code {
            "missing_target_or_operation" => {
                "pdd --call requires <STORY|PROMPT.md> and --call <operation>. Run pdd . --help."
            }
            "conflicting_input_sources" => {
                "Choose at most one of --input, --input-file, or --stdin."
            }
            "invalid_prompt_path" => {
                "--prompt must be a clean repository-relative path without '..' segments."
            }
            "invalid_max_calls" => "--max-calls must be an integer from 1 to 10000.",
            _ => "Invalid arguments for pdd --call. Run pdd . --help.",
        };
        return emit_call_input_error(json, code, message);
    }

    let parsed_input: Value = match checked.input_source.as_deref() {
        Some("inline") => match serde_json::from_str(input_json.unwrap_or("")) {
            Ok(v) => v,
            Err(err) => {
                return emit_call_input_error(
                    json,
                    "invalid_json",
                    &format!("--input is not valid JSON: {err}"),
                );
            }
        },
        Some("file") => {
            let raw_path = input_file.unwrap_or("");
            let path = Path::new(raw_path);
            let full = if path.is_absolute() {
                path.to_path_buf()
            } else {
                opts.cwd.join(path)
            };
            let text = match fs::read_to_string(&full) {
                Ok(t) => t,
                Err(err) => {
                    return emit_call_input_error(
                        json,
                        "input_file_unreadable",
                        &format!("Could not read --input-file \"{raw_path}\": {err}"),
                    );
                }
            };
            match serde_json::from_str(&text) {
                Ok(v) => v,
                Err(err) => {
                    return emit_call_input_error(
                        json,
                        "invalid_json",
                        &format!("--input-file \"{raw_path}\" is not valid JSON: {err}"),
                    );
                }
            }
        }
        Some("stdin") => {
            let mut text = String::new();
            if let Err(err) = io::stdin().read_to_string(&mut text) {
                return emit_call_input_error(
                    json,
                    "stdin_unreadable",
                    &format!("Could not read JSON from stdin: {err}"),
                );
            }
            if text.trim().is_empty() {
                return emit_call_input_error(
                    json,
                    "invalid_json",
                    "--stdin requires a JSON payload on standard input.",
                );
            }
            match serde_json::from_str(&text) {
                Ok(v) => v,
                Err(err) => {
                    return emit_call_input_error(
                        json,
                        "invalid_json",
                        &format!("Standard input is not valid JSON: {err}"),
                    );
                }
            }
        }
        _ => serde_json::json!({}),
    };

    let req = CallRequest {
        target: target.trim().to_string(),
        operation: operation.trim().to_string(),
        input: parsed_input,
        prompt: checked.prompt,
        fresh,
        new_session,
        max_calls,
        json,
        quiet,
        no_repo_metadata: has_flag(&plan.options, "--no-repo-metadata"),
    };
    super::code_jit::dispatch(plan, opts, Some(&req))
        .unwrap_or_else(|| run_call(opts.cwd, &req, opts.env))
}

pub(crate) fn dispatch_draw(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let check = has_flag(&plan.options, "--check");
    let json = has_flag(&plan.options, "--json");
    let verbose = has_flag(&plan.options, "--verbose");
    let theme_str = opt_str(&plan.options, "--theme").unwrap_or("auto");
    let Some(theme) = Theme::parse(theme_str) else {
        write_stderr_safe(&format!(
            "pdd draw: unsupported --theme value {theme_str:?}\n"
        ));
        return 2;
    };
    let out_dir = opt_str(&plan.options, "--out-dir").map(std::path::PathBuf::from);

    let targets: Vec<std::path::PathBuf> = if plan.operands.is_empty() && out_dir.is_some() {
        let root = git_root(opts.cwd).unwrap_or_else(|| opts.cwd.to_path_buf());
        let local_prompts = opts.cwd.join("prompts");
        let repo_prompts = root.join("prompts");
        vec![if local_prompts.is_dir() {
            local_prompts
        } else if repo_prompts.is_dir() {
            repo_prompts
        } else {
            opts.cwd.to_path_buf()
        }]
    } else {
        plan.operands.iter().map(std::path::PathBuf::from).collect()
    };

    let report = match draw_paths_in(
        opts.cwd,
        &targets,
        &DrawOptions {
            check,
            theme,
            out_dir,
        },
    ) {
        Ok(r) => r,
        Err(err) => {
            if json {
                let payload = serde_json::json!({
                    "schema_version": "pdd.draw.v1",
                    "ok": false,
                    "check": check,
                    "error": err.message,
                });
                let _ = write_stdout_epipe_safe(&format!("{payload}\n"));
            } else {
                write_stderr_safe(&format!("pdd draw: {}\n", err.message));
            }
            return 2;
        }
    };

    for warning in &report.warnings {
        write_stderr_safe(&format!("{warning}\n"));
    }

    let sparse_scope = if targets.is_empty() {
        "processed cards in the selected worktree"
    } else {
        "processed cards for the requested targets"
    };
    let sparse_note = sparse_scope_note(report.sparse_excluded_paths, sparse_scope);
    if json {
        let mut payload = serde_json::json!({
            "schema_version": "pdd.draw.v1",
            "ok": report.ok,
            "check": report.check,
            "written": report.written,
            "unchanged": report.unchanged,
            "fresh": report.fresh,
            "stale": report.stale,
            "missing": report.missing,
            "orphan": report.orphan,
            "failed": report.failed,
            "cards": report.cards,
            "skipped": report.skipped,
        });
        if let Some(note) = sparse_note {
            payload["sparse_excluded_paths"] = report.sparse_excluded_paths.into();
            payload["notes"] = serde_json::json!([note]);
        }
        let _ = write_stdout_epipe_safe(&format!("{payload}\n"));
        return if report.ok { 0 } else { 1 };
    }
    if let Some(note) = sparse_note {
        let _ = write_stdout_epipe_safe(&format!("{note}\n"));
    }

    let card_id = |card: &pdd_draw::CardReport| -> String {
        if card.id.is_empty() {
            let fallback = if !card.prompt_path.as_os_str().is_empty() {
                &card.prompt_path
            } else {
                &card.svg_path
            };
            fallback
                .file_name()
                .map(|s| s.to_string_lossy().into_owned())
                .unwrap_or_default()
        } else {
            card.id.clone()
        }
    };
    let status_label = |status: &CardStatus| -> &'static str {
        match status {
            CardStatus::Written => "WRITTEN",
            CardStatus::Unchanged | CardStatus::Fresh => "OK",
            CardStatus::Stale => "STALE",
            CardStatus::Missing => "MISSING",
            CardStatus::Orphan => "ORPHAN",
            CardStatus::Failed => "FAILED",
        }
    };

    if verbose {
        if !report.cards.is_empty() {
            let mut out = format!(
                "{:<28} {:<13} {:>6} {:>7} {:>6} {:>6} {:>9}  {:<22} {:>7} {:>7}  {}\n",
                "prompt",
                "rows",
                "inputs",
                "outputs",
                "merged",
                "on row",
                "crossings",
                "below P / C / S / ports",
                "height",
                "bytes",
                "status"
            );
            for card in &report.cards {
                let rows_col = format!("{} {}", card.entries, card.word);
                let deps_col = format!(
                    "{} / {} / {} / {}",
                    card.deps[0], card.deps[1], card.deps[2], card.deps[3]
                );
                let id_col = card_id(card);
                out.push_str(&format!(
                    "{id_col:<28} {rows_col:<13} {:>6} {:>7} {:>6} {:>6} {:>9}  {deps_col:<22} {:>5}px {:>7}  {}\n",
                    card.inputs,
                    card.outputs,
                    card.merged,
                    card.inline,
                    card.crossings,
                    card.height,
                    card.bytes,
                    status_label(&card.status),
                ));
                for pr in card.problems.iter().take(8) {
                    out.push_str(&format!("     - {pr}\n"));
                }
            }
            let _ = write_stdout_epipe_safe(&out);
        }
        for sk in &report.skipped {
            let rel = sk.path.strip_prefix(opts.cwd).unwrap_or(&sk.path).display();
            let _ = write_stdout_epipe_safe(&format!("skipped, no card: {rel} ({})\n", sk.reason));
        }
    } else {
        let mut out = String::new();
        for card in &report.cards {
            let show = match card.status {
                CardStatus::Fresh | CardStatus::Unchanged => false,
                CardStatus::Written => !check,
                CardStatus::Stale
                | CardStatus::Missing
                | CardStatus::Orphan
                | CardStatus::Failed => true,
            };
            if show {
                let id_col = card_id(card);
                out.push_str(&format!("{id_col:<32} {}\n", status_label(&card.status)));
                for pr in card.problems.iter().take(8) {
                    out.push_str(&format!("  - {pr}\n"));
                }
            }
        }
        if !out.is_empty() {
            let _ = write_stdout_epipe_safe(&out);
        }
    }

    if report.ok {
        if verbose {
            let _ = write_stdout_epipe_safe("all cards OK\n");
        } else if check {
            let skipped_note = if report.skipped.is_empty() {
                String::new()
            } else {
                format!(" ({} skipped)", report.skipped.len())
            };
            let card_word = if report.fresh == 1 { "card" } else { "cards" };
            let _ = write_stdout_epipe_safe(&format!(
                "Draw check OK: {} {card_word} valid and fresh{skipped_note}.\n",
                report.fresh
            ));
        } else {
            let skipped_note = if report.skipped.is_empty() {
                String::new()
            } else {
                format!(", {} skipped", report.skipped.len())
            };
            let _ = write_stdout_epipe_safe(&format!(
                "Draw OK: {} written, {} unchanged{skipped_note} (all cards OK)\n",
                report.written, report.unchanged
            ));
        }
        0
    } else {
        if report.stale > 0 || report.missing > 0 {
            let _ = write_stdout_epipe_safe(&format!(
                "{} stale, {} missing. Run: pdd draw\n",
                report.stale, report.missing
            ));
        }
        if report.orphan > 0 {
            let _ = write_stdout_epipe_safe(&format!(
                "{} orphan .prompt.svg cards found (remove stale card files)\n",
                report.orphan
            ));
        }
        if report.failed > 0 {
            let _ = write_stdout_epipe_safe(&format!("{} cards FAILED\n", report.failed));
        }
        1
    }
}

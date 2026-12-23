// Prompt: prompts/cli/pdd-cli.prompt.md

//! Dispatch handlers for core authoring, lint, prove, test, and direct prompt execution commands.

use super::ai_lint::dispatch_adaptive_ai_lint;
use crate::catalog::{NAME_LINT, NAME_TEST};
use crate::dispatch::RunCliOptions;
use crate::parser::{OptionValue, ParsedPlan};
use pdd_core::discovery::{
    discover_project, discover_project_with_runtime_policy, is_non_code_pdd_or_doc_path,
    is_shared_config_manifest, is_story_path, is_test_folder_json, plan_affected_ci_scope,
    prompt_markdown_targets, read_prompt, AffectedCiMode, AffectedCiScopePlan, DiscoveredProject,
    MatchedTest,
};
use pdd_core::ownership::{find_owners, run_owner};
use pdd_core::runtime_scope::{
    ensure_no_allowlisted_symlinks, load_runtime_include, load_runtime_upload_policy,
    parse_runtime_upload_policy_json, validate_runtime_include_paths, RuntimeScopeError,
};
use pdd_core::status::{run_status_with_options, StatusRequest};
use pdd_draw::{draw_paths_in, CardStatus, DrawOptions, Theme};
use pdd_infra::git::{
    git_exec, git_root, merge_base, resolve_default_base_ref, sparse_scope_note, split_null_tokens,
};
use pdd_infra::path::{join_posix, posix_dirname};
use pdd_infra::redact::cause_text;
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use pdd_lint::runner::{run_local_lint_with_opts, LocalLintOptions, LocalLintRequest};
use pdd_lint::ui::screen_compare::{format_screen_comparison, run_screen_compare_with_options};
use pdd_lint::vector_export::{run_vector_export, VectorExportRequest, DEFAULT_EXPORT_MAX_STEPS};
use pdd_prove::{run_prove_with_options, ProveOptions, ProveRequest};
use pdd_runtime::{
    is_valid_uuid, plan_headless_call, run_blind_build, run_call, run_check, run_check_ext,
    run_compiled_test_with_options, run_compiled_test_with_verbose, run_request_mode,
    run_target_both, run_try_ext, BlindBuildOptions, CallRequest, CheckOptions, CheckOptionsExt,
    CodeTestOptions, HeadlessCallPlanRequest, LiveLocalOptions, ServeOptions, TargetBothOptions,
    TryOptions, TryOptionsExt, LF_CACHE_RESET_UNSUPPORTED, RETRY_UNRESOLVED_UNSUPPORTED,
    STEP_MODE_UNSUPPORTED, STEP_TARGET_REQUIRED,
};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::fs;
use std::io::{self, Read};
use std::path::Path;

const LINT_FORBIDDEN_TEST_FLAGS: &[&str] = &[
    "--live-local",
    "--command-manifest",
    "--allow-live-writes",
    "--affected",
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

fn is_standalone_program_target(word: &str) -> bool {
    word.to_ascii_lowercase().ends_with(".prompt.md")
}

fn validate_live_local_plan(
    plan: &ParsedPlan,
    cwd: &Path,
    is_check: bool,
) -> Result<LiveLocalOptions, i32> {
    let enabled = has_flag(&plan.options, "--live-local");
    let manifest = opt_str(&plan.options, "--command-manifest").map(String::from);
    let allow_live_writes = has_flag(&plan.options, "--allow-live-writes");
    if !enabled {
        if plan.options.contains_key("--command-manifest")
            || plan.options.contains_key("--allow-live-writes")
        {
            write_stderr_safe("--command-manifest and --allow-live-writes require --live-local.\n");
            return Err(2);
        }
        return Ok(LiveLocalOptions::default());
    }
    if manifest.as_deref().is_none_or(|s| s.trim().is_empty()) {
        write_stderr_safe(
            "--live-local requires an explicit --command-manifest path and Boolean write flag.\n",
        );
        return Err(2);
    }
    let incompatible = if is_check {
        LIVE_LOCAL_INCOMPATIBLE_TEST_FLAGS
    } else {
        LIVE_LOCAL_INCOMPATIBLE_TRY_FLAGS
    };
    if incompatible.iter().any(|f| plan.options.contains_key(*f)) {
        if is_check {
            write_stderr_safe(&format!(
                "This option combination is unavailable with --live-local. Run pdd {NAME_TEST} --help.\n"
            ));
        } else {
            write_stderr_safe(
                "This option combination is unavailable with --live-local. Live Prompt Interpreter sessions must stay in the foreground.\n",
            );
        }
        return Err(2);
    }
    if !is_check {
        let standalone_arg = plan
            .operands
            .iter()
            .any(|w| is_standalone_program_target(w));
        let solo_no_stories = plan.operands.is_empty()
            && git_root(cwd).is_some_and(|r| {
                discover_project(&r, false).is_ok_and(|proj| proj.tests().is_empty())
            });
        if standalone_arg || solo_no_stories {
            write_stderr_safe(
                "--live-local applies to Story runs, not standalone .prompt.md targets.\n",
            );
            return Err(2);
        }
    }
    if let Some(ref mpath) = manifest {
        let p = Path::new(mpath);
        if p.is_absolute() && !p.is_file() {
            write_stderr_safe("live-local-manifest-invalid\n");
            return Err(2);
        }
    }
    Ok(LiveLocalOptions {
        enabled: true,
        command_manifest: manifest,
        allow_live_writes,
    })
}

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

fn opt_u64(options: &BTreeMap<String, OptionValue>, key: &str) -> Option<u64> {
    opt_str(options, key).and_then(|s| s.parse::<u64>().ok())
}

fn opt_minutes_to_secs(options: &BTreeMap<String, OptionValue>, key: &str) -> Option<u64> {
    opt_u64(options, key).map(|mins| mins.saturating_mul(60))
}

/// Build `CheckOptions` for `pdd lint --remote`, converting CLI `--timeout MIN` to seconds.
pub fn build_lint_remote_check_options(plan: &ParsedPlan) -> CheckOptions {
    CheckOptions {
        lint_only: true,
        scenario_only: has_flag(&plan.options, "--scenario-only"),
        local_only: false,
        remote: has_flag(&plan.options, "--remote"),
        details: has_flag(&plan.options, "--details"),
        json: has_flag(&plan.options, "--json"),
        max_calls: opt_u64(&plan.options, "--max-calls"),
        timeout_secs: opt_minutes_to_secs(&plan.options, "--timeout"),
        maintenance_timeout_secs: opt_u64(&plan.options, "--maintenance-timeout"),
        fail_fast: has_flag(&plan.options, "--fail-fast"),
        ..CheckOptions::default()
    }
}

/// Build `CheckOptions` for `pdd test`, converting CLI `--timeout MIN` and
/// `--batch-timeout MIN` from minutes to seconds.
pub fn build_test_check_options(plan: &ParsedPlan) -> CheckOptions {
    let read_opt = plan
        .options
        .get("--read")
        .map(|v| v.as_str().map(String::from));
    let journeys_opt = plan
        .options
        .get("--journeys")
        .map(|v| v.as_str().map(String::from));

    CheckOptions {
        lint_only: false,
        scenario_only: has_flag(&plan.options, "--scenario-only"),
        local_only: false,
        remote: false,
        affected: has_flag(&plan.options, "--affected"),
        affected_base_sha: None,
        journeys: journeys_opt,
        files: has_flag(&plan.options, "--files"),
        explain_bindings: has_flag(&plan.options, "--explain-bindings"),
        read: read_opt,
        retry: opt_str(&plan.options, "--retry").map(String::from),
        reconcile: None,
        reconcile_stale: false,
        last_failed: has_flag(&plan.options, "--lf"),
        fresh: has_flag(&plan.options, "--fresh"),
        cache_clear: has_flag(&plan.options, "--cache-clear"),
        details: has_flag(&plan.options, "--details") || has_flag(&plan.options, "--verbose"),
        json: has_flag(&plan.options, "--json"),
        no_open: has_flag(&plan.options, "--no-open"),
        no_repo_metadata: has_flag(&plan.options, "--no-repo-metadata"),
        max_calls: opt_u64(&plan.options, "--max-calls"),
        max_total_calls: opt_u64(&plan.options, "--max-total-calls"),
        timeout_secs: opt_minutes_to_secs(&plan.options, "--timeout"),
        batch_timeout_secs: opt_minutes_to_secs(&plan.options, "--batch-timeout"),
        maintenance_timeout_secs: opt_u64(&plan.options, "--maintenance-timeout"),
        fail_fast: has_flag(&plan.options, "--fail-fast"),
        no_restart_replacement: has_flag(&plan.options, "--no-restart-replacement"),
        single_request: has_flag(&plan.options, "--single-request"),
        steps: opt_list(&plan.options, "--step"),
        poll_ms: None,
    }
}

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
        data_file: opt_str(&plan.options, "--data").map(String::from),
        show_data: has_flag(&plan.options, "--show-data"),
        quiet: has_flag(&plan.options, "--quiet") || has_flag(&plan.options, "-q"),
    }
}

pub(crate) fn dispatch_status(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    run_status_with_options(StatusRequest {
        cwd: opts.cwd,
        paths: &plan.operands,
        files: has_flag(&plan.options, "--files"),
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
        "--live-local",
        "--target",
    ];
    let route_conflicts = if lint {
        &[
            "--ai",
            "--graph",
            "--diff",
            "--base",
            "--no-git",
            "--fix",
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

    if has_flag(&plan.options, "--graph") {
        let extra = plan
            .options
            .keys()
            .any(|k| !matches!(k.as_str(), "--lint" | "--graph" | "--json" | "--no-git"));
        if extra || !plan.operands.is_empty() {
            write_stderr_safe(&format!(
                "pdd {NAME_LINT} --graph prints the graph of the whole repository, so it takes no targets. It accepts only --no-git and --json.\n"
            ));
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

    if is_remote {
        if max_warnings.is_some() {
            write_stderr_safe(&format!(
                "pdd {NAME_LINT} --remote does not support --fail-on-warning or --max-warnings. Use offline pdd {NAME_LINT} with these flags.\n"
            ));
            return 2;
        }
        if has_flag(&plan.options, "--fix") {
            write_stderr_safe(&format!(
                "pdd {NAME_LINT} --remote does not support --fix. Use offline pdd {NAME_LINT} --fix instead.\n"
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
    run_local_lint_with_opts(
        &req,
        LocalLintOptions {
            no_git,
            metrics: has_flag(&plan.options, "--metrics"),
            max_warnings,
            fix: has_flag(&plan.options, "--fix"),
        },
    )
}

pub(crate) fn dispatch_test(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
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
        // --screen, --request, --live-local) are ruled out so mode-specific errors stay clear.
        let is_other_mode = plan.options.contains_key("--target")
            || plan.options.contains_key("--blind-build")
            || plan.options.contains_key("--screen")
            || plan.options.contains_key("--drawing")
            || plan.options.contains_key("--look")
            || plan.options.contains_key("--full-page")
            || plan.options.contains_key("--request")
            || plan.options.contains_key("--live-local");
        if !is_other_mode && plan.operands.len() != 1 {
            write_stderr_safe(STEP_TARGET_REQUIRED);
            return 2;
        }
    }

    let explicit_base = opt_str(&plan.options, "--base");
    if explicit_base.is_some()
        && (!has_flag(&plan.options, "--affected")
            || [
                "--read",
                "--retry",
                "--explain-bindings",
                "--bind-criteria",
                "--journeys",
            ]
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
            || plan
                .options
                .keys()
                .any(|k| !matches!(k.as_str(), "--reconcile" | "--json"));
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
            || plan
                .options
                .keys()
                .any(|k| !matches!(k.as_str(), "--reconcile-stale" | "--json"));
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
            || plan
                .options
                .keys()
                .any(|k| !matches!(k.as_str(), "--request" | "--json"));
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

    if plan.options.contains_key("--screen")
        || plan.options.contains_key("--drawing")
        || has_flag(&plan.options, "--look")
        || has_flag(&plan.options, "--full-page")
    {
        let disallowed = !plan.operands.is_empty()
            || plan.options.keys().any(|k| {
                !matches!(
                    k.as_str(),
                    "--screen" | "--drawing" | "--look" | "--full-page" | "--json"
                )
            });
        let (Some(url), Some(drawing)) = (
            opt_str(&plan.options, "--screen"),
            opt_str(&plan.options, "--drawing"),
        ) else {
            write_stderr_safe(
                "Use pdd test --screen URL --drawing PATH [--look] [--full-page] [--json].\n",
            );
            return 2;
        };
        if disallowed {
            write_stderr_safe("This mix of options does not work together. Run pdd test --help.\n");
            return 2;
        }
        let look = has_flag(&plan.options, "--look");
        let full_page = has_flag(&plan.options, "--full-page");
        let as_json = has_flag(&plan.options, "--json");
        match run_screen_compare_with_options(url, drawing, look, full_page, opts.cwd, opts.env) {
            Ok(report) => {
                let text = if as_json {
                    serde_json::to_string_pretty(&report).unwrap_or_else(|_| "{}".to_string())
                } else {
                    format_screen_comparison(&report)
                };
                let _ = write_stdout_epipe_safe(&format!("{text}\n"));
                return report.exit_code;
            }
            Err(err) => {
                write_stderr_safe(&format!("{}\n", err.message));
                return err.exit_code;
            }
        }
    }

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
        let bb_opts = BlindBuildOptions {
            builds: opt_u64(&plan.options, "--builds").unwrap_or(1) as u8,
            agent: opt_str(&plan.options, "--agent").map(String::from),
            timeout_mins: opt_u64(&plan.options, "--timeout").unwrap_or(30),
            resume: opt_str(&plan.options, "--resume").map(String::from),
            json: has_flag(&plan.options, "--json"),
        };
        return run_blind_build(opts.cwd, &plan.operands, &bb_opts, opts.env);
    }

    if opt_str(&plan.options, "--target") == Some("code") {
        let disallowed = plan.options.keys().any(|k| {
            !matches!(
                k.as_str(),
                "--target" | "--json" | "--verbose" | "--ports" | "--affected" | "--base"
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
            let changed = if let Some(base_ref) = explicit_base {
                let result = explicit_affected_anchor(&real_root, base_ref)
                    .and_then(|anchor| collect_changed_files(&real_root, &anchor));
                match result {
                    Ok(changed) => changed,
                    Err(message) => {
                        write_stderr_safe(&format!("{message}\n"));
                        return 2;
                    }
                }
            } else {
                let base_ref =
                    resolve_default_base_ref(&real_root).unwrap_or_else(|| "HEAD".to_string());
                collect_changed_files_from_base(&real_root, &base_ref).unwrap_or_default()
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
                affected_fallback_reason: ci_plan.fallback_reason.clone(),
                ..CodeTestOptions::default()
            };
            let words: Vec<String> = match ci_plan.mode {
                AffectedCiMode::PromptOnly => Vec::new(),
                AffectedCiMode::CodeAffected => ci_plan.selected_code_scenarios,
                AffectedCiMode::CodeFull => plan.operands.clone(),
            };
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
            )
        });
        if disallowed {
            write_stderr_safe(
                "pdd test --target both accepts only --fresh, --max-calls, --timeout, --json, --verbose and Story selections.\n",
            );
            return 2;
        }
        let tb_opts = TargetBothOptions {
            json: has_flag(&plan.options, "--json"),
            verbose: has_flag(&plan.options, "--verbose"),
            ports: opt_str(&plan.options, "--ports").map(String::from),
            fresh: has_flag(&plan.options, "--fresh"),
            max_calls: opt_u64(&plan.options, "--max-calls"),
            timeout_secs: opt_minutes_to_secs(&plan.options, "--timeout"),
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

    let run_hosted = |anchor| {
        let mut check_opts = build_test_check_options(plan);
        check_opts.affected_base_sha = anchor;
        let ext = CheckOptionsExt {
            base: check_opts,
            retry_unresolved: None,
            live_local,
            skip_auto_reconcile: false,
            suppress_stdout: false,
        };
        run_check_ext(opts.cwd, &plan.operands, &ext, opts.env)
    };
    if has_flag(&plan.options, "--affected") {
        let preview = has_flag(&plan.options, "--files");
        let Some(root) = git_root(opts.cwd) else {
            if !preview && explicit_base.is_none() {
                return run_hosted(None);
            }
            write_stderr_safe("No Git project root is available.\n");
            return 2;
        };
        let real_root = fs::canonicalize(&root).unwrap_or(root);
        let (base_anchor, changed) = if let Some(base_ref) = explicit_base {
            match explicit_affected_anchor(&real_root, base_ref) {
                Ok(anchor) => match collect_changed_files(&real_root, &anchor) {
                    Ok(changed) => (Some(anchor), changed),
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
        } else {
            let base_ref =
                resolve_default_base_ref(&real_root).unwrap_or_else(|| "HEAD".to_string());
            let anchor = merge_base(&real_root, "HEAD", &base_ref).unwrap_or(base_ref.clone());
            let changed =
                collect_changed_files_from_base(&real_root, &base_ref).unwrap_or_default();
            (Some(anchor), changed)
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
        let selected_paths = select_tests_affected_by_paths(
            &real_root,
            &found,
            found.tests(),
            &changed,
            include_res.include.as_deref(),
            base_anchor.as_deref(),
        );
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
            return run_hosted(explicit_base.and(base_anchor));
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
        if has_flag(&plan.options, "--json") {
            let payload = serde_json::json!({
                "repo": real_root.to_string_lossy(),
                "exit_code": 0,
                "summary_line": format!("{} affected Story test(s). 0 AI calls.", selected_paths.len()),
                "affected_stories": affected_stories,
                "affected_tests": selected_paths,
                "rows": [],
                "files": selected_paths,
                "warnings": [],
            });
            let _ = write_stdout_epipe_safe(&format!("{payload}\n"));
            return 0;
        }
        let mut out = String::from("Affected selection:\n");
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

    run_hosted(None)
}

pub(super) fn refuse_missing_index(
    tests: &[MatchedTest],
    json: bool,
    selected: impl Fn(&str) -> bool,
) -> Option<i32> {
    for test in tests {
        let Some(refusal) = test.short_refusal().filter(|r| {
            r.code() == "invalid-simulation-binding" && r.section().ends_with(".call_index")
        }) else {
            continue;
        };
        let path = test.path();
        if !selected(path) {
            continue;
        }
        if json {
            let mut problem = serde_json::json!(refusal);
            problem["path"] = serde_json::json!(path);
            let report = serde_json::json!({
                "exit_code": 4, "problems": [problem],
                "rows": [{"test": path, "state": "refused", "refusals": [problem]}],
            });
            let _ = write_stdout_epipe_safe(&format!("{report}\n"));
        } else {
            write_stderr_safe(&format!(
                "{path} [{}]: {}\n",
                refusal.code(),
                refusal.message()
            ));
        }
        return Some(4);
    }
    None
}

/// Read-only single-request lookup for `pdd test --request <UUID>` (0 AI calls, never submits work).
fn dispatch_test_request(req_id: &str, json: bool, opts: &RunCliOptions<'_>) -> i32 {
    run_request_mode(req_id, json, opts.cwd, opts.env)
}

fn explicit_affected_anchor(cwd: &Path, base_ref: &str) -> Result<String, String> {
    let root = git_root(cwd).ok_or("No Git project root is available.")?;
    let verify_target = format!("{base_ref}^{{commit}}");
    let verified = git_exec(
        &root,
        &[
            "rev-parse",
            "--verify",
            "--quiet",
            "--end-of-options",
            &verify_target,
        ],
    );
    if !verified.ok() {
        return Err(format!(
            "Could not resolve base ref \"{}\" locally.",
            cause_text(base_ref, &[])
        ));
    }
    merge_base(&root, "HEAD", verified.stdout_utf8().trim()).ok_or_else(|| {
        format!(
            "No merge base with \"{}\" is available locally.",
            cause_text(base_ref, &[])
        )
    })
}

fn collect_changed_files_from_base(root: &Path, base_ref: &str) -> Result<Vec<String>, String> {
    let verify_target = format!("{base_ref}^{{commit}}");
    let verified = git_exec(root, &["rev-parse", "--verify", "--quiet", &verify_target]);
    if !verified.ok() {
        return Err(format!(
            "Could not resolve base ref \"{}\" locally.",
            cause_text(base_ref, &[])
        ));
    }
    let anchor = merge_base(root, "HEAD", base_ref).unwrap_or_else(|| base_ref.to_string());
    collect_changed_files(root, &anchor)
}

fn collect_changed_files(root: &Path, anchor: &str) -> Result<Vec<String>, String> {
    let mut changed = BTreeSet::new();
    let base_diff = git_exec(
        root,
        &[
            "diff",
            "--no-color",
            "--no-renames",
            "--name-only",
            "-z",
            anchor,
            "--",
        ],
    );
    if !base_diff.ok() {
        return Err(format!(
            "Could not diff against base ref \"{}\".",
            cause_text(anchor, &[])
        ));
    }
    for p in split_null_tokens(&base_diff.stdout_utf8()) {
        if !p.is_empty() {
            changed.insert(p);
        }
    }
    for args in [
        &[
            "diff",
            "--no-color",
            "--no-renames",
            "--cached",
            "--name-only",
            "-z",
        ][..],
        &["diff", "--no-color", "--no-renames", "--name-only", "-z"][..],
        &["ls-files", "--others", "--exclude-standard", "-z"][..],
    ] {
        let out = git_exec(root, args);
        if out.ok() {
            for p in split_null_tokens(&out.stdout_utf8()) {
                if !p.is_empty() {
                    changed.insert(p);
                }
            }
        }
    }
    Ok(changed.into_iter().collect())
}

fn is_ephemeral_pdd_local_artifact(path: &str) -> bool {
    let p = path
        .trim()
        .strip_prefix("./")
        .unwrap_or_else(|| path.trim());
    p == ".pdd/.gitignore"
        || p.starts_with(".pdd/code-test/")
        || p.starts_with(".pdd/cache/")
        || p.starts_with(".pdd/records/")
}

fn plan_code_affected_scope(
    root: &Path,
    found: &DiscoveredProject,
    changed: &[String],
) -> AffectedCiScopePlan {
    let filtered_changed: Vec<String> = changed
        .iter()
        .filter(|p| !is_ephemeral_pdd_local_artifact(p))
        .cloned()
        .collect();
    let code_candidates: Vec<String> = filtered_changed
        .iter()
        .filter(|p| !is_non_code_pdd_or_doc_path(p) && !is_shared_config_manifest(p))
        .cloned()
        .collect();
    let mut code_owners: BTreeMap<String, String> = BTreeMap::new();
    if !code_candidates.is_empty() {
        let owners = find_owners(root, &code_candidates, None);
        for row in owners.files() {
            if let Some(owner) = row.owner().filter(|o| o.ends_with(".prompt.md")) {
                code_owners.insert(row.path().to_string(), owner.to_string());
            }
        }
    }

    let mut prompt_deps: HashMap<String, Vec<String>> = HashMap::new();
    for path in found.visible() {
        if !path.ends_with(".prompt.md") {
            continue;
        }
        if let Ok(pr) = read_prompt(root, found.visible_set(), path, found.workspace()) {
            let mut deps = prompt_markdown_targets(pr.text(), path, found.visible_set());
            if let Some(calls) = pr
                .interface_obj()
                .and_then(|o| o.get("calls"))
                .and_then(Value::as_array)
            {
                let dir = posix_dirname(path);
                for c in calls {
                    if let Some(t) = c.get("target").and_then(Value::as_str) {
                        let dep = if t.starts_with("prompts/") {
                            t.to_string()
                        } else {
                            join_posix(dir, t)
                        };
                        if dep.ends_with(".prompt.md") {
                            deps.push(dep);
                        }
                    }
                }
            }
            prompt_deps.insert(path.clone(), deps);
        }
    }

    let mut stories_by_prompt: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for test in found.tests() {
        let mut seeds: BTreeSet<String> = BTreeSet::new();
        if let Some(doc) = test.doc() {
            if let Some(ep) = doc.get("entry_path").and_then(Value::as_str) {
                seeds.insert(ep.to_string());
            }
            if let Some(eps) = doc.get("entry_paths").and_then(Value::as_array) {
                for ep in eps.iter().filter_map(Value::as_str) {
                    seeds.insert(ep.to_string());
                }
            }
            if let Some(steps) = doc.get("steps").and_then(Value::as_array) {
                for s in steps {
                    if let Some(ep) = s.get("entry_path").and_then(Value::as_str) {
                        seeds.insert(ep.to_string());
                    }
                }
            }
        }
        let mut reachable: BTreeSet<String> = seeds.clone();
        let mut queue: VecDeque<String> = seeds.into_iter().collect();
        while let Some(cur) = queue.pop_front() {
            if let Some(deps) = prompt_deps.get(&cur) {
                for dep in deps {
                    if reachable.insert(dep.clone()) {
                        queue.push_back(dep.clone());
                    }
                }
            }
        }
        for prompt_path in reachable {
            stories_by_prompt
                .entry(prompt_path)
                .or_default()
                .push(test.path().to_string());
        }
    }

    plan_affected_ci_scope(&filtered_changed, &code_owners, &stories_by_prompt)
}

fn select_tests_affected_by_paths(
    root: &Path,
    found: &DiscoveredProject,
    candidates: &[MatchedTest],
    changed: &[String],
    resolved_include: Option<&[String]>,
    base_anchor: Option<&str>,
) -> Vec<String> {
    if changed.is_empty() {
        return Vec::new();
    }
    let pdd_json_runtime_changed = changed.iter().any(|p| p == "pdd.json")
        && (load_runtime_upload_policy(root)
            .is_ok_and(|p| p.is_configured() || p.include().is_some())
            || base_anchor.is_some_and(|anchor| {
                pdd_infra::git::git_show(root, &format!("{anchor}:pdd.json"))
                    .ok()
                    .and_then(|raw| parse_runtime_upload_policy_json(&raw).ok())
                    .is_some_and(|p| p.is_configured() || p.include().is_some())
            }));
    let included_file_changed = resolved_include.is_some_and(|inc| {
        let inc_set: HashSet<&str> = inc.iter().map(String::as_str).collect();
        changed.iter().any(|p| inc_set.contains(p.as_str()))
    });
    if pdd_json_runtime_changed
        || included_file_changed
        || changed.iter().any(|p| {
            matches!(
                p.as_str(),
                "app-map.json" | "app/app-map.json" | "pdd-workspace.json" | "pdd-source.json"
            )
        })
    {
        return candidates.iter().map(|t| t.path().to_string()).collect();
    }

    let changed_set: HashSet<&str> = changed.iter().map(String::as_str).collect();
    let mut touched_prompts: HashSet<String> = changed
        .iter()
        .filter(|p| p.ends_with(".prompt.md"))
        .cloned()
        .collect();
    let code_changes: Vec<String> = changed
        .iter()
        .filter(|p| !p.ends_with(".prompt.md") && !is_story_path(p) && !is_test_folder_json(p))
        .cloned()
        .collect();
    if !code_changes.is_empty() {
        let owners = find_owners(root, &code_changes, None);
        for row in owners.files() {
            if let Some(owner) = row.owner() {
                touched_prompts.insert(owner.to_string());
            }
            for o in row.owners() {
                touched_prompts.insert(o.clone());
            }
        }
    }

    let mut reverse_prompt_deps: HashMap<String, Vec<String>> = HashMap::new();
    for path in found.visible() {
        if !path.ends_with(".prompt.md") {
            continue;
        }
        if let Ok(pr) = read_prompt(root, found.visible_set(), path, found.workspace()) {
            for dep in prompt_markdown_targets(pr.text(), path, found.visible_set()) {
                reverse_prompt_deps
                    .entry(dep)
                    .or_default()
                    .push(path.clone());
            }
            if let Some(calls) = pr
                .interface_obj()
                .and_then(|o| o.get("calls"))
                .and_then(Value::as_array)
            {
                let dir = posix_dirname(path);
                for c in calls {
                    if let Some(t) = c.get("target").and_then(Value::as_str) {
                        let dep = if t.starts_with("prompts/") {
                            t.to_string()
                        } else {
                            join_posix(dir, t)
                        };
                        if dep.ends_with(".prompt.md") {
                            reverse_prompt_deps
                                .entry(dep)
                                .or_default()
                                .push(path.clone());
                        }
                    }
                }
            }
        }
    }

    let mut queue: VecDeque<String> = touched_prompts.iter().cloned().collect();
    while let Some(cur) = queue.pop_front() {
        if let Some(parents) = reverse_prompt_deps.get(&cur) {
            for p in parents {
                if touched_prompts.insert(p.clone()) {
                    queue.push_back(p.clone());
                }
            }
        }
    }

    candidates
        .iter()
        .filter(|test| {
            let direct_hit = changed_set.contains(test.path())
                || test.story_path().is_some_and(|sp| changed_set.contains(sp));
            let prompt_hit = test.doc().is_some_and(|doc| {
                doc.get("entry_path")
                    .and_then(Value::as_str)
                    .is_some_and(|ep| touched_prompts.contains(ep))
                    || doc
                        .get("steps")
                        .and_then(Value::as_array)
                        .is_some_and(|steps| {
                            steps.iter().any(|s| {
                                s.get("entry_path")
                                    .and_then(Value::as_str)
                                    .is_some_and(|ep| touched_prompts.contains(ep))
                            })
                        })
            });
            direct_hit || prompt_hit
        })
        .map(|t| t.path().to_string())
        .collect()
}

const CALL_ONLY_TRY_FLAGS: &[&str] = &["--input", "--input-file", "--stdin", "--prompt", "--json"];

const CALL_INCOMPATIBLE_TRY_FLAGS: &[&str] = &[
    "--serve",
    "--allow-origins",
    "--trust-proxy",
    "--serve-token",
    "--serve-header",
    "--stop",
    "--save-last",
    "--page",
    "--cli",
    "--shell",
    "--live-local",
    "--command-manifest",
    "--allow-live-writes",
    "--product",
    "--parts",
    "--journey",
    "--tab",
    "--maintenance-timeout",
    "--fail-fast",
    "--no-open",
    "--direct",
    "--no-wait",
    "--data",
    "--show-data",
];

pub(crate) fn dispatch_try(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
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
    let ext = TryOptionsExt {
        base: try_opts,
        serve_options: ServeOptions {
            allow_origins: opt_str(&plan.options, "--allow-origins").map(String::from),
            trust_proxy: has_flag(&plan.options, "--trust-proxy"),
            serve_token: opt_str(&plan.options, "--serve-token").map(String::from),
            serve_header: opt_str(&plan.options, "--serve-header").map(String::from),
            explicit_port: opt_str(&plan.options, "--serve").is_some(),
        },
        live_local,
    };
    run_try_ext(opts.cwd, &plan.operands, &ext, opts.env)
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
            "invalid_max_calls" => "--max-calls must be an integer from 1 to 1000.",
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
    run_call(opts.cwd, &req, opts.env)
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

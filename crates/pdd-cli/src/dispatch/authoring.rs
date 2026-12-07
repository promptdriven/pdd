//! Dispatch handlers for core authoring, lint, prove, test, and direct prompt execution commands.

use crate::catalog::{NAME_LINT, NAME_TEST};
use crate::dispatch::RunCliOptions;
use crate::parser::{OptionValue, ParsedPlan};
use pdd_core::discovery::scenario_cmds::normalize_selection_words;
use pdd_core::discovery::{
    discover_project, is_story_path, is_test_folder_json, prompt_markdown_targets, read_prompt,
    select_tests, DiscoveredProject, MatchedTest, NO_TESTS,
};
use pdd_core::ownership::{find_owners, run_owner};
use pdd_core::status::{run_status_with_options, StatusRequest};
use pdd_core::workspace::load_workspace_policy;
use pdd_infra::fs_safe::read_bounded_utf8;
use pdd_infra::git::{git_exec, git_root, merge_base, resolve_default_base_ref, split_null_tokens};
use pdd_infra::path::{join_posix, posix_basename, posix_dirname};
use pdd_infra::redact::known_secret_values;
use pdd_infra::redact::{cause_text, redact_secrets};
use pdd_infra::subprocess::run_command_with_stdin;
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use pdd_lint::ai_lint::{
    apply_verifier_decisions, build_adaptive_lint_prompt, build_ai_lint_target,
    build_verifier_prompt, collect_linked_manifest, compute_ai_lint_cache_key, load_checklist_docs,
    pass1_json_schema, rank_and_cap_findings, read_ai_lint_cache, resolve_ai_lint_cache_dir,
    run_adaptive_ai_lint, select_review_checklists, should_run_second_eyes_verifier,
    verifier_json_schema, verify_candidate_findings, write_ai_lint_cache, AdaptiveAiLintRequest,
    AdaptiveAiLintResult, AiLintModelRunner, VerifierDecision, AI_LINT_MODES, MAX_AI_LINT_FINDINGS,
};
use pdd_lint::runner::{run_local_lint_buffered, run_local_lint_with_options, LocalLintRequest};
use pdd_lint::ui::screen_compare::{format_screen_comparison, run_screen_compare_with_options};
use pdd_lint::vector_export::{run_vector_export, VectorExportRequest, DEFAULT_EXPORT_MAX_STEPS};
use pdd_prove::{run_prove_with_options, ProveOptions, ProveRequest};
use pdd_runtime::ai_lint::{
    build_readonly_agent_args, extract_json_object, prepare_readonly_sandbox, scrub_readonly_env,
};
use pdd_runtime::check::reconcile::is_valid_uuid;
use pdd_runtime::check::render::{exit_for, render_text, summary_line};
use pdd_runtime::client::state::BatchRow;
use pdd_runtime::client::{is_terminal_job_state, RuntimeClient};
use pdd_runtime::{
    run_blind_build, run_check, run_check_ext, run_compiled_test_with_verbose, run_target_both,
    run_try_ext, valid_browser_link, BlindBuildOptions, BrowserLinkKind, CheckOptions,
    CheckOptionsExt, LiveLocalOptions, ServeOptions, TargetBothOptions, TryOptions, TryOptionsExt,
};
use pdd_setup::mcp::{load_agent_definitions, AgentDefinition};
use serde_json::{Map, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};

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
    "--app-map",
    "--request",
    "--bind-criteria",
];

const LIVE_LOCAL_INCOMPATIBLE_TEST_FLAGS: &[&str] = &[
    "--lint",
    "--codex",
    "--local",
    "--remote",
    "--target",
    "--ports",
    "--blind-build",
    "--builds",
    "--agent",
    "--resume",
    "--ai",
    "--provider",
    "--model",
    "--ai-emit-pack",
    "--ai-emit-verify",
    "--ai-apply",
    "--read",
    "--retry",
    "--retry-unresolved",
    "--reconcile",
    "--reconcile-stale",
    "--files",
    "--explain-bindings",
    "--app-map",
    "--screen",
    "--drawing",
    "--look",
    "--emit-v1",
    "--write",
    "--bind-criteria",
    "--affected",
    "--journeys",
    "--lf",
    "--cache-clear",
    "--diff",
    "--base",
    "--issue",
    "--request",
];

const LIVE_LOCAL_INCOMPATIBLE_TRY_FLAGS: &[&str] = &[
    "--product",
    "--parts",
    "--journey",
    "--stop",
    "--save-last",
    "--no-wait",
    "--agent",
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

const DIFF_BASE_INCOMPATIBLE_TEST_FLAGS: &[&str] = &[
    "--affected",
    "--journeys",
    "--lf",
    "--read",
    "--retry",
    "--retry-unresolved",
    "--reconcile",
    "--reconcile-stale",
    "--request",
    "--screen",
    "--drawing",
    "--look",
    "--full-page",
    "--target",
    "--ports",
    "--blind-build",
    "--builds",
    "--agent",
    "--resume",
    "--live-local",
    "--command-manifest",
    "--allow-live-writes",
    "--local",
    "--remote",
    "--codex",
    "--issue",
    "--emit-v1",
    "--write",
    "--bind-criteria",
];

fn is_standalone_program_target(word: &str) -> bool {
    let lower = word.to_ascii_lowercase();
    lower.ends_with(".prompt.md") || posix_basename(&lower) == "app-map.json"
}

fn validate_live_local_plan(plan: &ParsedPlan, is_check: bool) -> Result<LiveLocalOptions, i32> {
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
    if !is_check
        && plan
            .operands
            .iter()
            .any(|w| is_standalone_program_target(w))
    {
        write_stderr_safe(
            "--live-local applies to Story runs, not standalone .prompt.md or app-map.json targets.\n",
        );
        return Err(2);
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

fn opt_u64(options: &BTreeMap<String, OptionValue>, key: &str) -> Option<u64> {
    opt_str(options, key).and_then(|s| s.parse::<u64>().ok())
}

fn opt_minutes_to_secs(options: &BTreeMap<String, OptionValue>, key: &str) -> Option<u64> {
    opt_u64(options, key).map(|mins| mins.saturating_mul(60))
}

/// Build `CheckOptions` for `pdd lint --remote`, `--emit-v1`, `--write`, or `--bind-criteria`,
/// converting CLI `--timeout MIN` to seconds.
pub fn build_lint_remote_check_options(plan: &ParsedPlan) -> CheckOptions {
    CheckOptions {
        lint_only: true,
        local_only: false,
        remote: has_flag(&plan.options, "--remote"),
        emit_v1: has_flag(&plan.options, "--emit-v1"),
        write: has_flag(&plan.options, "--write"),
        bind_criteria: has_flag(&plan.options, "--bind-criteria"),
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
        lint_only: has_flag(&plan.options, "--lint"),
        local_only: has_flag(&plan.options, "--local"),
        remote: has_flag(&plan.options, "--remote"),
        emit_v1: has_flag(&plan.options, "--emit-v1"),
        write: has_flag(&plan.options, "--write"),
        bind_criteria: has_flag(&plan.options, "--bind-criteria"),
        affected: has_flag(&plan.options, "--affected"),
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
        max_calls: opt_u64(&plan.options, "--max-calls"),
        max_total_calls: opt_u64(&plan.options, "--max-total-calls"),
        timeout_secs: opt_minutes_to_secs(&plan.options, "--timeout"),
        batch_timeout_secs: opt_minutes_to_secs(&plan.options, "--batch-timeout"),
        maintenance_timeout_secs: opt_u64(&plan.options, "--maintenance-timeout"),
        fail_fast: has_flag(&plan.options, "--fail-fast"),
        no_restart_replacement: has_flag(&plan.options, "--no-restart-replacement"),
        app_map: opt_str(&plan.options, "--app-map").map(String::from),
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
        app_map: opt_str(&plan.options, "--app-map").map(String::from),
        max_calls: opt_u64(&plan.options, "--max-calls"),
        maintenance_timeout_secs: opt_u64(&plan.options, "--maintenance-timeout"),
        fail_fast: has_flag(&plan.options, "--fail-fast"),
        no_open: has_flag(&plan.options, "--no-open"),
        no_wait: has_flag(&plan.options, "--no-wait"),
        agent: opt_str(&plan.options, "--agent").map(String::from),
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
        focused: has_flag(&plan.options, "--focused"),
        verbose: has_flag(&plan.options, "--verbose"),
        explicit_timeout_minutes,
        idle_timeout_ms: None,
        repeat_loop_threshold: None,
    };
    run_prove_with_options(&req, &prove_opts).exit_code
}

const MAX_PLUMBING_BYTES: usize = 4 * 1024 * 1024;

struct CliAiLintRunner<'a> {
    label: &'a str,
    kind: &'static str,
    command: &'a str,
    model: Option<&'a str>,
    timeout_ms: u64,
    env: &'a BTreeMap<String, String>,
    extra_env: &'a BTreeMap<String, String>,
    secrets: &'a [String],
}

impl CliAiLintRunner<'_> {
    fn invoke_json(&self, prompt: &str) -> Result<Value, String> {
        let scratch =
            tempfile::tempdir().map_err(|e| format!("Failed to create AI lint temp dir: {e}"))?;
        let (work_dir, output_file, policy_file) =
            prepare_readonly_sandbox(scratch.path(), self.kind)?;
        let (default_bin, args) = build_readonly_agent_args(
            self.kind,
            self.model,
            true,
            output_file.as_deref(),
            policy_file.as_deref(),
        )?;
        let bin = if self.command.trim().is_empty() {
            default_bin.as_str()
        } else {
            self.command
        };
        let mut clean_env = scrub_readonly_env(self.env, self.kind);
        for (k, v) in self.extra_env {
            clean_env.insert(k.clone(), v.clone());
        }
        let res = run_command_with_stdin(
            bin,
            &args,
            &work_dir,
            &clean_env,
            Some(prompt.as_bytes()),
            self.timeout_ms,
        );
        if !res.ok() {
            let detail = if res.stderr().trim().is_empty() {
                res.stdout().trim()
            } else {
                res.stderr().trim()
            };
            return Err(format!(
                "AI lint provider {} failed (exit {:?}): {}",
                self.label,
                res.exit_code(),
                redact_secrets(detail, self.secrets)
            ));
        }
        let raw_text = output_file
            .as_deref()
            .and_then(|p| fs::read_to_string(p).ok())
            .filter(|s| !s.trim().is_empty())
            .unwrap_or_else(|| res.stdout().to_string());
        let map = extract_json_object(&raw_text, |_| true)
            .ok_or_else(|| "AI lint provider returned non-JSON output.".to_string())?;
        Ok(Value::Object(map))
    }
}

impl AiLintModelRunner for CliAiLintRunner<'_> {
    fn run_pass1(&mut self, prompt: &str, _schema: &Value) -> Result<Value, String> {
        self.invoke_json(prompt)
    }

    fn run_verifier(&mut self, prompt: &str, _schema: &Value) -> Result<Value, String> {
        self.invoke_json(prompt)
    }
}

fn is_exec_file(path: &Path) -> bool {
    let Ok(meta) = fs::metadata(path) else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        true
    }
}

fn command_on_path(bin: &str, env: &BTreeMap<String, String>) -> bool {
    let trimmed = bin.trim();
    if trimmed.is_empty() {
        return false;
    }
    if trimmed.contains('/') || trimmed.contains('\\') {
        return is_exec_file(Path::new(trimmed));
    }
    let Some(path_val) = env.get("PATH").filter(|s| !s.is_empty()) else {
        return false;
    };
    for dir in std::env::split_paths(path_val) {
        if is_exec_file(&dir.join(trimmed)) {
            return true;
        }
        #[cfg(windows)]
        {
            for ext in [".exe", ".cmd", ".bat"] {
                if is_exec_file(&dir.join(format!("{trimmed}{ext}"))) {
                    return true;
                }
            }
        }
    }
    false
}

fn env_nonempty<'a>(env: &'a BTreeMap<String, String>, key: &str) -> Option<&'a str> {
    env.get(key)
        .map(String::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
}

fn detect_host_session_provider(env: &BTreeMap<String, String>) -> Option<&'static str> {
    let in_claude = env.get("CLAUDECODE").is_some_and(|v| !v.trim().is_empty())
        || env.iter().any(|(k, v)| {
            k.to_ascii_uppercase().starts_with("CLAUDE_CODE_") && !v.trim().is_empty()
        });
    if in_claude {
        return Some("claude");
    }
    let in_codex = env
        .get("CODEX_THREAD_ID")
        .is_some_and(|v| !v.trim().is_empty())
        || env.iter().any(|(k, v)| {
            k.to_ascii_uppercase().starts_with("CODEX_SANDBOX") && !v.trim().is_empty()
        });
    if in_codex {
        return Some("codex");
    }
    let in_gemini = env.iter().any(|(k, v)| {
        k.to_ascii_uppercase().starts_with("GEMINI_CLI_SESSION") && !v.trim().is_empty()
    });
    if in_gemini {
        return Some("gemini");
    }
    None
}

fn lookup_custom_ai_agent(
    raw_name: &str,
    env: &BTreeMap<String, String>,
) -> Option<AgentDefinition> {
    let defs = load_agent_definitions(env).ok()?;
    let custom_defs: Vec<AgentDefinition> = defs
        .into_iter()
        .filter(|d| d.id.starts_with("custom-"))
        .collect();
    if let Some(exact) = custom_defs.iter().find(|d| d.name == raw_name) {
        return Some(exact.clone());
    }
    let ci_matches: Vec<&AgentDefinition> = custom_defs
        .iter()
        .filter(|d| d.name.eq_ignore_ascii_case(raw_name))
        .collect();
    if ci_matches.len() == 1 {
        return Some(ci_matches[0].clone());
    }
    None
}

struct ResolvedAiProvider {
    available: bool,
    label: String,
    kind: Option<&'static str>,
    command: Option<String>,
    provider_mode: Option<&'static str>,
    extra_env: BTreeMap<String, String>,
    unavailable_reason: Option<String>,
}

fn resolve_ai_provider(
    provider_raw: &str,
    env: &BTreeMap<String, String>,
    skip_binary_check: bool,
) -> Result<ResolvedAiProvider, String> {
    let has_bin = |cmd: &str| skip_binary_check || command_on_path(cmd, env);
    let chosen_raw = provider_raw.trim();
    let chosen_lower = chosen_raw.to_ascii_lowercase();

    // 1. Personal built-in CLIs: codex | claude | gemini
    if let Some(kind) = match chosen_lower.as_str() {
        "codex" => Some("codex"),
        "claude" => Some("claude"),
        "gemini" => Some("gemini"),
        _ => None,
    } {
        let mut extra_env = BTreeMap::new();
        extra_env.insert("PDD_CLOUD_STEP_ISOLATED".to_string(), "1".to_string());
        if !has_bin(kind) {
            return Ok(ResolvedAiProvider {
                available: false,
                label: kind.to_string(),
                kind: Some(kind),
                command: Some(kind.to_string()),
                provider_mode: Some("personal"),
                extra_env,
                unavailable_reason: Some(format!(
                    "AI CLI \"{kind}\" was not found on PATH. Install \"{kind}\" or choose another tool with --provider."
                )),
            });
        }
        return Ok(ResolvedAiProvider {
            available: true,
            label: kind.to_string(),
            kind: Some(kind),
            command: Some(kind.to_string()),
            provider_mode: Some("personal"),
            extra_env,
            unavailable_reason: None,
        });
    }

    // 2. Cloud pool providers: pdd-codex | pdd-claude
    if let Some(kind) = match chosen_lower.as_str() {
        "pdd-codex" => Some("codex"),
        "pdd-claude" => Some("claude"),
        _ => None,
    } {
        if !has_bin(kind) {
            return Ok(ResolvedAiProvider {
                available: false,
                label: chosen_lower.clone(),
                kind: Some(kind),
                command: Some(kind.to_string()),
                provider_mode: Some("cloud"),
                extra_env: BTreeMap::new(),
                unavailable_reason: Some(format!(
                    "{chosen_lower} requires \"{kind}\" on PATH. Install \"{kind}\" or choose another tool with --provider."
                )),
            });
        }
        return Ok(ResolvedAiProvider {
            available: true,
            label: chosen_lower,
            kind: Some(kind),
            command: Some(kind.to_string()),
            provider_mode: Some("cloud"),
            extra_env: BTreeMap::new(),
            unavailable_reason: None,
        });
    }

    // 3. Auto-detection
    if chosen_lower == "auto" {
        let mut extra_env = BTreeMap::new();
        extra_env.insert("PDD_CLOUD_STEP_ISOLATED".to_string(), "1".to_string());
        if let Some(host_kind) = detect_host_session_provider(env) {
            if has_bin(host_kind) {
                return Ok(ResolvedAiProvider {
                    available: true,
                    label: host_kind.to_string(),
                    kind: Some(host_kind),
                    command: Some(host_kind.to_string()),
                    provider_mode: Some("personal"),
                    extra_env,
                    unavailable_reason: None,
                });
            }
        }
        for cand in ["codex", "claude", "gemini"] {
            if has_bin(cand) {
                return Ok(ResolvedAiProvider {
                    available: true,
                    label: cand.to_string(),
                    kind: Some(cand),
                    command: Some(cand.to_string()),
                    provider_mode: Some("personal"),
                    extra_env,
                    unavailable_reason: None,
                });
            }
        }
        return Ok(ResolvedAiProvider {
            available: false,
            label: "auto".to_string(),
            kind: None,
            command: None,
            provider_mode: None,
            extra_env: BTreeMap::new(),
            unavailable_reason: Some(
                "No supported AI CLI provider (codex, claude, gemini) found on PATH; offline checks passed (advisory exit 0)."
                    .to_string(),
            ),
        });
    }

    // 4. Custom entry from ~/.config/pdd/agents.json
    if let Some(custom) = lookup_custom_ai_agent(chosen_raw, env) {
        let supported_kind = match custom.kind.as_str() {
            "codex" => Some("codex"),
            "claude" => Some("claude"),
            "gemini" => Some("gemini"),
            _ => None,
        };
        let Some(kind) = supported_kind else {
            return Ok(ResolvedAiProvider {
                available: false,
                label: custom.name.clone(),
                kind: None,
                command: Some(custom.command),
                provider_mode: Some("personal"),
                extra_env: BTreeMap::new(),
                unavailable_reason: Some(format!(
                    "Configured agent \"{}\" uses kind \"{}\", which is not supported for read-only AI lint (supported: codex, claude, gemini).",
                    custom.name, custom.kind
                )),
            });
        };
        if !has_bin(&custom.command) {
            return Ok(ResolvedAiProvider {
                available: false,
                label: custom.name.clone(),
                kind: Some(kind),
                command: Some(custom.command.clone()),
                provider_mode: Some("personal"),
                extra_env: BTreeMap::new(),
                unavailable_reason: Some(format!(
                    "Configured agent \"{}\" command \"{}\" was not found or is not executable.",
                    custom.name, custom.command
                )),
            });
        }
        let mut extra_env = custom.env;
        extra_env
            .entry("PDD_CLOUD_STEP_ISOLATED".to_string())
            .or_insert_with(|| "1".to_string());
        return Ok(ResolvedAiProvider {
            available: true,
            label: custom.name,
            kind: Some(kind),
            command: Some(custom.command),
            provider_mode: Some("personal"),
            extra_env,
            unavailable_reason: None,
        });
    }

    Err(format!(
        "Unsupported --provider value \"{provider_raw}\". Choose one of: auto, codex, claude, gemini, pdd-codex, pdd-claude, or an entry from ~/.config/pdd/agents.json."
    ))
}

fn read_plumbing_input(path_or_dash: &str, cwd: &Path) -> Result<String, String> {
    if path_or_dash == "-" {
        let mut buf = Vec::new();
        let mut reader = std::io::stdin().take((MAX_PLUMBING_BYTES + 1) as u64);
        reader
            .read_to_end(&mut buf)
            .map_err(|e| format!("Failed reading stdin: {e}"))?;
        if buf.len() > MAX_PLUMBING_BYTES {
            return Err("Plumbing input from stdin exceeds 4 MiB limit.".to_string());
        }
        return String::from_utf8(buf)
            .map_err(|_| "Plumbing input from stdin is not valid UTF-8.".to_string());
    }
    let abs = if Path::new(path_or_dash).is_absolute() {
        PathBuf::from(path_or_dash)
    } else {
        cwd.join(path_or_dash)
    };
    let st = fs::symlink_metadata(&abs)
        .map_err(|e| format!("Cannot inspect plumbing input {path_or_dash}: {e}"))?;
    if st.file_type().is_symlink() || !st.file_type().is_file() {
        return Err(format!(
            "Plumbing input must be a regular non-symlink file: {path_or_dash}"
        ));
    }
    if st.len() as usize > MAX_PLUMBING_BYTES {
        return Err(format!(
            "Plumbing input exceeds 4 MiB limit: {path_or_dash}"
        ));
    }
    read_bounded_utf8(&abs, MAX_PLUMBING_BYTES, true)
}

fn parse_verifier_decisions(raw_verifier: &Value) -> Option<Vec<VerifierDecision>> {
    let arr: Vec<Value> = if let Some(list) = raw_verifier.as_array() {
        list.clone()
    } else if let Some(s) = raw_verifier.as_str() {
        let unwrapped =
            extract_json_object(s, |doc| doc.get("decisions").is_some_and(Value::is_array))?;
        unwrapped.get("decisions")?.as_array()?.clone()
    } else if let Some(obj) = raw_verifier.as_object() {
        obj.get("decisions")?.as_array()?.clone()
    } else {
        return None;
    };

    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let obj = item.as_object()?;
        let id = obj.get("id")?.as_str()?.trim();
        if id.is_empty() {
            return None;
        }
        let verdict = obj.get("verdict")?.as_str()?.trim().to_ascii_lowercase();
        if !matches!(verdict.as_str(), "keep" | "drop") {
            return None;
        }
        let reason = obj
            .get("reason")
            .and_then(Value::as_str)
            .map(str::trim)
            .unwrap_or("")
            .to_string();
        out.push(VerifierDecision {
            id: id.to_string(),
            verdict,
            reason,
        });
    }
    Some(out)
}

#[allow(clippy::too_many_arguments)]
fn emit_adaptive_ai_lint_output(
    as_json: bool,
    mode: &str,
    provider_label: &str,
    provider_mode: Option<&str>,
    model: Option<&str>,
    cached: bool,
    cache_key: &str,
    ai_status: &str,
    ai_warning: Option<&str>,
    checklists: &[String],
    checklist_reasons: &BTreeMap<String, Vec<String>>,
    targets: &[pdd_lint::ai_lint::AiLintTarget],
    manifest: &pdd_lint::ai_lint::LinkedManifest,
    graph_facts: &pdd_lint::ai_lint::GraphFacts,
    funnel: Value,
    findings: &[pdd_lint::ai_lint::VerifiedAiFinding],
    off_out: &str,
    secrets: &[String],
) -> i32 {
    let clean_warning = ai_warning.map(|w| redact_secrets(w, secrets));
    let summary_line = if let Some(ref warn) = clean_warning {
        format!("AI lint incomplete/unavailable ({provider_label}): {warn}")
    } else if findings.is_empty() {
        format!(
            "AI lint OK ({}, {} checklist(s), 0 findings).",
            provider_label,
            checklists.len()
        )
    } else {
        format!(
            "AI lint: {} finding(s) ({}, {} checklist(s)).",
            findings.len(),
            provider_label,
            checklists.len()
        )
    };

    if as_json {
        let payload = serde_json::json!({
            "schema_version": "pdd.ai-lint.v2",
            "ok": true,
            "exit_code": 0,
            "advisory_only": true,
            "ai_status": ai_status,
            "ai_warning": clean_warning,
            "cached": cached,
            "cache_key": cache_key,
            "mode": mode,
            "provider": provider_label,
            "provider_mode": provider_mode,
            "model": model,
            "checklists": checklists,
            "checklist_reasons": checklist_reasons,
            "targets": targets.iter().map(|t| serde_json::json!({
                "path": t.path,
                "kind": t.kind,
                "lines": t.lines,
                "is_new": t.is_new,
                "native_only": t.native_only,
            })).collect::<Vec<_>>(),
            "manifest": manifest,
            "graph_facts": graph_facts,
            "tier0_errors": [],
            "findings": findings,
            "funnel": funnel,
            "warnings": [],
            "summary_line": summary_line,
        });
        if let Ok(encoded) = serde_json::to_string_pretty(&payload) {
            let _ = write_stdout_epipe_safe(&format!("{encoded}\n"));
        }
    } else if let Some(ref warn) = clean_warning {
        if !off_out.is_empty() && ai_status == "unavailable" {
            let _ = write_stdout_epipe_safe(off_out);
        }
        write_stderr_safe(&format!("Note: AI lint unavailable/incomplete: {warn}\n"));
    } else if findings.is_empty() {
        let _ = write_stdout_epipe_safe(&format!("{summary_line}\n"));
    } else {
        for f in findings {
            let _ = write_stdout_epipe_safe(&format!(
                "[{}] {}:{}: {} — {}\n",
                f.severity,
                f.file,
                f.line,
                f.checklist,
                redact_secrets(&f.message, secrets)
            ));
        }
    }
    0
}

fn dispatch_adaptive_ai_lint(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let raw_mode = env_nonempty(opts.env, "PDD_AI_LINT_MODE").unwrap_or("adaptive");
    let mode_lower = raw_mode.to_ascii_lowercase();
    if !AI_LINT_MODES.contains(&mode_lower.as_str()) {
        write_stderr_safe(&format!(
            "Unsupported PDD_AI_LINT_MODE \"{raw_mode}\". Choose one of: {}.\n",
            AI_LINT_MODES.join(", ")
        ));
        return 2;
    }
    let resolved_mode = mode_lower.as_str();

    let emit_pack = has_flag(&plan.options, "--ai-emit-pack");
    let emit_verify_path = opt_str(&plan.options, "--ai-emit-verify");
    let apply_path = opt_str(&plan.options, "--ai-apply");
    let is_plumbing = emit_pack || emit_verify_path.is_some() || apply_path.is_some();

    let provider_raw = opt_str(&plan.options, "--provider")
        .or_else(|| opt_str(&plan.options, "--agent"))
        .or_else(|| env_nonempty(opts.env, "PDD_AI_LINT_PROVIDER"))
        .or_else(|| env_nonempty(opts.env, "PDD_LINT_AGENT"))
        .unwrap_or("auto");
    let prov_res = match resolve_ai_provider(provider_raw, opts.env, is_plumbing) {
        Ok(r) => r,
        Err(msg) => {
            write_stderr_safe(&format!("{msg}\n"));
            return 2;
        }
    };

    let as_json = has_flag(&plan.options, "--json");
    let model =
        opt_str(&plan.options, "--model").or_else(|| env_nonempty(opts.env, "PDD_AI_LINT_MODEL"));
    let verify_min_override = env_nonempty(opts.env, "PDD_AI_LINT_VERIFY_MIN")
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&n| n >= 1);
    let verify_min_cache = verify_min_override.unwrap_or(1);
    let verify_gate_spec = match verify_min_override {
        Some(n) => Value::Number((n as u64).into()),
        None => Value::String("adaptive".to_string()),
    };
    let max_findings = env_nonempty(opts.env, "PDD_AI_LINT_MAX_FINDINGS")
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&n| n >= 1)
        .unwrap_or(MAX_AI_LINT_FINDINGS);
    let no_cache = env_nonempty(opts.env, "PDD_AI_LINT_NO_CACHE")
        .is_some_and(|v| v == "1" || v.eq_ignore_ascii_case("true"));

    // Always run offline Tier-0 structural lint first (errors exit 1; invalid args exit 2).
    let diff_opt: Option<Option<&str>> = plan.options.get("--diff").map(|v| match v {
        OptionValue::Text(s) => Some(s.as_str()),
        _ => None,
    });
    let base_ref = opt_str(&plan.options, "--base");
    let mut off_out = String::new();
    let mut off_err = String::new();
    let offline_rc = run_local_lint_buffered(
        &LocalLintRequest {
            cwd: opts.cwd,
            words: &plan.operands,
            json: as_json,
            diff: diff_opt,
            base_ref,
            run_commands: false,
            trust_working_tree: false,
            include_svg: true,
            include_upstream: false,
        },
        &mut off_out,
        &mut off_err,
    );
    if offline_rc != 0 {
        if !off_out.is_empty() {
            let _ = write_stdout_epipe_safe(&off_out);
        }
        if !off_err.is_empty() {
            write_stderr_safe(&off_err);
        }
        return offline_rc;
    }

    let real_root = fs::canonicalize(opts.cwd).unwrap_or_else(|_| opts.cwd.to_path_buf());
    let real_cwd = fs::canonicalize(opts.cwd).unwrap_or_else(|_| opts.cwd.to_path_buf());
    let allowed_files = discover_project(&real_root, false)
        .map(|proj| proj.visible().to_vec())
        .unwrap_or_default();
    let candidate_paths: Vec<String> = if !plan.operands.is_empty() {
        plan.operands
            .iter()
            .map(|op| {
                pdd_core::ownership::normalize_candidate_rel(&real_root, &real_cwd.join(op))
                    .unwrap_or_else(|| op.trim_start_matches("./").to_string())
            })
            .collect()
    } else {
        allowed_files
            .iter()
            .filter(|rel| {
                rel.ends_with(".prompt.md")
                    || rel.starts_with("user_stories/")
                    || rel.ends_with("app-map.json")
            })
            .cloned()
            .collect()
    };
    let targets: Vec<_> = candidate_paths
        .iter()
        .filter_map(|rel| build_ai_lint_target(&real_root, rel, false))
        .collect();
    let mut all_secret_env = opts.env.clone();
    for (k, v) in &prov_res.extra_env {
        all_secret_env.insert(k.clone(), v.clone());
    }
    let secrets = known_secret_values(&all_secret_env, &[]);
    let cache_dir = if no_cache {
        None
    } else {
        resolve_ai_lint_cache_dir(opts.env)
    };
    let (manifest, graph_facts) = collect_linked_manifest(&real_root, &allowed_files, &targets);
    let selected = select_review_checklists(resolved_mode, &targets, &manifest, &graph_facts, &[]);
    let checklist_docs = load_checklist_docs(selected.checklists(), opts.package_root);
    let cache_key = compute_ai_lint_cache_key(
        &real_root,
        resolved_mode,
        &prov_res.label,
        model,
        verify_min_cache,
        None,
        &checklist_docs,
        &targets,
        &manifest,
        &graph_facts,
    );

    if emit_pack {
        let cached = cache_dir
            .as_deref()
            .and_then(|d| read_ai_lint_cache(d, &cache_key));
        let prompt = build_adaptive_lint_prompt(
            &targets,
            &checklist_docs,
            &manifest,
            &graph_facts,
            &secrets,
        );
        let pack = serde_json::json!({
            "schema_version": "pdd.ai-lint-pack.v1",
            "mode": resolved_mode,
            "provider": prov_res.label,
            "provider_mode": prov_res.provider_mode,
            "model": model,
            "verify_min": verify_gate_spec,
            "cache_key": cache_key,
            "cache_hit": cached.is_some(),
            "repo_root": real_root.to_string_lossy(),
            "targets": targets.iter().map(|t| serde_json::json!({
                "path": t.path,
                "kind": t.kind,
                "lines": t.lines,
                "is_new": t.is_new,
                "native_only": t.native_only,
            })).collect::<Vec<_>>(),
            "checklists": selected.checklists(),
            "checklist_reasons": selected.reasons(),
            "manifest": manifest,
            "graph_facts": graph_facts,
            "tier0_errors": [],
            "prompt": prompt,
            "json_schema": pass1_json_schema(),
        });
        if let Ok(encoded) = serde_json::to_string_pretty(&pack) {
            let _ = write_stdout_epipe_safe(&format!("{encoded}\n"));
        }
        return 0;
    }

    if let Some(verify_input_path) = emit_verify_path {
        let raw_input = match read_plumbing_input(verify_input_path, &real_cwd) {
            Ok(text) => text,
            Err(err) => {
                write_stderr_safe(&format!(
                    "Could not read --ai-emit-verify input: {}\n",
                    cause_text(&err, &secrets)
                ));
                return 2;
            }
        };
        let Some(parsed) = extract_json_object(&raw_input, |doc| {
            doc.get("findings").is_some_and(Value::is_array)
        }) else {
            write_stderr_safe(
                "Could not parse JSON with \"findings\" array for --ai-emit-verify.\n",
            );
            return 2;
        };
        let raw_findings = parsed
            .get("findings")
            .and_then(Value::as_array)
            .cloned()
            .unwrap_or_default();
        let policy = load_workspace_policy(&real_root).ok();
        let qv = verify_candidate_findings(&real_root, &raw_findings, policy.as_ref(), false);
        let needs_verify =
            should_run_second_eyes_verifier(&qv.verified, resolved_mode, verify_min_override);
        let verify_prompt = if needs_verify {
            build_verifier_prompt(&qv.verified, &targets, &manifest, &secrets)
        } else {
            String::new()
        };
        let verify_pack = serde_json::json!({
            "schema_version": "pdd.ai-lint-verify-pack.v1",
            "mode": resolved_mode,
            "provider": prov_res.label,
            "provider_mode": prov_res.provider_mode,
            "model": model,
            "cache_key": cache_key,
            "verify_min": verify_gate_spec,
            "needs_verify": needs_verify,
            "candidates": qv.verified,
            "quote_dropped": qv.dropped,
            "funnel": {
                "raw_candidates": qv.raw_candidates,
                "quote_verified": qv.quote_verified,
                "quote_dropped": qv.quote_dropped,
            },
            "verify_prompt": verify_prompt,
            "json_schema": verifier_json_schema(),
        });
        if let Ok(encoded) = serde_json::to_string_pretty(&verify_pack) {
            let _ = write_stdout_epipe_safe(&format!("{encoded}\n"));
        }
        return 0;
    }

    if let Some(apply_input_path) = apply_path {
        let raw_input = match read_plumbing_input(apply_input_path, &real_cwd) {
            Ok(text) => text,
            Err(err) => {
                write_stderr_safe(&format!(
                    "Could not read --ai-apply input: {}\n",
                    cause_text(&err, &secrets)
                ));
                return 2;
            }
        };
        let parsed_opt = extract_json_object(&raw_input, |doc| {
            doc.get("findings").is_some_and(Value::is_array)
                || doc.get("candidates").is_some_and(Value::is_array)
                || doc
                    .get("candidates")
                    .and_then(Value::as_object)
                    .is_some_and(|c| {
                        c.get("findings").is_some_and(Value::is_array)
                            || c.get("candidates").is_some_and(Value::is_array)
                    })
                || doc
                    .get("verify_pack")
                    .and_then(Value::as_object)
                    .is_some_and(|vp| vp.get("candidates").is_some_and(Value::is_array))
        });
        let Some(parsed) = parsed_opt else {
            return emit_adaptive_ai_lint_output(
                as_json,
                resolved_mode,
                &prov_res.label,
                prov_res.provider_mode,
                model,
                false,
                &cache_key,
                "incomplete",
                Some("unreadable JSON payload supplied to --ai-apply"),
                selected.checklists(),
                selected.reasons(),
                &targets,
                &manifest,
                &graph_facts,
                serde_json::json!({
                    "raw_candidates": 0,
                    "quote_verified": 0,
                    "quote_dropped": 0,
                    "verifier_ran": false,
                    "verifier_kept": 0,
                    "verifier_dropped": 0,
                    "cap7_dropped": 0,
                    "final_count": 0,
                }),
                &[],
                &off_out,
                &secrets,
            );
        };

        let verify_pack_obj = parsed
            .get("verify_pack")
            .and_then(Value::as_object)
            .filter(|vp| {
                vp.get("schema_version").and_then(Value::as_str)
                    == Some("pdd.ai-lint-verify-pack.v1")
            })
            .or_else(|| {
                parsed
                    .get("candidates")
                    .and_then(Value::as_object)
                    .filter(|vp| {
                        vp.get("schema_version").and_then(Value::as_str)
                            == Some("pdd.ai-lint-verify-pack.v1")
                    })
            });
        if let Some(vp) = verify_pack_obj {
            if let Some(vp_key) = vp.get("cache_key").and_then(Value::as_str) {
                if vp_key != cache_key {
                    write_stderr_safe(
                        "Stale verify_pack: cache_key does not match current repository inputs; re-run --ai-emit-pack and --ai-emit-verify.\n",
                    );
                    return 2;
                }
            }
        }

        let raw_candidates: Vec<Value> = if let Some(vp) = verify_pack_obj {
            vp.get("candidates")
                .and_then(Value::as_array)
                .cloned()
                .unwrap_or_default()
        } else if let Some(arr) = parsed.get("findings").and_then(Value::as_array) {
            arr.clone()
        } else if let Some(arr) = parsed
            .get("candidates")
            .and_then(|c| c.get("findings"))
            .and_then(Value::as_array)
        {
            arr.clone()
        } else if let Some(arr) = parsed.get("candidates").and_then(Value::as_array) {
            arr.clone()
        } else {
            Vec::new()
        };

        let policy = load_workspace_policy(&real_root).ok();
        let qv = verify_candidate_findings(&real_root, &raw_candidates, policy.as_ref(), true);
        let prior_dropped = verify_pack_obj
            .and_then(|vp| vp.get("funnel"))
            .and_then(|f| f.get("quote_dropped"))
            .and_then(Value::as_u64)
            .map(|n| n as usize)
            .unwrap_or(0);
        let total_raw_candidates = verify_pack_obj
            .and_then(|vp| vp.get("funnel"))
            .and_then(|f| f.get("raw_candidates"))
            .and_then(Value::as_u64)
            .map(|n| (n as usize).max(qv.raw_candidates + prior_dropped))
            .unwrap_or(qv.raw_candidates);
        let total_quote_dropped = qv.quote_dropped + prior_dropped;

        let mut working = qv.verified.clone();
        let mut verifier_ran = false;
        let mut verifier_kept = working.len();
        let mut verifier_dropped = 0usize;
        let mut apply_ai_status = "ok";
        let mut apply_ai_warning: Option<&str> = None;

        let raw_verifier = if parsed.contains_key("verifier") {
            parsed.get("verifier")
        } else {
            parsed.get("decisions")
        };
        if let Some(rv) = raw_verifier.filter(|v| !v.is_null()) {
            if resolved_mode != "single" {
                match parse_verifier_decisions(rv) {
                    Some(decisions) => {
                        verifier_ran = true;
                        let applied = apply_verifier_decisions(&working, &decisions);
                        working = applied.kept;
                        verifier_kept = applied.verifier_kept;
                        verifier_dropped = applied.verifier_dropped;
                    }
                    None => {
                        apply_ai_status = "incomplete";
                        apply_ai_warning =
                            Some("malformed verifier payload supplied to --ai-apply");
                    }
                }
            }
        }

        let capped = rank_and_cap_findings(&working, max_findings);
        let verifier_required =
            should_run_second_eyes_verifier(&qv.verified, resolved_mode, verify_min_override);
        if apply_ai_status == "ok" && !no_cache && (!verifier_required || verifier_ran) {
            if let Some(cdir) = cache_dir.as_deref() {
                let cached_res = AdaptiveAiLintResult {
                    schema_version: "pdd.ai-lint.v2".to_string(),
                    ok: true,
                    exit_code: 0,
                    mode: resolved_mode.to_string(),
                    provider: prov_res.label.clone(),
                    checklists: selected.checklists().to_vec(),
                    cache_key: cache_key.clone(),
                    cache_hit: false,
                    raw_candidates: total_raw_candidates,
                    quote_verified: qv.quote_verified,
                    quote_dropped: total_quote_dropped,
                    verifier_ran,
                    verifier_kept,
                    verifier_dropped,
                    cap7_dropped: capped.cap7_dropped,
                    findings: capped.findings.clone(),
                    error: None,
                };
                let record = serde_json::json!({
                    "cache_schema": "pdd.ai-lint-cache.v2",
                    "cache_key": cache_key,
                    "result": cached_res,
                });
                let _ = write_ai_lint_cache(cdir, &cache_key, &record);
            }
        }

        return emit_adaptive_ai_lint_output(
            as_json,
            resolved_mode,
            &prov_res.label,
            prov_res.provider_mode,
            model,
            false,
            &cache_key,
            apply_ai_status,
            apply_ai_warning,
            selected.checklists(),
            selected.reasons(),
            &targets,
            &manifest,
            &graph_facts,
            serde_json::json!({
                "raw_candidates": total_raw_candidates,
                "quote_verified": qv.quote_verified,
                "quote_dropped": total_quote_dropped,
                "verifier_ran": verifier_ran,
                "verifier_kept": verifier_kept,
                "verifier_dropped": verifier_dropped,
                "cap7_dropped": capped.cap7_dropped,
                "final_count": capped.findings.len(),
            }),
            &capped.findings,
            &off_out,
            &secrets,
        );
    }

    if !prov_res.available {
        return emit_adaptive_ai_lint_output(
            as_json,
            resolved_mode,
            &prov_res.label,
            prov_res.provider_mode,
            model,
            false,
            &cache_key,
            "unavailable",
            prov_res.unavailable_reason.as_deref(),
            selected.checklists(),
            selected.reasons(),
            &targets,
            &manifest,
            &graph_facts,
            serde_json::json!({
                "raw_candidates": 0,
                "quote_verified": 0,
                "quote_dropped": 0,
                "verifier_ran": false,
                "verifier_kept": 0,
                "verifier_dropped": 0,
                "cap7_dropped": 0,
                "final_count": 0,
            }),
            &[],
            &off_out,
            &secrets,
        );
    }

    let kind = prov_res.kind.expect("available provider must have kind");
    let command = prov_res.command.as_deref().unwrap_or(kind);
    let timeout_min = opt_str(&plan.options, "--timeout")
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(10);
    let mut runner = CliAiLintRunner {
        label: &prov_res.label,
        kind,
        command,
        model,
        timeout_ms: timeout_min.saturating_mul(60_000),
        env: opts.env,
        extra_env: &prov_res.extra_env,
        secrets: &secrets,
    };
    let res = run_adaptive_ai_lint(
        &AdaptiveAiLintRequest {
            real_root: &real_root,
            package_root: opts.package_root,
            allowed_files: &allowed_files,
            targets: &targets,
            changed_support_files: &[],
            mode: resolved_mode,
            provider: &prov_res.label,
            model,
            verify_min: verify_min_cache,
            use_cache: cache_dir.is_some(),
            cache_dir: cache_dir.as_deref(),
            workspace_policy: None,
            secrets: &secrets,
        },
        &mut runner,
    );
    let ai_status = if res.error.is_some() {
        "unavailable"
    } else if res.cache_hit {
        "cached"
    } else {
        "ok"
    };
    emit_adaptive_ai_lint_output(
        as_json,
        &res.mode,
        &res.provider,
        prov_res.provider_mode,
        model,
        res.cache_hit,
        &res.cache_key,
        ai_status,
        res.error.as_deref(),
        &res.checklists,
        selected.reasons(),
        &targets,
        &manifest,
        &graph_facts,
        serde_json::json!({
            "raw_candidates": res.raw_candidates,
            "quote_verified": res.quote_verified,
            "quote_dropped": res.quote_dropped,
            "verifier_ran": res.verifier_ran,
            "verifier_kept": res.verifier_kept,
            "verifier_dropped": res.verifier_dropped,
            "cap7_dropped": res.cap7_dropped,
            "final_count": res.findings.len(),
        }),
        &res.findings,
        &off_out,
        &secrets,
    )
}

pub(crate) fn dispatch_lint(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    if LINT_FORBIDDEN_TEST_FLAGS
        .iter()
        .any(|f| plan.options.contains_key(*f))
    {
        write_stderr_safe(&format!(
            "This mix of options does not work together. Run pdd {NAME_LINT} --help.\n"
        ));
        return 2;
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
            )
        });
        if disallowed {
            write_stderr_safe(&format!(
                "pdd {NAME_LINT} --ai accepts target paths, --diff [BASE], --base REF, --provider NAME (or --agent NAME), --json, and --timeout MIN.\n"
            ));
            return 2;
        }
        return dispatch_adaptive_ai_lint(plan, opts);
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
        let check_opts = build_lint_remote_check_options(plan);
        return run_check(opts.cwd, &plan.operands, &check_opts, opts.env);
    }

    // Default `pdd lint` and `pdd lint --local` / `pdd lint --diff`: unified offline 0-AI structural lint.
    let diff_opt = plan.options.get("--diff");
    let diff = diff_opt.map(OptionValue::as_str);
    let base_ref =
        opt_str(&plan.options, "--base").or_else(|| diff_opt.and_then(OptionValue::as_str));
    let no_git = has_flag(&plan.options, "--no-git");
    let req = LocalLintRequest {
        cwd: opts.cwd,
        words: &plan.operands,
        json: has_flag(&plan.options, "--json"),
        diff,
        base_ref,
        run_commands: false,
        trust_working_tree: false,
        include_svg: true,
        include_upstream: false,
    };
    run_local_lint_with_options(&req, no_git, has_flag(&plan.options, "--metrics"))
}

pub(crate) fn dispatch_test(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let live_local = match validate_live_local_plan(plan, true) {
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

    if has_flag(&plan.options, "--local") {
        write_stderr_safe("--local requires --lint and accepts only Story words and --json.\n");
        return 2;
    }

    if has_flag(&plan.options, "--remote") {
        write_stderr_safe(&format!(
            "Use pdd {NAME_LINT} --remote [STORY...] [--json] [--timeout MIN] [--max-calls N].\n"
        ));
        return 2;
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
        let disallowed = plan
            .options
            .keys()
            .any(|k| !matches!(k.as_str(), "--target" | "--json" | "--verbose" | "--ports"));
        if disallowed {
            write_stderr_safe(
                "pdd test --target code accepts only --json, --verbose and Story selections.\n",
            );
            return 2;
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

    let effective_operands =
        if plan.options.contains_key("--diff") || plan.options.contains_key("--base") {
            match resolve_diff_scoped_tests(plan, opts) {
                DiffScopeOutcome::Selected(paths) => paths,
                DiffScopeOutcome::Done(code) => return code,
            }
        } else {
            plan.operands.clone()
        };

    let check_opts = build_test_check_options(plan);
    let ext = CheckOptionsExt {
        base: check_opts,
        retry_unresolved: opt_str(&plan.options, "--retry-unresolved").map(String::from),
        live_local,
        skip_auto_reconcile: false,
        suppress_stdout: false,
    };
    run_check_ext(opts.cwd, &effective_operands, &ext, opts.env)
}

fn empty_request_row(req_id: &str) -> BatchRow {
    BatchRow {
        test: "-".to_string(),
        story: "-".to_string(),
        story_path: None,
        title: Some("-".to_string()),
        state: "unknown".to_string(),
        reason_code: None,
        reason: None,
        request_ids: vec![req_id.to_string()],
        calls: Some(Value::Number(0.into())),
        accounting_complete: Some(false),
        seconds: None,
        report_url: None,
        engine_sha: None,
        requested_model: None,
        failed_checks: None,
        checks: None,
        all_checks: None,
        refusals: None,
        cached_at: None,
        draft: None,
        restarted_once: None,
        cap: None,
        dropped_clause_citations: None,
        clause_warnings: None,
        targeted_scenario: None,
        sibling_covered_criteria: None,
        reservation_reconciled: None,
        note: None,
        recovery_state: None,
        binding_plan: None,
    }
}

fn request_identity_conflicts(doc: &Value, req_id: &str) -> bool {
    if let Some(rid) = doc.get("requestId").and_then(Value::as_str) {
        if !rid.is_empty() && rid != req_id {
            return true;
        }
    }
    if let Some(id) = doc.get("id").and_then(Value::as_str) {
        if !id.is_empty() && id != req_id {
            return true;
        }
    }
    if let Some(cmd) = doc.get("command").and_then(Value::as_str) {
        if !cmd.is_empty() && cmd != "check" {
            return true;
        }
    }
    false
}

/// Read-only single-request lookup for `pdd test --request <UUID>` (0 AI calls, never submits work).
fn dispatch_test_request(req_id: &str, json: bool, opts: &RunCliOptions<'_>) -> i32 {
    let client = match RuntimeClient::from_env(opts.env) {
        Ok(c) => c,
        Err(e) => {
            write_stderr_safe(&format!("{}\n", e.message()));
            return e.exit_code();
        }
    };

    let mut row = empty_request_row(req_id);
    match client.poll_run(req_id, None, false, |_| {}) {
        Ok(reply) => {
            let status = reply.status();
            if status == 200 {
                if let Some(doc) = reply.json() {
                    if request_identity_conflicts(doc, req_id) {
                        row.reason_code = Some("job-identity-mismatch".to_string());
                        row.reason = Some(
                            "The interpreter answered with another request ID or command."
                                .to_string(),
                        );
                    } else {
                        let state = doc
                            .get("state")
                            .and_then(Value::as_str)
                            .unwrap_or("unknown");
                        let result = doc.get("result").and_then(Value::as_object);
                        let usage = doc.get("usage").and_then(Value::as_object);
                        row.state = state.to_string();
                        if let Some(t) = doc
                            .get("scenario")
                            .or_else(|| doc.get("test"))
                            .and_then(Value::as_str)
                            .filter(|s| !s.is_empty())
                        {
                            row.test = t.to_string();
                        }
                        if let Some(s) = doc
                            .get("story")
                            .and_then(Value::as_str)
                            .filter(|s| !s.is_empty())
                        {
                            row.story = s.to_string();
                        }
                        row.calls = usage
                            .and_then(|u| u.get("calls").or_else(|| u.get("ai_calls")))
                            .or_else(|| result.and_then(|r| r.get("calls")))
                            .cloned()
                            .or_else(|| Some(Value::Number(0.into())));
                        row.accounting_complete = usage
                            .and_then(|u| u.get("accounting_complete"))
                            .and_then(Value::as_bool)
                            .or_else(|| Some(is_terminal_job_state(state)));
                        row.report_url = doc
                            .get("report_url")
                            .or_else(|| result.and_then(|r| r.get("report_url")))
                            .and_then(Value::as_str)
                            .and_then(|u| {
                                valid_browser_link(u, client.origin(), BrowserLinkKind::Report)
                            });
                        row.engine_sha = doc
                            .get("engine_sha")
                            .and_then(Value::as_str)
                            .map(String::from);
                        row.requested_model = usage
                            .and_then(|u| u.get("model").or_else(|| u.get("requested_model")))
                            .and_then(Value::as_str)
                            .map(String::from);
                        row.reason_code = doc
                            .get("reason_code")
                            .or_else(|| result.and_then(|r| r.get("reason_code")))
                            .or_else(|| doc.get("error").and_then(|e| e.get("code")))
                            .and_then(Value::as_str)
                            .map(String::from);
                        row.reason = doc
                            .get("reason")
                            .or_else(|| result.and_then(|r| r.get("reason")))
                            .or_else(|| doc.get("error").and_then(|e| e.get("message")))
                            .and_then(Value::as_str)
                            .map(|m| redact_secrets(m, &[]));
                        row.checks = result
                            .and_then(|r| r.get("checks"))
                            .and_then(Value::as_array)
                            .cloned();
                        row.failed_checks = result
                            .and_then(|r| r.get("failed_checks"))
                            .and_then(Value::as_array)
                            .cloned();
                        row.refusals = result
                            .and_then(|r| r.get("refusals").or_else(|| r.get("problems")))
                            .and_then(Value::as_array)
                            .cloned();
                    }
                } else {
                    row.reason_code = Some("invalid-run-response".to_string());
                    row.reason = Some("pdd could not read this run.".to_string());
                }
            } else if status == 404 {
                row.reason_code = Some("run-not-found".to_string());
                row.reason = Some("pdd could not read this run.".to_string());
            } else if status == 410 {
                row.reason_code = Some("result-expired".to_string());
                row.reason = Some("The result expired.".to_string());
            } else {
                row.reason_code = Some(format!("http-{status}"));
                row.reason = Some(format!("pdd could not read this run (HTTP {status})."));
            }
        }
        Err(err) => {
            let clean_msg = redact_secrets(err.message(), &[]);
            if err.exit_code() == 5 {
                write_stderr_safe(&format!("{clean_msg}\n"));
            }
            row.reason_code = Some(err.code().to_string());
            row.reason = Some(clean_msg);
        }
    }

    let exit_code = exit_for(&row.state);
    if json {
        let reported_calls = row.calls.as_ref().and_then(Value::as_u64).unwrap_or(0);
        let calls_label = if reported_calls == 1 {
            "1 AI call".to_string()
        } else {
            format!("{reported_calls} AI calls")
        };
        let summary = format!(
            "{} ({calls_label})",
            summary_line(std::slice::from_ref(&row), None)
        );
        let mut row_val = serde_json::to_value(&row).unwrap_or_else(|_| serde_json::json!({}));
        if let Some(obj) = row_val.as_object_mut() {
            obj.insert("request_id".to_string(), Value::String(req_id.to_string()));
        }
        let repo_val = git_root(opts.cwd)
            .map(|p| Value::String(p.to_string_lossy().into_owned()))
            .unwrap_or(Value::Null);
        let mut payload = Map::new();
        payload.insert(
            "schema_version".to_string(),
            Value::String("pdd-runtime.check-result.v1".to_string()),
        );
        payload.insert("ok".to_string(), Value::Bool(exit_code == 0));
        payload.insert("batch".to_string(), Value::Null);
        payload.insert("repo".to_string(), repo_val);
        payload.insert("exit_code".to_string(), Value::Number(exit_code.into()));
        payload.insert("summary_line".to_string(), Value::String(summary));
        if let Some(ref url) = row.report_url {
            if !url.is_empty() {
                payload.insert("report_url".to_string(), Value::String(url.clone()));
            }
        }
        payload.insert("rows".to_string(), Value::Array(vec![row_val]));
        payload.insert("warnings".to_string(), Value::Array(Vec::new()));
        let _ = write_stdout_epipe_safe(&format!(
            "{}\n",
            serde_json::to_string(&Value::Object(payload)).unwrap_or_else(|_| "{}".to_string())
        ));
    } else {
        let out = render_text(
            std::slice::from_ref(&row),
            None,
            row.report_url.as_deref(),
            false,
            &[],
        );
        let _ = write_stdout_epipe_safe(&out);
    }
    exit_code
}

enum DiffScopeOutcome {
    Selected(Vec<String>),
    Done(i32),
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
    let mut changed = BTreeSet::new();
    let base_diff = git_exec(
        root,
        &[
            "diff",
            "--no-color",
            "--no-renames",
            "--name-only",
            "-z",
            &anchor,
            "--",
        ],
    );
    if !base_diff.ok() {
        return Err(format!(
            "Could not diff against base ref \"{}\".",
            cause_text(base_ref, &[])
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

fn select_tests_affected_by_paths(
    root: &Path,
    found: &DiscoveredProject,
    candidates: &[MatchedTest],
    changed: &[String],
) -> Vec<String> {
    if changed.is_empty() {
        return Vec::new();
    }
    if changed.iter().any(|p| {
        matches!(
            p.as_str(),
            "app-map.json"
                | "app/app-map.json"
                | "pdd-workspace.json"
                | "pdd-bindings.json"
                | "pdd-source.json"
        )
    }) {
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
                doc.get("steps")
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

/// Scope `pdd test --diff [BASE]` / `pdd test --base REF` to Stories affected since `BASE`.
fn resolve_diff_scoped_tests(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> DiffScopeOutcome {
    if DIFF_BASE_INCOMPATIBLE_TEST_FLAGS
        .iter()
        .any(|f| plan.options.contains_key(*f))
    {
        write_stderr_safe(&format!(
            "This mix of options does not work together. Run pdd {NAME_TEST} --help.\n"
        ));
        return DiffScopeOutcome::Done(2);
    }

    let base_opt = opt_str(&plan.options, "--base").map(str::trim);
    let diff_ref = plan
        .options
        .get("--diff")
        .and_then(OptionValue::as_str)
        .map(str::trim);
    if let (Some(b), Some(d)) = (base_opt, diff_ref) {
        if b != d {
            write_stderr_safe(
                "Pass one base ref: use either --diff BASE or --base BASE, not two different refs.\n",
            );
            return DiffScopeOutcome::Done(2);
        }
    }
    let explicit_base = base_opt.or(diff_ref);
    if let Some(raw) = explicit_base {
        if raw.is_empty() || raw.starts_with('-') {
            write_stderr_safe(&format!(
                "Invalid base ref \"{}\" for --diff/--base.\n",
                cause_text(raw, &[])
            ));
            return DiffScopeOutcome::Done(2);
        }
    }

    let Some(root) = git_root(opts.cwd) else {
        write_stderr_safe("No Git project root is available.\n");
        return DiffScopeOutcome::Done(2);
    };
    let real_root = fs::canonicalize(&root).unwrap_or(root);
    let base_ref = match explicit_base {
        Some(b) => b.to_string(),
        None => resolve_default_base_ref(&real_root).unwrap_or_else(|| "HEAD".to_string()),
    };

    let changed = match collect_changed_files_from_base(&real_root, &base_ref) {
        Ok(c) => c,
        Err(msg) => {
            write_stderr_safe(&format!("{msg}\n"));
            return DiffScopeOutcome::Done(2);
        }
    };

    let found = match discover_project(&real_root, plan.operands.is_empty()) {
        Ok(f) => f,
        Err(e) => {
            write_stderr_safe(&format!("{}\n", e.message()));
            return DiffScopeOutcome::Done(e.exit_code());
        }
    };
    if found.tests().is_empty() {
        write_stderr_safe(&format!("{NO_TESTS}\n"));
        return DiffScopeOutcome::Done(2);
    }

    let candidates: Vec<MatchedTest> = if plan.operands.is_empty() {
        found.tests().to_vec()
    } else {
        let norm_words = normalize_selection_words(&plan.operands, opts.cwd, &real_root, &found);
        let sel = select_tests(&found, &norm_words);
        if !sel.unknown().is_empty() || !sel.untested().is_empty() {
            let mut bad = sel.unknown().to_vec();
            bad.extend_from_slice(sel.untested());
            write_stderr_safe(&format!("No selected Story tests: {}\n", bad.join(", ")));
            return DiffScopeOutcome::Done(2);
        }
        sel.selected().to_vec()
    };

    let selected_paths = select_tests_affected_by_paths(&real_root, &found, &candidates, &changed);
    if selected_paths.is_empty() {
        let summary =
            format!("No Story tests are affected by changes against {base_ref}. 0 AI calls.");
        if has_flag(&plan.options, "--json") {
            let payload = serde_json::json!({
                "schema_version": "pdd-runtime.check-result.v1",
                "ok": true,
                "batch": Value::Null,
                "repo": real_root.to_string_lossy(),
                "base": base_ref,
                "changed_paths": changed,
                "exit_code": 0,
                "summary_line": summary,
                "rows": [],
                "files": [],
                "warnings": [],
            });
            let _ = write_stdout_epipe_safe(&format!("{payload}\n"));
        } else {
            let _ = write_stdout_epipe_safe(&format!("{summary}\n"));
        }
        return DiffScopeOutcome::Done(0);
    }

    DiffScopeOutcome::Selected(selected_paths)
}

pub(crate) fn dispatch_try(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let live_local = match validate_live_local_plan(plan, false) {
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
        },
        live_local,
    };
    run_try_ext(opts.cwd, &plan.operands, &ext, opts.env)
}

// Prompt: prompts/cli/pdd-cli.prompt.md

//! CLI dispatch bridge connecting `pdd test`, `pdd prove`, `pdd .`,
//! `pdd connect`, `pdd auto-approve`, `pdd approvals`, and `--agent-sandbox`
//! to the native live-local controller.

use super::access::{run_approvals, run_auto_approve, run_connect};
use super::agent_sandbox::run_sandboxed_agent;
use super::manifest::load_command_manifest;
use super::mutations::run_mutation_check_cli;
use super::policy::is_interactive_terminal;
use super::prompt_bridge::{discover_story_test_targets, PromptSpaceBridgeConfig};
use super::runner::{
    evaluate_prior_live_state_with_hashes, execute_live_local, LiveLocalRunRequest,
    LiveLocalRunResult, LiveLocalTrigger,
};
use crate::catalog::NAME_TEST;
use crate::parser::{OptionValue, ParsedPlan};
use pdd_core::discovery::discover_project;
use pdd_core::live_local::{
    build_simulated_report, detect_repo_trust, load_repo_live_local_declarations,
    parse_live_local_declarations, probe_host_readiness_readonly, EvidenceItem,
    LiveLocalDeclarations, LiveLocalReport, NeedSpec, ProofLevel, RepoTrust,
};
use pdd_core::verify_paths::load_verify_config;
use pdd_infra::git::{git_exec, git_root, merge_base, resolve_commit, resolve_default_base_ref};
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use pdd_prove::{LiveLocalProveHook, LiveLocalProveOutcome};
use pdd_runtime::LiveLocalOptions;
use std::collections::{BTreeMap, BTreeSet};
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
    "--base",
    "--stale",
    "--journeys",
    "--lf",
    "--request",
    "--single-request",
    "--step",
    "--scenario-only",
    "--jit",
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
    "--host-mode",
    "--surfaces",
    "--allow-origins",
    "--trust-proxy",
    "--serve-token",
    "--serve-header",
    "--auto-rollover",
    "--call",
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

const EXPLICIT_PROVE_LOCAL_PROOF_FLAGS: &[&str] = &[
    "--dangerously-skip-permissions",
    "--real",
    "--sandbox",
    "--agent-sandbox",
];

pub fn has_explicit_local_proof_flags(options: &BTreeMap<String, OptionValue>) -> bool {
    EXPLICIT_LOCAL_PROOF_FLAGS
        .iter()
        .any(|f| options.contains_key(*f))
}

pub fn has_explicit_prove_local_proof_flags(options: &BTreeMap<String, OptionValue>) -> bool {
    EXPLICIT_PROVE_LOCAL_PROOF_FLAGS
        .iter()
        .any(|f| options.contains_key(*f))
}

fn has_incompatible_local_proof_flags(
    options: &BTreeMap<String, OptionValue>,
    is_check: bool,
) -> bool {
    let incompatible = if is_check {
        LIVE_LOCAL_INCOMPATIBLE_TEST_FLAGS
    } else {
        LIVE_LOCAL_INCOMPATIBLE_TRY_FLAGS
    };
    incompatible.iter().any(|f| options.contains_key(*f))
}

fn extract_selected_stems(operands: &[String]) -> BTreeSet<String> {
    operands
        .iter()
        .filter_map(|op| {
            let trimmed = op.trim().trim_start_matches("./").replace('\\', "/");
            if trimmed.is_empty() || trimmed == "." {
                return None;
            }
            let is_scenario_json = trimmed.to_ascii_lowercase().ends_with(".json");
            Path::new(&trimmed)
                .file_stem()
                .and_then(|s| s.to_str())
                .map(|s| (s.trim_end_matches(".prompt").to_string(), is_scenario_json))
        })
        .flat_map(|(stem, is_scenario_json)| {
            let split_base = is_scenario_json
                .then(|| {
                    stem.split_once('.')
                        .map(|(head, _)| head.to_string())
                        .filter(|head| !head.is_empty() && *head != stem)
                })
                .flatten();
            std::iter::once(stem).chain(split_base)
        })
        .collect()
}

/// Resolve which declared proof clauses (`Live-local` and `Simulated`) are in scope for
/// `operands`. Whole-repo selections (`operands` empty or `.`) select all declared clauses;
/// explicit Story targets match dedicated clause/part names first and never drag in unrelated
/// `Live-local` clauses.
pub fn selected_clause_ids_for_operands(
    repo_root: &Path,
    decl: &LiveLocalDeclarations,
    operands: &[String],
) -> BTreeSet<String> {
    if decl.proof_clauses().is_empty() {
        return BTreeSet::new();
    }
    let mut selected_stems = extract_selected_stems(operands);
    if selected_stems.is_empty() {
        return decl.proof_clauses().keys().cloned().collect();
    }
    for st in discover_story_test_targets(repo_root, operands) {
        if !st.stem.is_empty() {
            selected_stems.insert(st.stem);
        }
    }

    let live_ids: Vec<&String> = decl
        .proof_clauses()
        .iter()
        .filter(|(_, c)| c.level() == ProofLevel::LiveLocal)
        .map(|(cid, _)| cid)
        .collect();
    let allow_bare_part = decl.proof_clauses().len() == 1 || live_ids.len() == 1;

    let mut direct_matches = BTreeSet::new();
    for (cid, clause) in decl.proof_clauses() {
        let matched = selected_stems.contains(cid)
            || clause.parts().iter().any(|part| {
                selected_stems.contains(&format!("{cid}-{part}"))
                    || selected_stems.contains(&format!("{cid}_{part}"))
                    || (allow_bare_part && selected_stems.contains(part))
            });
        if matched {
            direct_matches.insert(cid.clone());
        }
    }
    if !direct_matches.is_empty() {
        return direct_matches;
    }

    let all_stories = discover_story_test_targets(repo_root, &[]);
    let verify_cfg = load_verify_config(repo_root, None);
    // In a verify.checks-only repository with zero Story files on disk, no Story file can
    // disambiguate clauses by filename, so all declared clauses remain in scope.
    if all_stories.is_empty() && !verify_cfg.checks().is_empty() {
        return decl.proof_clauses().keys().cloned().collect();
    }

    // No explicit name match: only fall back to a SINGLE live clause when there is no
    // dedicated Story for that clause on disk AND either `verify.checks` exist or the
    // selected Story is the repo's only Story or declares external ports.
    if live_ids.len() == 1 {
        let only_cid = live_ids[0];
        let only_clause = &decl.proof_clauses()[only_cid];
        let dedicated_story_exists = all_stories.iter().any(|st| {
            st.stem == *only_cid
                || only_clause.parts().iter().any(|part| {
                    st.stem == format!("{only_cid}-{part}")
                        || st.stem == format!("{only_cid}_{part}")
                })
        });
        if dedicated_story_exists {
            return BTreeSet::new();
        }
        if !verify_cfg.checks().is_empty() || all_stories.len() <= 1 {
            return BTreeSet::from([only_cid.clone()]);
        }
        let selected_stories = discover_story_test_targets(repo_root, operands);
        if selected_stories.iter().any(|st| !st.ports.is_empty()) {
            return BTreeSet::from([only_cid.clone()]);
        }
    }

    BTreeSet::new()
}

struct LocalProofGate {
    enabled: bool,
    has_explicit_local: bool,
    has_incompatible: bool,
}

fn evaluate_local_proof_gate(plan: &ParsedPlan, cwd: &Path, is_check: bool) -> LocalProofGate {
    let mock = has_flag(&plan.options, "--mock");
    let has_explicit_local = has_explicit_local_proof_flags(&plan.options);
    let has_incompatible = has_incompatible_local_proof_flags(&plan.options, is_check);

    if mock {
        return LocalProofGate {
            enabled: false,
            has_explicit_local,
            has_incompatible,
        };
    }
    if has_explicit_local {
        return LocalProofGate {
            enabled: true,
            has_explicit_local,
            has_incompatible,
        };
    }
    if has_incompatible
        || (!is_check
            && plan
                .operands
                .iter()
                .any(|w| is_standalone_program_target(w)))
    {
        return LocalProofGate {
            enabled: false,
            has_explicit_local,
            has_incompatible,
        };
    }
    let repo_root = git_root(cwd).unwrap_or_else(|| cwd.to_path_buf());
    let raw_pdd = pdd_infra::fs_safe::read_safe_utf8(
        &repo_root,
        "pdd.json",
        pdd_infra::fs_safe::DEFAULT_MAX_FILE_BYTES,
    );
    let pdd_json_syntax_ok = raw_pdd
        .as_deref()
        .is_some_and(|raw| serde_json::from_str::<serde_json::Value>(raw).is_ok());
    let decl = match raw_pdd.as_deref() {
        Some(raw) => parse_live_local_declarations(raw),
        None => LiveLocalDeclarations::default(),
    };
    if pdd_json_syntax_ok && decl.is_declared() && !decl.is_valid() {
        return LocalProofGate {
            enabled: true,
            has_explicit_local,
            has_incompatible,
        };
    }
    let effective_decl = decl.with_default_live_clause_if_needed();
    if !effective_decl.is_valid() || !effective_decl.has_live_clauses() {
        return LocalProofGate {
            enabled: false,
            has_explicit_local,
            has_incompatible,
        };
    }
    if !is_check && discover_project(&repo_root, false).is_ok_and(|proj| proj.tests().is_empty()) {
        return LocalProofGate {
            enabled: false,
            has_explicit_local,
            has_incompatible,
        };
    }
    let selected = selected_clause_ids_for_operands(&repo_root, &effective_decl, &plan.operands);
    let has_selected_live = selected.iter().any(|cid| {
        effective_decl
            .proof_clauses()
            .get(cid)
            .is_some_and(|c| c.level() == ProofLevel::LiveLocal)
    });
    LocalProofGate {
        enabled: has_selected_live,
        has_explicit_local,
        has_incompatible,
    }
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
    let gate = evaluate_local_proof_gate(plan, cwd, is_check);

    if unsafe_no_sandbox {
        write_stderr_safe(
            "--unsafe-no-sandbox is forbidden; local proof requires verified sandbox isolation.\n",
        );
        return Err(2);
    }

    if mock {
        if gate.has_explicit_local {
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
        if is_check
            && (plan.options.contains_key("--jit")
                || plan.options.contains_key("--blind-build")
                || plan.options.contains_key("--target"))
        {
            write_stderr_safe(&format!(
                "--mock cannot be combined with --jit, --target code, --target both, or --blind-build. Run pdd {NAME_TEST} --help.\n"
            ));
            return Err(2);
        }
        return Ok(LiveLocalOptions::default());
    }

    if !gate.enabled {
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
    if gate.has_incompatible {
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
        let solo_no_stories = gate.has_explicit_local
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
        let envelope = if let Some(serde_json::Value::Object(mut hosted)) = res.hosted_json.clone()
        {
            hosted.insert("exit_code".to_string(), serde_json::json!(res.exit_code));
            if hosted.contains_key("ok") {
                hosted.insert("ok".to_string(), serde_json::json!(res.exit_code == 0));
            }
            hosted.insert(
                "live_local".to_string(),
                serde_json::to_value(&res.report).unwrap_or(serde_json::Value::Null),
            );
            serde_json::Value::Object(hosted)
        } else {
            serde_json::json!({
                "exit_code": res.exit_code,
                "live_local": res.report,
            })
        };
        let _ = write_stdout_epipe_safe(&format!("{envelope}\n"));
    } else {
        let _ = write_stdout_epipe_safe(&res.report.format_plain());
    }
}

/// Returns true when a parsed plan activates real local sandboxed execution
/// (using the single shared gate predicate).
pub fn plan_selects_local_proof(plan: &ParsedPlan, cwd: &Path, is_check: bool) -> bool {
    evaluate_local_proof_gate(plan, cwd, is_check).enabled
}

/// When direct Try (`pdd <STORY|.>`) activates automatic (non-explicit) local proof in a
/// non-interactive terminal, with `--no-open`, or in an unapproved repository, return a concise
/// stderr note so `dispatch_try` opens the ordinary mocked Prompt Space session rather than
/// blocking indefinitely.
pub fn should_fallback_auto_try_to_mocked(
    plan: &ParsedPlan,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    stdin_is_tty: bool,
    no_open: bool,
) -> Option<&'static str> {
    if has_explicit_local_proof_flags(&plan.options) {
        return None;
    }
    let repo_root = git_root(cwd).unwrap_or_else(|| cwd.to_path_buf());
    let decl = load_repo_live_local_declarations(&repo_root);
    if !decl.is_valid() {
        return None;
    }
    if !stdin_is_tty || !is_interactive_terminal(env) || no_open {
        return Some(
            "Note: running mocked Prompt Space session (non-interactive or --no-open); run pdd test in a terminal for local proof.",
        );
    }
    let snapshot = probe_host_readiness_readonly(&repo_root, &decl, env, 500);
    let signed_skip_authorized =
        snapshot.auto_approve() && snapshot.owner_approved() && snapshot.auto_approve_signed();
    if !snapshot.approved() && !signed_skip_authorized {
        return Some(
            "Note: running mocked Prompt Space session (local proof not yet approved; run pdd doctor or pass --mock).",
        );
    }
    None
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
    let max_total_calls =
        opt_str(&plan.options, "--max-total-calls").and_then(|s| s.parse::<u64>().ok());
    let decl_for_scope =
        load_repo_live_local_declarations(&repo_root).with_default_live_clause_if_needed();
    let has_specific_operands = !extract_selected_stems(&plan.operands).is_empty();
    let selected_clauses = if has_specific_operands && decl_for_scope.is_valid() {
        Some(selected_clause_ids_for_operands(
            &repo_root,
            &decl_for_scope,
            &plan.operands,
        ))
    } else {
        None
    };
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
        max_total_calls,
        selected_clauses: selected_clauses.as_ref(),
        prompt_space_bridge,
    });
    emit_live_local_cli_output(&res, json);
    res.exit_code
}

/// Build a selection-aware simulated proof report for `--mock` (and non-live ordinary) runs
/// across `pdd test` and direct mocked Try. Returns `None` when the selected Stories map to
/// zero declared clauses (preventing false hints for unrelated Stories).
pub fn build_selected_simulated_report(
    cwd: &Path,
    operands: &[String],
    env: &BTreeMap<String, String>,
    hosted_exit_code: i32,
) -> Option<LiveLocalReport> {
    let root = git_root(cwd)?;
    let decl = load_repo_live_local_declarations(&root).with_default_live_clause_if_needed();
    if !decl.is_declared() || !decl.is_valid() || decl.proof_clauses().is_empty() {
        return None;
    }
    let selected_ids = selected_clause_ids_for_operands(&root, &decl, operands);
    if selected_ids.is_empty() {
        return None;
    }
    let scoped_clauses: BTreeMap<String, pdd_core::live_local::ProofClause> = decl
        .proof_clauses()
        .iter()
        .filter(|(cid, _)| selected_ids.contains(*cid))
        .map(|(cid, c)| (cid.clone(), c.clone()))
        .collect();
    let scoped_decl = LiveLocalDeclarations::from_parts(
        decl.needs().clone(),
        decl.runtime_parts().to_vec(),
        scoped_clauses,
    );
    let (prior, stale) = evaluate_prior_live_state_with_hashes(&root, &scoped_decl, env);
    let mut selected_stems = extract_selected_stems(operands);
    if !selected_stems.is_empty() {
        for st in discover_story_test_targets(&root, operands) {
            if !st.stem.is_empty() {
                selected_stems.insert(st.stem);
            }
        }
    }
    let mut sim_evidence = Vec::new();
    for (cid, clause) in scoped_decl.proof_clauses() {
        let matched_parts: BTreeSet<&str> = if selected_stems.is_empty()
            || selected_stems.contains(cid)
            || clause.parts().len() <= 1
        {
            clause.parts().iter().map(String::as_str).collect()
        } else {
            let explicit_parts: BTreeSet<&str> = clause
                .parts()
                .iter()
                .filter(|part| {
                    selected_stems.contains(&format!("{cid}-{part}"))
                        || selected_stems.contains(&format!("{cid}_{part}"))
                        || selected_stems.contains(part.as_str())
                })
                .map(String::as_str)
                .collect();
            if explicit_parts.is_empty() {
                clause.parts().iter().map(String::as_str).collect()
            } else {
                explicit_parts
            }
        };
        for part in clause.parts() {
            if !matched_parts.contains(part.as_str()) {
                continue;
            }
            if hosted_exit_code == 0 {
                sim_evidence.push(EvidenceItem::passed(cid, part));
            } else if hosted_exit_code == 1 {
                sim_evidence.push(EvidenceItem::failed(cid, part));
            }
        }
    }
    let (report, _) = build_simulated_report(&scoped_decl, &sim_evidence, prior);
    Some(report.with_stale_hashes(stale))
}

/// Merge a `LiveLocalReport` into a captured hosted Check JSON stdout string without discarding
/// any hosted Check fields.
pub fn merge_live_local_into_json_stdout(
    raw_stdout: Option<&str>,
    report: &LiveLocalReport,
    exit_code: i32,
) -> String {
    if let Some(raw) = raw_stdout {
        if let Ok(serde_json::Value::Object(mut map)) =
            serde_json::from_str::<serde_json::Value>(raw.trim())
        {
            map.insert(
                "live_local".to_string(),
                serde_json::to_value(report).unwrap_or(serde_json::Value::Null),
            );
            return format!("{}\n", serde_json::Value::Object(map));
        }
        return raw.to_string();
    }
    let fallback = serde_json::json!({
        "exit_code": exit_code,
        "live_local": report,
    });
    format!("{fallback}\n")
}

/// Emit selection-aware simulated hint and stale-hash lines after a passing mocked Check or Try.
pub fn emit_selected_stage1_live_hint(
    cwd: &Path,
    operands: &[String],
    env: &BTreeMap<String, String>,
) {
    if let Some(report) = build_selected_simulated_report(cwd, operands, env, 0) {
        if let Some(stale) = report.stale_hashes() {
            if !stale.is_empty() {
                let _ =
                    write_stdout_epipe_safe(&format!("Stale proof hashes: {}\n", stale.join(", ")));
            }
        }
        if let Some(hint) = report.hint() {
            let _ = write_stdout_epipe_safe(&format!("{hint}\n"));
        }
    }
}

/// Print `Run pdd test for local proof.` after a passing `--mock` `pdd test` when
/// declared live-local clauses have missing or stale proof receipts (including offline hash drift).
pub fn maybe_emit_stage1_live_hint(cwd: &Path, env: &BTreeMap<String, String>) {
    emit_selected_stage1_live_hint(cwd, &[], env);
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
            max_total_calls: None,
            selected_clauses: None,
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

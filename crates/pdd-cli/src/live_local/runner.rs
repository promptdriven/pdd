// Prompt: prompts/cli/live-local.prompt.md

//! End-to-end live-local proof orchestrator (P0 + P1 + P2).
//!
//! Coordinates declaration validation, optional narrowing `--command-manifest`,
//! repo approval and server-signed skip mode (`--dangerously-skip-permissions`),
//! outside-sandbox `test-api` proxy key-swap & atomic caps, `--real <need>` biometric/
//! passkey verification, OS/VM isolation mode selection (`--sandbox os|vm`),
//! sandbox-internal `program` spawns (never executed on host), per-clause proxy
//! need isolation, `--agent-sandbox` reporting, machine-wide 2-slot locks, orphan
//! sweeping, offline `ProofHashManifest` receipts, and honest exit codes (`0`/`1`/`2`/`3`).

use super::access::verify_human_real_auth;
use super::manifest::{load_command_manifest, ManifestCommand, ManifestCommandMode};
use super::policy::{
    format_manifest_excluded_line, format_unconfirmed_write_line, is_interactive_terminal,
    prompt_yes_no, validate_unsafe_no_sandbox, UnsafePolicyContext, ALLOW_WRITE_PROMPT,
    APPROVE_REPO_PROMPT, BLOCKED_BY_SANDBOX_LINE, BLOCKED_BY_VM_SANDBOX_LINE, NOT_READY_LINE,
    QUEUED_FOR_APPROVAL_LINE, UNTRUSTED_OS_FORBIDDEN_LINE,
};
#[cfg(unix)]
use super::prompt_attribution::{attribute_prompt_space_live_evidence, StoryRunObservation};
use super::prompt_attribution::{
    extract_calls_used_from_json, merge_hosted_check_json, resolve_check_command_for_cell,
    synthesize_default_clause_for_declared_needs, synthesize_legacy_manifest_declarations,
    synthesize_prompt_runtime_manifest_declarations,
};
#[cfg(unix)]
use super::prompt_bridge::{
    discover_story_test_targets, synthesize_prompt_runtime_manifest, SandboxExecBridge,
};
use super::prompt_bridge::{PromptSpaceBridgeConfig, PromptSpaceLiveKind};
use super::sandbox::{
    PrepareFailure, ProxyApproval, SandboxAttempt, SandboxMode, SandboxRunner, TestApiProxyRoute,
    UntrustedReportArtifact,
};
use super::slots::LiveRunSlot;
use super::spawns::{
    wrap_check_with_sandboxed_program_spawns, SandboxedProgramSpawn, SpawnManager,
};
use pdd_core::live_local::{
    build_live_report, canonical_repo_identity, check_prior_live_state_with_hashes,
    compute_repo_proof_hashes, count_rolling_24h_usage, enqueue_approval_item,
    find_host_tool_outside_repo, find_keychain_binding, find_real_grant, load_keychain_secret,
    load_owner_profile, load_repo_live_local_declarations, parse_live_local_declarations,
    probe_host_readiness_readonly, raw_live_local_fingerprint, record_rolling_24h_call,
    save_live_proof_receipt, save_repo_approval, sha256_hex, ApprovalQueueItem, EvidenceItem,
    LiveLocalDeclarations, LiveLocalOutcome, LiveLocalReport, LiveProofReceipt, NeedSpec,
    PriorLiveState, ProofLevel, RepoKey, RepoTrust, SpawnTarget, TestApiLimits, UsageKind,
    DEFAULT_PDD_MAX_CALLS_PER_24H, DEFAULT_PDD_MAX_CALLS_PER_RUN, SANDBOX_POLICY_VERSION,
};
use pdd_core::verify_paths::load_verify_config;
use pdd_infra::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::git_exec;
use pdd_infra::subprocess::write_stderr_safe;
use std::collections::{BTreeMap, BTreeSet};
use std::net::SocketAddr;
use std::path::{Path, PathBuf};

const DEFAULT_CHECK_TIMEOUT_MS: u64 = 120_000;
const FAILURE_SNIPPET_MAX_CHARS: usize = 240;

/// Invocation mode that determines whether interactive approval prompting is allowed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LiveLocalTrigger {
    ExplicitTest,
    AutoProve,
    AutoProjectRun,
}

/// Request passed to the live-local proof orchestrator.
pub struct LiveLocalRunRequest<'a> {
    pub repo_root: &'a Path,
    pub trigger: LiveLocalTrigger,
    pub command_manifest: Option<&'a Path>,
    pub allow_live_writes: bool,
    pub unsafe_no_sandbox: bool,
    pub skip_prompts: bool,
    pub dangerously_skip_permissions: bool,
    pub real_needs: &'a [String],
    pub sandbox_mode: Option<&'a str>,
    pub agent_sandbox: bool,
    pub json: bool,
    pub git_ref_override: Option<&'a str>,
    pub simulated_evidence: Vec<EvidenceItem>,
    pub env: &'a BTreeMap<String, String>,
    pub timeout_ms: Option<u64>,
    pub max_total_calls: Option<u64>,
    pub selected_clauses: Option<&'a BTreeSet<String>>,
    pub prompt_space_bridge: Option<PromptSpaceBridgeConfig<'a>>,
}

/// Complete result of a live-local proof stage.
#[derive(Debug, Clone)]
pub struct LiveLocalRunResult {
    pub exit_code: i32,
    pub report: LiveLocalReport,
    pub untrusted_reports: Vec<UntrustedReportArtifact>,
    pub sandbox_backend: Option<String>,
    pub blocked_attempts: Vec<SandboxAttempt>,
    /// True when this invocation ran an interactive Prompt Space Try preview session (not a Check proof).
    pub interactive_try: bool,
    /// Captured hosted Check JSON envelope (if a hosted Check ran) to extend with `live_local`.
    pub hosted_json: Option<serde_json::Value>,
}

/// Compute `priorLive` freshness (`Current` | `Stale` | `Missing`) and offline
/// `stale_hashes` keys for stage-1 `pdd test` and cached proof checks.
pub fn evaluate_prior_live_state_with_hashes(
    repo_root: &Path,
    decl: &LiveLocalDeclarations,
    env: &BTreeMap<String, String>,
) -> (PriorLiveState, Vec<String>) {
    let required_live: BTreeSet<String> = decl
        .proof_clauses()
        .iter()
        .filter(|(_, c)| c.level() == ProofLevel::LiveLocal)
        .map(|(id, _)| id.clone())
        .collect();
    if required_live.is_empty() {
        return (PriorLiveState::Current, Vec::new());
    }
    let repo_id = canonical_repo_identity(repo_root);
    let raw_pdd = read_safe_utf8(repo_root, "pdd.json", DEFAULT_MAX_FILE_BYTES);
    let decl_sha = declarations_hash(raw_pdd.as_deref());
    let src_sha = repo_source_fingerprint(repo_root);
    let snapshot = probe_host_readiness_readonly(repo_root, decl, env, 500);
    let tool_fps: BTreeMap<String, String> = snapshot
        .tool_identities()
        .iter()
        .map(|(k, v)| (k.clone(), v.fingerprint()))
        .collect();
    let current_hashes = compute_repo_proof_hashes(repo_root);
    check_prior_live_state_with_hashes(
        &repo_id,
        &decl_sha,
        &src_sha,
        &tool_fps,
        None,
        Some(&current_hashes),
        decl,
        env,
    )
}

/// Compute `priorLive` freshness (`Current` | `Stale` | `Missing`) for stage-1 `pdd test`.
pub fn evaluate_prior_live_state(
    repo_root: &Path,
    decl: &LiveLocalDeclarations,
    env: &BTreeMap<String, String>,
) -> PriorLiveState {
    evaluate_prior_live_state_with_hashes(repo_root, decl, env).0
}

fn env_test_skip_active(env: &BTreeMap<String, String>) -> bool {
    #[cfg(any(test, debug_assertions))]
    {
        env.get("PDD_LIVE_LOCAL_SKIP")
            .is_some_and(|v| v == "1" || v.eq_ignore_ascii_case("true"))
    }
    #[cfg(not(any(test, debug_assertions)))]
    {
        let _ = env;
        false
    }
}

fn resolve_pdd_test_api_limits(env: &BTreeMap<String, String>) -> Option<TestApiLimits> {
    #[cfg(any(test, debug_assertions))]
    let (per_run, per_24h) = {
        let pr = match env.get("PDD_TEST_PDD_MAX_RUN") {
            Some(v) => v.trim().parse::<u64>().ok()?,
            None => DEFAULT_PDD_MAX_CALLS_PER_RUN,
        };
        let p24 = match env.get("PDD_TEST_PDD_MAX_24H") {
            Some(v) => v.trim().parse::<u64>().ok()?,
            None => DEFAULT_PDD_MAX_CALLS_PER_24H,
        };
        (pr, p24)
    };
    #[cfg(not(any(test, debug_assertions)))]
    let (per_run, per_24h) = {
        let _ = env;
        (DEFAULT_PDD_MAX_CALLS_PER_RUN, DEFAULT_PDD_MAX_CALLS_PER_24H)
    };
    if per_run == 0 || per_24h == 0 {
        return None;
    }
    Some(TestApiLimits {
        max_calls_per_run: per_run,
        max_calls_per_24h: per_24h,
    })
}

/// Resolve an optional loopback-only test upstream override (strictly debug/test builds only!).
fn resolve_test_api_upstream_override(
    hosts: &[String],
    env: &BTreeMap<String, String>,
) -> Option<SocketAddr> {
    #[cfg(any(test, debug_assertions))]
    {
        let raw = env.get("PDD_TEST_API_UPSTREAM_MAP")?.trim();
        for entry in raw.split(',') {
            let Some((host, addr_str)) = entry.trim().split_once('=') else {
                continue;
            };
            if hosts.iter().any(|h| h.eq_ignore_ascii_case(host.trim())) {
                if let Ok(addr) = addr_str.trim().parse::<SocketAddr>() {
                    if addr.ip().is_loopback() {
                        return Some(addr);
                    }
                }
            }
        }
        None
    }
    #[cfg(not(any(test, debug_assertions)))]
    {
        let _ = (hosts, env);
        None
    }
}

fn parse_unpinned_spawns_hook(env: &BTreeMap<String, String>) -> BTreeSet<String> {
    #[cfg(any(test, debug_assertions))]
    {
        env.get("PDD_TEST_UNPINNED_SPAWNS")
            .map(|raw| {
                raw.split(',')
                    .map(|s| s.trim().to_string())
                    .filter(|s| !s.is_empty())
                    .collect()
            })
            .unwrap_or_default()
    }
    #[cfg(not(any(test, debug_assertions)))]
    {
        let _ = env;
        BTreeSet::new()
    }
}

fn make_queue_item_id(kind: &str, repo: &str, key: &str) -> String {
    let digest = sha256_hex(format!("{kind}:{repo}:{key}").as_bytes());
    format!("q_{}", &digest[..12])
}

fn truncate_snippet(raw: &str) -> String {
    let single: String = raw
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect::<Vec<_>>()
        .join(" | ");
    if single.chars().count() <= FAILURE_SNIPPET_MAX_CHARS {
        single
    } else {
        let mut s: String = single.chars().take(FAILURE_SNIPPET_MAX_CHARS).collect();
        s.push_str("...");
        s
    }
}

fn emit_failed_check_diagnostic(
    clause_id: &str,
    part_id: &str,
    exit_code: Option<i32>,
    stderr: &str,
    stdout: &str,
) {
    let code_str = exit_code
        .map(|c| c.to_string())
        .unwrap_or_else(|| "signal".to_string());
    let detail_raw = if !stderr.trim().is_empty() {
        stderr
    } else {
        stdout
    };
    let snippet = truncate_snippet(detail_raw);
    if snippet.is_empty() {
        write_stderr_safe(&format!(
            "Live-local check failed ({clause_id}:{part_id}, exit {code_str}).\n"
        ));
    } else {
        write_stderr_safe(&format!(
            "Live-local check failed ({clause_id}:{part_id}, exit {code_str}): {snippet}\n"
        ));
    }
}

/// Execute the complete live-local stage and return the structured report and honest exit code.
pub fn execute_live_local(req: &LiveLocalRunRequest<'_>) -> LiveLocalRunResult {
    // 1. Validate optional --command-manifest strictly before any sandbox or repo work.
    let manifest = match req.command_manifest {
        Some(path) => match load_command_manifest(path) {
            Ok(m) => Some(m),
            Err(err) => {
                write_stderr_safe(&format!("{err}\n"));
                return usage_error_result();
            }
        },
        None => None,
    };

    // Validate --sandbox flag value early.
    if let Some(mode_raw) = req.sandbox_mode {
        if mode_raw != "os" && mode_raw != "vm" {
            write_stderr_safe("Invalid --sandbox value; expected os or vm.\n");
            return usage_error_result();
        }
    }

    // 2. Load and strictly validate pdd.json declarations (at trusted git ref if provided).
    let raw_pdd = match req.git_ref_override {
        Some(gref) => {
            let show = git_exec(req.repo_root, &["show", &format!("{gref}:pdd.json")]);
            show.ok().then(|| show.stdout_utf8())
        }
        None => read_safe_utf8(req.repo_root, "pdd.json", DEFAULT_MAX_FILE_BYTES),
    };
    let mut decl = match raw_pdd.as_deref() {
        Some(text) => parse_live_local_declarations(text),
        None => LiveLocalDeclarations::default(),
    };
    if !decl.is_valid() {
        for err in decl.errors() {
            write_stderr_safe(&format!("{}\n", err.message()));
        }
        return usage_error_result();
    }

    if let Some(selected) = req.selected_clauses {
        if !decl.proof_clauses().is_empty() {
            let scoped_clauses: BTreeMap<String, pdd_core::live_local::ProofClause> = decl
                .proof_clauses()
                .iter()
                .filter(|(cid, _)| selected.contains(*cid))
                .map(|(cid, c)| (cid.clone(), c.clone()))
                .collect();
            if scoped_clauses.is_empty() {
                let empty_decl = LiveLocalDeclarations::from_parts(
                    decl.needs().clone(),
                    decl.runtime_parts().to_vec(),
                    BTreeMap::new(),
                );
                let (report, exit_code) =
                    build_live_report(&empty_decl, &[], &[], &BTreeSet::new(), false);
                return LiveLocalRunResult {
                    exit_code,
                    report,
                    sandbox_backend: None,
                    blocked_attempts: Vec::new(),
                    untrusted_reports: Vec::new(),
                    interactive_try: false,
                    hosted_json: None,
                };
            }
            if scoped_clauses.len() < decl.proof_clauses().len() {
                decl = LiveLocalDeclarations::from_parts(
                    decl.needs().clone(),
                    decl.runtime_parts().to_vec(),
                    scoped_clauses,
                );
            }
        }
    }

    // Validate every --real <id> names a declared `real` or unrecognized need.
    for real_id in req.real_needs {
        match decl.needs().get(real_id) {
            Some(NeedSpec::Real { .. } | NeedSpec::Unknown { .. }) => {}
            _ => {
                write_stderr_safe(&format!(
                    "--real {real_id} must name a declared real need.\n"
                ));
                return usage_error_result();
            }
        }
    }

    // 3. Probe read-only host readiness & trust before policy checks.
    let mut snapshot = probe_host_readiness_readonly(req.repo_root, &decl, req.env, 1_000);
    let repo_id = snapshot.repo_identity().to_string();

    // Untrusted repos strictly forbid `--sandbox os` (exit 2, 0 port calls).
    if snapshot.trust() == RepoTrust::Untrusted && req.sandbox_mode == Some("os") {
        write_stderr_safe(&format!("{UNTRUSTED_OS_FORBIDDEN_LINE}\n"));
        return usage_error_result();
    }
    let effective_mode =
        if req.sandbox_mode == Some("vm") || snapshot.trust() == RepoTrust::Untrusted {
            SandboxMode::Vm
        } else {
            SandboxMode::Os
        };

    // Determine skip mode (never ask, never always-yes).
    let skip_mode = req.dangerously_skip_permissions
        || env_test_skip_active(req.env)
        || (snapshot.auto_approve() && !snapshot.approved());

    // 4. Enforce unconditional `--unsafe-no-sandbox` refusal (exit 2 in every mode!).
    let profile = load_owner_profile(req.env);
    let home = resolve_home_path(req.env);
    let has_non_local_needs = decl.needs().values().any(|spec| {
        matches!(
            spec,
            NeedSpec::TestApi { .. } | NeedSpec::Real { .. } | NeedSpec::Unknown { .. }
        )
    });
    let unsafe_ctx = UnsafePolicyContext {
        is_prove_or_move_gate: req.trigger == LiveLocalTrigger::AutoProve,
        skip_mode: skip_mode || req.skip_prompts,
        agent_sandbox: req.agent_sandbox,
        vm_mode: effective_mode == SandboxMode::Vm,
        has_non_local_needs,
        profile: &profile,
        home: &home,
        env: req.env,
    };
    if let Err(err) = validate_unsafe_no_sandbox(req.unsafe_no_sandbox, &unsafe_ctx) {
        write_stderr_safe(&format!("{err}\n"));
        return usage_error_result();
    }

    // 5. Support manifest-only legacy command bindings when pdd.json declares no proof_clauses.
    let is_interactive_try = req
        .prompt_space_bridge
        .as_ref()
        .is_some_and(|b| b.kind == PromptSpaceLiveKind::Try);
    let decl_from_pdd_json = decl.is_declared();
    let legacy_commands: Vec<ManifestCommand> = if decl.proof_clauses().is_empty() {
        manifest
            .as_ref()
            .map(|m| m.commands().to_vec())
            .unwrap_or_default()
    } else {
        Vec::new()
    };
    if decl.proof_clauses().is_empty() && !legacy_commands.is_empty() {
        decl = synthesize_legacy_manifest_declarations(&legacy_commands);
        snapshot = probe_host_readiness_readonly(req.repo_root, &decl, req.env, 1_000);
    } else if decl.proof_clauses().is_empty() {
        if let Some(ref m) = manifest {
            if m.is_prompt_runtime_manifest() {
                if decl.needs().is_empty() {
                    if req.prompt_space_bridge.is_some() {
                        decl = synthesize_prompt_runtime_manifest_declarations(m);
                        snapshot =
                            probe_host_readiness_readonly(req.repo_root, &decl, req.env, 1_000);
                    }
                } else {
                    decl = synthesize_default_clause_for_declared_needs(
                        &decl,
                        Some(m),
                        req.real_needs,
                    );
                }
            } else if !decl.needs().is_empty() {
                decl = synthesize_default_clause_for_declared_needs(&decl, Some(m), req.real_needs);
            }
        } else if !decl.needs().is_empty() {
            decl = synthesize_default_clause_for_declared_needs(&decl, None, req.real_needs);
        }
    }

    // Empty inventory on explicit live request -> Not proved (exit 3), zero sandbox calls.
    if decl.proof_clauses().is_empty() {
        let report = LiveLocalReport::new(LiveLocalOutcome::NotProved, BTreeMap::new(), None)
            .with_sandbox_mode(effective_mode.as_str())
            .with_agent_sandbox(req.agent_sandbox);
        return LiveLocalRunResult {
            exit_code: 3,
            report,
            untrusted_reports: Vec::new(),
            sandbox_backend: None,
            blocked_attempts: Vec::new(),
            interactive_try: false,
            hosted_json: None,
        };
    }

    // Check offline proof hash staleness so blocked/incomplete runs surface `stale_hashes`.
    let (_, prior_stale_hashes) =
        evaluate_prior_live_state_with_hashes(req.repo_root, &decl, req.env);

    let interactive =
        is_interactive_terminal(req.env) && !req.skip_prompts && !skip_mode && !req.json;
    let mut blocked_clauses = BTreeSet::new();
    let mut clause_reasons: BTreeMap<String, String> = BTreeMap::new();
    let mut queued_approvals: Vec<ApprovalQueueItem> = Vec::new();
    let mut emitted_not_ready = false;
    let mut emitted_queued = false;
    let mut emitted_blocks = BTreeSet::new();

    let emit_queued_once = |flag: &mut bool| {
        if !*flag {
            write_stderr_safe(&format!("{QUEUED_FOR_APPROVAL_LINE}\n"));
            *flag = true;
        }
    };

    // 6. Skip-mode fail-closed owner + server-signature gate (before running ANY need!).
    if skip_mode && (!snapshot.owner_approved() || !snapshot.auto_approve_signed()) {
        let detail = if !snapshot.auto_approve_signed() {
            "skip mode requires a server-signed auto-approve policy".to_string()
        } else {
            format!(
                "owner {} is not approved for skip mode",
                snapshot.repo_owner().unwrap_or("unknown")
            )
        };
        let item = ApprovalQueueItem {
            id: make_queue_item_id("owner", &repo_id, snapshot.repo_owner().unwrap_or("owner")),
            kind: "owner".to_string(),
            repo: Some(repo_id.clone()),
            owner: snapshot.repo_owner().map(String::from),
            need: None,
            target: None,
            host: None,
            limits: None,
            detail: detail.clone(),
        };
        let _ = enqueue_approval_item(item.clone(), req.env);
        queued_approvals.push(item);
        emit_queued_once(&mut emitted_queued);

        for (cid, clause) in decl.proof_clauses() {
            if clause.level() == ProofLevel::LiveLocal {
                blocked_clauses.insert(cid.clone());
                clause_reasons.insert(cid.clone(), detail.clone());
            }
        }
        let (report, exit_code) =
            build_live_report(&decl, &req.simulated_evidence, &[], &blocked_clauses, true);
        let report = report
            .with_reasons(clause_reasons)
            .with_queued_approvals(queued_approvals)
            .with_sandbox_mode(effective_mode.as_str())
            .with_agent_sandbox(req.agent_sandbox)
            .with_stale_hashes(prior_stale_hashes);
        return LiveLocalRunResult {
            exit_code,
            report,
            untrusted_reports: Vec::new(),
            sandbox_backend: None,
            blocked_attempts: Vec::new(),
            interactive_try: false,
            hosted_json: None,
        };
    }

    // 7. Evaluate clause needs (manifest narrowing, tool/spawn readiness, test-api, real/unknown).
    let mut eligible_live_clauses = BTreeSet::new();
    let mut confirmed_legacy_commands: Vec<ManifestCommand> = Vec::new();
    let mut test_api_routes_by_id: BTreeMap<String, TestApiProxyRoute> = BTreeMap::new();
    let mut approved_real_needs: BTreeSet<String> = BTreeSet::new();
    let pdd_limits = resolve_pdd_test_api_limits(req.env);
    let unpinned_spawns = parse_unpinned_spawns_hook(req.env);

    if !legacy_commands.is_empty() {
        for cmd in &legacy_commands {
            if cmd.mode() == ManifestCommandMode::Write {
                let confirmed = if !req.allow_live_writes || !interactive {
                    false
                } else {
                    prompt_yes_no(ALLOW_WRITE_PROMPT)
                };
                if !confirmed {
                    let line = format_unconfirmed_write_line(cmd.id());
                    if emitted_blocks.insert(line.clone()) {
                        write_stderr_safe(&format!("{line}\n"));
                    }
                    blocked_clauses.insert(cmd.clause().to_string());
                    continue;
                }
            }
            if !snapshot
                .tools_ready()
                .get(cmd.id())
                .copied()
                .unwrap_or(false)
            {
                if !emitted_not_ready {
                    write_stderr_safe(&format!("{NOT_READY_LINE}\n"));
                    emitted_not_ready = true;
                }
                blocked_clauses.insert(cmd.clause().to_string());
                continue;
            }
            eligible_live_clauses.insert(cmd.clause().to_string());
            confirmed_legacy_commands.push(cmd.clone());
        }
    } else {
        let mut real_auth_cache: BTreeMap<String, bool> = BTreeMap::new();
        for (clause_id, clause) in decl.proof_clauses() {
            if clause.level() != ProofLevel::LiveLocal {
                continue;
            }
            let mut clause_ok = true;
            for need_id in clause.needs() {
                let Some(spec) = decl.needs().get(need_id) else {
                    clause_ok = false;
                    continue;
                };
                if let Some(ref m) = manifest {
                    if !m.allows_need(need_id) {
                        let line = format_manifest_excluded_line(
                            matches!(spec, NeedSpec::Spawn(_)),
                            need_id,
                        );
                        if emitted_blocks.insert(line.clone()) {
                            write_stderr_safe(&format!("{line}\n"));
                        }
                        clause_ok = false;
                        continue;
                    }
                }
                match spec {
                    NeedSpec::Tool { .. } => {
                        if !snapshot
                            .tools_ready()
                            .get(need_id)
                            .copied()
                            .unwrap_or(false)
                        {
                            if !emitted_not_ready {
                                write_stderr_safe(&format!("{NOT_READY_LINE}\n"));
                                emitted_not_ready = true;
                            }
                            clause_reasons
                                .entry(clause_id.clone())
                                .or_insert_with(|| format!("tool need {need_id} is not ready."));
                            clause_ok = false;
                        }
                    }
                    NeedSpec::Spawn(target) => {
                        if skip_mode && unpinned_spawns.contains(need_id) {
                            let detail = format!("spawn {need_id} uses an unpinned image");
                            let item = ApprovalQueueItem {
                                id: make_queue_item_id("unpinned_image", &repo_id, need_id),
                                kind: "unpinned_image".to_string(),
                                repo: Some(repo_id.clone()),
                                owner: snapshot.repo_owner().map(String::from),
                                need: Some(need_id.clone()),
                                target: match target {
                                    SpawnTarget::Image { alias } => Some(alias.clone()),
                                    SpawnTarget::Program { program, .. } => Some(program.clone()),
                                },
                                host: None,
                                limits: None,
                                detail: detail.clone(),
                            };
                            let _ = enqueue_approval_item(item.clone(), req.env);
                            queued_approvals.push(item);
                            emit_queued_once(&mut emitted_queued);
                            clause_reasons.entry(clause_id.clone()).or_insert(detail);
                            clause_ok = false;
                            continue;
                        }
                        if !snapshot
                            .spawns_ready()
                            .get(need_id)
                            .copied()
                            .unwrap_or(false)
                        {
                            if !emitted_not_ready {
                                write_stderr_safe(&format!("{NOT_READY_LINE}\n"));
                                emitted_not_ready = true;
                            }
                            clause_reasons
                                .entry(clause_id.clone())
                                .or_insert_with(|| format!("spawn need {need_id} is not ready."));
                            clause_ok = false;
                        }
                    }
                    NeedSpec::TestApi { hosts, limits, .. } => {
                        let binding = find_keychain_binding(&repo_id, need_id, req.env);
                        let secret = binding
                            .as_ref()
                            .and_then(|b| load_keychain_secret(&b.token_id, req.env));
                        let connected_ok = binding.as_ref().is_some_and(|b| {
                            b.server_signed && b.repo == repo_id && secret.is_some()
                        });
                        if !connected_ok {
                            let reason = format!(
                                "test-api need {need_id} is not connected. Run pdd connect {need_id}."
                            );
                            if skip_mode {
                                let item = ApprovalQueueItem {
                                    id: make_queue_item_id("key", &repo_id, need_id),
                                    kind: "key".to_string(),
                                    repo: Some(repo_id.clone()),
                                    owner: snapshot.repo_owner().map(String::from),
                                    need: Some(need_id.clone()),
                                    target: None,
                                    host: hosts.first().cloned(),
                                    limits: Some(*limits),
                                    detail: reason.clone(),
                                };
                                let _ = enqueue_approval_item(item.clone(), req.env);
                                queued_approvals.push(item);
                                emit_queued_once(&mut emitted_queued);
                            } else if !emitted_not_ready {
                                write_stderr_safe(&format!("{NOT_READY_LINE}\n"));
                                emitted_not_ready = true;
                            }
                            clause_reasons.entry(clause_id.clone()).or_insert(reason);
                            clause_ok = false;
                            continue;
                        }
                        let binding = binding.expect("checked above");
                        let secret = secret.expect("checked above");

                        if let Some(unapproved_host) =
                            hosts.iter().find(|h| !binding.hosts.contains(h))
                        {
                            let line = format!(
                                "PDD blocked host {unapproved_host}: host not in signed approval."
                            );
                            if skip_mode {
                                let item = ApprovalQueueItem {
                                    id: make_queue_item_id(
                                        "host",
                                        &repo_id,
                                        &format!("{need_id}:{unapproved_host}"),
                                    ),
                                    kind: "host".to_string(),
                                    repo: Some(repo_id.clone()),
                                    owner: snapshot.repo_owner().map(String::from),
                                    need: Some(need_id.clone()),
                                    target: None,
                                    host: Some(unapproved_host.clone()),
                                    limits: Some(*limits),
                                    detail: format!(
                                        "host {unapproved_host} for {need_id} is not in signed approval"
                                    ),
                                };
                                let _ = enqueue_approval_item(item.clone(), req.env);
                                queued_approvals.push(item);
                                emit_queued_once(&mut emitted_queued);
                            } else if emitted_blocks.insert(line.clone()) {
                                write_stderr_safe(&format!("{line}\n"));
                            }
                            clause_reasons.entry(clause_id.clone()).or_insert(line);
                            clause_ok = false;
                            continue;
                        }

                        let Some(pdd_lim) = pdd_limits else {
                            let line = format!(
                                "PDD blocked test-api {need_id}: limits exceed signed approval."
                            );
                            if emitted_blocks.insert(line.clone()) {
                                write_stderr_safe(&format!("{line}\n"));
                            }
                            clause_reasons.entry(clause_id.clone()).or_insert(line);
                            clause_ok = false;
                            continue;
                        };
                        if limits.max_calls_per_run > binding.approved_limits.max_calls_per_run
                            || limits.max_calls_per_24h > binding.approved_limits.max_calls_per_24h
                        {
                            let line = format!(
                                "PDD blocked test-api {need_id}: limits exceed signed approval."
                            );
                            if skip_mode {
                                let item = ApprovalQueueItem {
                                    id: make_queue_item_id("higher_cap", &repo_id, need_id),
                                    kind: "higher_cap".to_string(),
                                    repo: Some(repo_id.clone()),
                                    owner: snapshot.repo_owner().map(String::from),
                                    need: Some(need_id.clone()),
                                    target: None,
                                    host: hosts.first().cloned(),
                                    limits: Some(*limits),
                                    detail: format!(
                                        "requested limits {}/run, {}/24h exceed approved {}/run, {}/24h for {need_id}",
                                        limits.max_calls_per_run,
                                        limits.max_calls_per_24h,
                                        binding.approved_limits.max_calls_per_run,
                                        binding.approved_limits.max_calls_per_24h
                                    ),
                                };
                                let _ = enqueue_approval_item(item.clone(), req.env);
                                queued_approvals.push(item);
                                emit_queued_once(&mut emitted_queued);
                            } else if emitted_blocks.insert(line.clone()) {
                                write_stderr_safe(&format!("{line}\n"));
                            }
                            clause_reasons.entry(clause_id.clone()).or_insert(line);
                            clause_ok = false;
                            continue;
                        }

                        // Enforce rolling 24-hour cap in ALL modes using type-safe (UsageKind, RepoKey)!
                        let mut eff_24h = limits
                            .max_calls_per_24h
                            .min(binding.approved_limits.max_calls_per_24h)
                            .min(pdd_lim.max_calls_per_24h);
                        if let Some(prof_lim) = profile.profile_limits() {
                            eff_24h = eff_24h.min(prof_lim.max_calls_per_24h);
                        }
                        let used_24h = count_rolling_24h_usage(
                            UsageKind::TestApi,
                            RepoKey(&repo_id),
                            need_id,
                            req.env,
                        );
                        if used_24h >= eff_24h {
                            let line = format!("PDD blocked test-api {need_id}: 24h cap reached.");
                            if emitted_blocks.insert(line.clone()) {
                                write_stderr_safe(&format!("{line}\n"));
                            }
                            clause_reasons.entry(clause_id.clone()).or_insert_with(|| {
                                format!("test-api need {need_id} reached its 24h cap.")
                            });
                            clause_ok = false;
                            continue;
                        }

                        test_api_routes_by_id
                            .entry(need_id.clone())
                            .or_insert_with(|| TestApiProxyRoute {
                                approval: ProxyApproval {
                                    need: need_id.clone(),
                                    repo: binding.repo.clone(),
                                    connected: true,
                                    repo_linked: true,
                                    server_signed: binding.server_signed,
                                    approved_hosts: binding.hosts.clone(),
                                    approved_limits: Some(binding.approved_limits),
                                },
                                repo_limits: *limits,
                                profile_limits: profile.profile_limits(),
                                pdd_limits: pdd_lim,
                                secret_value: secret,
                                upstream_override: resolve_test_api_upstream_override(
                                    hosts, req.env,
                                ),
                            });
                    }
                    NeedSpec::Real { target, limits, .. } => {
                        let grant = find_real_grant(&repo_id, need_id, req.env);
                        let eff_24h = match (
                            limits.max_calls_per_24h,
                            grant.as_ref().and_then(|g| g.max_calls_per_24h),
                        ) {
                            (Some(a), Some(b)) => Some(a.min(b)),
                            (Some(a), None) => Some(a),
                            (None, Some(b)) => Some(b),
                            (None, None) => None,
                        };
                        let used_24h = count_rolling_24h_usage(
                            UsageKind::Real,
                            RepoKey(&repo_id),
                            need_id,
                            req.env,
                        );
                        if eff_24h.is_some_and(|cap| used_24h >= cap) {
                            let line = format!("PDD blocked real {need_id}: 24h cap reached.");
                            if emitted_blocks.insert(line.clone()) {
                                write_stderr_safe(&format!("{line}\n"));
                            }
                            clause_reasons.entry(clause_id.clone()).or_insert_with(|| {
                                format!("real need {need_id} reached its 24h cap.")
                            });
                            clause_ok = false;
                            continue;
                        }

                        if skip_mode {
                            let grant_ok = grant.as_ref().is_some_and(|g| {
                                !g.is_expired()
                                    && g.target == *target
                                    && limits.max_calls_per_run <= g.max_calls_per_run
                                    && limits.max_calls_per_24h.is_none_or(|req_24h| {
                                        g.max_calls_per_24h.is_none_or(|g_24h| req_24h <= g_24h)
                                    })
                            });
                            if grant_ok {
                                approved_real_needs.insert(need_id.clone());
                            } else {
                                let detail = format!(
                                    "real need {need_id} ({target}) requires human approval"
                                );
                                let item = ApprovalQueueItem {
                                    id: make_queue_item_id("real", &repo_id, need_id),
                                    kind: "real".to_string(),
                                    repo: Some(repo_id.clone()),
                                    owner: snapshot.repo_owner().map(String::from),
                                    need: Some(need_id.clone()),
                                    target: Some(target.clone()),
                                    host: None,
                                    limits: Some(TestApiLimits {
                                        max_calls_per_run: limits.max_calls_per_run,
                                        max_calls_per_24h: eff_24h
                                            .unwrap_or(limits.max_calls_per_run),
                                    }),
                                    detail: detail.clone(),
                                };
                                let _ = enqueue_approval_item(item.clone(), req.env);
                                queued_approvals.push(item);
                                emit_queued_once(&mut emitted_queued);
                                clause_reasons.entry(clause_id.clone()).or_insert(detail);
                                clause_ok = false;
                            }
                        } else if !req.real_needs.iter().any(|r| r == need_id) {
                            let line = format!(
                                "Real need {need_id} skipped: pass --real {need_id} to run with human approval."
                            );
                            if emitted_blocks.insert(line.clone()) {
                                write_stderr_safe(&format!("{line}\n"));
                            }
                            clause_reasons.entry(clause_id.clone()).or_insert_with(|| {
                                format!(
                                    "real need {need_id} requires --real {need_id} and human approval."
                                )
                            });
                            clause_ok = false;
                        } else {
                            let verified = *real_auth_cache
                                .entry(need_id.clone())
                                .or_insert_with(|| {
                                    let per_24h_desc = eff_24h
                                        .map(|v| format!(", {v}/24h"))
                                        .unwrap_or_default();
                                    write_stderr_safe(&format!(
                                        "Approve real need {need_id} (target: {target}, limit: {}/run{per_24h_desc}) via Touch ID / Windows Hello / passkey.\n",
                                        limits.max_calls_per_run
                                    ));
                                    verify_human_real_auth(
                                        need_id,
                                        target,
                                        limits.max_calls_per_run,
                                        eff_24h,
                                        Some(req.repo_root),
                                        req.env,
                                    )
                                });
                            if verified {
                                approved_real_needs.insert(need_id.clone());
                            } else {
                                let line = format!(
                                    "Real need {need_id} was not approved by human verification."
                                );
                                if emitted_blocks.insert(line.clone()) {
                                    write_stderr_safe(&format!("{line}\n"));
                                }
                                clause_reasons.entry(clause_id.clone()).or_insert_with(|| {
                                    format!(
                                        "real need {need_id} was not approved by human verification."
                                    )
                                });
                                clause_ok = false;
                            }
                        }
                    }
                    NeedSpec::Unknown { kind } => {
                        let target = format!("unknown:{kind}");
                        if skip_mode {
                            let detail = format!(
                                "unknown need {need_id} (kind {kind}) requires human approval"
                            );
                            let item = ApprovalQueueItem {
                                id: make_queue_item_id("real", &repo_id, need_id),
                                kind: "real".to_string(),
                                repo: Some(repo_id.clone()),
                                owner: snapshot.repo_owner().map(String::from),
                                need: Some(need_id.clone()),
                                target: Some(target),
                                host: None,
                                limits: None,
                                detail: detail.clone(),
                            };
                            let _ = enqueue_approval_item(item.clone(), req.env);
                            queued_approvals.push(item);
                            emit_queued_once(&mut emitted_queued);
                            clause_reasons.entry(clause_id.clone()).or_insert(detail);
                            clause_ok = false;
                        } else if !req.real_needs.iter().any(|r| r == need_id) {
                            let line = format!(
                                "Unknown need {need_id} blocked: requires --real {need_id} and human approval."
                            );
                            if emitted_blocks.insert(line.clone()) {
                                write_stderr_safe(&format!("{line}\n"));
                            }
                            clause_reasons.entry(clause_id.clone()).or_insert_with(|| {
                                format!(
                                    "unknown need {need_id} requires --real {need_id} and human approval."
                                )
                            });
                            clause_ok = false;
                        } else {
                            let verified = *real_auth_cache
                                .entry(need_id.clone())
                                .or_insert_with(|| {
                                    write_stderr_safe(&format!(
                                        "Approve real need {need_id} (target: {target}, limit: 1/run) via Touch ID / Windows Hello / passkey.\n"
                                    ));
                                    verify_human_real_auth(
                                        need_id,
                                        &target,
                                        1,
                                        None,
                                        Some(req.repo_root),
                                        req.env,
                                    )
                                });
                            if verified {
                                approved_real_needs.insert(need_id.clone());
                            } else {
                                let line = format!(
                                    "Real need {need_id} was not approved by human verification."
                                );
                                if emitted_blocks.insert(line.clone()) {
                                    write_stderr_safe(&format!("{line}\n"));
                                }
                                clause_reasons.entry(clause_id.clone()).or_insert_with(|| {
                                    format!(
                                        "unknown need {need_id} was not approved by human verification."
                                    )
                                });
                                clause_ok = false;
                            }
                        }
                    }
                }
            }
            if clause_ok {
                eligible_live_clauses.insert(clause_id.clone());
            } else {
                blocked_clauses.insert(clause_id.clone());
            }
        }
    }

    // If no live clauses are eligible, return without prompting or starting sandbox!
    if eligible_live_clauses.is_empty() {
        let (report, exit_code) =
            build_live_report(&decl, &req.simulated_evidence, &[], &blocked_clauses, true);
        let report = report
            .with_reasons(clause_reasons)
            .with_queued_approvals(queued_approvals)
            .with_sandbox_mode(effective_mode.as_str())
            .with_agent_sandbox(req.agent_sandbox)
            .with_stale_hashes(prior_stale_hashes);
        return LiveLocalRunResult {
            exit_code,
            report,
            untrusted_reports: Vec::new(),
            sandbox_backend: None,
            blocked_attempts: Vec::new(),
            interactive_try: false,
            hosted_json: None,
        };
    }

    // 8. Repo approval gate (explicit interactive test prompts once; signed skip mode skips prompt).
    let signed_skip_authorized =
        snapshot.auto_approve() && snapshot.owner_approved() && snapshot.auto_approve_signed();
    if !snapshot.approved() && !signed_skip_authorized {
        let approved_now = if req.trigger == LiveLocalTrigger::ExplicitTest && interactive {
            if prompt_yes_no(APPROVE_REPO_PROMPT) {
                save_repo_approval(&repo_id, req.env).is_ok()
            } else {
                false
            }
        } else {
            false
        };
        if !approved_now {
            if !emitted_not_ready {
                write_stderr_safe(&format!("{NOT_READY_LINE}\n"));
            }
            for cid in &eligible_live_clauses {
                blocked_clauses.insert(cid.clone());
                clause_reasons.entry(cid.clone()).or_insert_with(|| {
                    "repository is not approved for local proof; run pdd test in a terminal."
                        .to_string()
                });
            }
            let (report, exit_code) =
                build_live_report(&decl, &req.simulated_evidence, &[], &blocked_clauses, true);
            let report = report
                .with_reasons(clause_reasons)
                .with_queued_approvals(queued_approvals)
                .with_sandbox_mode(effective_mode.as_str())
                .with_agent_sandbox(req.agent_sandbox)
                .with_stale_hashes(prior_stale_hashes);
            return LiveLocalRunResult {
                exit_code,
                report,
                untrusted_reports: Vec::new(),
                sandbox_backend: None,
                blocked_attempts: Vec::new(),
                interactive_try: false,
                hosted_json: None,
            };
        }
        snapshot = probe_host_readiness_readonly(req.repo_root, &decl, req.env, 1_000);
    }

    // 9. Acquire one of 2 machine-wide live slots (sweeps dead orphans first).
    let slot = match LiveRunSlot::acquire(req.env, None) {
        Ok(s) => s,
        Err(err) => {
            write_stderr_safe(&format!("{err}\n"));
            for cid in &eligible_live_clauses {
                blocked_clauses.insert(cid.clone());
            }
            let (report, exit_code) =
                build_live_report(&decl, &req.simulated_evidence, &[], &blocked_clauses, true);
            let report = report
                .with_reasons(clause_reasons)
                .with_queued_approvals(queued_approvals)
                .with_sandbox_mode(effective_mode.as_str())
                .with_agent_sandbox(req.agent_sandbox)
                .with_stale_hashes(prior_stale_hashes);
            return LiveLocalRunResult {
                exit_code,
                report,
                untrusted_reports: Vec::new(),
                sandbox_backend: None,
                blocked_attempts: Vec::new(),
                interactive_try: false,
                hosted_json: None,
            };
        }
    };

    // Collect distinct needed IDs across all eligible live clauses.
    let needed_ids: Vec<String> = eligible_live_clauses
        .iter()
        .filter_map(|cid| decl.proof_clauses().get(cid))
        .flat_map(|c| c.needs().iter().cloned())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();

    // 10. Record the run slot BEFORE starting Docker spawns/networks so even SIGKILL/Ctrl-C
    //     during spawn startup is reclaimed by `slots::sweep_orphaned_runs` on the next run.
    slot.record_active_resources(Path::new(""), &[]);
    let mut spawns = SpawnManager::new(slot.run_id(), req.repo_root, req.env);
    let (spawn_endpoints, spawn_endpoint_owners) =
        match spawns.start_image_spawns(&needed_ids, decl.needs()) {
            Ok(eps) => eps,
            Err(err) => {
                let _ = spawns.teardown();
                write_stderr_safe(&format!("{NOT_READY_LINE} ({err})\n"));
                for cid in &eligible_live_clauses {
                    blocked_clauses.insert(cid.clone());
                }
                let (report, exit_code) =
                    build_live_report(&decl, &req.simulated_evidence, &[], &blocked_clauses, true);
                let report = report
                    .with_reasons(clause_reasons)
                    .with_queued_approvals(queued_approvals)
                    .with_sandbox_mode(effective_mode.as_str())
                    .with_agent_sandbox(req.agent_sandbox)
                    .with_stale_hashes(prior_stale_hashes);
                return LiveLocalRunResult {
                    exit_code,
                    report,
                    untrusted_reports: Vec::new(),
                    sandbox_backend: None,
                    blocked_attempts: Vec::new(),
                    interactive_try: false,
                    hosted_json: None,
                };
            }
        };

    let extra_ro_dirs: Vec<PathBuf> = snapshot
        .tool_identities()
        .values()
        .filter_map(|id| Path::new(id.path()).parent().map(Path::to_path_buf))
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();

    let active_test_api_routes: Vec<TestApiProxyRoute> = needed_ids
        .iter()
        .filter_map(|id| test_api_routes_by_id.get(id).cloned())
        .collect();

    // 11. Prepare OS or VM sandbox (fail-closed, zero VM->OS silent downgrade!).
    let mut runner = match SandboxRunner::prepare_with_mode_and_owners(
        slot.run_id(),
        req.repo_root,
        req.env,
        &spawn_endpoints,
        &spawn_endpoint_owners,
        active_test_api_routes,
        extra_ro_dirs,
        effective_mode,
        false,
    ) {
        Ok(r) => r,
        Err((PrepareFailure::VmUnavailable | PrepareFailure::VmSelfTestFailed, _detail)) => {
            let _ = spawns.teardown();
            write_stderr_safe(&format!("{BLOCKED_BY_VM_SANDBOX_LINE}\n"));
            for cid in &eligible_live_clauses {
                blocked_clauses.insert(cid.clone());
            }
            let (report, exit_code) =
                build_live_report(&decl, &req.simulated_evidence, &[], &blocked_clauses, true);
            let report = report
                .with_reasons(clause_reasons)
                .with_queued_approvals(queued_approvals)
                .with_sandbox_mode("vm")
                .with_agent_sandbox(req.agent_sandbox)
                .with_stale_hashes(prior_stale_hashes);
            return LiveLocalRunResult {
                exit_code,
                report,
                untrusted_reports: Vec::new(),
                sandbox_backend: None,
                blocked_attempts: Vec::new(),
                interactive_try: false,
                hosted_json: None,
            };
        }
        Err((PrepareFailure::Unavailable | PrepareFailure::SelfTestFailed, _detail)) => {
            let _ = spawns.teardown();
            write_stderr_safe(&format!("{BLOCKED_BY_SANDBOX_LINE}\n"));
            for cid in &eligible_live_clauses {
                blocked_clauses.insert(cid.clone());
            }
            let (report, exit_code) =
                build_live_report(&decl, &req.simulated_evidence, &[], &blocked_clauses, true);
            let report = report
                .with_reasons(clause_reasons)
                .with_queued_approvals(queued_approvals)
                .with_sandbox_mode(effective_mode.as_str())
                .with_agent_sandbox(req.agent_sandbox)
                .with_stale_hashes(prior_stale_hashes);
            return LiveLocalRunResult {
                exit_code,
                report,
                untrusted_reports: Vec::new(),
                sandbox_backend: None,
                blocked_attempts: Vec::new(),
                interactive_try: false,
                hosted_json: None,
            };
        }
    };

    runner.attach_declared_host_tools(&decl, &snapshot);
    for (id, spec) in decl.needs() {
        if let NeedSpec::Spawn(SpawnTarget::Image { alias }) = spec {
            if alias == "postgres" && needed_ids.contains(id) {
                runner.ensure_postgres_socket_for_need(id);
            }
        }
    }

    let backend_name = runner.attestation_backend_key();
    slot.record_active_resources(runner.scratch_root(), &spawns.child_pids());

    // Validate all repo-local `program` spawns inside `work_dir` (NEVER launched on host!).
    let validated_program_spawns =
        match SpawnManager::validate_program_spawns(&needed_ids, decl.needs(), runner.work_dir()) {
            Ok(list) => list,
            Err(err) => {
                let _ = spawns.teardown();
                let _ = runner.release();
                write_stderr_safe(&format!("{NOT_READY_LINE} ({err})\n"));
                for cid in &eligible_live_clauses {
                    blocked_clauses.insert(cid.clone());
                }
                let (report, exit_code) =
                    build_live_report(&decl, &req.simulated_evidence, &[], &blocked_clauses, true);
                let report = report
                    .with_reasons(clause_reasons)
                    .with_queued_approvals(queued_approvals)
                    .with_sandbox_mode(effective_mode.as_str())
                    .with_agent_sandbox(req.agent_sandbox)
                    .with_stale_hashes(prior_stale_hashes);
                return LiveLocalRunResult {
                    exit_code,
                    report,
                    untrusted_reports: Vec::new(),
                    sandbox_backend: Some(backend_name),
                    blocked_attempts: Vec::new(),
                    interactive_try: false,
                    hosted_json: None,
                };
            }
        };
    let program_spawns_by_id: BTreeMap<String, SandboxedProgramSpawn> = validated_program_spawns
        .into_iter()
        .map(|s| (s.need_id.clone(), s))
        .collect();

    // Record persistent rolling 24h usage for every approved `real` need actually entered (type-safe!).
    for real_id in &approved_real_needs {
        if needed_ids.contains(real_id) {
            let _ = record_rolling_24h_call(UsageKind::Real, RepoKey(&repo_id), real_id, req.env);
        }
    }

    // 12. Run real sandboxed checks for each eligible (clause, part) with strict per-clause need scoping!
    let verify_cfg = load_verify_config(req.repo_root, req.git_ref_override);
    let timeout_ms = req.timeout_ms.unwrap_or(DEFAULT_CHECK_TIMEOUT_MS);
    let mut sim_evidence = req.simulated_evidence.clone();
    let mut live_evidence = Vec::new();
    let mut all_attempts = Vec::new();
    #[allow(unused_mut)]
    let mut unmapped_story_failed = false;
    #[allow(unused_mut)]
    let mut unmapped_story_errored = false;
    #[allow(unused_mut)]
    let mut hosted_non_fail_exit: Option<i32> = None;
    #[allow(unused_mut)]
    let mut hosted_json_outputs: Vec<String> = Vec::new();
    #[allow(unused_mut)]
    let mut all_passed_tests: BTreeSet<String> = BTreeSet::new();
    #[allow(unused_mut)]
    let mut pending_verification: Option<pdd_core::verification_records::VerificationRun> = None;
    #[allow(unused_mut)]
    let mut remaining_max_total_calls = req.max_total_calls;
    #[allow(unused_mut)]
    let mut hosted_story_check_ran = false;

    // Mixed Simulated + Live-local repos: evaluate Simulated clauses safely inside sandbox if none supplied.
    if sim_evidence.is_empty() {
        for (clause_id, clause) in decl.proof_clauses() {
            if clause.level() != ProofLevel::Simulated {
                continue;
            }
            runner.enter_clause_scope(vec![clause_id.clone()], Some(BTreeSet::new()), Vec::new());
            for part_id in clause.parts() {
                let Some(check_cmd) =
                    resolve_check_command_for_cell(&verify_cfg, clause_id, part_id, clause.needs())
                else {
                    continue;
                };
                let mut extra = BTreeMap::new();
                extra.insert("PDD_CLAUSE".to_string(), clause_id.clone());
                extra.insert("PDD_PART".to_string(), part_id.clone());
                let args = vec!["-c".to_string(), check_cmd];
                if let Ok(exec) = runner.run_command("/bin/sh", &args, &extra, timeout_ms) {
                    if !exec.timed_out() {
                        if exec.ok() {
                            sim_evidence.push(EvidenceItem::passed(clause_id, part_id));
                        } else {
                            emit_failed_check_diagnostic(
                                clause_id,
                                part_id,
                                exec.exit_code(),
                                exec.stderr(),
                                exec.stdout(),
                            );
                            sim_evidence.push(EvidenceItem::failed(clause_id, part_id));
                        }
                    }
                }
            }
        }
    }

    // 12a. Prompt Space Live-Local Bridge: run for pure Prompt Space repos (no `verify.checks`)
    // or explicit prompt-runtime `--command-manifest`, and NEVER when legacy commands are running
    // or when a Code Space repo has `verify.checks` (which must execute inside the sandbox below!).
    #[cfg(unix)]
    if let Some(ref bridge_cfg) = req.prompt_space_bridge {
        let explicit_prompt_manifest = manifest
            .as_ref()
            .is_some_and(|m| m.is_prompt_runtime_manifest());
        let pure_prompt_space = verify_cfg.checks().is_empty();
        let should_bridge =
            confirmed_legacy_commands.is_empty() && (explicit_prompt_manifest || pure_prompt_space);
        let eligible_need_set: BTreeSet<String> = needed_ids.iter().cloned().collect();
        if should_bridge {
            if let Some(synthesized_manifest_json) = synthesize_prompt_runtime_manifest(
                req.repo_root,
                bridge_cfg.operands,
                &decl,
                &eligible_need_set,
                manifest.as_ref(),
                decl_from_pdd_json,
            ) {
                let story_targets = discover_story_test_targets(req.repo_root, bridge_cfg.operands);
                let all_eligible_clauses: Vec<String> =
                    eligible_live_clauses.iter().cloned().collect();
                let all_program_spawns: Vec<SandboxedProgramSpawn> =
                    program_spawns_by_id.values().cloned().collect();
                let all_bind_ports: Vec<u16> = all_program_spawns
                    .iter()
                    .flat_map(|s| s.ports.values().copied())
                    .collect();
                runner.enter_clause_scope(
                    all_eligible_clauses,
                    Some(eligible_need_set.clone()),
                    all_bind_ports,
                );

                match SandboxExecBridge::start(
                    slot.run_id(),
                    req.repo_root,
                    req.env,
                    runner,
                    &decl,
                    &needed_ids,
                    all_program_spawns,
                    &synthesized_manifest_json,
                ) {
                    Ok(bridge) => {
                        let mut bridge_env = req.env.clone();
                        bridge.apply_child_env(&mut bridge_env, &backend_name, slot.run_id());

                        let mut try_hosted_rc = 0;
                        let mut story_runs: Vec<StoryRunObservation> = Vec::new();
                        if bridge_cfg.kind == PromptSpaceLiveKind::Try {
                            let out = (bridge_cfg.run_fn)(
                                Some(bridge.manifest_path()),
                                bridge_cfg.operands,
                                &bridge_env,
                                remaining_max_total_calls,
                            );
                            try_hosted_rc = out.exit_code;
                        } else if story_targets.len() > 1 {
                            hosted_story_check_ran = true;
                            // Run each Story individually against the live sandbox bridge,
                            // snapshotting & resetting telemetry per Story so two Stories
                            // sharing the same command (e.g. `git.branch`) never bleed credit,
                            // while sharing a single `--max-total-calls` budget across Stories.
                            for (idx, target) in story_targets.iter().enumerate() {
                                if remaining_max_total_calls == Some(0) {
                                    unmapped_story_errored = true;
                                    break;
                                }
                                let remaining_stories =
                                    story_targets.len().saturating_sub(idx).max(1) as u64;
                                // Share a single `--max-total-calls` budget across Stories in BOTH
                                // JSON and plain-text runs: in JSON mode deduct exact observed calls
                                // (at least 1 per Story); in plain-text mode partition the remaining
                                // budget evenly so sum(per_story_cap) <= budget.
                                let per_story_cap = remaining_max_total_calls.map(|rem| {
                                    if req.json {
                                        rem
                                    } else {
                                        (rem / remaining_stories).max(1).min(rem)
                                    }
                                });
                                let scoped = [target.test_path.clone()];
                                let out = (bridge_cfg.run_fn)(
                                    Some(bridge.manifest_path()),
                                    &scoped,
                                    &bridge_env,
                                    per_story_cap,
                                );
                                if let Some(ref raw) = out.stdout_json {
                                    if let Some(ref mut rem) = remaining_max_total_calls {
                                        let used = extract_calls_used_from_json(raw)
                                            .map(|n| n.max(1))
                                            .unwrap_or_else(|| per_story_cap.unwrap_or(*rem));
                                        *rem = rem.saturating_sub(used);
                                    }
                                    hosted_json_outputs.push(raw.clone());
                                } else if let (Some(ref mut rem), Some(share)) =
                                    (&mut remaining_max_total_calls, per_story_cap)
                                {
                                    *rem = rem.saturating_sub(share);
                                }
                                all_passed_tests.extend(out.passed_tests);
                                if pending_verification.is_none() {
                                    pending_verification = out.verification;
                                }
                                let obs = bridge.take_observation();
                                story_runs.push(StoryRunObservation {
                                    story_key: Some(target.story_key.clone()),
                                    stem: Some(target.stem.clone()),
                                    rc: out.exit_code,
                                    declared_ports: target.ports.clone(),
                                    obs,
                                });
                            }
                        } else if let Some(target) = story_targets.first() {
                            hosted_story_check_ran = true;
                            let out = (bridge_cfg.run_fn)(
                                Some(bridge.manifest_path()),
                                bridge_cfg.operands,
                                &bridge_env,
                                remaining_max_total_calls,
                            );
                            if let Some(raw) = out.stdout_json {
                                hosted_json_outputs.push(raw);
                            }
                            all_passed_tests.extend(out.passed_tests);
                            if pending_verification.is_none() {
                                pending_verification = out.verification;
                            }
                            let obs = bridge.take_observation();
                            story_runs.push(StoryRunObservation {
                                story_key: Some(target.story_key.clone()),
                                stem: Some(target.stem.clone()),
                                rc: out.exit_code,
                                declared_ports: target.ports.clone(),
                                obs,
                            });
                        } else {
                            hosted_story_check_ran = true;
                            let out = (bridge_cfg.run_fn)(
                                Some(bridge.manifest_path()),
                                bridge_cfg.operands,
                                &bridge_env,
                                remaining_max_total_calls,
                            );
                            if let Some(raw) = out.stdout_json {
                                hosted_json_outputs.push(raw);
                            }
                            all_passed_tests.extend(out.passed_tests);
                            if pending_verification.is_none() {
                                pending_verification = out.verification;
                            }
                            let obs = bridge.take_observation();
                            story_runs.push(StoryRunObservation {
                                story_key: None,
                                stem: None,
                                rc: out.exit_code,
                                declared_ports: BTreeSet::new(),
                                obs,
                            });
                        }

                        let (returned_runner, _, _, _, bridge_attempts) = bridge.finish();
                        runner = returned_runner;

                        if !bridge_attempts.is_empty() {
                            for att in &bridge_attempts {
                                let line = att.format_diagnostic();
                                if emitted_blocks.insert(line.clone()) {
                                    write_stderr_safe(&format!("{line}\n"));
                                }
                            }
                            all_attempts.extend(bridge_attempts);
                            for cid in &eligible_live_clauses {
                                blocked_clauses.insert(cid.clone());
                            }
                        }

                        if bridge_cfg.kind == PromptSpaceLiveKind::Try {
                            let untrusted_reports = runner.collect_untrusted_reports();
                            let spawn_teardown_ok = spawns.teardown();
                            let sandbox_release_ok = runner.release().is_ok();
                            let release_ok = spawn_teardown_ok && sandbox_release_ok;
                            drop(slot);
                            if !release_ok
                                && emitted_blocks.insert(BLOCKED_BY_SANDBOX_LINE.to_string())
                            {
                                write_stderr_safe(&format!("{BLOCKED_BY_SANDBOX_LINE}\n"));
                            }
                            // Interactive Try is a sandboxed live preview, NEVER an automated
                            // Check proof: fail closed (exit 3) on blocked attempts or failed
                            // release, never credit `Proved`, and never persist a proof receipt.
                            let try_exit = if !all_attempts.is_empty() || !release_ok {
                                3
                            } else {
                                try_hosted_rc
                            };
                            let try_report = LiveLocalReport::new(
                                LiveLocalOutcome::NotProved,
                                BTreeMap::new(),
                                None,
                            )
                            .with_sandbox_mode(effective_mode.as_str())
                            .with_agent_sandbox(req.agent_sandbox);
                            return LiveLocalRunResult {
                                exit_code: try_exit,
                                report: try_report,
                                untrusted_reports,
                                sandbox_backend: Some(backend_name),
                                blocked_attempts: all_attempts,
                                interactive_try: true,
                                hosted_json: None,
                            };
                        }

                        if all_attempts.is_empty() {
                            if story_runs.iter().any(|r| r.rc == 1) {
                                unmapped_story_failed = true;
                            }
                            if let Some(err_run) =
                                story_runs.iter().find(|r| r.rc != 0 && r.rc != 1)
                            {
                                unmapped_story_errored = true;
                                hosted_non_fail_exit.get_or_insert(err_run.rc);
                            }
                            live_evidence.extend(attribute_prompt_space_live_evidence(
                                &decl,
                                &eligible_live_clauses,
                                &verify_cfg,
                                bridge_cfg.operands,
                                &story_runs,
                            ));
                        }
                    }
                    Err(err) => {
                        let _ = spawns.teardown();
                        drop(slot);
                        write_stderr_safe(&format!("{BLOCKED_BY_SANDBOX_LINE} ({err})\n"));
                        for cid in &eligible_live_clauses {
                            blocked_clauses.insert(cid.clone());
                        }
                        let (report, exit_code) = build_live_report(
                            &decl,
                            &req.simulated_evidence,
                            &[],
                            &blocked_clauses,
                            true,
                        );
                        let report = report
                            .with_reasons(clause_reasons)
                            .with_queued_approvals(queued_approvals)
                            .with_sandbox_mode(effective_mode.as_str())
                            .with_agent_sandbox(req.agent_sandbox)
                            .with_stale_hashes(prior_stale_hashes);
                        return LiveLocalRunResult {
                            exit_code,
                            report,
                            untrusted_reports: Vec::new(),
                            sandbox_backend: Some(backend_name),
                            blocked_attempts: Vec::new(),
                            interactive_try: false,
                            hosted_json: None,
                        };
                    }
                }
            }
        }
    }
    // 12b. Mixed Prompt + Code Space repos (with `verify.checks` AND discovered Stories):
    // `pdd test` MUST always run the hosted Story check and propagate its failure rather than
    // reporting `Proved` solely from passing `verify.checks`!
    if !hosted_story_check_ran {
        if let Some(ref bridge_cfg) = req.prompt_space_bridge {
            if bridge_cfg.kind == PromptSpaceLiveKind::Check {
                match pdd_core::discovery::discover_project(req.repo_root, false) {
                    Ok(proj) if !proj.tests().is_empty() => {
                        let out = (bridge_cfg.run_fn)(
                            None,
                            bridge_cfg.operands,
                            req.env,
                            remaining_max_total_calls,
                        );
                        if let Some(raw) = out.stdout_json {
                            hosted_json_outputs.push(raw);
                        }
                        all_passed_tests.extend(out.passed_tests);
                        if pending_verification.is_none() {
                            pending_verification = out.verification;
                        }
                        if out.exit_code == 1 {
                            unmapped_story_failed = true;
                        } else if out.exit_code != 0 {
                            unmapped_story_errored = true;
                            hosted_non_fail_exit.get_or_insert(out.exit_code);
                        }
                    }
                    Ok(_) => {}
                    Err(err) => {
                        write_stderr_safe(&format!(
                            "Could not discover Stories for live-local check: {}
",
                            err.message()
                        ));
                        unmapped_story_errored = true;
                        hosted_non_fail_exit.get_or_insert(3);
                    }
                }
            }
        }
    }
    #[cfg(not(unix))]
    if req.prompt_space_bridge.is_some()
        && confirmed_legacy_commands.is_empty()
        && verify_cfg.checks().is_empty()
    {
        write_stderr_safe(
            "Prompt Space live-local bridge requires a Unix host sandbox; clauses remain Not proved.\n",
        );
        for cid in &eligible_live_clauses {
            blocked_clauses.insert(cid.clone());
        }
    }

    for clause_id in &eligible_live_clauses {
        let Some(clause) = decl.proof_clauses().get(clause_id) else {
            continue;
        };
        // Gather ONLY the `program` spawns declared on THIS clause (run strictly inside sandbox!).
        let clause_program_spawns: Vec<SandboxedProgramSpawn> = clause
            .needs()
            .iter()
            .filter_map(|nid| program_spawns_by_id.get(nid).cloned())
            .collect();
        let clause_need_set: BTreeSet<String> = clause.needs().iter().cloned().collect();
        let clause_bind_ports: Vec<u16> = clause_program_spawns
            .iter()
            .flat_map(|s| s.ports.values().copied())
            .collect();
        // Enforce strict per-clause proxy need isolation & Seatbelt bind scoping atomically!
        runner.enter_clause_scope(
            vec![clause_id.clone()],
            Some(clause_need_set),
            clause_bind_ports,
        );

        if !confirmed_legacy_commands.is_empty() {
            for cmd in confirmed_legacy_commands
                .iter()
                .filter(|c| c.clause() == clause_id)
            {
                let mut extra = BTreeMap::new();
                extra.insert("PDD_CLAUSE".to_string(), clause_id.clone());
                extra.insert("PDD_PART".to_string(), cmd.part().to_string());
                match runner.run_command(cmd.binary(), cmd.args(), &extra, timeout_ms) {
                    Ok(exec) => {
                        let attempts = runner.drain_blocked_attempts();
                        if !attempts.is_empty() {
                            for att in &attempts {
                                let line = att.format_diagnostic();
                                if emitted_blocks.insert(line.clone()) {
                                    write_stderr_safe(&format!("{line}\n"));
                                }
                            }
                            all_attempts.extend(attempts);
                            blocked_clauses.insert(clause_id.clone());
                        } else if exec.timed_out() {
                            if emitted_blocks.insert(BLOCKED_BY_SANDBOX_LINE.to_string()) {
                                write_stderr_safe(&format!("{BLOCKED_BY_SANDBOX_LINE}\n"));
                            }
                            blocked_clauses.insert(clause_id.clone());
                        } else if exec.ok() {
                            live_evidence.push(EvidenceItem::passed(clause_id, cmd.part()));
                        } else {
                            emit_failed_check_diagnostic(
                                clause_id,
                                cmd.part(),
                                exec.exit_code(),
                                exec.stderr(),
                                exec.stdout(),
                            );
                            live_evidence.push(EvidenceItem::failed(clause_id, cmd.part()));
                        }
                    }
                    Err(_) => {
                        if emitted_blocks.insert(BLOCKED_BY_SANDBOX_LINE.to_string()) {
                            write_stderr_safe(&format!("{BLOCKED_BY_SANDBOX_LINE}\n"));
                        }
                        blocked_clauses.insert(clause_id.clone());
                    }
                }
            }
            continue;
        }

        for part_id in clause.parts() {
            let Some(check_cmd) =
                resolve_check_command_for_cell(&verify_cfg, clause_id, part_id, clause.needs())
            else {
                continue;
            };
            let wrapped_cmd =
                wrap_check_with_sandboxed_program_spawns(&clause_program_spawns, &check_cmd);
            let mut extra = BTreeMap::new();
            extra.insert("PDD_CLAUSE".to_string(), clause_id.clone());
            extra.insert("PDD_PART".to_string(), part_id.clone());
            let args = vec!["-c".to_string(), wrapped_cmd];

            match runner.run_command("/bin/sh", &args, &extra, timeout_ms) {
                Ok(exec) => {
                    let attempts = runner.drain_blocked_attempts();
                    if !attempts.is_empty() {
                        for att in &attempts {
                            let line = att.format_diagnostic();
                            if emitted_blocks.insert(line.clone()) {
                                write_stderr_safe(&format!("{line}\n"));
                            }
                        }
                        all_attempts.extend(attempts);
                        blocked_clauses.insert(clause_id.clone());
                    } else if exec.timed_out() {
                        if emitted_blocks.insert(BLOCKED_BY_SANDBOX_LINE.to_string()) {
                            write_stderr_safe(&format!("{BLOCKED_BY_SANDBOX_LINE}\n"));
                        }
                        blocked_clauses.insert(clause_id.clone());
                    } else if exec.ok() {
                        live_evidence.push(EvidenceItem::passed(clause_id, part_id));
                    } else {
                        emit_failed_check_diagnostic(
                            clause_id,
                            part_id,
                            exec.exit_code(),
                            exec.stderr(),
                            exec.stdout(),
                        );
                        live_evidence.push(EvidenceItem::failed(clause_id, part_id));
                    }
                }
                Err(_) => {
                    if emitted_blocks.insert(BLOCKED_BY_SANDBOX_LINE.to_string()) {
                        write_stderr_safe(&format!("{BLOCKED_BY_SANDBOX_LINE}\n"));
                    }
                    blocked_clauses.insert(clause_id.clone());
                }
            }
        }
    }

    // 13. Collect untrusted report artifacts (never auto-copying repo edits back!) and teardown.
    let untrusted_reports = runner.collect_untrusted_reports();
    let spawn_teardown_ok = spawns.teardown();
    let sandbox_release_ok = runner.release().is_ok();
    let release_ok = spawn_teardown_ok && sandbox_release_ok;
    drop(slot);

    if !release_ok && emitted_blocks.insert(BLOCKED_BY_SANDBOX_LINE.to_string()) {
        write_stderr_safe(&format!("{BLOCKED_BY_SANDBOX_LINE}\n"));
    }

    // 14. Build honest coverage report + exit code (`0` / `1` / `3`) and persist proof receipt.
    let (mut report, mut exit_code) = build_live_report(
        &decl,
        &sim_evidence,
        &live_evidence,
        &blocked_clauses,
        release_ok,
    );
    // P1-1: Any failing Story (even one not mapped to a named clause) MUST force `Failed` (exit 1)
    // and prevent saving a `LiveProofReceipt`. Likewise any runtime-errored Story prevents `Proved`.
    if unmapped_story_failed && exit_code != 1 {
        report = LiveLocalReport::new(
            LiveLocalOutcome::Failed,
            report.coverage().clone(),
            report.hint().map(String::from),
        );
        exit_code = 1;
    } else if unmapped_story_errored && exit_code == 0 {
        report = LiveLocalReport::new(
            LiveLocalOutcome::NotProved,
            report.coverage().clone(),
            report.hint().map(String::from),
        );
        exit_code = hosted_non_fail_exit.unwrap_or(3);
    }
    if exit_code == 1 && !untrusted_reports.is_empty() {
        let names: Vec<&str> = untrusted_reports
            .iter()
            .map(UntrustedReportArtifact::relative_path)
            .collect();
        write_stderr_safe(&format!(
            "Untrusted report artifacts captured ({}): {}\n",
            names.len(),
            names.join(", ")
        ));
    }

    report = report
        .with_reasons(clause_reasons)
        .with_queued_approvals(queued_approvals)
        .with_sandbox_mode(effective_mode.as_str())
        .with_agent_sandbox(req.agent_sandbox);
    if exit_code != 0 && !prior_stale_hashes.is_empty() {
        report = report.with_stale_hashes(prior_stale_hashes);
    }

    if exit_code == 0 && release_ok && !is_interactive_try {
        let proved_clauses: BTreeSet<String> = decl
            .proof_clauses()
            .iter()
            .filter(|(_, c)| c.level() == ProofLevel::LiveLocal)
            .map(|(id, _)| id.clone())
            .collect();
        let tool_fps: BTreeMap<String, String> = snapshot
            .tool_identities()
            .iter()
            .map(|(k, v)| (k.clone(), v.fingerprint()))
            .collect();
        let receipt = LiveProofReceipt {
            repo: repo_id,
            declarations_sha256: declarations_hash(raw_pdd.as_deref()),
            source_sha256: repo_source_fingerprint(req.repo_root),
            tool_fingerprints: tool_fps,
            sandbox_policy_version: SANDBOX_POLICY_VERSION.to_string(),
            manifest_sha256: manifest.as_ref().map(|m| m.sha256().to_string()),
            proved_clauses,
            proof_hashes: Some(compute_repo_proof_hashes(req.repo_root)),
        };
        let _ = save_live_proof_receipt(&receipt, req.env);
        if let Some(verification) = pending_verification.take() {
            verification.save_passed(
                pdd_core::verification_records::VerificationScope::Prompt,
                &all_passed_tests,
            );
        }
    } else if exit_code == 1 && !is_interactive_try {
        if let Some(verification) = pending_verification.take() {
            verification.save_failed(
                pdd_core::verification_records::VerificationScope::Prompt,
                &BTreeSet::new(),
            );
        }
    }

    LiveLocalRunResult {
        exit_code,
        report,
        untrusted_reports,
        sandbox_backend: Some(backend_name),
        blocked_attempts: all_attempts,
        interactive_try: false,
        hosted_json: merge_hosted_check_json(&hosted_json_outputs),
    }
}

fn usage_error_result() -> LiveLocalRunResult {
    LiveLocalRunResult {
        exit_code: 2,
        report: LiveLocalReport::new(LiveLocalOutcome::NotProved, BTreeMap::new(), None),
        untrusted_reports: Vec::new(),
        sandbox_backend: None,
        blocked_attempts: Vec::new(),
        interactive_try: false,
        hosted_json: None,
    }
}

fn declarations_hash(raw_pdd: Option<&str>) -> String {
    match raw_live_local_fingerprint(raw_pdd) {
        Some(Ok(val)) => sha256_hex(val.to_string().as_bytes()),
        _ => sha256_hex(b"none"),
    }
}

fn repo_source_fingerprint(repo_root: &Path) -> String {
    let head = git_exec(repo_root, &["rev-parse", "HEAD"]);
    let status = git_exec(repo_root, &["status", "--porcelain=v1"]);
    let diff = git_exec(repo_root, &["diff", "HEAD"]);
    let combined = format!(
        "{}|{}|{}",
        head.stdout_utf8().trim(),
        status.stdout_utf8(),
        diff.stdout_utf8()
    );
    sha256_hex(combined.as_bytes())
}

fn resolve_home_path(env: &BTreeMap<String, String>) -> PathBuf {
    env.get("HOME")
        .or_else(|| env.get("USERPROFILE"))
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .or_else(dirs::home_dir)
        .unwrap_or_else(|| PathBuf::from("/nonexistent-home"))
}

/// Quick check whether `repo_root/pdd.json` declares live-local clauses or needs.
pub fn repo_has_live_local_declarations(repo_root: &Path) -> bool {
    load_repo_live_local_declarations(repo_root).is_declared()
}

/// Quick check whether a host tool exists outside the repository (re-exported for tests).
pub fn host_tool_exists_outside_repo(
    binary: &str,
    repo_root: &Path,
    env: &BTreeMap<String, String>,
) -> bool {
    find_host_tool_outside_repo(binary, repo_root, env).is_some()
}

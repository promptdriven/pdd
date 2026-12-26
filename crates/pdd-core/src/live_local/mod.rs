// Prompt: prompts/cli/live-local.prompt.md

//! Shared live-local project declarations, digest-pinned spawn catalog, coverage
//! reports, doctor checklists, offline proof hashes, mutation checks, and
//! outside-repo approval/keychain state helpers (P0 + P1 + P2).

pub mod access_store;
pub mod catalog;
pub mod common;
pub mod integrity;
pub mod report;
pub mod schema;
pub mod state;

pub use access_store::{
    count_rolling_24h_usage, detect_repo_owner, enqueue_approval_item, find_any_binding_for_need,
    find_keychain_binding, find_real_grant, load_approval_queue, load_auto_approve_policy,
    load_keychain_bindings, load_keychain_secret, now_secs, parse_git_remote_owner,
    record_rolling_24h_call, reserve_rolling_24h_call, save_approval_queue,
    save_auto_approve_policy, save_keychain_binding, save_real_grant, ApprovalQueueItem,
    AutoApprovePolicy, KeychainBinding, PatternSource, RealApprovalGrant, RepoKey, TestApiAuthMode,
    UsageKind, SIGNED_KEYCHAIN_HELPER,
};
pub use catalog::{
    catalog_image_aliases, lookup_catalog_image, CatalogEnv, CatalogImage, CatalogPort,
    LOCKED_SANDBOX_RUNNER_REFS,
};
pub use integrity::{
    check_story_mutation, compute_repo_proof_hashes, extract_prompt_rules, verify_proof_hashes,
    MutantStoryResult, MutationCheckResult, MutationRuleOutcome, ProofHashManifest,
    ProofHashVerification,
};
pub use report::{
    build_live_report, build_simulated_report, CellStatus, ChecklistContext, ClauseCoverage,
    EvidenceItem, LiveLocalChecklist, LiveLocalOutcome, LiveLocalReport, PriorLiveState,
    SandboxChecklistState, LIVE_LOCAL_HINT, OPTIONAL_MANIFEST_LINE, OUT_OF_SCOPE_CELL,
    UBUNTU_BWRAP_APPARMOR_FIX,
};
pub use schema::{
    builtin_must_match_pattern, is_safe_relative_program, is_valid_need_id,
    is_valid_normalized_host, is_valid_tool_binary, parse_live_local_declarations,
    raw_live_local_fingerprint, DeclarationError, LiveLocalDeclarations, NeedKind, NeedSpec,
    ProofClause, ProofLevel, RealLimits, SpawnTarget, TestApiLimits, DEFAULT_PDD_MAX_CALLS_PER_24H,
    DEFAULT_PDD_MAX_CALLS_PER_RUN,
};
pub use state::{
    canonical_repo_identity, check_prior_live_state, check_prior_live_state_with_hashes,
    current_os_version_key, detect_repo_trust, detect_sandbox_backend_readonly,
    detect_vm_sandbox_backend_readonly, find_docker_runner_image_readonly,
    find_host_tool_outside_repo, is_docker_daemon_ready_readonly,
    is_forbidden_locked_docker_tool_binary, is_locked_docker_builtin_tool, is_repo_approved,
    is_tool_usable_in_locked_docker, linux_bwrap_blocked_by_apparmor, load_live_proof_receipt,
    load_owner_profile, probe_host_readiness_readonly, read_sandbox_attestation,
    resolve_live_local_state_dir, save_live_proof_receipt, save_repo_approval, sha256_hex,
    write_sandbox_attestation, HostReadinessSnapshot, HostToolIdentity, LiveProofReceipt,
    OwnerLiveLocalProfile, RepoTrust, SandboxAttestation, SANDBOX_POLICY_VERSION,
};

use pdd_infra::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use std::path::Path;

/// Load and parse live-local declarations from `repo_root/pdd.json`.
/// Returns an empty undeclared struct when `pdd.json` does not exist.
pub fn load_repo_live_local_declarations(repo_root: &Path) -> LiveLocalDeclarations {
    match read_safe_utf8(repo_root, "pdd.json", DEFAULT_MAX_FILE_BYTES) {
        Some(raw) => parse_live_local_declarations(&raw),
        None => LiveLocalDeclarations::default(),
    }
}

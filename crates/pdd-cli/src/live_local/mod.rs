// Prompt: prompts/cli/live-local.prompt.md

//! Live-local P0 + P1 + P2 controller:
//! - Policy engine, manifest parser, machine-wide 2-slot locks, PDD-managed spawns
//! - Throwaway OS / VM / native Windows sandboxes & outside-sandbox proxy key-swap
//! - `pdd connect`, `pdd auto-approve`, `pdd approvals` passkey access commands
//! - Offline proof hashes, weak-Story mutation checker, and `--agent-sandbox` wrapper

pub mod access;
pub mod agent_sandbox;
pub mod cli_bridge;
pub mod manifest;
pub mod mutations;
pub mod policy;
mod prompt_attribution;
pub mod prompt_bridge;
pub mod runner;
pub mod sandbox;
pub mod slots;
pub mod spawns;

pub use access::{
    run_approvals, run_auto_approve, run_connect, verify_human_real_auth, verify_passkey,
    PasskeyVerification,
};
pub use agent_sandbox::run_sandboxed_agent;
pub use manifest::{
    load_command_manifest, parse_command_manifest_text, ManifestCommand, ManifestCommandMode,
    ValidatedCommandManifest, MANIFEST_INVALID_CODE,
};
pub use mutations::{evaluate_repo_mutations, run_mutation_check_cli};
pub use policy::{
    detect_host_credentials, is_interactive_terminal, is_yes_answer, validate_unsafe_no_sandbox,
    UnsafePolicyContext, BLOCKED_BY_SANDBOX_LINE, BLOCKED_BY_VM_SANDBOX_LINE, NOT_READY_LINE,
    QUEUED_FOR_APPROVAL_LINE, UNTRUSTED_OS_FORBIDDEN_LINE,
};
#[cfg(unix)]
pub use prompt_bridge::SandboxExecBridge;
pub use prompt_bridge::{
    discover_prompt_external_ports, synthesize_prompt_runtime_manifest, DiscoveredPromptPort,
    PromptSpaceBridgeConfig, PromptSpaceLiveKind,
};
pub use runner::{
    evaluate_prior_live_state, evaluate_prior_live_state_with_hashes, execute_live_local,
    host_tool_exists_outside_repo, repo_has_live_local_declarations, LiveLocalRunRequest,
    LiveLocalRunResult, LiveLocalTrigger,
};
pub use sandbox::{
    authorize_proxy_call, is_forbidden_upstream_ip, mask_secret_text, run_sandbox_self_test,
    DisposableWorkspace, EffectiveCaps, PrepareFailure, ProbeOutcome, ProxyApproval, ProxyDecision,
    ProxyRequestInfo, SandboxAttempt, SandboxAttemptKind, SandboxBackend, SandboxDisposition,
    SandboxMode, SandboxProxy, SandboxRunner, SandboxedExecOutput, SelfTestReport,
    TestApiProxyRoute, UntrustedReportArtifact, WindowsSandboxPlan, WINDOWS_REQUIRED_CANARIES,
};
pub use slots::{
    generate_run_id, reclaim_docker_containers_for_run, sweep_orphaned_runs, ActiveRunRecord,
    LiveRunSlot, MAX_CONCURRENT_LIVE_RUNS,
};
pub use spawns::{wrap_check_with_sandboxed_program_spawns, SandboxedProgramSpawn, SpawnManager};

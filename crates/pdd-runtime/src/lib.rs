//! Thin Prompt Runtime delegation bridge to managed `@promptdriven/runtime-client`,
//! plus the Client JIT bridge (`jit`) and local compiled code test runner (`compiled_test`).

pub mod agent_timing;
pub mod agent_timing_sync;
pub mod bridge;
pub mod client;
pub mod code_jit;
pub mod compiled_test;
pub mod jit;
pub mod manager;
pub mod runners;
pub mod telemetry;

#[cfg(all(test, unix))]
#[path = "../../test-support/executable.rs"]
mod test_executable;

pub use bridge::{
    capture_source_summary, classify_plain_ui_serve, exit_for, is_valid_uuid,
    normalize_remote_to_repo_slug, plan_headless_call, preflight_mcp_runtime_policy,
    read_saved_story_evidence, repo_metadata_opted_out, resolve_repo_metadata, run_call,
    run_call_captured, run_call_captured_with_world, run_check, run_check_ext,
    run_check_ext_captured, run_jobs, run_mcp, run_request_mode, run_try, run_try_ext,
    spawn_mcp_child, CallRequest, CapturedCheckRun, CapturedSourceSummary, CheckOptions,
    CheckOptionsExt, HeadlessCallPlanRequest, HeadlessCallPlanResult, JitShellContext,
    LiveLocalOptions, PlainUiServeInput, PlainUiServeMode, RealCodeHandoff, RealCodeUnit,
    RepoMetadataHeaders, SavedStoryEvidenceInput, SavedStoryEvidenceReply, SavedStoryEvidenceRow,
    ServeOptions, SpawnedMcpChild, TryOptions, TryOptionsExt, LF_CACHE_RESET_UNSUPPORTED,
    REAL_CODE_HANDOFF_SCHEMA_VERSION, RETRY_UNRESOLVED_UNSUPPORTED, STEP_MODE_UNSUPPORTED,
    STEP_TARGET_REQUIRED,
};
pub use compiled_test::blind_build::{run_blind_build, BlindBuildOptions};
pub use compiled_test::target_both::{run_target_both, TargetBothOptions};
pub use compiled_test::{
    plan_code_scenario_steps, run_compiled_test, run_compiled_test_captured, run_compiled_test_ext,
    run_compiled_test_with_options, run_compiled_test_with_verbose, CodeScenarioStepPlan,
    CodeTestOptions,
};

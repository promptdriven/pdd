// Prompt: prompts/cli/code-checks.prompt.md

//! Re-exports the canonical 16-operator check evaluator and 3-state static world-check API
//! from `pdd-core::scenario::evaluate` so offline `pdd-lint` and local compiled execution
//! share a single source of truth.

pub use pdd_core::scenario::evaluate::{
    check_support_error, collect_check_world_pointers, collect_world_check_dependencies,
    evaluate_code_check, evaluate_world_check_static, pointer_tokens, pointers_overlap,
    resolve_step_input_refs, CheckOp, CodeCheckResult, PriorStepOutcome, StaticVerdict,
    StepObservation, WorldCheckDeps, SUPPORTED_CHECK_OPS,
};
pub use pdd_core::scenario::world_seed::evaluate_world_check_static_against_world;

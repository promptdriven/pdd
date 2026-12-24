// Prompt: prompts/cli/code-checks.prompt.md

//! Re-exports the canonical 16-operator check evaluator from `pdd-core::scenario::evaluate`
//! so offline `pdd-lint` and local compiled execution share a single source of truth.

pub use pdd_core::scenario::evaluate::{
    check_support_error, evaluate_code_check, resolve_step_input_refs, CheckOp, CodeCheckResult,
    PriorStepOutcome, StepObservation, SUPPORTED_CHECK_OPS,
};

// Prompt: prompts/cli/prove.prompt.md

pub mod blind_audit;
pub mod contrast;
pub mod detect;
pub mod exec;
mod gates;
mod lock;
pub mod runner;
#[cfg(unix)]
mod termination;
pub mod types;
mod worktree;

pub use contrast::run_bug_contrast;
pub use detect::{
    detect_repo_test_command, detect_repo_test_command_with_env,
    detect_repo_test_command_with_probe, resolve_local_venv_pytest,
};
pub use exec::{exec_shell, summarize_output, CommandResult, ExecConfig, DEFAULT_TIMEOUT_MS};
pub use runner::{run_prove, run_prove_with_options};
pub use types::{
    LiveLocalProveHook, LiveLocalProveOutcome, ProveOptions, ProveOutput, ProveRequest,
    EXIT_FAILED, EXIT_NOT_PROVED, EXIT_PROVED, EXIT_USAGE, OUTCOME_FAILED, OUTCOME_NOT_PROVED,
    OUTCOME_PROVED,
};

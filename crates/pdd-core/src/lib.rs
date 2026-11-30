// Prompt: prompts/pdd-core/os-shell.prompt.md

pub mod cli;

pub mod core {
    pub mod diff_symbols;
    pub mod discovery;
    pub mod files;
    pub mod glob;
    pub mod lint;
    pub mod owner;
    pub mod paths;
    pub mod prove;
    pub mod scenario_preflight;
    pub mod status;
    pub mod story_lint;
    pub mod svg_lint;
    pub mod update;
}

mod native;

pub use crate::native::{
    exec_shell_command, run_argv_native, CommandExecution, PROVE_OUTPUT_CAP_BYTES,
};

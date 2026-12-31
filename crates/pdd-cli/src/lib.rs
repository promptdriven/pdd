pub mod billing;
pub mod catalog;
pub mod completion;
pub mod dispatch;
pub mod live_local;
pub mod mcp_mux;
pub mod parser;

#[cfg(all(test, unix))]
#[path = "../../test-support/executable.rs"]
mod test_executable;

pub use catalog::{render_help, render_topic};
pub use completion::render_completion;
pub use dispatch::{
    derive_package_root, run_cli, run_jit_shell_observe_cli, RunCliOptions, JIT_SHELL_OBSERVE_ARG,
};
pub use parser::{parse_argv, parse_argv_with_entry, CommandInputError, OptionValue, ParsedPlan};

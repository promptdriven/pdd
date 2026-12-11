// Prompt: prompts/cli/pdd-cli.prompt.md

pub mod catalog;
pub mod completion;
pub mod dispatch;
pub mod parser;

pub use catalog::{render_help, render_topic};
pub use completion::render_completion;
pub use dispatch::{run_cli, RunCliOptions};
pub use parser::{parse_argv, CommandInputError, OptionValue, ParsedPlan};

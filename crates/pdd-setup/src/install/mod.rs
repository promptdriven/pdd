// Prompt: prompts/cli/cli-update.prompt.md

mod activation;
pub mod auto_update;
pub mod kind;
mod managed;
mod native_release;
pub mod path_diag;
pub mod tool;
pub mod update;

#[cfg(all(test, any(target_os = "linux", target_os = "macos")))]
mod auto_update_tests;

//! Single clean, polyglot, prompt-first PDD 0.1.57 Autopilot (`src/autopilot/*`):
//! `start`, `stop`, `status`, `tick`, `cluster`, `investigate`, `eject`.

pub mod account_pool;
pub mod breaker;
pub mod claims;
pub mod cli;
pub mod cli_helpers;
pub mod ledger;
mod local_build;
mod machine_config;
pub mod merge_gate;
pub mod parallel;
pub mod providers;
pub mod redaction;
pub mod run_bundle;
pub mod runner;
mod stage_probe;
pub mod tick;
mod triage;
pub mod verify_gate;
pub mod workflow;

pub use cli::{run_autopilot_command, AutopilotCommandInput, AutopilotCommandReply, AutopilotFlag};

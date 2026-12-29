pub use graph::migrate;
pub use pdd_infra::cli_version;

pub mod code_jit;
pub mod discovery;
pub mod graph;
pub mod live_local;
pub mod markdown;
pub mod ownership;
pub mod project_entry;
pub mod prompt_meta;
pub mod runtime_scope;
pub mod scenario;
pub mod status;
pub mod test_runner;
pub mod verification_records;
pub mod verify_paths;
pub mod workspace;

#[cfg(all(test, unix))]
#[path = "../../test-support/executable.rs"]
mod test_executable;

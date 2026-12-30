//! PDD Cloud Accounts, local login pool, Codex/Claude gateway isolation,
//! native POSIX PTY supervisor, and `pdd-codex` / `pdd-claude` launchers.

pub mod cli;
pub mod cloud;
pub mod codex_proxy;
pub mod config;
pub mod core;
pub mod leases;
pub mod wrappers;
pub use config::wrapper_native_parity;

#[cfg(all(test, any(target_os = "macos", target_os = "linux")))]
#[path = "../../test-support/executable.rs"]
mod test_executable;

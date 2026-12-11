// Prompt: prompts/cli/login-pool.prompt.md

//! PDD Cloud Accounts, local login pool, Codex/Claude gateway isolation,
//! native POSIX PTY supervisor, and `pdd-codex` / `pdd-claude` launchers.

pub mod cli;
pub mod cloud;
pub mod config;
pub mod core;
pub mod leases;
pub mod wrappers;

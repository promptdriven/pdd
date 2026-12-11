// Prompt: prompts/cli/login-pool.prompt.md

//! Layer 1: Shared domain errors, pool environment isolation, crypto/time primitives,
//! TOML codec, cross-process locking, and native POSIX PTY engine.

pub mod lock;
pub mod pty;
pub mod toml_codec;
pub mod types;

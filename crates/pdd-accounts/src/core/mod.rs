//! Layer 1: Shared domain errors, pool environment isolation, crypto/time primitives,
//! TOML codec, cross-process locking, process-tree lifecycle, and native POSIX PTY engine.

pub mod lock;
pub mod process_lifecycle;
pub mod pty;
pub mod toml_codec;
pub mod types;

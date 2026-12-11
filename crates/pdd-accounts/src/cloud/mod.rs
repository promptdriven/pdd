// Prompt: prompts/cli/login-pool.prompt.md

//! Layer 2: Cloud API HTTP client, auth/quota error classifiers, local accounts state store,
//! and Codex app-server rate-limit reader.

pub mod classify;
pub mod client;
pub mod codex_limits;
pub mod state;

pub mod upload_crypto;

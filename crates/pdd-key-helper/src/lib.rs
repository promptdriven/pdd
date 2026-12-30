// Prompt: prompts/cli/key-helper.prompt.md

//! Path A Local-Only Rust Key Helper (`pdd-key-helper`).
//!
//! Keeps provider logins strictly local with zero export commands or APIs, enforces
//! `PDD_TELEMETRY=0` offline execution for local quota/optimizer/auto-switching, implements
//! ciphertext-only authenticated device pairing (Ed25519 + RFC 7748 X25519 + HKDF-SHA256 +
//! AES-256-GCM), and enforces Day-1 personal Build Pinning + fresh AWS Nitro attestation checks.

pub mod cli;
pub mod offline;
pub mod pairing;
pub mod pinning;
pub mod store;

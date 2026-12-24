// Prompt: prompts/cli/live-local.prompt.md

//! Leaf shared utilities for `pdd_core::live_local` (acyclic dependency base).

#[cfg(target_os = "macos")]
use pdd_infra::subprocess::run_direct_command;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

/// Version tag bumped whenever the OS/VM sandbox isolation rules change.
pub const SANDBOX_POLICY_VERSION: &str = "p0-v2";

/// Resolve the owner-scoped live-local state directory outside any repo checkout.
pub fn resolve_live_local_state_dir(env: &BTreeMap<String, String>) -> PathBuf {
    if let Some(dir) = env
        .get("PDD_STATE_DIR")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        return PathBuf::from(dir).join("live-local");
    }
    if let Some(xdg) = env
        .get("XDG_STATE_HOME")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        return PathBuf::from(xdg).join("pdd").join("live-local");
    }
    if let Some(home) = env
        .get("HOME")
        .or_else(|| env.get("USERPROFILE"))
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        return PathBuf::from(home)
            .join(".local")
            .join("state")
            .join("pdd")
            .join("live-local");
    }
    dirs::state_dir()
        .or_else(dirs::data_local_dir)
        .unwrap_or_else(std::env::temp_dir)
        .join("pdd")
        .join("live-local")
}

/// Canonical owner-scoped identity string for a repository checkout.
pub fn canonical_repo_identity(repo_root: &Path) -> String {
    fs::canonicalize(repo_root)
        .unwrap_or_else(|_| repo_root.to_path_buf())
        .to_string_lossy()
        .into_owned()
}

/// SHA-256 hex helper for receipts and cache keys.
pub fn sha256_hex(bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    hex::encode(hasher.finalize())
}

/// Read the OS version key used to invalidate sandbox self-test attestations on OS updates.
pub fn current_os_version_key() -> String {
    #[cfg(target_os = "macos")]
    {
        let empty = BTreeMap::new();
        let res = run_direct_command(
            "/usr/bin/sw_vers",
            &["-productVersion".to_string()],
            Path::new("/"),
            &empty,
            1000,
        );
        if res.ok() {
            let v = res.stdout().trim().to_string();
            if !v.is_empty() {
                return format!("macos-{v}");
            }
        }
        "macos-unknown".to_string()
    }
    #[cfg(target_os = "linux")]
    {
        if let Ok(rel) = fs::read_to_string("/proc/sys/kernel/osrelease") {
            let trimmed = rel.trim();
            if !trimmed.is_empty() {
                return format!("linux-{trimmed}");
            }
        }
        "linux-unknown".to_string()
    }
    #[cfg(not(any(target_os = "macos", target_os = "linux")))]
    {
        std::env::consts::OS.to_string()
    }
}

// Prompt: prompts/cli/live-local.prompt.md

//! Owner-scoped local proof state outside the checkout:
//! - Repo approval store (`approvals.json`)
//! - Owner profile (`profile.toml` / `auto_approve`, rejecting `unsafe_no_sandbox`, optional `profile_limits`)
//! - Sandbox self-test attestation cache keyed by `(pdd_version, os_version, backend, policy_version)`
//! - Local live proof receipts with offline `ProofHashManifest`
//! - Strictly read-only host tool, spawn, `test-api`, VM, and sandbox readiness probing

use super::access_store::{
    detect_repo_owner, find_keychain_binding, load_auto_approve_policy, load_keychain_secret,
};
use super::catalog::{lookup_catalog_image, LOCKED_SANDBOX_RUNNER_REFS};
use super::integrity::{verify_proof_hashes, ProofHashManifest};
use super::report::{ChecklistContext, LiveLocalChecklist, PriorLiveState, SandboxChecklistState};
use super::schema::{
    is_valid_tool_binary, LiveLocalDeclarations, NeedSpec, SpawnTarget, TestApiLimits,
};
use pdd_infra::cli_version::current_cli_version;
use pdd_infra::fs_safe::write_atomic_private;
use pdd_infra::subprocess::run_direct_command;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

pub use super::common::{
    canonical_repo_identity, current_os_version_key, resolve_live_local_state_dir, sha256_hex,
    SANDBOX_POLICY_VERSION,
};

/// Trust classification for the current repository.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RepoTrust {
    Trusted,
    Untrusted,
}

/// Resolved host binary identity outside the repository checkout.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HostToolIdentity {
    path: String,
    size: u64,
    mtime_secs: u64,
}

impl HostToolIdentity {
    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn fingerprint(&self) -> String {
        format!("{}:{}:{}", self.path, self.size, self.mtime_secs)
    }
}

/// Owner profile settings read from outside the checkout.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct OwnerLiveLocalProfile {
    auto_approve: bool,
    allowed_repos: BTreeSet<String>,
    forbidden_unsafe_setting: bool,
    profile_limits: Option<TestApiLimits>,
}

impl OwnerLiveLocalProfile {
    pub const fn auto_approve(&self) -> bool {
        self.auto_approve
    }

    pub fn allows_repo(&self, canonical_repo: &str) -> bool {
        self.allowed_repos.contains(canonical_repo)
    }

    /// True if the owner profile attempted to set `unsafe_no_sandbox` (always rejected).
    pub const fn has_forbidden_unsafe_setting(&self) -> bool {
        self.forbidden_unsafe_setting
    }

    /// Optional owner-configured `test-api` ceiling applied in `min(repo, approved, profile, pdd)`.
    pub const fn profile_limits(&self) -> Option<TestApiLimits> {
        self.profile_limits
    }
}

/// Cached attestation of a real fail-closed sandbox self-test.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SandboxAttestation {
    pub pdd_version: String,
    pub os_version: String,
    pub backend: String,
    pub policy_version: String,
    pub passed: bool,
    pub detail: String,
}

/// Local proof receipt stored outside the checkout to determine `priorLive` and `stale_hashes`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LiveProofReceipt {
    pub repo: String,
    pub declarations_sha256: String,
    pub source_sha256: String,
    pub tool_fingerprints: BTreeMap<String, String>,
    pub sandbox_policy_version: String,
    pub manifest_sha256: Option<String>,
    pub proved_clauses: BTreeSet<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub proof_hashes: Option<ProofHashManifest>,
}

/// Read-only host readiness snapshot computed without launching any sandbox or repo code.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostReadinessSnapshot {
    repo_identity: String,
    repo_owner: Option<String>,
    approved: bool,
    auto_approve: bool,
    owner_approved: bool,
    auto_approve_signed: bool,
    trust: RepoTrust,
    tools_ready: BTreeMap<String, bool>,
    tools_unavailable_in_fallback: BTreeMap<String, String>,
    tool_identities: BTreeMap<String, HostToolIdentity>,
    spawns_ready: BTreeMap<String, bool>,
    test_apis_connected: BTreeMap<String, bool>,
    sandbox_state: SandboxChecklistState,
    vm_sandbox_state: SandboxChecklistState,
    detected_backend: Option<String>,
    detected_vm_backend: Option<String>,
    bwrap_blocked_by_apparmor: bool,
}

impl HostReadinessSnapshot {
    pub fn repo_identity(&self) -> &str {
        &self.repo_identity
    }

    pub fn repo_owner(&self) -> Option<&str> {
        self.repo_owner.as_deref()
    }

    pub const fn approved(&self) -> bool {
        self.approved
    }

    pub const fn auto_approve(&self) -> bool {
        self.auto_approve
    }

    pub const fn owner_approved(&self) -> bool {
        self.owner_approved
    }

    pub const fn auto_approve_signed(&self) -> bool {
        self.auto_approve_signed
    }

    pub const fn trust(&self) -> RepoTrust {
        self.trust
    }

    pub fn tools_ready(&self) -> &BTreeMap<String, bool> {
        &self.tools_ready
    }

    pub fn tools_unavailable_in_fallback(&self) -> &BTreeMap<String, String> {
        &self.tools_unavailable_in_fallback
    }

    pub const fn bwrap_blocked_by_apparmor(&self) -> bool {
        self.bwrap_blocked_by_apparmor
    }

    pub fn tool_identities(&self) -> &BTreeMap<String, HostToolIdentity> {
        &self.tool_identities
    }

    pub fn spawns_ready(&self) -> &BTreeMap<String, bool> {
        &self.spawns_ready
    }

    pub fn test_apis_connected(&self) -> &BTreeMap<String, bool> {
        &self.test_apis_connected
    }

    pub const fn sandbox_state(&self) -> SandboxChecklistState {
        self.sandbox_state
    }

    pub const fn vm_sandbox_state(&self) -> SandboxChecklistState {
        self.vm_sandbox_state
    }

    pub fn detected_backend(&self) -> Option<&str> {
        self.detected_backend.as_deref()
    }

    pub fn detected_vm_backend(&self) -> Option<&str> {
        self.detected_vm_backend.as_deref()
    }

    pub fn build_checklist(&self, decl: &LiveLocalDeclarations) -> LiveLocalChecklist {
        let signed_skip = self.auto_approve && self.owner_approved && self.auto_approve_signed;
        LiveLocalChecklist::build_full(
            decl,
            &ChecklistContext {
                tools_ready: &self.tools_ready,
                tools_unavailable_in_fallback: &self.tools_unavailable_in_fallback,
                spawns_ready: &self.spawns_ready,
                test_apis_connected: &self.test_apis_connected,
                approved_or_auto: self.approved || signed_skip,
                sandbox_state: Some(self.sandbox_state),
                untrusted_repo: self.trust == RepoTrust::Untrusted,
                vm_sandbox_state: Some(self.vm_sandbox_state),
                bwrap_blocked_by_apparmor: self.bwrap_blocked_by_apparmor,
            },
        )
    }
}

#[derive(Debug, Default, Serialize, Deserialize)]
struct ApprovalStoreFile {
    #[serde(default)]
    repos: BTreeSet<String>,
}

fn approvals_path(env: &BTreeMap<String, String>) -> PathBuf {
    resolve_live_local_state_dir(env).join("approvals.json")
}

/// Read-only check whether `repo_identity` is in the owner's saved approval store.
pub fn is_repo_approved(repo_identity: &str, env: &BTreeMap<String, String>) -> bool {
    let path = approvals_path(env);
    let Ok(raw) = fs::read_to_string(path) else {
        return false;
    };
    serde_json::from_str::<ApprovalStoreFile>(&raw)
        .map(|store| store.repos.contains(repo_identity))
        .unwrap_or(false)
}

/// Persist one-time owner repo approval outside the checkout with owner-only permissions.
pub fn save_repo_approval(
    repo_identity: &str,
    env: &BTreeMap<String, String>,
) -> Result<(), String> {
    let path = approvals_path(env);
    let mut store = fs::read_to_string(&path)
        .ok()
        .and_then(|raw| serde_json::from_str::<ApprovalStoreFile>(&raw).ok())
        .unwrap_or_default();
    store.repos.insert(repo_identity.to_string());
    let payload = serde_json::to_string_pretty(&store)
        .map_err(|e| format!("Failed to encode approvals: {e}"))?;
    write_atomic_private(&path, format!("{payload}\n").as_bytes(), 0o700, 0o600)?;
    Ok(())
}

fn profile_candidate_paths(env: &BTreeMap<String, String>) -> Vec<PathBuf> {
    let mut paths = vec![resolve_live_local_state_dir(env).join("profile.toml")];
    if let Some(cfg) = env
        .get("PDD_CONFIG_DIR")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        paths.push(PathBuf::from(cfg).join("profile.toml"));
    } else if let Some(xdg) = env
        .get("XDG_CONFIG_HOME")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        paths.push(PathBuf::from(xdg).join("pdd").join("profile.toml"));
    } else if let Some(home) = env.get("HOME").map(|s| s.trim()).filter(|s| !s.is_empty()) {
        paths.push(
            PathBuf::from(home)
                .join(".config")
                .join("pdd")
                .join("profile.toml"),
        );
    }
    paths
}

/// Read owner-scoped live-local profile settings (`auto_approve`, `allowed_repos`, `profile_limits`).
/// Repository files and env vars cannot grant passkey-signed skip mode.
pub fn load_owner_profile(env: &BTreeMap<String, String>) -> OwnerLiveLocalProfile {
    let mut profile = OwnerLiveLocalProfile::default();
    for path in profile_candidate_paths(env) {
        let Ok(raw) = fs::read_to_string(&path) else {
            continue;
        };
        parse_profile_toml(&raw, &mut profile);
    }
    profile
}

fn parse_profile_toml(raw: &str, out: &mut OwnerLiveLocalProfile) {
    let Ok(val) = pdd_infra::toml_util::parse_toml_to_json(raw) else {
        return;
    };
    let Some(table) = val.as_object() else {
        return;
    };
    let check_table = |t: &serde_json::Map<String, serde_json::Value>,
                       dst: &mut OwnerLiveLocalProfile| {
        if t.get("auto_approve").and_then(serde_json::Value::as_bool) == Some(true) {
            dst.auto_approve = true;
        }
        if t.contains_key("unsafe_no_sandbox") || t.contains_key("unsafe-no-sandbox") {
            dst.forbidden_unsafe_setting = true;
        }
        if let Some(arr) = t.get("allowed_repos").and_then(serde_json::Value::as_array) {
            for item in arr {
                if let Some(s) = item.as_str() {
                    if !s.trim().is_empty() {
                        dst.allowed_repos.insert(s.trim().to_string());
                    }
                }
            }
        }
        if let Some(lim) = t
            .get("test_api_limits")
            .and_then(serde_json::Value::as_object)
        {
            let r = lim
                .get("max_calls_per_run")
                .and_then(serde_json::Value::as_u64);
            let d = lim
                .get("max_calls_per_24h")
                .and_then(serde_json::Value::as_u64);
            if let (Some(pr), Some(pd)) = (r, d) {
                let candidate = TestApiLimits::new(pr, pd);
                if candidate.is_valid() {
                    dst.profile_limits = Some(candidate);
                }
            }
        }
    };
    check_table(table, out);
    if let Some(sub) = table
        .get("live_local")
        .and_then(serde_json::Value::as_object)
    {
        check_table(sub, out);
    }
}

fn attestation_path(backend: &str, env: &BTreeMap<String, String>) -> PathBuf {
    let safe: String = backend
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '-' || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect();
    resolve_live_local_state_dir(env).join(format!("sandbox-attestation-{safe}.json"))
}

/// Read cached sandbox self-test attestation if it matches the current
/// `(pdd_version, os_version, backend, policy_version)` key.
pub fn read_sandbox_attestation(
    backend: &str,
    env: &BTreeMap<String, String>,
) -> Option<SandboxAttestation> {
    let raw = fs::read_to_string(attestation_path(backend, env)).ok()?;
    let att: SandboxAttestation = serde_json::from_str(&raw).ok()?;
    let matches_key = att.pdd_version == current_cli_version()
        && att.os_version == current_os_version_key()
        && att.backend == backend
        && att.policy_version == SANDBOX_POLICY_VERSION;
    matches_key.then_some(att)
}

/// Save a controller-verified sandbox self-test attestation outside the checkout.
pub fn write_sandbox_attestation(
    backend: &str,
    passed: bool,
    detail: impl Into<String>,
    env: &BTreeMap<String, String>,
) -> Result<(), String> {
    let path = attestation_path(backend, env);
    let att = SandboxAttestation {
        pdd_version: current_cli_version().to_string(),
        os_version: current_os_version_key(),
        backend: backend.to_string(),
        policy_version: SANDBOX_POLICY_VERSION.to_string(),
        passed,
        detail: detail.into(),
    };
    let payload = serde_json::to_string_pretty(&att)
        .map_err(|e| format!("Failed to encode attestation: {e}"))?;
    write_atomic_private(&path, format!("{payload}\n").as_bytes(), 0o700, 0o600)?;
    Ok(())
}

fn receipt_path(repo_identity: &str, env: &BTreeMap<String, String>) -> PathBuf {
    let key = sha256_hex(repo_identity.as_bytes());
    resolve_live_local_state_dir(env)
        .join("receipts")
        .join(format!("{key}.json"))
}

/// Load a previously stored live proof receipt outside the checkout.
pub fn load_live_proof_receipt(
    repo_identity: &str,
    env: &BTreeMap<String, String>,
) -> Option<LiveProofReceipt> {
    let raw = fs::read_to_string(receipt_path(repo_identity, env)).ok()?;
    serde_json::from_str::<LiveProofReceipt>(&raw).ok()
}

/// Save a verified live proof receipt outside the checkout.
pub fn save_live_proof_receipt(
    receipt: &LiveProofReceipt,
    env: &BTreeMap<String, String>,
) -> Result<(), String> {
    let path = receipt_path(&receipt.repo, env);
    let payload = serde_json::to_string_pretty(receipt)
        .map_err(|e| format!("Failed to encode receipt: {e}"))?;
    write_atomic_private(&path, format!("{payload}\n").as_bytes(), 0o700, 0o600)?;
    Ok(())
}

/// Determine whether a prior live proof receipt is `Current`, `Stale`, or `Missing`,
/// also returning sorted `stale_hashes` keys when offline proof hashes drifted.
#[allow(clippy::too_many_arguments)]
pub fn check_prior_live_state_with_hashes(
    repo_identity: &str,
    declarations_sha256: &str,
    source_sha256: &str,
    tool_fingerprints: &BTreeMap<String, String>,
    manifest_sha256: Option<&str>,
    current_hashes: Option<&ProofHashManifest>,
    decl: &LiveLocalDeclarations,
    env: &BTreeMap<String, String>,
) -> (PriorLiveState, Vec<String>) {
    let required_live_clauses: BTreeSet<String> = decl
        .proof_clauses()
        .iter()
        .filter(|(_, c)| c.level() == super::schema::ProofLevel::LiveLocal)
        .map(|(id, _)| id.clone())
        .collect();
    if required_live_clauses.is_empty() {
        return (PriorLiveState::Current, Vec::new());
    }
    let Some(receipt) = load_live_proof_receipt(repo_identity, env) else {
        return (PriorLiveState::Missing, Vec::new());
    };
    let all_clauses_covered = required_live_clauses
        .iter()
        .all(|c| receipt.proved_clauses.contains(c));
    if !all_clauses_covered {
        return (PriorLiveState::Missing, Vec::new());
    }
    if let (Some(rec_h), Some(cur_h)) = (receipt.proof_hashes.as_ref(), current_hashes) {
        let verified = verify_proof_hashes(Some(rec_h), cur_h, decl.proof_clauses());
        if !verified.stale_fields.is_empty() {
            return (PriorLiveState::Stale, verified.stale_fields);
        }
    }
    let matches_inputs = receipt.repo == repo_identity
        && receipt.declarations_sha256 == declarations_sha256
        && receipt.source_sha256 == source_sha256
        && receipt.tool_fingerprints == *tool_fingerprints
        && receipt.sandbox_policy_version == SANDBOX_POLICY_VERSION
        && receipt.manifest_sha256.as_deref() == manifest_sha256;
    if matches_inputs {
        (PriorLiveState::Current, Vec::new())
    } else {
        (PriorLiveState::Stale, Vec::new())
    }
}

/// Backward-compatible wrapper returning `PriorLiveState` only.
pub fn check_prior_live_state(
    repo_identity: &str,
    declarations_sha256: &str,
    source_sha256: &str,
    tool_fingerprints: &BTreeMap<String, String>,
    manifest_sha256: Option<&str>,
    required_live_clauses: &BTreeSet<String>,
    env: &BTreeMap<String, String>,
) -> PriorLiveState {
    if required_live_clauses.is_empty() {
        return PriorLiveState::Current;
    }
    let Some(receipt) = load_live_proof_receipt(repo_identity, env) else {
        return PriorLiveState::Missing;
    };
    let all_clauses_covered = required_live_clauses
        .iter()
        .all(|c| receipt.proved_clauses.contains(c));
    if !all_clauses_covered {
        return PriorLiveState::Missing;
    }
    let matches_inputs = receipt.repo == repo_identity
        && receipt.declarations_sha256 == declarations_sha256
        && receipt.source_sha256 == source_sha256
        && receipt.tool_fingerprints == *tool_fingerprints
        && receipt.sandbox_policy_version == SANDBOX_POLICY_VERSION
        && receipt.manifest_sha256.as_deref() == manifest_sha256;
    if matches_inputs {
        PriorLiveState::Current
    } else {
        PriorLiveState::Stale
    }
}

/// Locate an installed host binary strictly OUTSIDE `repo_root` without executing
/// any repository code, symlinks pointing into the repo, or relative PATH entries.
pub fn find_host_tool_outside_repo(
    binary: &str,
    repo_root: &Path,
    env: &BTreeMap<String, String>,
) -> Option<HostToolIdentity> {
    if !is_valid_tool_binary(binary) {
        return None;
    }
    let canonical_repo = fs::canonicalize(repo_root).ok();
    let path_var = env
        .get("PATH")
        .cloned()
        .unwrap_or_else(|| "/usr/local/bin:/usr/bin:/bin".to_string());

    for raw_dir in std::env::split_paths(&path_var) {
        if raw_dir.as_os_str().is_empty() || !raw_dir.is_absolute() {
            continue;
        }
        let Ok(canon_dir) = fs::canonicalize(&raw_dir) else {
            continue;
        };
        if let Some(ref repo) = canonical_repo {
            if canon_dir.starts_with(repo) {
                continue;
            }
        }
        let candidate = canon_dir.join(binary);
        let Ok(canon_bin) = fs::canonicalize(&candidate) else {
            continue;
        };
        if let Some(ref repo) = canonical_repo {
            if canon_bin.starts_with(repo) {
                continue;
            }
        }
        let Ok(meta) = fs::metadata(&canon_bin) else {
            continue;
        };
        if !meta.is_file() || !is_executable_meta(&meta) {
            continue;
        }
        let mtime_secs = meta
            .modified()
            .ok()
            .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
            .map(|d| d.as_secs())
            .unwrap_or(0);
        return Some(HostToolIdentity {
            path: canon_bin.to_string_lossy().into_owned(),
            size: meta.len(),
            mtime_secs,
        });
    }
    None
}

#[cfg(unix)]
fn is_executable_meta(meta: &fs::Metadata) -> bool {
    use std::os::unix::fs::PermissionsExt;
    (meta.permissions().mode() & 0o111) != 0
}

#[cfg(not(unix))]
fn is_executable_meta(meta: &fs::Metadata) -> bool {
    meta.is_file()
}

/// Check read-only whether Ubuntu/AppArmor restricts unprivileged `bwrap` userns.
#[cfg(target_os = "linux")]
pub fn linux_bwrap_blocked_by_apparmor() -> bool {
    let restricted = fs::read_to_string("/proc/sys/kernel/apparmor_restrict_unprivileged_userns")
        .map(|s| s.trim() == "1")
        .unwrap_or(false);
    if !restricted {
        return false;
    }
    !Path::new("/etc/apparmor.d/bwrap").exists()
        && !Path::new("/etc/apparmor.d/usr.bin.bwrap").exists()
        && !Path::new("/etc/apparmor.d/bwrap-userns-restrict").exists()
}

#[cfg(not(target_os = "linux"))]
pub fn linux_bwrap_blocked_by_apparmor() -> bool {
    false
}

/// Tools guaranteed built-in to PDD's primary digest-pinned `python:3.12-slim` locked-docker runner.
const LOCKED_DOCKER_BUILTIN_TOOLS: &[&str] = &[
    "sh",
    "dash",
    "bash",
    "python3",
    "python",
    "pip",
    "pip3",
    "true",
    "false",
    "test",
    "[",
    "cat",
    "ls",
    "cp",
    "mv",
    "rm",
    "mkdir",
    "rmdir",
    "head",
    "tail",
    "grep",
    "egrep",
    "fgrep",
    "sed",
    "awk",
    "find",
    "sort",
    "uniq",
    "wc",
    "cut",
    "tr",
    "diff",
    "printf",
    "echo",
    "sleep",
    "date",
    "uname",
    "id",
    "chmod",
    "touch",
    "mktemp",
    "basename",
    "dirname",
    "realpath",
    "readlink",
    "tar",
    "gzip",
    "gunzip",
    "base64",
    "sha256sum",
    "md5sum",
    "tee",
    "ln",
    "pwd",
    "which",
    "cmp",
    "comm",
    "join",
    "paste",
    "od",
    "expr",
    "seq",
    "stat",
];

/// Shared libraries verified present inside PDD's digest-pinned `python:3.12-slim` runner.
#[cfg(any(target_os = "linux", test))]
const LOCKED_DOCKER_PYTHON_SLIM_LIBS: &[&str] = &[
    "libc.so.6",
    "libm.so.6",
    "libpthread.so.0",
    "libdl.so.2",
    "librt.so.1",
    "libz.so.1",
    "libpcre2-8.so.0",
    "libzstd.so.1",
    "libgcc_s.so.1",
    "libcrypto.so.3",
    "libssl.so.3",
    "libffi.so.8",
    "libsqlite3.so.0",
    "libbz2.so.1.0",
    "libbz2.so.1",
    "liblzma.so.5",
    "liblz4.so.1",
    "libtinfo.so.6",
    "libreadline.so.8",
    "libncursesw.so.6",
    "libgmp.so.10",
    "libcrypt.so.1",
    "libresolv.so.2",
    "libutil.so.1",
    "libuuid.so.1",
    "libacl.so.1",
    "libattr.so.1",
    "libcap.so.2",
    "libseccomp.so.2",
    "libxxhash.so.0",
    "libbsd.so.0",
    "libmd.so.0",
    "libnettle.so.8",
    "libhogweed.so.6",
    "libgdbm.so.6",
    "linux-vdso.so.1",
];

/// Minimal shared libraries guaranteed inside PDD's digest-pinned `node:22-bookworm-slim` runner.
#[cfg(any(target_os = "linux", test))]
const LOCKED_DOCKER_NODE_SLIM_LIBS: &[&str] = &[
    "libc.so.6",
    "libm.so.6",
    "libpthread.so.0",
    "libdl.so.2",
    "librt.so.1",
    "libz.so.1",
    "libgcc_s.so.1",
    "libstdc++.so.6",
    "linux-vdso.so.1",
];

/// Privileged or escape binaries that PDD never bind-mounts into `locked-docker`.
pub fn is_forbidden_locked_docker_tool_binary(binary: &str) -> bool {
    matches!(
        binary.to_ascii_lowercase().as_str(),
        "docker"
            | "podman"
            | "sudo"
            | "su"
            | "doas"
            | "pkexec"
            | "mount"
            | "umount"
            | "chroot"
            | "nsenter"
            | "ssh"
            | "scp"
            | "sftp"
            | "gpg"
            | "gpg2"
            | "security"
            | "osascript"
            | "launchctl"
            | "open"
    )
}

/// Parsed ELF64 dynamic library and GLIBC symbol version requirements.
#[derive(Debug, Clone, Default)]
pub struct Elf64Requirements {
    pub needed_libs: Vec<String>,
    pub max_glibc_version: Option<(u32, u32)>,
}

fn parse_glibc_version_tag(tag: &str) -> Option<(u32, u32)> {
    let rest = tag.strip_prefix("GLIBC_")?;
    let mut parts = rest.split('.');
    let major: u32 = parts.next()?.parse().ok()?;
    let minor: u32 = parts.next()?.parse().ok()?;
    Some((major, minor))
}

fn read_cstr(buf: &[u8], start: usize) -> Option<&str> {
    if start >= buf.len() {
        return None;
    }
    let end = buf[start..]
        .iter()
        .position(|&b| b == 0)
        .map(|p| start + p)
        .unwrap_or(buf.len());
    std::str::from_utf8(&buf[start..end]).ok()
}

/// Strictly read-only ELF64 `DT_NEEDED` + `SHT_GNU_verneed` parser (zero subprocesses, bounded reads).
/// Returns `Some(Elf64Requirements)` for a valid 64-bit little-endian ELF executable, or `None`
/// for scripts/non-ELF/corrupt files.
pub fn read_elf64_requirements(path: &Path) -> Option<Elf64Requirements> {
    use std::io::{Read, Seek, SeekFrom};

    let mut file = fs::File::open(path).ok()?;
    let mut ehdr = [0u8; 64];
    file.read_exact(&mut ehdr).ok()?;
    if &ehdr[0..4] != b"\x7fELF" || ehdr[4] != 2 || ehdr[5] != 1 {
        return None;
    }
    let e_shoff = u64::from_le_bytes(ehdr[40..48].try_into().ok()?);
    let e_shentsize = u16::from_le_bytes(ehdr[58..60].try_into().ok()?) as usize;
    let e_shnum = u16::from_le_bytes(ehdr[60..62].try_into().ok()?) as usize;
    if e_shoff == 0 || e_shentsize < 64 || e_shnum == 0 || e_shnum > 4096 {
        return None;
    }
    let sh_total = e_shnum.checked_mul(e_shentsize)?;
    if sh_total > 2 * 1024 * 1024 {
        return None;
    }
    file.seek(SeekFrom::Start(e_shoff)).ok()?;
    let mut sh_buf = vec![0u8; sh_total];
    file.read_exact(&mut sh_buf).ok()?;

    let mut dyn_section: Option<(u64, u64, usize)> = None;
    let mut verneed_section: Option<(u64, u64, usize, u32)> = None;
    for i in 0..e_shnum {
        let off = i * e_shentsize;
        let sh_type = u32::from_le_bytes(sh_buf[off + 4..off + 8].try_into().ok()?);
        let sh_offset = u64::from_le_bytes(sh_buf[off + 24..off + 32].try_into().ok()?);
        let sh_size = u64::from_le_bytes(sh_buf[off + 32..off + 40].try_into().ok()?);
        let sh_link = u32::from_le_bytes(sh_buf[off + 40..off + 44].try_into().ok()?) as usize;
        let sh_info = u32::from_le_bytes(sh_buf[off + 44..off + 48].try_into().ok()?);
        if sh_type == 6 && dyn_section.is_none() {
            // SHT_DYNAMIC
            dyn_section = Some((sh_offset, sh_size, sh_link));
        } else if sh_type == 0x6fff_fffe && verneed_section.is_none() {
            // SHT_GNU_verneed
            verneed_section = Some((sh_offset, sh_size, sh_link, sh_info));
        }
    }
    // No SHT_DYNAMIC => statically linked ELF binary (zero external shared libraries needed).
    let Some((dyn_off, dyn_size, strtab_idx)) = dyn_section else {
        return Some(Elf64Requirements::default());
    };
    if strtab_idx >= e_shnum || dyn_size > 1_048_576 {
        return None;
    }
    let str_hdr = strtab_idx * e_shentsize;
    let str_off = u64::from_le_bytes(sh_buf[str_hdr + 24..str_hdr + 32].try_into().ok()?);
    let str_size = u64::from_le_bytes(sh_buf[str_hdr + 32..str_hdr + 40].try_into().ok()?);
    if str_size == 0 || str_size > 4_194_304 {
        return None;
    }
    let mut dyn_buf = vec![0u8; dyn_size as usize];
    file.seek(SeekFrom::Start(dyn_off)).ok()?;
    file.read_exact(&mut dyn_buf).ok()?;

    let mut str_buf = vec![0u8; str_size as usize];
    file.seek(SeekFrom::Start(str_off)).ok()?;
    file.read_exact(&mut str_buf).ok()?;

    let mut needed = Vec::new();
    for chunk in dyn_buf.as_chunks::<16>().0 {
        let d_tag = i64::from_le_bytes(chunk[0..8].try_into().ok()?);
        let d_val = u64::from_le_bytes(chunk[8..16].try_into().ok()?);
        if d_tag == 0 {
            break;
        }
        if d_tag == 1 {
            // DT_NEEDED
            let name = read_cstr(&str_buf, d_val as usize)?.to_string();
            needed.push(name);
        }
    }

    let mut max_glibc: Option<(u32, u32)> = None;
    if let Some((vn_off, vn_size, vn_str_idx, vn_num)) = verneed_section {
        if vn_str_idx >= e_shnum || vn_size > 1_048_576 {
            return None;
        }
        let vn_str_buf = if vn_str_idx == strtab_idx {
            str_buf
        } else {
            let hdr = vn_str_idx * e_shentsize;
            let off = u64::from_le_bytes(sh_buf[hdr + 24..hdr + 32].try_into().ok()?);
            let sz = u64::from_le_bytes(sh_buf[hdr + 32..hdr + 40].try_into().ok()?);
            if sz == 0 || sz > 4_194_304 {
                return None;
            }
            let mut buf = vec![0u8; sz as usize];
            file.seek(SeekFrom::Start(off)).ok()?;
            file.read_exact(&mut buf).ok()?;
            buf
        };
        let mut vn_buf = vec![0u8; vn_size as usize];
        file.seek(SeekFrom::Start(vn_off)).ok()?;
        file.read_exact(&mut vn_buf).ok()?;

        let mut cur = 0usize;
        for _ in 0..vn_num.min(512) {
            if cur + 16 > vn_buf.len() {
                return None;
            }
            let vn_cnt = u16::from_le_bytes(vn_buf[cur + 2..cur + 4].try_into().ok()?) as usize;
            let vn_aux = u32::from_le_bytes(vn_buf[cur + 8..cur + 12].try_into().ok()?) as usize;
            let vn_next = u32::from_le_bytes(vn_buf[cur + 12..cur + 16].try_into().ok()?) as usize;
            let mut aux_cur = cur.checked_add(vn_aux)?;
            for _ in 0..vn_cnt.min(1024) {
                if aux_cur + 16 > vn_buf.len() {
                    return None;
                }
                let vna_name =
                    u32::from_le_bytes(vn_buf[aux_cur + 8..aux_cur + 12].try_into().ok()?) as usize;
                let vna_next =
                    u32::from_le_bytes(vn_buf[aux_cur + 12..aux_cur + 16].try_into().ok()?)
                        as usize;
                if let Some(tag) = read_cstr(&vn_str_buf, vna_name) {
                    if let Some(ver) = parse_glibc_version_tag(tag) {
                        max_glibc = Some(match max_glibc {
                            Some(prev) if prev >= ver => prev,
                            _ => ver,
                        });
                    }
                }
                if vna_next == 0 {
                    break;
                }
                aux_cur = aux_cur.checked_add(vna_next)?;
            }
            if vn_next == 0 {
                break;
            }
            cur = cur.checked_add(vn_next)?;
        }
    }

    Some(Elf64Requirements {
        needed_libs: needed,
        max_glibc_version: max_glibc,
    })
}

/// Check strictly read-only whether a declared host tool binary can execute inside PDD's
/// pinned `locked-docker` fallback container (`python:3.12-slim` / `node:22-bookworm-slim`).
/// Returns true if `binary` is guaranteed built-in to PDD's pinned `locked-docker` runner image
/// (and therefore must NEVER be shadowed by bind-mounting a host executable).
pub fn is_locked_docker_builtin_tool(binary: &str, runner_image_ref: Option<&str>) -> bool {
    if LOCKED_DOCKER_BUILTIN_TOOLS.contains(&binary) {
        return true;
    }
    runner_image_ref.is_some_and(|r| r.starts_with("node@"))
        && matches!(binary, "node" | "npm" | "npx")
}

#[cfg(any(target_os = "linux", test))]
fn locked_docker_max_glibc(runner_image_ref: Option<&str>) -> (u32, u32) {
    if runner_image_ref.is_some_and(|r| r.starts_with("node@")) {
        // node:22-bookworm-slim (Debian 12 bookworm, glibc 2.36)
        (2, 36)
    } else {
        // python:3.12-slim (Debian 13 trixie, glibc 2.41)
        (2, 41)
    }
}

/// Mirror `sandbox::docker::validate_safe_container_ro_tool_file` path restrictions so
/// `pdd doctor` never promises `Use installed <id>.` for a `$HOME` or sensitive-prefix tool
/// that `locked-docker` refuses to bind-mount.
fn is_safe_locked_docker_tool_host_path(host_path: &Path, env: &BTreeMap<String, String>) -> bool {
    let Ok(canon) = fs::canonicalize(host_path) else {
        return false;
    };
    let s = canon.to_string_lossy();
    if s.contains(',') || s.contains('\n') || s.contains('\r') {
        return false;
    }
    for prefix in [
        "/etc",
        "/var",
        "/proc",
        "/sys",
        "/dev",
        "/run",
        "/home",
        "/root",
        "/Users",
        "/private/etc",
        "/private/var",
    ] {
        if canon == Path::new(prefix) || canon.starts_with(prefix) {
            return false;
        }
    }
    let home = env
        .get("HOME")
        .or_else(|| env.get("USERPROFILE"))
        .map(PathBuf::from)
        .or_else(dirs::home_dir);
    if let Some(h) = home {
        let h_canon = fs::canonicalize(&h).unwrap_or(h);
        if canon == h_canon || canon.starts_with(&h_canon) {
            return false;
        }
    }
    true
}

pub fn is_tool_usable_in_locked_docker(
    binary: &str,
    host_path: &Path,
    runner_image_ref: Option<&str>,
) -> bool {
    if LOCKED_DOCKER_BUILTIN_TOOLS.contains(&binary) {
        return true;
    }
    if runner_image_ref.is_some_and(|r| r.starts_with("node@"))
        && matches!(binary, "node" | "npm" | "npx")
    {
        return true;
    }
    if is_forbidden_locked_docker_tool_binary(binary) {
        return false;
    }
    #[cfg(target_os = "linux")]
    {
        let Some(reqs) = read_elf64_requirements(host_path) else {
            return false;
        };
        let max_supported = locked_docker_max_glibc(runner_image_ref);
        if let Some(req_glibc) = reqs.max_glibc_version {
            if req_glibc > max_supported {
                return false;
            }
        }
        let allowed_libs = if runner_image_ref.is_some_and(|r| r.starts_with("node@")) {
            LOCKED_DOCKER_NODE_SLIM_LIBS
        } else {
            LOCKED_DOCKER_PYTHON_SLIM_LIBS
        };
        reqs.needed_libs.iter().all(|lib| {
            allowed_libs.contains(&lib.as_str())
                || lib.starts_with("ld-linux-")
                || lib.starts_with("linux-vdso")
        })
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = host_path;
        false
    }
}

/// Detect the preferred available OS sandbox backend name strictly read-only.
pub fn detect_sandbox_backend_readonly(
    repo_root: &Path,
    env: &BTreeMap<String, String>,
    timeout_ms: u64,
) -> Option<String> {
    #[cfg(any(test, debug_assertions))]
    if env
        .get("PDD_TEST_SANDBOX_UNAVAILABLE")
        .is_some_and(|v| v == "1")
    {
        return None;
    }

    #[cfg(target_os = "macos")]
    {
        if Path::new("/usr/bin/sandbox-exec").is_file() {
            return Some("seatbelt".to_string());
        }
    }

    #[cfg(target_os = "linux")]
    {
        if find_host_tool_outside_repo("bwrap", repo_root, env).is_some()
            && !linux_bwrap_blocked_by_apparmor()
        {
            return Some("bwrap".to_string());
        }
    }

    #[cfg(target_os = "windows")]
    {
        return Some("windows-appcontainer".to_string());
    }

    if is_docker_daemon_ready_readonly(repo_root, env, timeout_ms) {
        return Some("locked-docker".to_string());
    }
    None
}

/// Probe strictly read-only whether a real VM isolation runtime (`limactl`,
/// `tart`, `vfkit`, `firecracker`, or `qemu-system-*`) is installed outside the repo.
pub fn detect_vm_sandbox_backend_readonly(
    repo_root: &Path,
    env: &BTreeMap<String, String>,
) -> Option<String> {
    #[cfg(any(test, debug_assertions))]
    if env
        .get("PDD_TEST_VM_SANDBOX_UNAVAILABLE")
        .is_some_and(|v| v == "1")
    {
        return None;
    }
    for (bin, label) in [
        ("limactl", "vm-lima"),
        ("tart", "vm-tart"),
        ("vfkit", "vm-vfkit"),
        ("firecracker", "vm-firecracker"),
        ("qemu-system-aarch64", "vm-qemu"),
        ("qemu-system-x86_64", "vm-qemu"),
    ] {
        if find_host_tool_outside_repo(bin, repo_root, env).is_some() {
            return Some(label.to_string());
        }
    }
    None
}

/// Check read-only whether the host Docker daemon is reachable outside the repository.
pub fn is_docker_daemon_ready_readonly(
    repo_root: &Path,
    env: &BTreeMap<String, String>,
    timeout_ms: u64,
) -> bool {
    let Some(docker) = find_host_tool_outside_repo("docker", repo_root, env) else {
        return false;
    };
    let bound = timeout_ms.clamp(2_500, 5_000);
    let res = run_direct_command(
        docker.path(),
        &[
            "info".to_string(),
            "--format".to_string(),
            "{{.ServerVersion}}".to_string(),
        ],
        Path::new("/"),
        env,
        bound,
    );
    res.ok() && !res.stdout().trim().is_empty()
}

/// Check read-only whether Docker daemon is reachable and has a pinned fallback runner image.
pub fn find_docker_runner_image_readonly(
    repo_root: &Path,
    env: &BTreeMap<String, String>,
    timeout_ms: u64,
) -> Option<String> {
    let docker = find_host_tool_outside_repo("docker", repo_root, env)?;
    let bound = timeout_ms.clamp(200, 5_000);
    for pinned in LOCKED_SANDBOX_RUNNER_REFS {
        let res = run_direct_command(
            docker.path(),
            &[
                "image".to_string(),
                "inspect".to_string(),
                (*pinned).to_string(),
            ],
            Path::new("/"),
            env,
            bound,
        );
        if res.ok() {
            return Some((*pinned).to_string());
        }
    }
    None
}

fn check_catalog_image_ready_readonly(
    alias: &str,
    repo_root: &Path,
    env: &BTreeMap<String, String>,
    timeout_ms: u64,
) -> bool {
    let Some(entry) = lookup_catalog_image(alias) else {
        return false;
    };
    let Some(docker) = find_host_tool_outside_repo("docker", repo_root, env) else {
        return false;
    };
    let bound = timeout_ms.clamp(200, 5_000);
    for pinned in entry.accepted_refs() {
        let res = run_direct_command(
            docker.path(),
            &["image".to_string(), "inspect".to_string(), pinned],
            Path::new("/"),
            env,
            bound,
        );
        if res.ok() {
            return true;
        }
    }
    false
}

fn check_program_spawn_ready_readonly(repo_root: &Path, program: &str) -> bool {
    let Ok(canon_repo) = fs::canonicalize(repo_root) else {
        return false;
    };
    let candidate = canon_repo.join(program);
    let Ok(canon_prog) = fs::canonicalize(&candidate) else {
        return false;
    };
    canon_prog.starts_with(&canon_repo) && canon_prog.is_file()
}

/// Determine repository trust level (`Trusted` by default; `Untrusted` if marked by host policy).
pub fn detect_repo_trust(env: &BTreeMap<String, String>) -> RepoTrust {
    if env
        .get("PDD_LIVE_LOCAL_REPO_TRUST")
        .is_some_and(|v| v.eq_ignore_ascii_case("untrusted"))
    {
        RepoTrust::Untrusted
    } else {
        RepoTrust::Trusted
    }
}

/// Probe host readiness for every declared need, approval, `test-api` binding,
/// OS sandbox, and VM sandbox strictly read-only within `probe_timeout_ms`.
pub fn probe_host_readiness_readonly(
    repo_root: &Path,
    decl: &LiveLocalDeclarations,
    env: &BTreeMap<String, String>,
    probe_timeout_ms: u64,
) -> HostReadinessSnapshot {
    let repo_identity = canonical_repo_identity(repo_root);
    #[cfg(any(test, debug_assertions))]
    let repo_owner = env
        .get("PDD_LIVE_LOCAL_REPO_OWNER")
        .map(|s| s.trim().to_ascii_lowercase())
        .filter(|s| !s.is_empty())
        .or_else(|| detect_repo_owner(repo_root));
    #[cfg(not(any(test, debug_assertions)))]
    let repo_owner = detect_repo_owner(repo_root);

    let profile = load_owner_profile(env);
    let signed_policy = load_auto_approve_policy(env);
    let approved = is_repo_approved(&repo_identity, env) || profile.allows_repo(&repo_identity);
    let auto_approve = signed_policy.enabled || profile.auto_approve();
    let auto_approve_signed = signed_policy.enabled && signed_policy.server_signed;
    let owner_approved = repo_owner
        .as_deref()
        .is_some_and(|o| signed_policy.approves_owner(o));
    let trust = detect_repo_trust(env);

    let detected_backend = detect_sandbox_backend_readonly(repo_root, env, probe_timeout_ms);
    let bwrap_blocked_by_apparmor = linux_bwrap_blocked_by_apparmor();
    let locked_docker_active = detected_backend.as_deref() == Some("locked-docker");
    let locked_docker_image = if locked_docker_active {
        find_docker_runner_image_readonly(repo_root, env, probe_timeout_ms)
            .or_else(|| LOCKED_SANDBOX_RUNNER_REFS.first().map(|s| (*s).to_string()))
    } else {
        None
    };

    let mut tools_ready = BTreeMap::new();
    let mut tools_unavailable_in_fallback = BTreeMap::new();
    let mut tool_identities = BTreeMap::new();
    let mut spawns_ready = BTreeMap::new();
    let mut test_apis_connected = BTreeMap::new();

    for (id, spec) in decl.needs() {
        match spec {
            NeedSpec::Tool { binary } => {
                if let Some(ident) = find_host_tool_outside_repo(binary, repo_root, env) {
                    let tool_path = Path::new(ident.path());
                    let mount_path_ok =
                        is_locked_docker_builtin_tool(binary, locked_docker_image.as_deref())
                            || is_safe_locked_docker_tool_host_path(tool_path, env);
                    if locked_docker_active
                        && (!mount_path_ok
                            || !is_tool_usable_in_locked_docker(
                                binary,
                                tool_path,
                                locked_docker_image.as_deref(),
                            ))
                    {
                        tools_ready.insert(id.clone(), false);
                        tools_unavailable_in_fallback.insert(id.clone(), binary.clone());
                    } else {
                        tools_ready.insert(id.clone(), true);
                        tool_identities.insert(id.clone(), ident);
                    }
                } else {
                    tools_ready.insert(id.clone(), false);
                }
            }
            NeedSpec::Spawn(SpawnTarget::Image { alias }) => {
                let ready =
                    check_catalog_image_ready_readonly(alias, repo_root, env, probe_timeout_ms);
                spawns_ready.insert(id.clone(), ready);
            }
            NeedSpec::Spawn(SpawnTarget::Program { program, .. }) => {
                let ready = check_program_spawn_ready_readonly(repo_root, program);
                spawns_ready.insert(id.clone(), ready);
            }
            NeedSpec::TestApi { hosts, limits, .. } => {
                let connected = find_keychain_binding(&repo_identity, id, env).is_some_and(|b| {
                    b.server_signed
                        && b.repo == repo_identity
                        && load_keychain_secret(&b.token_id, env).is_some()
                        && hosts.iter().all(|h| b.hosts.contains(h))
                        && limits.max_calls_per_run <= b.approved_limits.max_calls_per_run
                        && limits.max_calls_per_24h <= b.approved_limits.max_calls_per_24h
                });
                test_apis_connected.insert(id.clone(), connected);
            }
            NeedSpec::Real { .. } | NeedSpec::Unknown { .. } => {}
        }
    }
    let sandbox_state = match detected_backend.as_deref() {
        None => SandboxChecklistState::Unavailable,
        Some(backend) => match read_sandbox_attestation(backend, env) {
            Some(att) if att.passed => SandboxChecklistState::Ready,
            Some(_) => SandboxChecklistState::SelfTestFailed,
            None => SandboxChecklistState::Unverified,
        },
    };

    let detected_vm_backend = detect_vm_sandbox_backend_readonly(repo_root, env);
    let vm_sandbox_state = match detected_vm_backend.as_deref() {
        None => SandboxChecklistState::Unavailable,
        Some(backend) => match read_sandbox_attestation(backend, env) {
            Some(att) if att.passed => SandboxChecklistState::Ready,
            Some(_) => SandboxChecklistState::SelfTestFailed,
            None => SandboxChecklistState::Unverified,
        },
    };

    HostReadinessSnapshot {
        repo_identity,
        repo_owner,
        approved,
        auto_approve,
        owner_approved,
        auto_approve_signed,
        trust,
        tools_ready,
        tools_unavailable_in_fallback,
        tool_identities,
        spawns_ready,
        test_apis_connected,
        sandbox_state,
        vm_sandbox_state,
        detected_backend,
        detected_vm_backend,
        bwrap_blocked_by_apparmor,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::tempdir;

    #[test]
    fn find_host_tool_never_accepts_repo_local_binary_or_symlink() {
        let dir = tempdir().unwrap();
        let repo = dir.path().join("repo");
        let bin_dir = repo.join("bin");
        fs::create_dir_all(&bin_dir).unwrap();
        let fake_tool = bin_dir.join("eviltool");
        fs::write(&fake_tool, "#!/bin/sh\necho pwned\n").unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&fake_tool, fs::Permissions::from_mode(0o755)).unwrap();
        }
        let mut env = BTreeMap::new();
        env.insert("PATH".to_string(), bin_dir.to_string_lossy().into_owned());
        assert!(find_host_tool_outside_repo("eviltool", &repo, &env).is_none());
    }

    #[test]
    fn approval_and_attestation_persist_outside_checkout() {
        let dir = tempdir().unwrap();
        let mut env = BTreeMap::new();
        env.insert(
            "PDD_STATE_DIR".to_string(),
            dir.path().to_string_lossy().into_owned(),
        );

        assert!(!is_repo_approved("/tmp/repo-a", &env));
        save_repo_approval("/tmp/repo-a", &env).unwrap();
        assert!(is_repo_approved("/tmp/repo-a", &env));

        assert!(read_sandbox_attestation("bwrap", &env).is_none());
        write_sandbox_attestation("bwrap", true, "all probes denied", &env).unwrap();
        let att = read_sandbox_attestation("bwrap", &env).unwrap();
        assert!(att.passed);
    }

    #[test]
    fn profile_flags_forbidden_unsafe_no_sandbox_setting() {
        let dir = tempdir().unwrap();
        let live_dir = dir.path().join("live-local");
        fs::create_dir_all(&live_dir).unwrap();
        fs::write(
            live_dir.join("profile.toml"),
            "auto_approve = true\nunsafe_no_sandbox = true\n",
        )
        .unwrap();
        let mut env = BTreeMap::new();
        env.insert(
            "PDD_STATE_DIR".to_string(),
            dir.path().to_string_lossy().into_owned(),
        );
        let profile = load_owner_profile(&env);
        assert!(profile.auto_approve());
        assert!(profile.has_forbidden_unsafe_setting());
    }

    #[test]
    fn elf64_verneed_checks_glibc_version_against_pinned_locked_docker_image() {
        assert_eq!(parse_glibc_version_tag("GLIBC_2.38"), Some((2, 38)));
        assert_eq!(parse_glibc_version_tag("GLIBC_2.41"), Some((2, 41)));
        assert_eq!(parse_glibc_version_tag("GLIBCXX_3.4"), None);
        assert_eq!(
            locked_docker_max_glibc(Some(
                "python@sha256:5b5fe805d367f8f5a359ded6ab2652b7f9a206453ee6ee789c0045ba6ec15016"
            )),
            (2, 41)
        );
        assert_eq!(
            locked_docker_max_glibc(Some(
                "node@sha256:48e4b67d85f87bd551df43704e24d252f56cc5f8e9718841aace50f19948f0f9"
            )),
            (2, 36)
        );
        #[cfg(target_os = "linux")]
        if Path::new("/usr/bin/git").is_file() {
            let reqs = read_elf64_requirements(Path::new("/usr/bin/git"))
                .expect("linux /usr/bin/git must parse as ELF64");
            assert!(
                reqs.needed_libs.iter().any(|l| l == "libc.so.6"),
                "needed={:?}",
                reqs.needed_libs
            );
            assert!(
                reqs.max_glibc_version.is_some(),
                "SHT_GNU_verneed must extract max GLIBC version for /usr/bin/git"
            );
            // If host git needs > GLIBC 2.36 (e.g. Ubuntu 24.04 GLIBC_2.38), it MUST be rejected
            // for bookworm node image (glibc 2.36) while accepted for trixie python image (glibc 2.41)!
            if reqs.max_glibc_version > Some((2, 36)) {
                assert!(!is_tool_usable_in_locked_docker(
                    "git",
                    Path::new("/usr/bin/git"),
                    Some("node@sha256:48e4b67d85f87bd551df43704e24d252f56cc5f8e9718841aace50f19948f0f9"),
                ));
            }
            if reqs.max_glibc_version <= Some((2, 41)) {
                assert!(is_tool_usable_in_locked_docker(
                    "git",
                    Path::new("/usr/bin/git"),
                    Some("python@sha256:5b5fe805d367f8f5a359ded6ab2652b7f9a206453ee6ee789c0045ba6ec15016"),
                ));
            }
        }
    }

    #[test]
    fn docker_daemon_ready_check_fails_closed_when_daemon_unreachable() {
        let dir = tempdir().unwrap();
        let mut env = BTreeMap::new();
        if let Ok(path) = std::env::var("PATH") {
            env.insert("PATH".to_string(), path);
        }
        env.insert(
            "DOCKER_HOST".to_string(),
            "unix:///nonexistent/pdd-unreachable-docker.sock".to_string(),
        );
        assert!(!is_docker_daemon_ready_readonly(dir.path(), &env, 1_000));
        assert!(find_docker_runner_image_readonly(dir.path(), &env, 1_000).is_none());
    }
}

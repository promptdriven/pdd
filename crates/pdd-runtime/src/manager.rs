// Prompt: prompts/cli/runtime-seam.prompt.md

//! Managed `@promptdriven/runtime-client` version resolver and atomic auto-updater.
//!
//! Resolution order:
//! 1. `PDD_RUNTIME_CLIENT_PATH` explicit override (fail-closed if set and invalid).
//! 2. Higher SemVer between `~/.pdd/runtime-client/current` (managed) and the
//!    bundled `@promptdriven/runtime-client` shipped alongside `@promptdriven/pdd`.
//! 3. First-run atomic install of `@promptdriven/runtime-client@>=2.2.0 <3.0.0` into
//!    `~/.pdd/runtime-client/` when neither managed nor bundled copy exists.
//!
//! Update triggers:
//! - Explicit `pdd update` (`refresh_managed_runtime_client`)
//! - Server-hinted non-blocking detached background refresh when the server advertises
//!   a strictly higher SemVer via `x-pdd-latest-runtime-client` or `latest_runtime_client`
//! - First-run install when missing
//!
//! - Detached daily npm check for cached hosted clients. Offline failures fail open.

use pdd_infra::fs_safe::{open_options_mode, open_options_nofollow};
use pdd_infra::subprocess::{lookup_path_env, run_prepared_command};
use serde::{Deserialize, Serialize};
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::fs::{self, OpenOptions};
use std::io::Write;
#[cfg(windows)]
use std::os::windows::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, SystemTime, UNIX_EPOCH};
use uuid::Uuid;

pub const RUNTIME_CLIENT_PACKAGE_NAME: &str = "@promptdriven/runtime-client";
pub const RUNTIME_CLIENT_MAX_MAJOR_EXCLUSIVE: u64 = 3;
pub const RUNTIME_CLIENT_MIN_VERSION: &str = "2.2.0";
pub const RUNTIME_CLIENT_LATEST_SPEC: &str = "@promptdriven/runtime-client@>=2.2.0 <3.0.0";
pub const RUNTIME_CLIENT_PATH_ENV: &str = "PDD_RUNTIME_CLIENT_PATH";
pub const RUNTIME_CLIENT_HOME_ENV: &str = "PDD_RUNTIME_CLIENT_HOME";
pub const RUNTIME_CLIENT_HINT_VERSION_ENV: &str = "PDD_RUNTIME_CLIENT_HINT_VERSION";
pub const RUNTIME_CLIENT_NO_INSTALL_ENV: &str = "PDD_RUNTIME_CLIENT_NO_INSTALL";
pub const RUNTIME_CLIENT_NO_BG_REFRESH_ENV: &str = "PDD_RUNTIME_CLIENT_NO_BG_REFRESH";
pub const RESOLVED_RUNTIME_CLIENT_DIR_ENV: &str = "PDD_RESOLVED_RUNTIME_CLIENT_DIR";
pub const RESOLVED_RUNTIME_CLIENT_SOURCE_ENV: &str = "PDD_RESOLVED_RUNTIME_CLIENT_SOURCE";

#[cfg(windows)]
const CREATE_NO_WINDOW: u32 = 0x08000000;
const EXE_ANCESTOR_LEVELS: usize = 8;
const LOCK_STALE_SECS: u64 = 600;
const NPM_INSTALL_TIMEOUT: Duration = Duration::from_secs(120);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SemVer {
    pub major: u64,
    pub minor: u64,
    pub patch: u64,
    pub prerelease: Vec<String>,
    pub raw: String,
}

/// Parse a SemVer string (`X.Y.Z`, optional leading `v`, optional `-prerelease`, optional `+build`).
pub fn parse_semver(raw: &str) -> Option<SemVer> {
    let trimmed = raw.trim();
    let no_v = trimmed
        .strip_prefix('v')
        .or_else(|| trimmed.strip_prefix('V'))
        .unwrap_or(trimmed);
    if no_v.is_empty() {
        return None;
    }
    let without_build = no_v.split('+').next()?;
    let (core, pre) = match without_build.split_once('-') {
        Some((c, p)) => {
            if p.is_empty() {
                return None;
            }
            (c, Some(p))
        }
        None => (without_build, None),
    };
    let mut parts = core.split('.');
    let parse_num = |part: Option<&str>| -> Option<u64> {
        let s = part?;
        if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        s.parse::<u64>().ok()
    };
    let major = parse_num(parts.next())?;
    let minor = parse_num(parts.next())?;
    let patch = parse_num(parts.next())?;
    if parts.next().is_some() {
        return None;
    }
    let prerelease = match pre {
        Some(p) => {
            let idents: Vec<String> = p.split('.').map(String::from).collect();
            if idents
                .iter()
                .any(|s| s.is_empty() || !s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-'))
            {
                return None;
            }
            idents
        }
        None => Vec::new(),
    };
    Some(SemVer {
        major,
        minor,
        patch,
        prerelease,
        raw: no_v.to_string(),
    })
}

impl Ord for SemVer {
    fn cmp(&self, other: &Self) -> Ordering {
        (self.major, self.minor, self.patch)
            .cmp(&(other.major, other.minor, other.patch))
            .then_with(
                || match (self.prerelease.is_empty(), other.prerelease.is_empty()) {
                    (true, true) => Ordering::Equal,
                    (true, false) => Ordering::Greater,
                    (false, true) => Ordering::Less,
                    (false, false) => {
                        let len = self.prerelease.len().max(other.prerelease.len());
                        for i in 0..len {
                            let a = self.prerelease.get(i);
                            let b = other.prerelease.get(i);
                            match (a, b) {
                                (None, Some(_)) => return Ordering::Less,
                                (Some(_), None) => return Ordering::Greater,
                                (Some(ai), Some(bi)) if ai == bi => continue,
                                (Some(ai), Some(bi)) => {
                                    let a_num = ai.parse::<u64>().ok();
                                    let b_num = bi.parse::<u64>().ok();
                                    return match (a_num, b_num) {
                                        (Some(an), Some(bn)) => an.cmp(&bn),
                                        (Some(_), None) => Ordering::Less,
                                        (None, Some(_)) => Ordering::Greater,
                                        (None, None) => ai.cmp(bi),
                                    };
                                }
                                (None, None) => break,
                            }
                        }
                        Ordering::Equal
                    }
                },
            )
    }
}

impl PartialOrd for SemVer {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

pub fn compare_semver(a: &str, b: &str) -> Ordering {
    match (parse_semver(a), parse_semver(b)) {
        (Some(va), Some(vb)) => va.cmp(&vb),
        (Some(_), None) => Ordering::Greater,
        (None, Some(_)) => Ordering::Less,
        (None, None) => Ordering::Equal,
    }
}

pub fn is_within_semver_ceiling(version: &str) -> bool {
    parse_semver(version).is_some_and(|v| v.major < RUNTIME_CLIENT_MAX_MAJOR_EXCLUSIVE)
}

fn valid_hint_version(version: &str) -> bool {
    static VERSION: std::sync::LazyLock<regex::Regex> = std::sync::LazyLock::new(|| {
        regex::Regex::new(concat!(
            r"^(?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)",
            r"(?:-(?:0|[1-9][0-9]*|[0-9]*[A-Za-z-][0-9A-Za-z-]*)",
            r"(?:\.(?:0|[1-9][0-9]*|[0-9]*[A-Za-z-][0-9A-Za-z-]*))*)?",
            r"(?:\+[0-9A-Za-z-]+(?:\.[0-9A-Za-z-]+)*)?$",
        ))
        .unwrap()
    });
    VERSION.is_match(version)
}

pub fn resolve_refresh_spec(env: &BTreeMap<String, String>, spec_override: Option<&str>) -> String {
    if let Some(explicit) = spec_override.map(str::trim).filter(|s| !s.is_empty()) {
        return explicit.to_string();
    }
    if let Some(hint) = env
        .get(RUNTIME_CLIENT_HINT_VERSION_ENV)
        .map(String::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        if let Some(parsed) = parse_semver(hint) {
            if valid_hint_version(&parsed.raw)
                && parsed.major < RUNTIME_CLIENT_MAX_MAJOR_EXCLUSIVE
                && compare_semver(&parsed.raw, RUNTIME_CLIENT_MIN_VERSION) != Ordering::Less
            {
                return format!("{RUNTIME_CLIENT_PACKAGE_NAME}@{}", parsed.raw);
            }
        }
    }
    RUNTIME_CLIENT_LATEST_SPEC.to_string()
}

fn exact_refresh_version(spec: &str) -> Option<&str> {
    let version = spec
        .strip_prefix(RUNTIME_CLIENT_PACKAGE_NAME)?
        .strip_prefix('@')?;
    parse_semver(version)?;
    Some(version)
}

pub fn is_higher_semver(candidate: &str, active: &str) -> bool {
    let Some(c) = parse_semver(candidate) else {
        return false;
    };
    let Some(a) = parse_semver(active) else {
        return true;
    };
    c > a
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RuntimeClientSource {
    Env,
    Managed,
    Vendor,
    Bundled,
}

impl RuntimeClientSource {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Env => "env",
            Self::Managed => "managed",
            Self::Vendor => "vendor",
            Self::Bundled => "package",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedRuntimeClient {
    pub dir: PathBuf,
    pub version: String,
    pub source: RuntimeClientSource,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RuntimeClientError {
    OverrideInvalid(PathBuf),
    NotFound(String),
}

impl RuntimeClientError {
    pub fn message(&self) -> String {
        match self {
            Self::OverrideInvalid(path) => format!(
                "PDD_RUNTIME_CLIENT_PATH \"{}\" is not a valid @promptdriven/runtime-client package (missing package.json or src/index.mjs).",
                path.display()
            ),
            Self::NotFound(detail) => detail.clone(),
        }
    }
}

pub struct ResolveOptions<'a> {
    pub env: &'a BTreeMap<String, String>,
    pub cwd: &'a Path,
    pub package_root: Option<&'a Path>,
    pub current_exe: Option<&'a Path>,
    pub allow_first_run_install: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RefreshOutcome {
    Updated {
        version: String,
        dir: PathBuf,
    },
    SkippedLockBusy {
        active: Option<ResolvedRuntimeClient>,
    },
    Failed {
        reason: String,
        active: Option<ResolvedRuntimeClient>,
    },
}

pub fn managed_runtime_client_base(env: &BTreeMap<String, String>) -> Option<PathBuf> {
    if let Some(override_dir) = env
        .get(RUNTIME_CLIENT_HOME_ENV)
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        return Some(PathBuf::from(override_dir));
    }
    let home = env
        .get("HOME")
        .or_else(|| env.get("USERPROFILE"))
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .or_else(dirs::home_dir)?;
    Some(home.join(".pdd").join("runtime-client"))
}

/// Validate a candidate `@promptdriven/runtime-client` directory:
/// requires `package.json` with exact name & valid SemVer plus `src/index.mjs` and `src/runtime/index.mjs`.
pub fn validate_runtime_client_dir(dir: &Path) -> Option<(PathBuf, String)> {
    let pkg_path = dir.join("package.json");
    let index_path = dir.join("src").join("index.mjs");
    let runtime_index = dir.join("src").join("runtime").join("index.mjs");
    if !pkg_path.is_file() || !index_path.is_file() || !runtime_index.is_file() {
        return None;
    }
    let raw = fs::read_to_string(&pkg_path).ok()?;
    let val: serde_json::Value = serde_json::from_str(&raw).ok()?;
    if val.get("name").and_then(|v| v.as_str()) != Some(RUNTIME_CLIENT_PACKAGE_NAME) {
        return None;
    }
    let version = val.get("version").and_then(|v| v.as_str())?;
    let parsed = parse_semver(version)?;
    let canon = fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf());
    Some((canon, parsed.raw))
}

pub fn find_managed_runtime_client(
    env: &BTreeMap<String, String>,
) -> Option<ResolvedRuntimeClient> {
    let base = managed_runtime_client_base(env)?;
    let candidates = [
        base.join("current")
            .join("node_modules")
            .join("@promptdriven")
            .join("runtime-client"),
        base.join("current"),
    ];
    for cand in candidates {
        if let Some((dir, version)) = validate_runtime_client_dir(&cand) {
            if !is_within_semver_ceiling(&version) {
                continue;
            }
            return Some(ResolvedRuntimeClient {
                dir,
                version,
                source: RuntimeClientSource::Managed,
            });
        }
    }
    None
}

pub fn find_bundled_runtime_client(
    env: &BTreeMap<String, String>,
    package_root: Option<&Path>,
    current_exe: Option<&Path>,
) -> Option<ResolvedRuntimeClient> {
    let mut roots: Vec<PathBuf> = Vec::new();
    if let Some(root) = package_root {
        roots.push(root.to_path_buf());
    }
    if let Some(env_root) = env
        .get("PDD_PACKAGE_ROOT")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        roots.push(PathBuf::from(env_root));
    }
    if let Some(exe) = current_exe {
        let canon = fs::canonicalize(exe).unwrap_or_else(|_| exe.to_path_buf());
        for dir in canon.ancestors().skip(1).take(EXE_ANCESTOR_LEVELS) {
            roots.push(dir.to_path_buf());
        }
    }

    for root in &roots {
        let vendor = root
            .join("runtime-jit")
            .join("vendor")
            .join("runtime-client");
        if let Some((dir, version)) = validate_runtime_client_dir(&vendor) {
            return Some(ResolvedRuntimeClient {
                dir,
                version,
                source: RuntimeClientSource::Vendor,
            });
        }
        let nm = root
            .join("node_modules")
            .join("@promptdriven")
            .join("runtime-client");
        if let Some((dir, version)) = validate_runtime_client_dir(&nm) {
            return Some(ResolvedRuntimeClient {
                dir,
                version,
                source: RuntimeClientSource::Bundled,
            });
        }
    }
    None
}

/// Resolve the active `@promptdriven/runtime-client` installation according to the contract:
/// 1. `PDD_RUNTIME_CLIENT_PATH` (fail-closed if set and invalid)
/// 2. Higher SemVer between `~/.pdd/runtime-client/current` and bundled copy
/// 3. First-run atomic install into `~/.pdd/runtime-client/` if missing & allowed
pub fn resolve_runtime_client(
    opts: &ResolveOptions<'_>,
) -> Result<ResolvedRuntimeClient, RuntimeClientError> {
    if let Some(raw) = opts
        .env
        .get(RUNTIME_CLIENT_PATH_ENV)
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        let p = PathBuf::from(raw);
        let full = if p.is_absolute() { p } else { opts.cwd.join(p) };
        return match validate_runtime_client_dir(&full) {
            Some((dir, version)) => Ok(ResolvedRuntimeClient {
                dir,
                version,
                source: RuntimeClientSource::Env,
            }),
            None => Err(RuntimeClientError::OverrideInvalid(full)),
        };
    }

    let no_install = install_disabled(opts.env);
    if let Some(cached) = current_active(opts.env, opts.package_root, opts.current_exe) {
        if opts.allow_first_run_install && !no_install {
            if let Some(exe) = opts.current_exe {
                schedule_npm_check(opts.env, exe);
            }
        }
        return Ok(cached);
    }
    if opts.allow_first_run_install && !no_install {
        match refresh_managed_runtime_client(opts.env, opts.package_root, opts.current_exe, None) {
            RefreshOutcome::Updated { version, dir } => {
                return Ok(ResolvedRuntimeClient {
                    dir,
                    version,
                    source: RuntimeClientSource::Managed,
                });
            }
            RefreshOutcome::SkippedLockBusy { .. } => {
                // Another process/thread is running the first-run install;
                // wait briefly for the atomic swap into `current/`.
                let deadline = std::time::Instant::now() + Duration::from_secs(30);
                while std::time::Instant::now() < deadline {
                    if let Some(m) = find_managed_runtime_client(opts.env) {
                        return Ok(m);
                    }
                    std::thread::sleep(Duration::from_millis(150));
                }
            }
            RefreshOutcome::Failed { .. } => {}
        }
    }
    Err(RuntimeClientError::NotFound(
        "The @promptdriven/runtime-client package is not installed. Run `pdd update`, install `@promptdriven/pdd` from npm, or set PDD_RUNTIME_CLIENT_PATH.".to_string(),
    ))
}

#[derive(Serialize, Deserialize)]
struct LockMeta {
    pid: u32,
    at_secs: u64,
}

fn now_secs() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0)
}

fn is_pid_alive(pid: u32) -> bool {
    if pid == 0 {
        return false;
    }
    #[cfg(unix)]
    {
        let rc = unsafe { libc::kill(pid as libc::pid_t, 0) };
        if rc == 0 {
            return true;
        }
        std::io::Error::last_os_error().raw_os_error() == Some(libc::EPERM)
    }
    #[cfg(not(unix))]
    {
        true
    }
}

struct LockGuard {
    path: PathBuf,
}

impl Drop for LockGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}

enum RefreshLockResult {
    Acquired(LockGuard),
    Busy,
    Unwritable(String),
}

fn acquire_refresh_lock(base_dir: &Path) -> RefreshLockResult {
    if let Err(err) = fs::create_dir_all(base_dir) {
        return RefreshLockResult::Unwritable(format!(
            "Cannot write managed runtime-client directory \"{}\" ({err}). Set PDD_RUNTIME_CLIENT_HOME or PDD_RUNTIME_CLIENT_PATH to a writable directory.",
            base_dir.display()
        ));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let _ = fs::set_permissions(base_dir, fs::Permissions::from_mode(0o700));
    }
    let lock_path = base_dir.join("refresh.lock");
    for _ in 0..2 {
        match OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&lock_path)
        {
            Ok(mut file) => {
                let meta = LockMeta {
                    pid: std::process::id(),
                    at_secs: now_secs(),
                };
                let _ = writeln!(
                    file,
                    "{}",
                    serde_json::to_string(&meta).unwrap_or_else(|_| "{}".to_string())
                );
                return RefreshLockResult::Acquired(LockGuard { path: lock_path });
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                let stale = match fs::read_to_string(&lock_path)
                    .ok()
                    .and_then(|s| serde_json::from_str::<LockMeta>(&s).ok())
                {
                    Some(meta) => {
                        !is_pid_alive(meta.pid)
                            || now_secs().saturating_sub(meta.at_secs) > LOCK_STALE_SECS
                    }
                    // The Node runner writes a millisecond timestamp. A newly
                    // created lock may also still be empty while its owner writes.
                    None => fs::metadata(&lock_path)
                        .and_then(|m| m.modified())
                        .ok()
                        .and_then(|t| t.elapsed().ok())
                        .is_some_and(|age| age.as_secs() > LOCK_STALE_SECS),
                };
                if !stale {
                    return RefreshLockResult::Busy;
                }
                let _ = fs::remove_file(&lock_path);
            }
            Err(e) => {
                return RefreshLockResult::Unwritable(format!(
                    "Cannot create refresh lock in \"{}\" ({e}). Set PDD_RUNTIME_CLIENT_HOME or PDD_RUNTIME_CLIENT_PATH to a writable directory.",
                    base_dir.display()
                ));
            }
        }
    }
    RefreshLockResult::Busy
}

fn find_npm(env: &BTreeMap<String, String>) -> Option<PathBuf> {
    if let Some(explicit) = env
        .get("PDD_NPM_BIN")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        let p = PathBuf::from(explicit);
        if p.is_file() {
            return Some(p);
        }
    }
    let path_var = lookup_path_env(env)?;
    let names: &[&str] = if cfg!(windows) {
        &["npm.cmd", "npm.exe", "npm"]
    } else {
        &["npm"]
    };
    for dir in std::env::split_paths(path_var) {
        if !dir.is_absolute() {
            continue;
        }
        for name in names {
            let cand = dir.join(name);
            if cand.is_file() {
                return Some(cand);
            }
        }
    }
    None
}

fn current_active(
    env: &BTreeMap<String, String>,
    package_root: Option<&Path>,
    current_exe: Option<&Path>,
) -> Option<ResolvedRuntimeClient> {
    let managed = find_managed_runtime_client(env);
    let bundled = find_bundled_runtime_client(env, package_root, current_exe);
    match (managed, bundled) {
        (Some(m), Some(b)) => {
            if compare_semver(&m.version, &b.version) == Ordering::Greater {
                Some(m)
            } else {
                Some(b)
            }
        }
        (Some(m), None) => Some(m),
        (None, Some(b)) => Some(b),
        (None, None) => None,
    }
}

/// Atomically install/refresh `@promptdriven/runtime-client` into `~/.pdd/runtime-client/current/`.
/// Offline or npm failures fail open without modifying any existing installation.
pub fn refresh_managed_runtime_client(
    env: &BTreeMap<String, String>,
    package_root: Option<&Path>,
    current_exe: Option<&Path>,
    spec_override: Option<&str>,
) -> RefreshOutcome {
    install_client(env, package_root, current_exe, spec_override, None)
}

/// Refresh an explicit update using the same exact release selected by its preview.
pub fn update_managed_runtime_client(
    env: &BTreeMap<String, String>,
    cwd: &Path,
    package_root: Option<&Path>,
    current_exe: Option<&Path>,
) -> RefreshOutcome {
    match resolve_update_release(env, cwd)
        .and_then(|release| release.ok_or("no compatible release found"))
    {
        Ok(version) => {
            let spec = format!("{RUNTIME_CLIENT_PACKAGE_NAME}@{version}");
            refresh_managed_runtime_client(env, package_root, current_exe, Some(&spec))
        }
        Err(reason) => RefreshOutcome::Failed {
            reason: reason.to_owned(),
            active: current_active(env, package_root, current_exe),
        },
    }
}

fn install_client(
    env: &BTreeMap<String, String>,
    package_root: Option<&Path>,
    current_exe: Option<&Path>,
    spec_override: Option<&str>,
    background_target: Option<&str>,
) -> RefreshOutcome {
    let Some(base_dir) = managed_runtime_client_base(env) else {
        return RefreshOutcome::Failed {
            reason: "Could not determine HOME directory for ~/.pdd/runtime-client.".to_string(),
            active: current_active(env, package_root, current_exe),
        };
    };
    let _guard = match acquire_refresh_lock(&base_dir) {
        RefreshLockResult::Acquired(guard) => guard,
        RefreshLockResult::Busy => {
            return RefreshOutcome::SkippedLockBusy {
                active: current_active(env, package_root, current_exe),
            };
        }
        RefreshLockResult::Unwritable(reason) => {
            return RefreshOutcome::Failed {
                reason,
                active: current_active(env, package_root, current_exe),
            };
        }
    };
    let Some(npm_bin) = find_npm(env) else {
        return RefreshOutcome::Failed {
            reason: "npm is not available on PATH.".to_string(),
            active: current_active(env, package_root, current_exe),
        };
    };

    let nonce: String = Uuid::new_v4()
        .simple()
        .to_string()
        .chars()
        .take(10)
        .collect();
    let staging = base_dir.join(format!(".staging-{}-{nonce}", std::process::id()));
    let current = base_dir.join("current");
    let previous = base_dir.join(format!(".prev-{}-{nonce}", std::process::id()));
    let spec = if let Some(target) = background_target {
        let active = current_active(env, package_root, current_exe);
        if !active
            .as_ref()
            .is_some_and(|a| eligible_release(target, &a.version))
        {
            return RefreshOutcome::Failed {
                reason: "No newer runtime client.".into(),
                active,
            };
        }
        format!("{RUNTIME_CLIENT_PACKAGE_NAME}@{target}")
    } else {
        resolve_refresh_spec(env, spec_override)
    };

    if let Err(err) = fs::create_dir_all(&staging) {
        return RefreshOutcome::Failed {
            reason: format!("Could not create staging directory: {err}"),
            active: current_active(env, package_root, current_exe),
        };
    }

    let mut child = {
        let mut attempt = 0u8;
        loop {
            let mut npm = Command::new(&npm_bin);
            #[cfg(windows)]
            if background_target.is_some() {
                npm.creation_flags(CREATE_NO_WINDOW);
            }
            match npm
                .args([
                    "install",
                    "--no-audit",
                    "--no-fund",
                    "--ignore-scripts",
                    "--prefix",
                ])
                .arg(&staging)
                .arg(&spec)
                .env_clear()
                .envs(env)
                .stdin(Stdio::null())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
            {
                Ok(c) => break c,
                Err(err) if err.raw_os_error() == Some(26) && attempt < 4 => {
                    attempt += 1;
                    std::thread::sleep(Duration::from_millis(15));
                }
                Err(err) => {
                    let _ = fs::remove_dir_all(&staging);
                    return RefreshOutcome::Failed {
                        reason: format!("Failed to start npm: {err}"),
                        active: current_active(env, package_root, current_exe),
                    };
                }
            }
        }
    };

    let started = std::time::Instant::now();
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break Ok(st),
            Ok(None) if started.elapsed() < NPM_INSTALL_TIMEOUT => {
                std::thread::sleep(Duration::from_millis(25));
            }
            Ok(None) => {
                let _ = child.kill();
                let _ = child.wait();
                break Err("npm install timed out".to_string());
            }
            Err(e) => break Err(format!("Failed waiting on npm: {e}")),
        }
    };

    let output_err = match status {
        Ok(st) if st.success() => None,
        Ok(st) => {
            let mut err_buf = String::new();
            if let Some(mut se) = child.stderr.take() {
                let _ = std::io::Read::read_to_string(&mut se, &mut err_buf);
            }
            let detail = err_buf.lines().next().unwrap_or("").trim().to_string();
            Some(if detail.is_empty() {
                format!("npm exited with status {}", st.code().unwrap_or(1))
            } else {
                detail
            })
        }
        Err(msg) => Some(msg),
    };

    if let Some(reason) = output_err {
        let _ = fs::remove_dir_all(&staging);
        return RefreshOutcome::Failed {
            reason,
            active: current_active(env, package_root, current_exe),
        };
    }

    let installed_pkg = staging
        .join("node_modules")
        .join("@promptdriven")
        .join("runtime-client");
    let Some((_, version)) = validate_runtime_client_dir(&installed_pkg) else {
        let _ = fs::remove_dir_all(&staging);
        return RefreshOutcome::Failed {
            reason:
                "Downloaded package failed verification (missing package.json or src/index.mjs)."
                    .to_string(),
            active: current_active(env, package_root, current_exe),
        };
    };
    if !is_within_semver_ceiling(&version) {
        let _ = fs::remove_dir_all(&staging);
        return RefreshOutcome::Failed {
            reason: format!(
                "Downloaded @promptdriven/runtime-client@{version} exceeds supported ceiling (<{RUNTIME_CLIENT_MAX_MAJOR_EXCLUSIVE}.0.0); upgrade pdd first."
            ),
            active: current_active(env, package_root, current_exe),
        };
    }

    if exact_refresh_version(&spec).is_some_and(|target| version != target) {
        let _ = fs::remove_dir_all(&staging);
        return RefreshOutcome::Failed {
            reason: "Downloaded client differs from the requested release.".into(),
            active: current_active(env, package_root, current_exe),
        };
    }

    let mut swapped_old = false;
    if current.exists() {
        if let Err(err) = fs::rename(&current, &previous) {
            let _ = fs::remove_dir_all(&staging);
            return RefreshOutcome::Failed {
                reason: format!("Could not move previous managed runtime-client aside: {err}"),
                active: current_active(env, package_root, current_exe),
            };
        }
        swapped_old = true;
    }

    if let Err(err) = fs::rename(&staging, &current) {
        if swapped_old && previous.exists() && !current.exists() {
            let _ = fs::rename(&previous, &current);
        }
        let _ = fs::remove_dir_all(&staging);
        return RefreshOutcome::Failed {
            reason: format!("Could not swap staged runtime-client into current: {err}"),
            active: current_active(env, package_root, current_exe),
        };
    }

    if swapped_old {
        let _ = fs::remove_dir_all(&previous);
    }

    let final_dir = current
        .join("node_modules")
        .join("@promptdriven")
        .join("runtime-client");
    RefreshOutcome::Updated {
        version,
        dir: fs::canonicalize(&final_dir).unwrap_or(final_dir),
    }
}

const CHECK_INTERVAL_SECS: u64 = 86_400;
pub const NPM_CHECK_ARG: &str = "--internal-runtime-client-npm-check";

fn is_env_truthy(env: &BTreeMap<String, String>, key: &str) -> bool {
    env.get(key)
        .is_some_and(|v| v == "1" || v.eq_ignore_ascii_case("true"))
}

fn install_disabled(env: &BTreeMap<String, String>) -> bool {
    is_env_truthy(env, RUNTIME_CLIENT_NO_INSTALL_ENV)
}

fn background_disabled(env: &BTreeMap<String, String>) -> bool {
    is_env_truthy(env, RUNTIME_CLIENT_NO_BG_REFRESH_ENV) || install_disabled(env)
}

// Open the final component without following links. A FIFO must not stall
// a hosted command before we can check the type of the opened handle.
fn open_check_file(path: &Path, lock: bool) -> std::io::Result<fs::File> {
    let mut opts = OpenOptions::new();
    opts.read(true).write(lock).create(lock);
    open_options_nofollow(&mut opts);
    open_options_mode(&mut opts, 0o600);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK);
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt;
        opts.custom_flags(0x00200000); // FILE_FLAG_OPEN_REPARSE_POINT
    }
    let file = opts.open(path)?;
    if !file.metadata()?.is_file() {
        return Err(std::io::ErrorKind::InvalidData.into());
    }
    Ok(file)
}

fn check_due(marker: &Path, now: u64) -> std::io::Result<bool> {
    use std::io::Read;
    let file = match open_check_file(marker, false) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(true),
        other => other?,
    };
    let mut bytes = Vec::new();
    file.take(33).read_to_end(&mut bytes)?;
    if bytes.len() > 32 {
        return Ok(true);
    }
    let last = std::str::from_utf8(&bytes)
        .ok()
        .and_then(|s| s.trim().parse::<u64>().ok());
    Ok(last
        .and_then(|at| now.checked_sub(at))
        .is_none_or(|age| age >= CHECK_INTERVAL_SECS))
}

fn claim_check(base: &Path, clock: impl Fn() -> u64) -> Option<()> {
    let marker = base.join("last-npm-check");
    if !check_due(&marker, clock()).ok()? {
        return None;
    }
    pdd_infra::fs_safe::create_private_dir_atomic(base, true).ok()?;
    // Serialize the second read and rename without waiting on npm or the install lock.
    // Keep the inode stable across callers. Closing the handle releases
    // the lock even when the process exits before writing the marker.
    let lock = open_check_file(&base.join(".npm-check.lock"), true).ok()?;
    lock.try_lock().ok()?;
    let now = clock();
    let claimed = matches!(check_due(&marker, now), Ok(true))
        && pdd_infra::fs_safe::write_atomic_private(
            &marker,
            now.to_string().as_bytes(),
            0o700,
            0o600,
        )
        .is_ok();
    // A concurrent fork can retain a copy of this descriptor until exec.
    let _ = lock.unlock();
    claimed.then_some(())
}

fn schedule_npm_check(env: &BTreeMap<String, String>, exe: &Path) {
    if background_disabled(env) {
        return;
    }
    if managed_runtime_client_base(env)
        .and_then(|base| claim_check(&base, now_secs))
        .is_some()
    {
        let mut cmd = Command::new(exe);
        cmd.arg(NPM_CHECK_ARG).env_clear().envs(env);
        spawn_detached(cmd);
    }
}

fn compatible_release(version: &str) -> bool {
    static RELEASE: std::sync::LazyLock<regex::Regex> = std::sync::LazyLock::new(|| {
        regex::Regex::new(
            r"^2\.(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)(?:\+[0-9A-Za-z-]+(?:\.[0-9A-Za-z-]+)*)?$",
        )
        .unwrap()
    });
    RELEASE.is_match(version)
        && compare_semver(version, RUNTIME_CLIENT_MIN_VERSION) != Ordering::Less
}

fn eligible_release(version: &str, installed: &str) -> bool {
    compatible_release(version) && is_higher_semver(version, installed)
}

fn registry_versions(output: &str) -> Option<Vec<String>> {
    use serde_json::Value;
    match serde_json::from_str(output).ok()? {
        Value::String(version) => Some(vec![version]),
        Value::Array(versions) => Some(
            versions
                .into_iter()
                .filter_map(|value| match value {
                    Value::String(version) => Some(version),
                    _ => None,
                })
                .collect(),
        ),
        _ => None,
    }
}

fn newest_release(output: &str, installed: &str) -> Option<String> {
    registry_versions(output)?
        .into_iter()
        .filter(|v| eligible_release(v, installed))
        .max_by(|a, b| compare_semver(a, b))
}

fn npm_view_command(
    npm: &Path,
    env: &BTreeMap<String, String>,
    cwd: &Path,
    spec: &str,
    field: &str,
) -> Command {
    let mut probe = Command::new(npm);
    probe
        .args(["view", spec, field, "--json"])
        .current_dir(cwd)
        .env_clear()
        .envs(env);
    #[cfg(windows)]
    probe.creation_flags(CREATE_NO_WINDOW);
    probe
}

/// Resolve the release for an explicit update, using the version hint when set.
/// A disposable prefix matches managed staging and keeps npm diagnostics outside user state.
pub fn resolve_update_release(
    env: &BTreeMap<String, String>,
    cwd: &Path,
) -> Result<Option<String>, &'static str> {
    let npm = find_npm(env).ok_or("npm is unavailable")?;
    let scratch = tempfile::tempdir().map_err(|_| "could not isolate the npm probe")?;
    let scratch_dir = scratch.path();
    let spec = resolve_refresh_spec(env, None);
    let requested = exact_refresh_version(&spec);
    // A range query reports E404 when no version matches. Keep an empty
    // compatible list distinguishable from a failed registry lookup.
    let (view_spec, field) = if requested.is_some() {
        (spec.as_str(), "version")
    } else {
        (RUNTIME_CLIENT_PACKAGE_NAME, "versions")
    };
    let mut probe = npm_view_command(&npm, env, cwd, view_spec, field);
    probe
        .arg("--prefix")
        .arg(scratch_dir)
        .arg("--cache")
        .arg(scratch_dir.join("cache"))
        .arg("--logs-dir")
        .arg(scratch_dir.join("logs"))
        .args([
            "--prefer-online",
            "--no-update-notifier",
            "--logs-max=0",
            "--no-timing",
        ]);
    let result = run_prepared_command(probe, None, 30_000);
    if !result.ok() {
        return Err("npm registry lookup failed");
    }
    let versions = registry_versions(result.stdout()).ok_or("invalid npm registry response")?;
    if let Some(requested) = requested {
        return versions
            .into_iter()
            .find(|version| version == requested)
            .map(Some)
            .ok_or("npm registry did not return the requested version");
    }
    Ok(versions
        .into_iter()
        .filter(|v| !v.contains('+') && compatible_release(v))
        .max_by(|a, b| compare_semver(a, b)))
}

/// Private CLI child. Probe outside the install lock so a slow registry cannot
/// prevent a server hint or an explicit update from making progress.
pub fn run_npm_check(env: &BTreeMap<String, String>, root: Option<&Path>, exe: Option<&Path>) {
    if background_disabled(env) {
        return;
    }
    let (Some(active), Some(npm), Some(base)) = (
        current_active(env, root, exe),
        find_npm(env),
        managed_runtime_client_base(env),
    ) else {
        return;
    };
    let probe = npm_view_command(&npm, env, &base, RUNTIME_CLIENT_PACKAGE_NAME, "versions");
    let result = run_prepared_command(probe, None, 30_000);
    if !result.ok() {
        return;
    }
    if let Some(target) = newest_release(result.stdout(), &active.version) {
        // A server hint may be installing a different version. Recheck
        // under the lock after it finishes, only in this detached worker.
        let deadline = std::time::Instant::now() + NPM_INSTALL_TIMEOUT;
        while let RefreshOutcome::SkippedLockBusy { .. } =
            install_client(env, root, exe, None, Some(&target))
        {
            if std::time::Instant::now() >= deadline {
                break;
            }
            std::thread::sleep(Duration::from_millis(250));
        }
    }
}

/// Spawn a non-blocking detached background refresh when the server advertises a strictly
/// higher SemVer version. Returns `true` if a detached refresh process was spawned.
pub fn maybe_spawn_background_refresh(
    hint_version: &str,
    active_version: &str,
    node_path: &Path,
    runner_path: &Path,
    env: &BTreeMap<String, String>,
) -> bool {
    if background_disabled(env) || !eligible_release(hint_version, active_version) {
        return false;
    }
    let mut cmd = Command::new(node_path);
    cmd.arg(runner_path)
        .arg("refresh-managed")
        .env_clear()
        .envs(env)
        .env(RUNTIME_CLIENT_HINT_VERSION_ENV, hint_version);
    spawn_detached(cmd)
}

fn spawn_detached(mut cmd: Command) -> bool {
    cmd.stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        unsafe {
            cmd.pre_exec(|| {
                libc::setsid();
                Ok(())
            });
        }
    }
    #[cfg(windows)]
    {
        const CREATE_NEW_PROCESS_GROUP: u32 = 0x00000200;
        cmd.creation_flags(CREATE_NO_WINDOW | CREATE_NEW_PROCESS_GROUP);
    }
    match cmd.spawn() {
        Ok(mut child) => {
            let _ = std::thread::Builder::new()
                .name("pdd-detached-reaper".to_string())
                .spawn(move || {
                    let _ = child.wait();
                });
            true
        }
        Err(_) => false,
    }
}

#[cfg(test)]
mod daily_tests {
    use super::*;

    #[test]
    fn one_claim_per_day_even_with_concurrent_callers() {
        let root = tempfile::tempdir().unwrap();
        let base = root.path();
        let marker = base.join("last-npm-check");
        for start in [
            None,
            Some("0"),
            Some("broken"),
            Some("999999"),
            Some("100000                          junk"),
        ] {
            if let Some(value) = start {
                fs::write(&marker, value).unwrap();
            }
            std::thread::scope(|s| {
                let jobs: Vec<_> = (0..16)
                    .map(|_| s.spawn(|| claim_check(base, || 100000)))
                    .collect();
                assert_eq!(
                    jobs.into_iter().filter_map(|j| j.join().unwrap()).count(),
                    1
                );
            });
            assert_eq!(fs::read_to_string(&marker).unwrap(), "100000");
            assert!(base.join(".npm-check.lock").is_file());
            assert_eq!(fs::read_dir(base).unwrap().count(), 2);
            for age in [0, 1, 86398, 86399, 86400, 86401, 90000] {
                assert_eq!(check_due(&marker, 100000 + age).unwrap(), age >= 86400);
            }
            assert!(claim_check(base, || 186399).is_none());
            assert!(claim_check(base, || 186400).is_some());
        }
    }

    #[test]
    fn single_version_registry_response_uses_the_same_release_rules() {
        assert_eq!(
            newest_release(r#""2.10.0""#, "2.9.0").as_deref(),
            Some("2.10.0")
        );
        for raw in [r#""2.9.0""#, r#""2.11.0-rc.1""#, r#""3.0.0""#, "null", "{}"] {
            assert_eq!(newest_release(raw, "2.9.0"), None);
        }
    }

    #[cfg(unix)]
    #[test]
    fn daily_check_refuses_symlinks_and_keeps_a_private_lock_inode() {
        use std::os::unix::fs::{symlink, MetadataExt};
        let root = tempfile::tempdir().unwrap();
        let base = root.path();
        let marker = base.join("last-npm-check");
        let lock = base.join(".npm-check.lock");
        let unrelated = base.join("unrelated");
        fs::write(&unrelated, "0").unwrap();
        for path in [&marker, &lock] {
            symlink(&unrelated, path).unwrap();
            assert!(claim_check(base, || 100_000).is_none());
            assert!(path.is_symlink());
            fs::remove_file(path).unwrap();
        }
        assert_eq!(fs::read_to_string(&unrelated).unwrap(), "0");
        claim_check(base, || 100_000).unwrap();
        let original = lock.metadata().unwrap();
        assert_eq!(original.mode() & 0o777, 0o600);
        let held = fs::File::open(&lock).unwrap();
        held.try_lock().unwrap();
        assert!(claim_check(base, || 200_000).is_none());
        held.unlock().unwrap();
        claim_check(base, || 200_000).unwrap();
        assert_eq!(original.ino(), lock.metadata().unwrap().ino());
    }

    #[test]
    fn only_newer_stable_npm_releases_qualify() {
        let versions = r#"["2.9.0","2.10.0","2.10.1-rc.1","3.0.0","2.11.0+!","2.12.01","invalid"]"#;
        assert_eq!(newest_release(versions, "2.2.0").as_deref(), Some("2.10.0"));
        for installed in ["2.10.0", "2.10.1", "3.0.0"] {
            assert_eq!(newest_release(versions, installed), None);
        }
        assert_eq!(newest_release(r#"["2.1.9"]"#, "1.0.0"), None);
        assert!(eligible_release("2.2.0", "2.1.9"));
        assert_eq!(newest_release("offline", "2.2.0"), None);
    }

    #[cfg(unix)]
    #[test]
    fn detached_child_is_reaped_while_parent_stays_alive() {
        let root = tempfile::tempdir().unwrap();
        let pid_file = root.path().join("child.pid");
        let tmp_file = root.path().join("child.pid.tmp");
        let mut cmd = Command::new("/bin/sh");
        cmd.args(["-c", "printf '%s' \"$$\" > \"$1\" && mv \"$1\" \"$2\"", "_"])
            .arg(&tmp_file)
            .arg(&pid_file);
        assert!(spawn_detached(cmd));

        let deadline = std::time::Instant::now() + Duration::from_secs(5);
        let pid: libc::pid_t = loop {
            if let Ok(raw) = fs::read_to_string(&pid_file) {
                if let Ok(pid) = raw.trim().parse::<libc::pid_t>() {
                    break pid;
                }
            }
            assert!(
                std::time::Instant::now() < deadline,
                "detached child did not write its pid"
            );
            std::thread::sleep(Duration::from_millis(10));
        };

        // On Unix, kill(pid, 0) succeeds for both live processes and unreaped zombies.
        // Once the reaper thread waits on the child, kill returns -1 with ESRCH.
        let reap_deadline = std::time::Instant::now() + Duration::from_secs(5);
        loop {
            let rc = unsafe { libc::kill(pid, 0) };
            if rc == -1 && std::io::Error::last_os_error().raw_os_error() == Some(libc::ESRCH) {
                break;
            }
            assert!(
                std::time::Instant::now() < reap_deadline,
                "detached child pid {pid} was not reaped while parent remained alive"
            );
            std::thread::sleep(Duration::from_millis(10));
        }
    }

    #[test]
    fn no_install_suppresses_background_npm_check_and_refresh() {
        let root = tempfile::tempdir().unwrap();
        let managed_home = root.path().join("managed");
        let pkg_dir = managed_home
            .join("current")
            .join("node_modules")
            .join("@promptdriven")
            .join("runtime-client");
        fs::create_dir_all(pkg_dir.join("src").join("runtime")).unwrap();
        fs::write(
            pkg_dir.join("package.json"),
            r#"{"name":"@promptdriven/runtime-client","version":"2.2.0","type":"module"}"#,
        )
        .unwrap();
        fs::write(
            pkg_dir.join("src").join("index.mjs"),
            "export * from './runtime/index.mjs';\n",
        )
        .unwrap();
        fs::write(
            pkg_dir.join("src").join("runtime").join("index.mjs"),
            "export const ok = true;\n",
        )
        .unwrap();

        let spawned = root.path().join("spawned.txt");
        let fake_exe = root.path().join("fake-exe");
        let fake_runner = root.path().join("runner.mjs");
        fs::write(&fake_runner, "// stub\n").unwrap();
        #[cfg(unix)]
        crate::test_executable::write_executable(
            &fake_exe,
            format!("#!/bin/sh\necho called > '{}'\n", spawned.display()),
            0o755,
        );
        #[cfg(not(unix))]
        {
            fs::write(&fake_exe, "").unwrap();
        }

        for truthy in ["1", "true", "TRUE", "True"] {
            let mut env = BTreeMap::new();
            env.insert(
                RUNTIME_CLIENT_HOME_ENV.to_string(),
                managed_home.to_string_lossy().into_owned(),
            );
            env.insert(
                RUNTIME_CLIENT_NO_INSTALL_ENV.to_string(),
                truthy.to_string(),
            );
            env.insert(
                "PDD_NPM_BIN".to_string(),
                fake_exe.to_string_lossy().into_owned(),
            );

            assert!(install_disabled(&env));
            assert!(background_disabled(&env));

            let resolved = resolve_runtime_client(&ResolveOptions {
                env: &env,
                cwd: root.path(),
                package_root: None,
                current_exe: Some(&fake_exe),
                allow_first_run_install: true,
            })
            .unwrap();
            assert_eq!(resolved.version, "2.2.0");
            assert!(!managed_home.join("last-npm-check").exists());

            schedule_npm_check(&env, &fake_exe);
            assert!(!managed_home.join("last-npm-check").exists());

            run_npm_check(&env, None, None);
            assert!(!maybe_spawn_background_refresh(
                "2.3.0",
                "2.2.0",
                &fake_exe,
                &fake_runner,
                &env
            ));
            assert!(!spawned.exists());
        }

        for falsy in ["0", "false", "FALSE", ""] {
            let mut env = BTreeMap::new();
            env.insert(RUNTIME_CLIENT_NO_INSTALL_ENV.to_string(), falsy.to_string());
            assert!(!install_disabled(&env));
            assert!(!background_disabled(&env));
        }
    }
}

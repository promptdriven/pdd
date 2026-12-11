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
//! Strictly zero blind periodic/24h/hourly npm polling. Offline failures fail open.

use pdd_infra::subprocess::lookup_path_env;
use serde::{Deserialize, Serialize};
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::fs::{self, OpenOptions};
use std::io::Write;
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
            if parsed.major < RUNTIME_CLIENT_MAX_MAJOR_EXCLUSIVE
                && compare_semver(&parsed.raw, RUNTIME_CLIENT_MIN_VERSION) != Ordering::Less
            {
                return format!("{RUNTIME_CLIENT_PACKAGE_NAME}@{}", parsed.raw);
            }
        }
    }
    RUNTIME_CLIENT_LATEST_SPEC.to_string()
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

    let managed = find_managed_runtime_client(opts.env);
    let bundled = find_bundled_runtime_client(opts.env, opts.package_root, opts.current_exe);

    match (managed, bundled) {
        (Some(m), Some(b)) => {
            if compare_semver(&m.version, &b.version) == Ordering::Greater {
                Ok(m)
            } else {
                Ok(b)
            }
        }
        (Some(m), None) => Ok(m),
        (None, Some(b)) => Ok(b),
        (None, None) => {
            let install_disabled = opts
                .env
                .get(RUNTIME_CLIENT_NO_INSTALL_ENV)
                .is_some_and(|v| v == "1" || v.eq_ignore_ascii_case("true"));
            if opts.allow_first_run_install && !install_disabled {
                match refresh_managed_runtime_client(
                    opts.env,
                    opts.package_root,
                    opts.current_exe,
                    None,
                ) {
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
    }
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

fn acquire_refresh_lock(base_dir: &Path) -> Option<LockGuard> {
    if fs::create_dir_all(base_dir).is_err() {
        return None;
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
                return Some(LockGuard { path: lock_path });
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
                    None => true,
                };
                if !stale {
                    return None;
                }
                let _ = fs::remove_file(&lock_path);
            }
            Err(_) => return None,
        }
    }
    None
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
    let Some(base_dir) = managed_runtime_client_base(env) else {
        return RefreshOutcome::Failed {
            reason: "Could not determine HOME directory for ~/.pdd/runtime-client.".to_string(),
            active: current_active(env, package_root, current_exe),
        };
    };
    let Some(_guard) = acquire_refresh_lock(&base_dir) else {
        return RefreshOutcome::SkippedLockBusy {
            active: current_active(env, package_root, current_exe),
        };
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
    let spec = resolve_refresh_spec(env, spec_override);

    if let Err(err) = fs::create_dir_all(&staging) {
        return RefreshOutcome::Failed {
            reason: format!("Could not create staging directory: {err}"),
            active: current_active(env, package_root, current_exe),
        };
    }

    let mut child = {
        let mut attempt = 0u8;
        loop {
            match Command::new(&npm_bin)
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

/// Spawn a non-blocking detached background refresh when the server advertises a strictly
/// higher SemVer version. Returns `true` if a detached refresh process was spawned.
pub fn maybe_spawn_background_refresh(
    hint_version: &str,
    active_version: &str,
    node_path: &Path,
    runner_path: &Path,
    env: &BTreeMap<String, String>,
) -> bool {
    if env
        .get(RUNTIME_CLIENT_NO_BG_REFRESH_ENV)
        .is_some_and(|v| v == "1" || v.eq_ignore_ascii_case("true"))
    {
        return false;
    }
    if !is_within_semver_ceiling(hint_version) || !is_higher_semver(hint_version, active_version) {
        return false;
    }
    let mut cmd = Command::new(node_path);
    cmd.arg(runner_path)
        .arg("refresh-managed")
        .env_clear()
        .envs(env)
        .env(RUNTIME_CLIENT_HINT_VERSION_ENV, hint_version)
        .stdin(Stdio::null())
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
    cmd.spawn().is_ok()
}

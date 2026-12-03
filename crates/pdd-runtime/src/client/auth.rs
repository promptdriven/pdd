//! Runtime origin validation, GitHub CLI authentication (`#3742`), identity caching,
//! and sandbox-aware state-dir resolution (`#3743`).

use pdd_infra::fs_safe::write_atomic;
use pdd_infra::git::git_root;
use pdd_infra::redact::{cause_text, remember_secret};
use pdd_infra::subprocess::{run_direct_command, write_stderr_safe};
use percent_encoding::{utf8_percent_encode, NON_ALPHANUMERIC};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};
use url::Url;
use uuid::Uuid;

pub const DEFAULT_RUNTIME_URL: &str = "https://runtime.promptdriven.ai";
pub const CLIENT_VERSION: &str = env!("CARGO_PKG_VERSION");
const IDENTITY_CACHE_TTL_SECS: u64 = 3600;
const GH_TOKEN_TIMEOUT_MS: u64 = 5_000;
const GH_USER_TIMEOUT_MS: u64 = 5_000;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuntimeIdentity {
    login: String,
    user_id: Option<String>,
    token: String,
}

impl RuntimeIdentity {
    pub fn new(
        login: impl Into<String>,
        user_id: Option<String>,
        token: impl Into<String>,
    ) -> Self {
        let token = token.into();
        if !token.is_empty() {
            remember_secret(&token);
        }
        Self {
            login: login.into(),
            user_id,
            token,
        }
    }

    pub fn login(&self) -> &str {
        &self.login
    }

    pub fn user_id(&self) -> Option<&str> {
        self.user_id.as_deref()
    }

    pub fn token(&self) -> &str {
        &self.token
    }
}

#[derive(Debug, Clone)]
pub struct AuthError {
    exit_code: i32,
    message: String,
}

impl AuthError {
    pub fn new(exit_code: i32, message: impl Into<String>) -> Self {
        Self {
            exit_code,
            message: message.into(),
        }
    }

    pub fn exit_code(&self) -> i32 {
        self.exit_code
    }

    pub fn message(&self) -> &str {
        &self.message
    }
}

#[derive(Debug, Serialize, Deserialize)]
struct CachedIdentityFile {
    login: String,
    user_id: Option<String>,
    cached_at_secs: u64,
}

pub fn now_epoch_secs() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0)
}

pub fn now_epoch_ms() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis() as u64)
        .unwrap_or(0)
}

pub fn sha256_hex(bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    hex::encode(hasher.finalize())
}

pub fn runtime_origin(env: &BTreeMap<String, String>) -> Result<String, String> {
    let raw = env
        .get("PDD_RUNTIME_URL")
        .map(String::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or(DEFAULT_RUNTIME_URL);
    validate_origin(raw)
}

pub fn validate_origin(raw: &str) -> Result<String, String> {
    let trimmed = raw.trim();
    let parsed = Url::parse(trimmed).map_err(|_| {
        format!(
            "Invalid PDD_RUNTIME_URL \"{}\": must be an https:// origin or loopback http:// origin.",
            cause_text(trimmed, &[])
        )
    })?;
    if !parsed.username().is_empty() || parsed.password().is_some() {
        return Err("Invalid PDD_RUNTIME_URL: embedded credentials are not allowed.".to_string());
    }
    if parsed.query().is_some() || parsed.fragment().is_some() {
        return Err(
            "Invalid PDD_RUNTIME_URL: query strings and fragments are not allowed.".to_string(),
        );
    }
    if !parsed.path().is_empty() && parsed.path() != "/" {
        return Err("Invalid PDD_RUNTIME_URL: path segments are not allowed.".to_string());
    }
    let host = parsed
        .host_str()
        .ok_or_else(|| "Invalid PDD_RUNTIME_URL: missing host.".to_string())?;
    let scheme = parsed.scheme();
    let is_loopback = matches!(host, "127.0.0.1" | "localhost" | "[::1]" | "::1");
    if scheme != "https" && !(scheme == "http" && is_loopback) {
        return Err(format!(
            "Invalid PDD_RUNTIME_URL \"{}\": only https:// or loopback http:// is allowed.",
            cause_text(trimmed, &[])
        ));
    }
    let mut origin = format!("{scheme}://{host}");
    if let Some(port) = parsed.port() {
        origin.push_str(&format!(":{port}"));
    }
    Ok(origin)
}

pub fn host_key_for_origin(origin: &str) -> String {
    let host_port = Url::parse(origin)
        .ok()
        .and_then(|u| {
            let host = u.host_str()?.to_string();
            Some(match u.port() {
                Some(p) => format!("{host}:{p}"),
                None => host,
            })
        })
        .unwrap_or_else(|| origin.to_string());
    utf8_percent_encode(&host_port, NON_ALPHANUMERIC).to_string()
}

fn realish_path(path: &Path) -> PathBuf {
    if let Ok(canon) = fs::canonicalize(path) {
        return canon;
    }
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir()
            .unwrap_or_else(|_| PathBuf::from("."))
            .join(path)
    };
    if let Some(parent) = abs.parent() {
        if let Ok(canon_parent) = fs::canonicalize(parent) {
            if let Some(name) = abs.file_name() {
                return canon_parent.join(name);
            }
        }
    }
    abs
}

fn is_path_inside(child: &Path, parent: &Path) -> bool {
    let c = realish_path(child);
    let p = realish_path(parent);
    c == p || c.starts_with(&p)
}

fn nearest_existing_dir(target: &Path) -> PathBuf {
    let mut cur = target.to_path_buf();
    for _ in 0..64 {
        if fs::symlink_metadata(&cur).is_ok() {
            return cur;
        }
        let Some(parent) = cur.parent() else {
            break;
        };
        if parent == cur {
            break;
        }
        cur = parent.to_path_buf();
    }
    cur
}

fn is_sandbox_fs_error_code(code: &str) -> bool {
    matches!(code, "EACCES" | "EPERM" | "EROFS")
}

fn errno_code(err: &std::io::Error) -> &'static str {
    if let Some(raw) = err.raw_os_error() {
        #[cfg(unix)]
        match raw {
            libc::EACCES => return "EACCES",
            libc::EPERM => return "EPERM",
            libc::EROFS => return "EROFS",
            libc::ENOENT => return "ENOENT",
            libc::ENOTDIR => return "ENOTDIR",
            _ => {}
        }
    }
    match err.kind() {
        ErrorKind::PermissionDenied => "EACCES",
        ErrorKind::NotFound => "ENOENT",
        _ => "EIO",
    }
}

#[cfg(unix)]
fn check_access(path: &Path, mode: libc::c_int) -> Result<(), &'static str> {
    use std::ffi::CString;
    use std::os::unix::ffi::OsStrExt;
    let Ok(cstr) = CString::new(path.as_os_str().as_bytes()) else {
        return Err("EINVAL");
    };
    let rc = unsafe { libc::access(cstr.as_ptr(), mode) };
    if rc == 0 {
        Ok(())
    } else {
        Err(errno_code(&std::io::Error::last_os_error()))
    }
}

#[cfg(not(unix))]
fn check_access(path: &Path, _mode: i32) -> Result<(), &'static str> {
    match fs::metadata(path) {
        Ok(m) if !m.permissions().readonly() => Ok(()),
        Ok(_) => Err("EACCES"),
        Err(e) => Err(errno_code(&e)),
    }
}

fn probe_state_dir_writable(dir_path: &Path) -> Result<(), &'static str> {
    match fs::metadata(dir_path) {
        Ok(meta) => {
            if !meta.is_dir() {
                return Err("ENOTDIR");
            }
            #[cfg(unix)]
            return check_access(dir_path, libc::R_OK | libc::W_OK | libc::X_OK);
            #[cfg(not(unix))]
            return check_access(dir_path, 0);
        }
        Err(e) if e.kind() != ErrorKind::NotFound => return Err(errno_code(&e)),
        Err(_) => {}
    }
    let ancestor = nearest_existing_dir(dir_path);
    match fs::metadata(&ancestor) {
        Ok(meta) => {
            if !meta.is_dir() {
                return Err("ENOTDIR");
            }
            #[cfg(unix)]
            return check_access(&ancestor, libc::W_OK | libc::X_OK);
            #[cfg(not(unix))]
            return check_access(&ancestor, 0);
        }
        Err(e) => Err(errno_code(&e)),
    }
}

fn is_safe_owned_fallback_dir(dir_path: &Path, real_root: Option<&Path>) -> bool {
    if let Some(root) = real_root {
        if is_path_inside(dir_path, root) {
            return false;
        }
    }
    let Ok(meta) = fs::symlink_metadata(dir_path) else {
        return false;
    };
    if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let my_uid = unsafe { libc::geteuid() };
        if meta.uid() != my_uid {
            return false;
        }
        if check_access(dir_path, libc::R_OK | libc::W_OK | libc::X_OK).is_err() {
            return false;
        }
    }
    true
}

fn allocate_sandbox_fallback_state_dir(
    env: &BTreeMap<String, String>,
    real_root: Option<&Path>,
    create: bool,
) -> Option<PathBuf> {
    let tmp_base = env
        .get("TMPDIR")
        .map(String::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(std::env::temp_dir);
    let tmp_abs = realish_path(&tmp_base);
    if let Some(root) = real_root {
        if is_path_inside(&tmp_abs, root) {
            return None;
        }
    }
    #[cfg(unix)]
    let uid_tag = unsafe { libc::geteuid() }.to_string();
    #[cfg(not(unix))]
    let uid_tag = "user".to_string();

    let deterministic = tmp_abs.join(format!("pdd-runtime-{uid_tag}"));
    if !create {
        return is_safe_owned_fallback_dir(&deterministic, real_root).then_some(deterministic);
    }

    match fs::symlink_metadata(&deterministic) {
        Err(e) if e.kind() == ErrorKind::NotFound => {
            if fs::create_dir(&deterministic).is_ok() {
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt;
                    let _ = fs::set_permissions(&deterministic, fs::Permissions::from_mode(0o700));
                }
                if is_safe_owned_fallback_dir(&deterministic, real_root) {
                    return Some(deterministic);
                }
            }
        }
        Ok(_) => {
            if is_safe_owned_fallback_dir(&deterministic, real_root) {
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt;
                    let _ = fs::set_permissions(&deterministic, fs::Permissions::from_mode(0o700));
                }
                return Some(deterministic);
            }
        }
        Err(_) => return None,
    }

    // Deterministic path was unsafe (e.g. symlink or foreign owner): allocate fresh private dir.
    let suffix: String = Uuid::new_v4()
        .simple()
        .to_string()
        .chars()
        .take(8)
        .collect();
    let private_dir = tmp_abs.join(format!("pdd-runtime-{suffix}"));
    if fs::create_dir(&private_dir).is_ok() {
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let _ = fs::set_permissions(&private_dir, fs::Permissions::from_mode(0o700));
        }
        if is_safe_owned_fallback_dir(&private_dir, real_root) {
            return Some(private_dir);
        }
    }
    None
}

/// Resolve runtime state directory with `#3743` read-only `$HOME` sandbox fallback:
/// - Explicit `PDD_STATE_DIR`: respected; exits `2` with actionable guidance if unwritable.
/// - Default `$HOME/.pdd/runtime`: used unchanged when writable; falls back to private `0700`
///   `$TMPDIR/pdd-runtime-<uid>` outside the Git repo when `$HOME/.pdd/runtime` is read-only.
pub fn resolve_runtime_state_dir(
    env: &BTreeMap<String, String>,
    cwd: Option<&Path>,
    needs_write: bool,
    quiet: bool,
) -> Result<PathBuf, (i32, String)> {
    let real_root = cwd.and_then(git_root).map(|r| realish_path(&r));

    if let Some(explicit_raw) = env
        .get("PDD_STATE_DIR")
        .map(String::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        let explicit_dir = PathBuf::from(explicit_raw);
        if let Ok(meta) = fs::symlink_metadata(&explicit_dir) {
            if meta.file_type().is_symlink() {
                return Err((
                    5,
                    format!(
                        "Refusing symlinked PDD state directory: {}",
                        explicit_dir.display()
                    ),
                ));
            }
            if !meta.file_type().is_dir() {
                return Err((
                    5,
                    format!(
                        "PDD state directory path is not a directory: {}",
                        explicit_dir.display()
                    ),
                ));
            }
        }
        if needs_write {
            if let Err(code) = probe_state_dir_writable(&explicit_dir) {
                if is_sandbox_fs_error_code(code) {
                    return Err((
                        2,
                        format!(
                            "Cannot write PDD_STATE_DIR \"{}\" ({code}). Point PDD_STATE_DIR to a writable folder outside this repository and rerun.",
                            explicit_dir.display()
                        ),
                    ));
                }
            }
        }
        return Ok(explicit_dir);
    }

    let home = env
        .get("HOME")
        .map(String::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .or_else(dirs::home_dir)
        .ok_or_else(|| {
            (
                5,
                "Could not determine HOME directory for PDD state.".to_string(),
            )
        })?;
    let default_dir = home.join(".pdd").join("runtime");

    if let Ok(meta) = fs::symlink_metadata(&default_dir) {
        if meta.file_type().is_symlink() {
            return Err((
                5,
                format!(
                    "Refusing symlinked PDD state directory: {}",
                    default_dir.display()
                ),
            ));
        }
        if !meta.file_type().is_dir() {
            return Err((
                5,
                format!(
                    "PDD state directory path is not a directory: {}",
                    default_dir.display()
                ),
            ));
        }
    }

    match probe_state_dir_writable(&default_dir) {
        Ok(()) => Ok(default_dir),
        Err(code) if is_sandbox_fs_error_code(code) => {
            if let Some(fallback_dir) =
                allocate_sandbox_fallback_state_dir(env, real_root.as_deref(), needs_write)
            {
                if needs_write && !quiet {
                    write_stderr_safe(&format!(
                        "Note: {} is not writable ({code}); using {} for PDD runtime state (override with PDD_STATE_DIR).\n",
                        default_dir.display(),
                        fallback_dir.display()
                    ));
                }
                return Ok(fallback_dir);
            }
            if !needs_write {
                return Ok(default_dir);
            }
            Err((
                2,
                format!(
                    "Cannot write PDD runtime state directory \"{}\" ({code}), and temporary fallback is unavailable. Set PDD_STATE_DIR to a writable folder outside this repository and rerun.",
                    default_dir.display()
                ),
            ))
        }
        Err(_) => Ok(default_dir),
    }
}

pub fn resolve_state_dir(env: &BTreeMap<String, String>) -> Result<PathBuf, String> {
    resolve_runtime_state_dir(env, None, true, true).map_err(|(_, msg)| msg)
}

pub fn repo_state_key(real_root: &Path) -> String {
    let canonical = fs::canonicalize(real_root).unwrap_or_else(|_| real_root.to_path_buf());
    let digest = sha256_hex(canonical.to_string_lossy().as_bytes());
    digest[..16].to_string()
}

pub enum GhTokenStatus {
    Token(String),
    MissingCli,
    SignedOut,
}

pub fn read_gh_token_status(env: &BTreeMap<String, String>) -> GhTokenStatus {
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let args = vec!["auth".to_string(), "token".to_string()];
    let out = run_direct_command("gh", &args, &cwd, env, GH_TOKEN_TIMEOUT_MS);
    if out.spawn_error().is_none() && out.exit_code() == Some(0) {
        let tok = out.stdout().trim();
        if !tok.is_empty() {
            remember_secret(tok);
            return GhTokenStatus::Token(tok.to_string());
        }
    }
    for key in ["GH_TOKEN", "GITHUB_TOKEN"] {
        if let Some(val) = env.get(key).map(|s| s.trim()).filter(|s| !s.is_empty()) {
            remember_secret(val);
            return GhTokenStatus::Token(val.to_string());
        }
    }
    if out.spawn_error_code() == Some("ENOENT") {
        GhTokenStatus::MissingCli
    } else {
        GhTokenStatus::SignedOut
    }
}

pub fn read_gh_token(env: &BTreeMap<String, String>) -> Option<String> {
    match read_gh_token_status(env) {
        GhTokenStatus::Token(t) => Some(t),
        _ => None,
    }
}

fn read_cached_identity(state_dir: &Path, token_hash: &str) -> Option<(String, Option<String>)> {
    let path = state_dir
        .join("identity")
        .join(format!("{token_hash}.json"));
    let meta = fs::symlink_metadata(&path).ok()?;
    if meta.file_type().is_symlink() || !meta.file_type().is_file() || meta.len() > 8192 {
        return None;
    }
    let raw = fs::read_to_string(&path).ok()?;
    let cached: CachedIdentityFile = serde_json::from_str(&raw).ok()?;
    let now = now_epoch_secs();
    if now.saturating_sub(cached.cached_at_secs) > IDENTITY_CACHE_TTL_SECS {
        return None;
    }
    if cached.login.trim().is_empty() {
        return None;
    }
    Some((cached.login, cached.user_id))
}

fn write_cached_identity(state_dir: &Path, token_hash: &str, login: &str, user_id: Option<&str>) {
    let dir = state_dir.join("identity");
    if fs::create_dir_all(&dir).is_err() {
        return;
    }
    let path = dir.join(format!("{token_hash}.json"));
    let record = CachedIdentityFile {
        login: login.to_string(),
        user_id: user_id.map(String::from),
        cached_at_secs: now_epoch_secs(),
    };
    if let Ok(json) = serde_json::to_string(&record) {
        let _ = write_atomic(&path, json.as_bytes());
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let _ = fs::set_permissions(&path, fs::Permissions::from_mode(0o600));
        }
    }
}

fn query_gh_user(env: &BTreeMap<String, String>) -> Option<(String, Option<String>)> {
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let args = vec![
        "api".to_string(),
        "user".to_string(),
        "--jq".to_string(),
        r#".login + " " + (.id|tostring)"#.to_string(),
    ];
    let out = run_direct_command("gh", &args, &cwd, env, GH_USER_TIMEOUT_MS);
    if out.spawn_error().is_some() || out.exit_code() != Some(0) {
        return None;
    }
    let trimmed = out.stdout().trim();
    if trimmed.is_empty() {
        return None;
    }
    let mut parts = trimmed.split_whitespace();
    let login = parts.next()?.to_string();
    let uid = parts.next().map(String::from);
    Some((login, uid))
}

pub fn authenticate(env: &BTreeMap<String, String>) -> Result<RuntimeIdentity, AuthError> {
    let token = match read_gh_token_status(env) {
        GhTokenStatus::Token(t) => t,
        GhTokenStatus::MissingCli => {
            return Err(AuthError::new(
                5,
                "Install the GitHub CLI, then run gh auth login",
            ));
        }
        GhTokenStatus::SignedOut => {
            return Err(AuthError::new(5, "Run gh auth login"));
        }
    };
    remember_secret(&token);
    let token_hash = sha256_hex(token.as_bytes())[..16].to_string();
    let state_dir = resolve_runtime_state_dir(env, None, true, true).ok();

    if let Some(ref sd) = state_dir {
        if let Some((login, uid)) = read_cached_identity(sd, &token_hash) {
            return Ok(RuntimeIdentity::new(login, uid, token));
        }
    }

    let (login, uid) = query_gh_user(env).unwrap_or_else(|| ("unknown".to_string(), None));
    if login != "unknown" {
        if let Some(ref sd) = state_dir {
            write_cached_identity(sd, &token_hash, &login, uid.as_deref());
        }
    }
    Ok(RuntimeIdentity::new(login, uid, token))
}

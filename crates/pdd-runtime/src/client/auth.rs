// Prompt: prompts/cli/runtime-seam.prompt.md

//! Runtime origin validation, GitHub CLI token lookup, and sandbox-aware
//! state-dir resolution (`#3743`).

use pdd_infra::git::git_root;
use pdd_infra::redact::{cause_text, remember_secret};
use pdd_infra::subprocess::{run_direct_command, write_stderr_safe};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use url::Url;

pub const DEFAULT_RUNTIME_URL: &str = "https://runtime.promptdriven.ai";
pub const CLIENT_VERSION: &str = env!("CARGO_PKG_VERSION");
const GH_TOKEN_TIMEOUT_MS: u64 = 5_000;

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
    matches!(code, "EACCES" | "EPERM" | "EROFS" | "ENOENT" | "ENOTDIR")
}

/// Pure decision inputs matching `plan_runtime_state_dir` in `prompts/cli/runtime-seam.prompt.md`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RuntimeStateDirPlanInput<'a> {
    pub explicit_state_dir: Option<&'a str>,
    pub home: Option<&'a str>,
    pub tmpdir: Option<&'a str>,
    pub uid: Option<&'a str>,
    pub explicit_state: Option<&'a str>,
    pub default_state: Option<&'a str>,
    pub fallback_state: Option<&'a str>,
    pub needs_write: bool,
    pub quiet: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuntimeStateDirPlan {
    pub ok: bool,
    pub state_dir: Option<String>,
    pub used_fallback: bool,
    pub warning: Option<String>,
    pub error_code: Option<&'static str>,
    pub exit_code: i32,
    pub hint: Option<String>,
}

fn join_clean_path(base: &str, suffix: &str) -> String {
    let trimmed = base.trim_end_matches('/');
    if trimmed.is_empty() {
        format!("/{suffix}")
    } else {
        format!("{trimmed}/{suffix}")
    }
}

/// Pure decision function implementing `plan_runtime_state_dir` in `prompts/cli/runtime-seam.prompt.md`.
pub fn plan_runtime_state_dir(input: &RuntimeStateDirPlanInput<'_>) -> RuntimeStateDirPlan {
    fn trim_opt(opt: Option<&str>) -> Option<&str> {
        opt.map(str::trim).filter(|s| !s.is_empty())
    }
    let explicit = trim_opt(input.explicit_state_dir);
    let home = trim_opt(input.home);
    let tmpdir = trim_opt(input.tmpdir);
    let uid = trim_opt(input.uid).unwrap_or("user");

    if let Some(explicit_dir) = explicit {
        return match input.explicit_state {
            Some("symlink") => RuntimeStateDirPlan {
                ok: false,
                state_dir: None,
                used_fallback: false,
                warning: None,
                error_code: Some("symlink_refused"),
                exit_code: 5,
                hint: Some(
                    "Set PDD_STATE_DIR to a real directory (not a symlink) outside the repository."
                        .to_string(),
                ),
            },
            Some("not_dir") => RuntimeStateDirPlan {
                ok: false,
                state_dir: None,
                used_fallback: false,
                warning: None,
                error_code: Some("not_a_directory"),
                exit_code: 5,
                hint: Some("Set PDD_STATE_DIR to a directory outside the repository.".to_string()),
            },
            Some("inside_repo") => RuntimeStateDirPlan {
                ok: false,
                state_dir: None,
                used_fallback: false,
                warning: None,
                error_code: Some("state_dir_inside_repo"),
                exit_code: 2,
                hint: Some(
                    "Set PDD_STATE_DIR to a writable folder outside this repository and rerun."
                        .to_string(),
                ),
            },
            Some("unwritable") if input.needs_write => RuntimeStateDirPlan {
                ok: false,
                state_dir: None,
                used_fallback: false,
                warning: None,
                error_code: Some("explicit_state_dir_unwritable"),
                exit_code: 2,
                hint: Some(
                    "Point PDD_STATE_DIR to a writable folder outside this repository and rerun."
                        .to_string(),
                ),
            },
            _ => RuntimeStateDirPlan {
                ok: true,
                state_dir: Some(explicit_dir.to_string()),
                used_fallback: false,
                warning: None,
                error_code: None,
                exit_code: 0,
                hint: None,
            },
        };
    }

    let Some(home_dir) = home else {
        return RuntimeStateDirPlan {
            ok: false,
            state_dir: None,
            used_fallback: false,
            warning: None,
            error_code: Some("home_missing"),
            exit_code: 5,
            hint: Some(
                "Set HOME or PDD_STATE_DIR to a writable folder outside this repository."
                    .to_string(),
            ),
        };
    };

    let default_dir = join_clean_path(home_dir, ".pdd/runtime");
    match input.default_state {
        Some("symlink") => RuntimeStateDirPlan {
            ok: false,
            state_dir: None,
            used_fallback: false,
            warning: None,
            error_code: Some("symlink_refused"),
            exit_code: 5,
            hint: Some(
                "Remove the symlink or set PDD_STATE_DIR to a real directory outside the repository."
                    .to_string(),
            ),
        },
        Some("not_dir") => RuntimeStateDirPlan {
            ok: false,
            state_dir: None,
            used_fallback: false,
            warning: None,
            error_code: Some("not_a_directory"),
            exit_code: 5,
            hint: Some("Set PDD_STATE_DIR to a directory outside the repository.".to_string()),
        },
        Some("unwritable") => {
            if let Some(tmp_base) = tmpdir {
                if input.fallback_state == Some("symlink") {
                    return RuntimeStateDirPlan {
                        ok: false,
                        state_dir: None,
                        used_fallback: false,
                        warning: None,
                        error_code: Some("symlink_refused"),
                        exit_code: 5,
                        hint: Some(
                            "Remove the symlink or set PDD_STATE_DIR to a real directory outside the repository."
                                .to_string(),
                        ),
                    };
                }
                if input.fallback_state == Some("writable") {
                    let fallback_dir = join_clean_path(tmp_base, &format!("pdd-runtime-{uid}"));
                    let warning = (input.needs_write && !input.quiet).then(|| {
                        format!(
                            "Note: {default_dir} is not writable; using {fallback_dir} for PDD runtime state (override with PDD_STATE_DIR)."
                        )
                    });
                    return RuntimeStateDirPlan {
                        ok: true,
                        state_dir: Some(fallback_dir),
                        used_fallback: true,
                        warning,
                        error_code: None,
                        exit_code: 0,
                        hint: None,
                    };
                }
            }
            if !input.needs_write {
                return RuntimeStateDirPlan {
                    ok: true,
                    state_dir: Some(default_dir),
                    used_fallback: false,
                    warning: None,
                    error_code: None,
                    exit_code: 0,
                    hint: None,
                };
            }
            RuntimeStateDirPlan {
                ok: false,
                state_dir: None,
                used_fallback: false,
                warning: None,
                error_code: Some("state_dir_unwritable"),
                exit_code: 2,
                hint: Some(
                    "Set PDD_STATE_DIR to a writable folder outside this repository and rerun."
                        .to_string(),
                ),
            }
        }
        _ => RuntimeStateDirPlan {
            ok: true,
            state_dir: Some(default_dir),
            used_fallback: false,
            warning: None,
            error_code: None,
            exit_code: 0,
            hint: None,
        },
    }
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

fn create_private_dir_0700(dir: &Path) -> std::io::Result<()> {
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        builder.mode(0o700);
    }
    builder.create(dir)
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

fn tighten_private_mode_0700(dir_path: &Path) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::{MetadataExt, PermissionsExt};
        if fs::set_permissions(dir_path, fs::Permissions::from_mode(0o700)).is_err() {
            return false;
        }
        fs::symlink_metadata(dir_path)
            .map(|m| {
                !m.file_type().is_symlink() && m.file_type().is_dir() && (m.mode() & 0o077) == 0
            })
            .unwrap_or(false)
    }
    #[cfg(not(unix))]
    {
        let _ = dir_path;
        true
    }
}

enum FallbackAllocation {
    Ready(PathBuf),
    SymlinkRefused(PathBuf),
    Unavailable,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedRuntimeStateDir {
    pub path: PathBuf,
    pub used_fallback: bool,
}

fn is_private_mode_0700(dir_path: &Path) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        fs::symlink_metadata(dir_path)
            .map(|m| {
                !m.file_type().is_symlink() && m.file_type().is_dir() && (m.mode() & 0o077) == 0
            })
            .unwrap_or(false)
    }
    #[cfg(not(unix))]
    {
        let _ = dir_path;
        true
    }
}

fn allocate_sandbox_fallback_state_dir(
    env: &BTreeMap<String, String>,
    real_root: Option<&Path>,
    create: bool,
) -> FallbackAllocation {
    let tmp_base = env
        .get("TMPDIR")
        .or_else(|| env.get("TEMP"))
        .or_else(|| env.get("TMP"))
        .map(String::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(std::env::temp_dir);
    let tmp_abs = realish_path(&tmp_base);
    if let Some(root) = real_root {
        if is_path_inside(&tmp_abs, root) {
            return FallbackAllocation::Unavailable;
        }
    }
    #[cfg(unix)]
    let uid_tag = unsafe { libc::geteuid() }.to_string();
    #[cfg(not(unix))]
    let uid_tag = "user".to_string();

    let deterministic = tmp_abs.join(format!("pdd-runtime-{uid_tag}"));
    if let Ok(meta) = fs::symlink_metadata(&deterministic) {
        if meta.file_type().is_symlink() {
            return FallbackAllocation::SymlinkRefused(deterministic);
        }
    }
    if let Some(root) = real_root {
        if is_path_inside(&deterministic, root) {
            return FallbackAllocation::Unavailable;
        }
    }

    let verify_existing = |meta: &fs::Metadata| -> FallbackAllocation {
        if meta.file_type().is_symlink() {
            return FallbackAllocation::SymlinkRefused(deterministic.clone());
        }
        if !meta.file_type().is_dir() {
            return FallbackAllocation::Unavailable;
        }
        if !create {
            return if is_safe_owned_fallback_dir(&deterministic, real_root)
                && is_private_mode_0700(&deterministic)
            {
                FallbackAllocation::Ready(deterministic.clone())
            } else {
                FallbackAllocation::Unavailable
            };
        }
        if is_safe_owned_fallback_dir(&deterministic, real_root)
            && tighten_private_mode_0700(&deterministic)
        {
            return FallbackAllocation::Ready(deterministic.clone());
        }
        FallbackAllocation::Unavailable
    };

    match fs::symlink_metadata(&deterministic) {
        Ok(meta) => return verify_existing(&meta),
        Err(e) if e.kind() == ErrorKind::NotFound => {}
        Err(_) => return FallbackAllocation::Unavailable,
    }
    if !create {
        return FallbackAllocation::Unavailable;
    }

    match create_private_dir_0700(&deterministic) {
        Ok(()) => {
            if is_safe_owned_fallback_dir(&deterministic, real_root)
                && tighten_private_mode_0700(&deterministic)
            {
                FallbackAllocation::Ready(deterministic)
            } else {
                FallbackAllocation::Unavailable
            }
        }
        Err(e) if e.kind() == ErrorKind::AlreadyExists => {
            // Concurrent creator raced on the deterministic directory; re-verify and reuse it.
            match fs::symlink_metadata(&deterministic) {
                Ok(meta) => verify_existing(&meta),
                Err(_) => FallbackAllocation::Unavailable,
            }
        }
        Err(_) => FallbackAllocation::Unavailable,
    }
}

/// Resolve runtime state directory with `#3743` read-only `$HOME` sandbox fallback.
pub fn resolve_runtime_state_dir(
    env: &BTreeMap<String, String>,
    cwd: Option<&Path>,
    needs_write: bool,
    quiet: bool,
) -> Result<PathBuf, (i32, String)> {
    resolve_runtime_state_dir_info(env, cwd, needs_write, quiet).map(|r| r.path)
}

/// Resolve runtime state directory and report whether a temporary fallback was selected.
pub fn resolve_runtime_state_dir_info(
    env: &BTreeMap<String, String>,
    cwd: Option<&Path>,
    needs_write: bool,
    quiet: bool,
) -> Result<ResolvedRuntimeStateDir, (i32, String)> {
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
                        "Refusing symlinked PDD state directory: {}. Set PDD_STATE_DIR to a real directory outside the repository.",
                        explicit_dir.display()
                    ),
                ));
            }
            if !meta.file_type().is_dir() {
                return Err((
                    5,
                    format!(
                        "PDD state directory path is not a directory: {}. Set PDD_STATE_DIR to a directory outside the repository.",
                        explicit_dir.display()
                    ),
                ));
            }
        }
        if let Some(ref root) = real_root {
            if is_path_inside(&explicit_dir, root) {
                return Err((
                    2,
                    "PDD_STATE_DIR is inside this repository. pdd keeps run state outside the repo. Set PDD_STATE_DIR to a writable folder outside this repository and rerun.".to_string(),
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
        return Ok(ResolvedRuntimeStateDir {
            path: explicit_dir,
            used_fallback: false,
        });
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
                "Could not determine HOME directory for PDD state. Set HOME or PDD_STATE_DIR to a writable folder outside this repository.".to_string(),
            )
        })?;
    let default_dir = home.join(".pdd").join("runtime");

    if let Ok(meta) = fs::symlink_metadata(&default_dir) {
        if meta.file_type().is_symlink() {
            return Err((
                5,
                format!(
                    "Refusing symlinked PDD state directory: {}. Remove the symlink or set PDD_STATE_DIR to a real directory outside the repository.",
                    default_dir.display()
                ),
            ));
        }
        if !meta.file_type().is_dir() {
            return Err((
                5,
                format!(
                    "PDD state directory path is not a directory: {}. Set PDD_STATE_DIR to a directory outside the repository.",
                    default_dir.display()
                ),
            ));
        }
    }

    match probe_state_dir_writable(&default_dir) {
        Ok(()) => Ok(ResolvedRuntimeStateDir {
            path: default_dir,
            used_fallback: false,
        }),
        Err(code) if is_sandbox_fs_error_code(code) => {
            match allocate_sandbox_fallback_state_dir(env, real_root.as_deref(), needs_write) {
                FallbackAllocation::Ready(fallback_dir) => {
                    if needs_write && !quiet {
                        write_stderr_safe(&format!(
                            "Note: {} is not writable ({code}); using {} for PDD runtime state (override with PDD_STATE_DIR).\n",
                            default_dir.display(),
                            fallback_dir.display()
                        ));
                    }
                    Ok(ResolvedRuntimeStateDir {
                        path: fallback_dir,
                        used_fallback: true,
                    })
                }
                FallbackAllocation::SymlinkRefused(bad_path) => Err((
                    5,
                    format!(
                        "Refusing symlinked PDD fallback state directory: {}. Remove the symlink or set PDD_STATE_DIR to a real directory outside the repository.",
                        bad_path.display()
                    ),
                )),
                FallbackAllocation::Unavailable => {
                    if !needs_write {
                        return Ok(ResolvedRuntimeStateDir {
                            path: default_dir,
                            used_fallback: false,
                        });
                    }
                    Err((
                        2,
                        format!(
                            "Cannot write PDD runtime state directory \"{}\" ({code}), and temporary fallback is unavailable. Set PDD_STATE_DIR to a writable folder outside this repository and rerun.",
                            default_dir.display()
                        ),
                    ))
                }
            }
        }
        Err(_) => Ok(ResolvedRuntimeStateDir {
            path: default_dir,
            used_fallback: false,
        }),
    }
}
pub fn repo_state_key(real_root: &Path) -> String {
    let canonical = fs::canonicalize(real_root).unwrap_or_else(|_| real_root.to_path_buf());
    let digest = sha256_hex(canonical.to_string_lossy().as_bytes());
    digest[..16].to_string()
}

pub fn read_gh_token(env: &BTreeMap<String, String>) -> Option<String> {
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let args = vec!["auth".to_string(), "token".to_string()];
    let out = run_direct_command("gh", &args, &cwd, env, GH_TOKEN_TIMEOUT_MS);
    if out.spawn_error().is_none() && out.exit_code() == Some(0) {
        let tok = out.stdout().trim();
        if !tok.is_empty() {
            remember_secret(tok);
            return Some(tok.to_string());
        }
    }
    for key in ["GH_TOKEN", "GITHUB_TOKEN"] {
        if let Some(val) = env.get(key).map(|s| s.trim()).filter(|s| !s.is_empty()) {
            remember_secret(val);
            return Some(val.to_string());
        }
    }
    None
}

#[cfg(test)]
mod readonly_home_state_dir_tests {
    use super::*;

    #[test]
    fn plan_runtime_state_dir_covers_all_story_criteria() {
        // 1. Explicit writable control
        let p1 = plan_runtime_state_dir(&RuntimeStateDirPlanInput {
            explicit_state_dir: Some("/var/pdd-state"),
            home: Some("/sandbox/ro-home"),
            tmpdir: Some("/tmp/rw"),
            uid: Some("1000"),
            explicit_state: Some("writable"),
            default_state: Some("unwritable"),
            fallback_state: Some("writable"),
            needs_write: true,
            quiet: false,
        });
        assert!(p1.ok && !p1.used_fallback && p1.exit_code == 0 && p1.warning.is_none());
        assert_eq!(p1.state_dir.as_deref(), Some("/var/pdd-state"));

        // 2. Read-only HOME + writable TMPDIR fallback
        let p2 = plan_runtime_state_dir(&RuntimeStateDirPlanInput {
            home: Some("/sandbox/ro-home"),
            tmpdir: Some("/tmp/rw"),
            uid: Some("1000"),
            default_state: Some("unwritable"),
            fallback_state: Some("writable"),
            needs_write: true,
            ..Default::default()
        });
        assert!(p2.ok && p2.used_fallback && p2.exit_code == 0);
        assert_eq!(p2.state_dir.as_deref(), Some("/tmp/rw/pdd-runtime-1000"));
        assert!(p2.warning.as_deref().unwrap().contains("PDD_STATE_DIR"));

        // 3. Both HOME and TMPDIR unwritable
        let p3 = plan_runtime_state_dir(&RuntimeStateDirPlanInput {
            home: Some("/sandbox/ro-home"),
            tmpdir: Some("/tmp/ro"),
            uid: Some("1000"),
            default_state: Some("unwritable"),
            fallback_state: Some("unwritable"),
            needs_write: true,
            ..Default::default()
        });
        assert!(!p3.ok && p3.exit_code == 2 && p3.error_code == Some("state_dir_unwritable"));
        assert!(p3.hint.as_deref().unwrap().contains("PDD_STATE_DIR"));

        // 4. Explicit unwritable PDD_STATE_DIR never falls back
        let p4 = plan_runtime_state_dir(&RuntimeStateDirPlanInput {
            explicit_state_dir: Some("/ro/state"),
            home: Some("/sandbox/ro-home"),
            tmpdir: Some("/tmp/rw"),
            explicit_state: Some("unwritable"),
            fallback_state: Some("writable"),
            needs_write: true,
            ..Default::default()
        });
        assert!(!p4.ok && !p4.used_fallback && p4.exit_code == 2);
        assert_eq!(p4.error_code, Some("explicit_state_dir_unwritable"));

        // 5. Symlink and inside_repo refused
        let p5 = plan_runtime_state_dir(&RuntimeStateDirPlanInput {
            explicit_state_dir: Some("/tmp/link"),
            explicit_state: Some("symlink"),
            needs_write: true,
            ..Default::default()
        });
        assert!(!p5.ok && p5.exit_code == 5 && p5.error_code == Some("symlink_refused"));

        let p5b = plan_runtime_state_dir(&RuntimeStateDirPlanInput {
            home: Some("/sandbox/ro-home"),
            tmpdir: Some("/repo/tmp"),
            default_state: Some("unwritable"),
            fallback_state: Some("inside_repo"),
            needs_write: true,
            ..Default::default()
        });
        assert!(!p5b.ok && p5b.exit_code == 2 && p5b.error_code == Some("state_dir_unwritable"));

        // 6. Read-only mode reuses existing fallback quietly or keeps default when absent
        let p6a = plan_runtime_state_dir(&RuntimeStateDirPlanInput {
            home: Some("/sandbox/ro-home"),
            tmpdir: Some("/tmp/rw"),
            uid: Some("1000"),
            default_state: Some("unwritable"),
            fallback_state: Some("writable"),
            needs_write: false,
            ..Default::default()
        });
        assert!(p6a.ok && p6a.used_fallback && p6a.warning.is_none());

        let p6b = plan_runtime_state_dir(&RuntimeStateDirPlanInput {
            home: Some("/sandbox/ro-home"),
            tmpdir: Some("/tmp/rw"),
            uid: Some("1000"),
            default_state: Some("unwritable"),
            fallback_state: Some("absent"),
            needs_write: false,
            ..Default::default()
        });
        assert!(
            p6b.ok
                && !p6b.used_fallback
                && p6b.state_dir.as_deref() == Some("/sandbox/ro-home/.pdd/runtime")
        );
    }

    #[cfg(unix)]
    #[test]
    fn resolve_runtime_state_dir_handles_real_readonly_home_and_readonly_tmpdir() {
        use std::os::unix::fs::PermissionsExt;
        let tmp = tempfile::tempdir().unwrap();
        let ro_home = tmp.path().join("ro-home");
        let rw_tmp = tmp.path().join("rw-tmp");
        let ro_tmp = tmp.path().join("ro-tmp");
        let explicit_rw = tmp.path().join("explicit-rw");
        fs::create_dir_all(&ro_home).unwrap();
        fs::create_dir_all(&rw_tmp).unwrap();
        fs::create_dir_all(&ro_tmp).unwrap();
        fs::create_dir_all(&explicit_rw).unwrap();
        fs::set_permissions(&ro_home, fs::Permissions::from_mode(0o555)).unwrap();
        fs::set_permissions(&ro_tmp, fs::Permissions::from_mode(0o555)).unwrap();

        // 1. Read-only HOME + writable TMPDIR -> safe 0700 fallback under rw_tmp
        let mut env = BTreeMap::new();
        env.insert("HOME".to_string(), ro_home.to_string_lossy().into_owned());
        env.insert("TMPDIR".to_string(), rw_tmp.to_string_lossy().into_owned());
        let resolved = resolve_runtime_state_dir(&env, None, true, true)
            .expect("should fall back to writable TMPDIR");
        assert!(resolved.starts_with(fs::canonicalize(&rw_tmp).unwrap()));
        let meta = fs::symlink_metadata(&resolved).unwrap();
        assert!(meta.is_dir() && !meta.file_type().is_symlink());
        assert_eq!(meta.permissions().mode() & 0o777, 0o700);

        // 2. Explicit writable PDD_STATE_DIR control -> used directly
        let mut env_explicit = env.clone();
        env_explicit.insert(
            "PDD_STATE_DIR".to_string(),
            explicit_rw.to_string_lossy().into_owned(),
        );
        let res_explicit = resolve_runtime_state_dir(&env_explicit, None, true, true).unwrap();
        assert_eq!(res_explicit, explicit_rw);

        // 3. Explicit unwritable PDD_STATE_DIR -> fails closed with exit 2 (no fallback!)
        let mut env_bad_explicit = env.clone();
        env_bad_explicit.insert(
            "PDD_STATE_DIR".to_string(),
            ro_home.join("nested").to_string_lossy().into_owned(),
        );
        let (code, msg) = resolve_runtime_state_dir(&env_bad_explicit, None, true, true)
            .expect_err("unwritable explicit PDD_STATE_DIR must fail");
        assert_eq!(code, 2);
        assert!(msg.contains("PDD_STATE_DIR"), "got: {msg}");

        // 4. Both HOME and TMPDIR read-only -> fails closed with exit 2 and PDD_STATE_DIR guidance
        let mut env_both_ro = BTreeMap::new();
        env_both_ro.insert("HOME".to_string(), ro_home.to_string_lossy().into_owned());
        env_both_ro.insert("TMPDIR".to_string(), ro_tmp.to_string_lossy().into_owned());
        let (code2, msg2) = resolve_runtime_state_dir(&env_both_ro, None, true, true)
            .expect_err("both HOME and TMPDIR read-only must fail");
        assert_eq!(code2, 2);
        assert!(msg2.contains("PDD_STATE_DIR"), "got: {msg2}");

        // Restore permissions for tempdir cleanup
        let _ = fs::set_permissions(&ro_home, fs::Permissions::from_mode(0o755));
        let _ = fs::set_permissions(&ro_tmp, fs::Permissions::from_mode(0o755));
    }
}

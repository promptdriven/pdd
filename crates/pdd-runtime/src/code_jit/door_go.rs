// Prompt: prompts/cli/code-space-jit.prompt.md

//! Temporary-copy Go adapter builder for the shared `pdd.door.v2` Host protocol.
//!
//! Copies verified Go module inputs into an owned temporary directory (default
//! `target/pdd-door-go`), establishes ownership via `.pdd-door-managed` before pruning or writing,
//! enforces 2-level in-process + cross-process locking, rejects symlinks and escaping `replace`
//! / `go.work` directives, verifies pinned SHA-256 `file_hashes` fail-closed across every compiled
//! Go module file from a single in-memory read, rewrites swapped `prompt`/`database` functions
//! (supporting both SQL helper functions and standard `database/sql` handles) and non-shadowed
//! `time.Now()`/`time.Since()`/`time.Until()` calls via Go's stdlib `go/parser`, `go/ast`, and
//! `go/format`, writes only changed files with an isolated `GOCACHE` for incremental builds,
//! keeps builds offline by default (`GOPROXY=off`, `GOSUMDB=off`, `GOWORK=off`,
//! `GOTOOLCHAIN=local` unless `PDD_DOOR_ALLOW_NETWORK=1` is set), isolates the NDJSON wire FD
//! from `os.Stdin`/`os.Stdout`, and compiles the persistent `pdd_door` binary.

use super::door::{validate_setup, DoorSetup};
use super::executor::error;
use serde_json::{json, Map, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    env, fs, io,
    path::{Component, Path, PathBuf},
    process::{Command, Stdio},
    sync::{Condvar, Mutex, OnceLock},
};

pub const DOOR_BUILD_GO_ARG: &str = "__pdd-door-build-go";
pub const GO_DOOR_REL_DIR: &str = "target/pdd-door-go";
const MANAGED_MARKER_FILE: &str = ".pdd-door-managed";
const MANAGED_MARKER_CONTENT: &[u8] = b"pdd.door.v2.go\n";
const OUT_DIR_GITIGNORE_FILE: &str = ".gitignore";
const OUT_DIR_GITIGNORE_CONTENT: &[u8] = b"# Managed by PDD Go door adapter\n*\n";

const MAX_HASHED_FILE_BYTES: u64 = 16 * 1024 * 1024;
const MAX_TOTAL_HASHED_BYTES: u64 = 32 * 1024 * 1024;
const MAX_HASHED_FILES: usize = 512;

pub fn go_door_binary_rel_path() -> &'static str {
    if cfg!(windows) {
        "target/pdd-door-go/bin/pdd_door.exe"
    } else {
        "target/pdd-door-go/bin/pdd_door"
    }
}

#[derive(Debug, Clone)]
pub struct GoDoorPrepared {
    pub out_dir: PathBuf,
    pub binary_path: PathBuf,
    pub module_path: String,
    pub main_pkg_rel: String,
    pub rewritten_files: Vec<String>,
    pub use_vendor: bool,
    pub has_go_sum: bool,
    pub pinned: bool,
}

static ACTIVE_GO_OUT_DIRS: OnceLock<(Mutex<BTreeSet<PathBuf>>, Condvar)> = OnceLock::new();

struct InProcessOutDirLock {
    key: PathBuf,
}

impl InProcessOutDirLock {
    fn acquire(key: PathBuf) -> Self {
        let (mtx, cv) =
            ACTIVE_GO_OUT_DIRS.get_or_init(|| (Mutex::new(BTreeSet::new()), Condvar::new()));
        let mut guard = mtx
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        while guard.contains(&key) {
            guard = cv
                .wait(guard)
                .unwrap_or_else(std::sync::PoisonError::into_inner);
        }
        guard.insert(key.clone());
        Self { key }
    }
}

impl Drop for InProcessOutDirLock {
    fn drop(&mut self) {
        if let Some((mtx, cv)) = ACTIVE_GO_OUT_DIRS.get() {
            let mut guard = mtx
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            guard.remove(&self.key);
            cv.notify_all();
        }
    }
}

struct OutDirLockGuard {
    _marker_file: fs::File,
    _file: fs::File,
    _proc: InProcessOutDirLock,
}

fn stable_lock_root() -> io::Result<PathBuf> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::{DirBuilderExt, MetadataExt};
        extern "C" {
            fn geteuid() -> u32;
        }
        // SAFETY: `geteuid()` is a standard POSIX syscall with no preconditions.
        let uid = unsafe { geteuid() };
        let base = if fs::metadata("/tmp").is_ok_and(|m| m.is_dir()) {
            PathBuf::from("/tmp")
        } else {
            env::temp_dir()
        };
        let lock_root = base.join(format!("pdd-door-go-locks-uid-{uid}"));
        match fs::symlink_metadata(&lock_root) {
            Ok(meta) => {
                if meta.file_type().is_symlink() || !meta.is_dir() || meta.uid() != uid {
                    return Err(error("permission"));
                }
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                let mut builder = fs::DirBuilder::new();
                builder.mode(0o700);
                match builder.create(&lock_root) {
                    Ok(()) => {}
                    Err(e2) if e2.kind() == io::ErrorKind::AlreadyExists => {
                        let meta = fs::symlink_metadata(&lock_root)?;
                        if meta.file_type().is_symlink() || !meta.is_dir() || meta.uid() != uid {
                            return Err(error("permission"));
                        }
                    }
                    Err(e2) => return Err(e2),
                }
            }
            Err(e) => return Err(e),
        }
        Ok(lock_root)
    }
    #[cfg(not(unix))]
    {
        let lock_root = env::temp_dir().join("pdd-door-go-locks");
        fs::create_dir_all(&lock_root)?;
        Ok(lock_root)
    }
}

fn lock_file_exclusive(file: &fs::File) -> io::Result<()> {
    #[cfg(unix)]
    {
        use std::os::unix::io::AsRawFd;
        let fd = file.as_raw_fd();
        loop {
            // SAFETY: `fd` is a valid open file descriptor for the lifetime of `file`.
            let rc = unsafe { libc::flock(fd, libc::LOCK_EX) };
            if rc == 0 {
                return Ok(());
            }
            let err = io::Error::last_os_error();
            if err.kind() == io::ErrorKind::Interrupted {
                continue;
            }
            return Err(err);
        }
    }
    #[cfg(windows)]
    {
        use std::os::windows::io::AsRawHandle;
        #[repr(C)]
        struct Overlapped {
            internal: usize,
            internal_high: usize,
            offset: u32,
            offset_high: u32,
            h_event: *mut std::ffi::c_void,
        }
        extern "system" {
            fn LockFileEx(
                h_file: *mut std::ffi::c_void,
                dw_flags: u32,
                dw_reserved: u32,
                n_bytes_low: u32,
                n_bytes_high: u32,
                lp_overlapped: *mut Overlapped,
            ) -> i32;
        }
        const LOCKFILE_EXCLUSIVE_LOCK: u32 = 0x0000_0002;
        let mut ov = Overlapped {
            internal: 0,
            internal_high: 0,
            offset: 0,
            offset_high: 0,
            h_event: std::ptr::null_mut(),
        };
        // SAFETY: valid handle & zeroed OVERLAPPED struct.
        let rc = unsafe {
            LockFileEx(
                file.as_raw_handle(),
                LOCKFILE_EXCLUSIVE_LOCK,
                0,
                1,
                0,
                &mut ov,
            )
        };
        if rc == 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(())
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = file;
        Ok(())
    }
}

fn strip_windows_verbatim(p: PathBuf) -> PathBuf {
    #[cfg(windows)]
    {
        if let Some(s) = p.to_str() {
            if let Some(rest) = s.strip_prefix(r"\\?\UNC\") {
                return PathBuf::from(format!(r"\\{rest}"));
            }
            if let Some(rest) = s.strip_prefix(r"\\?\") {
                return PathBuf::from(rest);
            }
        }
    }
    p
}

fn normalize_lexical_path(p: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in p.components() {
        match comp {
            Component::CurDir => {}
            other => out.push(other.as_os_str()),
        }
    }
    out
}

fn normalize_rel(raw: &str) -> String {
    let replaced = raw.replace('\\', "/");
    let trimmed = replaced.trim_start_matches("./");
    let parts: Vec<&str> = trimmed
        .split('/')
        .filter(|s| !s.is_empty() && *s != ".")
        .collect();
    parts.join("/")
}

fn is_safe_rel_path(path: &str) -> bool {
    if path.is_empty()
        || path.contains('\0')
        || Path::new(path).is_absolute()
        || path.starts_with('/')
        || path.starts_with('\\')
    {
        return false;
    }
    let bytes = path.as_bytes();
    if bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' {
        return false;
    }
    !path.split(['/', '\\']).any(|seg| seg == "..")
}

fn dir_contains_managed_marker(dir: &Path) -> bool {
    let marker = dir.join(MANAGED_MARKER_FILE);
    let Ok(meta) = fs::symlink_metadata(&marker) else {
        return false;
    };
    if meta.file_type().is_symlink() || !meta.is_file() {
        return false;
    }
    fs::read(&marker)
        .is_ok_and(|bytes| bytes == MANAGED_MARKER_CONTENT || bytes == b"pdd.door.v2.rust\n")
}

fn dir_contains_go_managed_marker(dir: &Path) -> bool {
    let marker = dir.join(MANAGED_MARKER_FILE);
    let Ok(meta) = fs::symlink_metadata(&marker) else {
        return false;
    };
    if meta.file_type().is_symlink() || !meta.is_file() {
        return false;
    }
    fs::read(&marker).is_ok_and(|bytes| bytes == MANAGED_MARKER_CONTENT)
}

fn has_nested_managed_descendant(dir: &Path, depth: usize) -> io::Result<bool> {
    if depth > 16 {
        return Ok(false);
    }
    let entries = match fs::read_dir(dir) {
        Ok(e) => e,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(false),
        Err(e) => return Err(e),
    };
    for entry in entries {
        let entry = entry?;
        let path = entry.path();
        let meta = fs::symlink_metadata(&path)?;
        if meta.file_type().is_symlink() {
            continue;
        }
        if meta.is_dir() {
            if dir_contains_managed_marker(&path) {
                return Ok(true);
            }
            if has_nested_managed_descendant(&path, depth + 1)? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

fn acquire_out_dir_lock(
    canon_project: &Path,
    out_dir: &Path,
) -> io::Result<(PathBuf, OutDirLockGuard)> {
    let lexical = if out_dir.is_absolute() {
        out_dir.to_path_buf()
    } else {
        canon_project.join(out_dir)
    };
    let abs_key = normalize_lexical_path(&lexical);
    let proc_lock = InProcessOutDirLock::acquire(abs_key.clone());

    let lock_root = stable_lock_root()?;
    let lock_hash = hex::encode(Sha256::digest(abs_key.to_string_lossy().as_bytes()));
    let lock_path = lock_root.join(format!("{lock_hash}.lock"));
    let lock_file = fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .read(true)
        .write(true)
        .open(&lock_path)?;
    lock_file_exclusive(&lock_file)?;

    // Global hierarchy lock across project root to prevent overlapping parent/child claims.
    let proj_hash = hex::encode(Sha256::digest(canon_project.to_string_lossy().as_bytes()));
    let hier_lock_path = lock_root.join(format!("proj-{proj_hash}.lock"));
    let hier_lock = fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .read(true)
        .write(true)
        .open(&hier_lock_path)?;
    lock_file_exclusive(&hier_lock)?;

    let canon_out = validate_and_claim_out_dir(canon_project, out_dir)?;
    drop(hier_lock);

    let marker_path = canon_out.join(MANAGED_MARKER_FILE);
    let marker_file = fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open(&marker_path)?;
    lock_file_exclusive(&marker_file)?;

    reject_symlinks_under(&canon_out, 0)?;

    Ok((
        canon_out,
        OutDirLockGuard {
            _marker_file: marker_file,
            _file: lock_file,
            _proc: proc_lock,
        },
    ))
}

fn reject_symlinks_under(dir: &Path, depth: usize) -> io::Result<()> {
    if depth > 64 {
        return Err(error("permission"));
    }
    let entries = match fs::read_dir(dir) {
        Ok(e) => e,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(e),
    };
    for entry in entries {
        let entry = entry?;
        let path = entry.path();
        let meta = fs::symlink_metadata(&path)?;
        if meta.file_type().is_symlink() {
            return Err(error("permission"));
        }
        if meta.is_dir() {
            reject_symlinks_under(&path, depth + 1)?;
        }
    }
    Ok(())
}

/// Validates that a CLI `--out` path is under `target/pdd-door-go` (or `target/pdd-door-go-*`),
/// never `target/debug`, `target/release`, `target/pdd-door`, or any unrelated directory.
pub(crate) fn is_safe_go_cli_out_rel(raw: &str) -> bool {
    if !is_safe_rel_path(raw) {
        return false;
    }
    let norm = normalize_rel(raw);
    let parts: Vec<&str> = norm.split('/').collect();
    parts.len() >= 2
        && parts[0] == "target"
        && (parts[1] == "pdd-door-go" || parts[1].starts_with("pdd-door-go-"))
        && parts
            .iter()
            .all(|p| !p.is_empty() && *p != "." && *p != "..")
}

fn resolve_safe_cli_out_dir(canon_project: &Path, out_rel: &str) -> io::Result<PathBuf> {
    if !is_safe_go_cli_out_rel(out_rel) {
        return Err(error("permission"));
    }
    let mut cur = canon_project.to_path_buf();
    for seg in out_rel.split('/') {
        cur.push(seg);
        if let Ok(meta) = fs::symlink_metadata(&cur) {
            if meta.file_type().is_symlink() {
                return Err(error("permission"));
            }
            let canon = strip_windows_verbatim(fs::canonicalize(&cur)?);
            if !canon.starts_with(canon_project) || canon == canon_project {
                return Err(error("permission"));
            }
        }
    }
    Ok(cur)
}

fn resolve_deepest_canonical(path: &Path) -> io::Result<PathBuf> {
    let mut existing = path.to_path_buf();
    let mut suffix: Vec<std::ffi::OsString> = Vec::new();
    while !existing.exists() {
        let Some(name) = existing.file_name() else {
            break;
        };
        suffix.push(name.to_os_string());
        if !existing.pop() {
            break;
        }
    }
    let mut resolved = if existing.exists() {
        strip_windows_verbatim(fs::canonicalize(&existing)?)
    } else {
        normalize_lexical_path(path)
    };
    for seg in suffix.into_iter().rev() {
        resolved.push(seg);
    }
    Ok(resolved)
}

fn check_protected_out_dir(canon_project: &Path, candidate: &Path) -> io::Result<()> {
    if candidate == canon_project || canon_project.starts_with(candidate) {
        return Err(error("permission"));
    }
    for protected in [
        canon_project.join(".git"),
        canon_project.join(".pdd"),
        canon_project.join("cmd"),
        canon_project.join("pkg"),
        canon_project.join("internal"),
        canon_project.join("vendor"),
        canon_project.join("target/debug"),
        canon_project.join("target/release"),
        canon_project.join("target/pdd-door"),
    ] {
        if candidate == protected
            || candidate.starts_with(&protected)
            || protected.starts_with(candidate)
        {
            return Err(error("permission"));
        }
    }
    let mut anc = candidate.parent();
    while let Some(parent_dir) = anc {
        if dir_contains_managed_marker(parent_dir) {
            return Err(error("permission"));
        }
        anc = parent_dir.parent();
    }
    Ok(())
}

fn validate_and_claim_out_dir(canon_project: &Path, out_dir: &Path) -> io::Result<PathBuf> {
    if out_dir.as_os_str().is_empty() {
        return Err(error("permission"));
    }
    if out_dir
        .components()
        .any(|c| matches!(c, Component::ParentDir))
    {
        return Err(error("permission"));
    }
    let lexical = if out_dir.is_absolute() {
        out_dir.to_path_buf()
    } else {
        canon_project.join(out_dir)
    };
    let abs_out = normalize_lexical_path(&lexical);
    check_protected_out_dir(canon_project, &abs_out)?;
    // Canonicalize the deepest existing ancestor BEFORE creating directories so symlinked
    // aliases pointing back into protected project dirs (e.g. `/tmp/link_to_repo/target/debug`)
    // are caught before `create_dir_all`.
    let resolved_out = resolve_deepest_canonical(&abs_out)?;
    check_protected_out_dir(canon_project, &resolved_out)?;
    let mut walk = PathBuf::new();
    for comp in abs_out.components() {
        walk.push(comp);
        if let Ok(meta) = fs::symlink_metadata(&walk) {
            if meta.file_type().is_symlink() {
                let inside_project = walk.starts_with(canon_project);
                let is_target_or_child = walk == abs_out;
                if inside_project || is_target_or_child {
                    return Err(error("permission"));
                }
            }
        }
    }
    if let Ok(meta) = fs::symlink_metadata(&resolved_out) {
        if meta.file_type().is_symlink() || !meta.is_dir() {
            return Err(error("permission"));
        }
        if has_nested_managed_descendant(&resolved_out, 0)? {
            return Err(error("permission"));
        }
        if !dir_contains_go_managed_marker(&resolved_out) {
            let is_empty = fs::read_dir(&resolved_out)?.next().is_none();
            if !is_empty {
                return Err(error("permission"));
            }
        }
    } else {
        fs::create_dir_all(&resolved_out)?;
    }
    let canon_out = strip_windows_verbatim(fs::canonicalize(&resolved_out)?);
    check_protected_out_dir(canon_project, &canon_out)?;
    let marker_path = canon_out.join(MANAGED_MARKER_FILE);
    match fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&marker_path)
    {
        Ok(mut f) => {
            use std::io::Write as _;
            f.write_all(MANAGED_MARKER_CONTENT)?;
            f.sync_all().ok();
        }
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {
            let meta = fs::symlink_metadata(&marker_path)?;
            if meta.file_type().is_symlink() || !meta.is_file() {
                return Err(error("permission"));
            }
            let existing = fs::read(&marker_path)?;
            if existing != MANAGED_MARKER_CONTENT {
                return Err(error("permission"));
            }
        }
        Err(e) => return Err(e),
    }
    let _ = write_safe_rel_if_changed(
        &canon_out,
        OUT_DIR_GITIGNORE_FILE,
        OUT_DIR_GITIGNORE_CONTENT,
    );
    Ok(canon_out)
}

/// Entrypoint for `pdd __pdd-door-build-go [--out target/pdd-door-go[/<subdir>]]`.
/// Reads `DoorSetup` JSON from the path in `PDD_DOOR_SETUP` and builds `pdd_door` in `cwd`.
pub fn run_go_door_build_cli(cwd: &Path, args: &[String]) -> io::Result<()> {
    let mut out_rel = GO_DOOR_REL_DIR.to_owned();
    let mut idx = 0usize;
    while idx < args.len() {
        match args[idx].as_str() {
            "--out" => {
                let Some(val) = args.get(idx + 1) else {
                    return Err(error("door-invalid-setup"));
                };
                if !is_safe_go_cli_out_rel(val) {
                    return Err(error("permission"));
                }
                out_rel = normalize_rel(val);
                idx += 2;
            }
            _ => return Err(error("door-invalid-setup")),
        }
    }
    let setup_path = env::var("PDD_DOOR_SETUP").map_err(|_| error("door-invalid-setup"))?;
    let raw = fs::read(&setup_path)?;
    let setup: DoorSetup = serde_json::from_slice(&raw).map_err(|_| error("door-invalid-setup"))?;
    let canon_cwd = strip_windows_verbatim(fs::canonicalize(cwd)?);
    let out_dir = resolve_safe_cli_out_dir(&canon_cwd, &out_rel)?;
    build_go_door(&canon_cwd, &setup, &out_dir)?;
    Ok(())
}

fn is_executable_file(path: &Path) -> bool {
    let Ok(meta) = fs::metadata(path) else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        true
    }
}

/// Finds the `go` executable on absolute `PATH` entries (or `$HOME/toolchains/go/bin/go`).
pub fn find_go_binary() -> Option<PathBuf> {
    let bin_name = if cfg!(windows) { "go.exe" } else { "go" };
    if let Some(path_var) = env::var_os("PATH") {
        for dir in env::split_paths(&path_var) {
            if dir.as_os_str().is_empty() || !dir.is_absolute() {
                continue;
            }
            let cand = dir.join(bin_name);
            if is_executable_file(&cand) {
                return Some(cand);
            }
        }
    }
    if let Some(home) = env::var_os("HOME") {
        let home_path = PathBuf::from(home);
        if home_path.is_absolute() {
            let cand = home_path.join("toolchains/go/bin").join(bin_name);
            if is_executable_file(&cand) {
                return Some(cand);
            }
        }
    }
    None
}

/// Rejects any project file path that would clobber or inject into PDD's reserved
/// internal directories/files inside `out_dir` (`.pdd-rt`, `.pdd-gen`, `.pdd-cmd`,
/// `.gocache`, `bin`, `.pdd-door-managed`, `vendor/pdd.local`, or generated bridge/main files).
fn is_reserved_out_rel(raw: &str) -> bool {
    let norm = normalize_rel(raw);
    if norm.is_empty() {
        return true;
    }
    let parts: Vec<String> = norm.split('/').map(|s| s.to_ascii_lowercase()).collect();
    let first = parts[0].as_str();
    if matches!(
        first,
        ".pdd-rt" | ".pdd-gen" | ".pdd-cmd" | ".gocache" | "bin" | ".pdd-door-managed"
    ) {
        return true;
    }
    if first == "vendor" && parts.get(1).map(String::as_str) == Some("pdd.local") {
        return true;
    }
    let last = parts.last().map(String::as_str).unwrap_or("");
    matches!(
        last,
        "pdd_door_bridge_gen.go"
            | "pdd_door_main_gen.go"
            | "000_pdd_door_wire_init_gen.go"
            | "pdd_door_wire_dep_gen.go"
    )
}

// ============================================================================
// Go Module / Workspace Parsing & Single-Read SHA-256 Pinning
// ============================================================================

#[derive(Debug, Clone, Default)]
struct ParsedGoMod {
    module_path: String,
    local_replaces: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ModTok {
    Word(String),
    LParen,
    RParen,
    Arrow,
    Newline,
}

fn lex_go_mod_file(text: &str) -> io::Result<Vec<ModTok>> {
    let mut out = Vec::new();
    let chars: Vec<char> = text.chars().collect();
    let mut i = 0usize;
    while i < chars.len() {
        let c = chars[i];
        if c == '\r' || c == '\n' {
            out.push(ModTok::Newline);
            i += 1;
            continue;
        }
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        if c == '/' && i + 1 < chars.len() && chars[i + 1] == '/' {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
            continue;
        }
        if c == '(' {
            out.push(ModTok::LParen);
            i += 1;
            continue;
        }
        if c == ')' {
            out.push(ModTok::RParen);
            i += 1;
            continue;
        }
        if c == '=' && i + 1 < chars.len() && chars[i + 1] == '>' {
            out.push(ModTok::Arrow);
            i += 2;
            continue;
        }
        if c == '"' || c == '`' {
            let q = c;
            i += 1;
            let mut val = String::new();
            let mut closed = false;
            while i < chars.len() {
                if q == '"' && chars[i] == '\\' {
                    if i + 1 >= chars.len() {
                        return Err(error("door-invalid-setup"));
                    }
                    match chars[i + 1] {
                        '\\' => val.push('\\'),
                        '"' => val.push('"'),
                        // Fail closed on Go string escapes (\xHH, \uHHHH, \UHHHHHHHH, octal \NNN, etc.)
                        // so quoted directives cannot obfuscate `pdd.local/doorrt` or escape paths.
                        _ => return Err(error("door-invalid-setup")),
                    }
                    i += 2;
                    continue;
                }
                if chars[i] == q {
                    i += 1;
                    closed = true;
                    break;
                }
                if q == '"' && (chars[i] == '\n' || chars[i] == '\r') {
                    return Err(error("door-invalid-setup"));
                }
                val.push(chars[i]);
                i += 1;
            }
            if !closed {
                return Err(error("door-invalid-setup"));
            }
            out.push(ModTok::Word(val));
            continue;
        }
        let start = i;
        while i < chars.len() {
            let ch = chars[i];
            if ch.is_whitespace()
                || ch == '('
                || ch == ')'
                || ch == '"'
                || ch == '`'
                || (ch == '/' && i + 1 < chars.len() && chars[i + 1] == '/')
                || (ch == '=' && i + 1 < chars.len() && chars[i + 1] == '>')
            {
                break;
            }
            i += 1;
        }
        let raw: String = chars[start..i].iter().collect();
        out.push(ModTok::Word(raw));
    }
    Ok(out)
}

fn split_go_mod_tokens(line: &str) -> Vec<String> {
    lex_go_mod_file(line)
        .unwrap_or_default()
        .into_iter()
        .filter_map(|t| match t {
            ModTok::Word(w) => Some(w),
            ModTok::LParen => Some("(".into()),
            ModTok::RParen => Some(")".into()),
            ModTok::Arrow => Some("=>".into()),
            ModTok::Newline => None,
        })
        .collect()
}

fn check_replace_spec(spec: &[ModTok], local_replaces: &mut Vec<String>) -> io::Result<()> {
    let Some(arrow_pos) = spec.iter().position(|t| *t == ModTok::Arrow) else {
        return Ok(());
    };
    let lhs: Vec<&str> = spec[..arrow_pos]
        .iter()
        .filter_map(|t| match t {
            ModTok::Word(w) => Some(w.as_str()),
            _ => None,
        })
        .collect();
    if let Some(&lhs_mod) = lhs.first() {
        let lhs_lower = lhs_mod.to_ascii_lowercase();
        if lhs_lower == "pdd.local/doorrt" || lhs_lower.starts_with("pdd.local/doorrt/") {
            return Err(error("door-invalid-setup"));
        }
    }
    let rhs: Vec<&str> = spec[arrow_pos + 1..]
        .iter()
        .filter_map(|t| match t {
            ModTok::Word(w) => Some(w.as_str()),
            _ => None,
        })
        .collect();
    if rhs.len() == 1 && !rhs[0].is_empty() {
        local_replaces.push(rhs[0].to_owned());
    }
    Ok(())
}

fn parse_go_mod(bytes: &[u8]) -> io::Result<ParsedGoMod> {
    let text = std::str::from_utf8(bytes).map_err(|_| error("door-invalid-setup"))?;
    let toks = lex_go_mod_file(text)?;
    let mut parsed = ParsedGoMod::default();
    let mut i = 0usize;
    while i < toks.len() {
        match &toks[i] {
            ModTok::Newline => {
                i += 1;
            }
            ModTok::Word(kw) if kw == "module" => {
                i += 1;
                if let Some(ModTok::Word(mp)) = toks.get(i) {
                    if parsed.module_path.is_empty() {
                        parsed.module_path = mp.clone();
                    }
                    i += 1;
                }
                while i < toks.len() && toks[i] != ModTok::Newline {
                    i += 1;
                }
            }
            ModTok::Word(kw) if kw == "replace" => {
                i += 1;
                if matches!(toks.get(i), Some(ModTok::LParen)) {
                    i += 1;
                    let mut cur: Vec<ModTok> = Vec::new();
                    while i < toks.len() {
                        match &toks[i] {
                            ModTok::RParen => {
                                if !cur.is_empty() {
                                    check_replace_spec(&cur, &mut parsed.local_replaces)?;
                                    cur.clear();
                                }
                                i += 1;
                                break;
                            }
                            ModTok::Newline => {
                                if !cur.is_empty() {
                                    check_replace_spec(&cur, &mut parsed.local_replaces)?;
                                    cur.clear();
                                }
                                i += 1;
                            }
                            other => {
                                cur.push(other.clone());
                                i += 1;
                            }
                        }
                    }
                    if !cur.is_empty() {
                        check_replace_spec(&cur, &mut parsed.local_replaces)?;
                    }
                } else {
                    let start = i;
                    while i < toks.len() && toks[i] != ModTok::Newline {
                        i += 1;
                    }
                    check_replace_spec(&toks[start..i], &mut parsed.local_replaces)?;
                }
            }
            _ => {
                while i < toks.len() && toks[i] != ModTok::Newline {
                    i += 1;
                }
            }
        }
    }
    if parsed.module_path.is_empty()
        || parsed.module_path.contains('\0')
        || parsed.module_path.contains("..")
    {
        return Err(error("door-invalid-setup"));
    }
    let mod_lower = parsed.module_path.to_ascii_lowercase();
    if mod_lower == "pdd.local/doorrt" || mod_lower.starts_with("pdd.local/doorrt/") {
        return Err(error("door-invalid-setup"));
    }
    Ok(parsed)
}

fn validate_project_go_work(canon_project: &Path) -> io::Result<()> {
    let go_work_path = canon_project.join("go.work");
    let Ok(meta) = fs::symlink_metadata(&go_work_path) else {
        return Ok(());
    };
    if meta.file_type().is_symlink() || !meta.is_file() {
        return Err(error("permission"));
    }
    let bytes = fs::read(&go_work_path)?;
    let text = std::str::from_utf8(&bytes).map_err(|_| error("go-door-unsupported-workspace"))?;
    let toks = lex_go_mod_file(text).map_err(|_| error("go-door-unsupported-workspace"))?;
    let mut i = 0usize;
    while i < toks.len() {
        match &toks[i] {
            ModTok::Newline => i += 1,
            ModTok::Word(kw) if kw == "use" => {
                i += 1;
                if matches!(toks.get(i), Some(ModTok::LParen)) {
                    i += 1;
                    while i < toks.len() {
                        match &toks[i] {
                            ModTok::RParen => {
                                i += 1;
                                break;
                            }
                            ModTok::Word(dir) => {
                                verify_workspace_rel_inside_root(canon_project, dir)?;
                                i += 1;
                            }
                            _ => i += 1,
                        }
                    }
                } else if let Some(ModTok::Word(dir)) = toks.get(i) {
                    verify_workspace_rel_inside_root(canon_project, dir)?;
                    i += 1;
                }
            }
            ModTok::Word(kw) if kw == "replace" => {
                i += 1;
                let mut locals = Vec::new();
                if matches!(toks.get(i), Some(ModTok::LParen)) {
                    i += 1;
                    let mut cur: Vec<ModTok> = Vec::new();
                    while i < toks.len() {
                        match &toks[i] {
                            ModTok::RParen => {
                                if !cur.is_empty() {
                                    check_replace_spec(&cur, &mut locals)?;
                                    cur.clear();
                                }
                                i += 1;
                                break;
                            }
                            ModTok::Newline => {
                                if !cur.is_empty() {
                                    check_replace_spec(&cur, &mut locals)?;
                                    cur.clear();
                                }
                                i += 1;
                            }
                            other => {
                                cur.push(other.clone());
                                i += 1;
                            }
                        }
                    }
                    if !cur.is_empty() {
                        check_replace_spec(&cur, &mut locals)?;
                    }
                } else {
                    let start = i;
                    while i < toks.len() && toks[i] != ModTok::Newline {
                        i += 1;
                    }
                    check_replace_spec(&toks[start..i], &mut locals)?;
                }
                for local in locals {
                    verify_workspace_rel_inside_root(canon_project, &local)?;
                }
            }
            _ => {
                while i < toks.len() && toks[i] != ModTok::Newline {
                    i += 1;
                }
            }
        }
    }
    Ok(())
}

fn verify_workspace_rel_inside_root(canon_project: &Path, raw: &str) -> io::Result<PathBuf> {
    if raw.is_empty() || raw.contains('\0') {
        return Err(error("go-door-unsupported-workspace"));
    }
    let p = Path::new(raw);
    if p.is_absolute()
        || raw.starts_with('/')
        || raw.starts_with('\\')
        || (raw.len() >= 2 && raw.as_bytes()[0].is_ascii_alphabetic() && raw.as_bytes()[1] == b':')
    {
        return Err(error("go-door-unsupported-workspace"));
    }
    let mut depth = 0isize;
    for seg in raw.replace('\\', "/").split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                depth -= 1;
                if depth < 0 {
                    return Err(error("go-door-unsupported-workspace"));
                }
            }
            _ => depth += 1,
        }
    }
    let candidate = canon_project.join(p);
    let canon = strip_windows_verbatim(
        fs::canonicalize(&candidate).map_err(|_| error("go-door-unsupported-workspace"))?,
    );
    if !canon.starts_with(canon_project) {
        return Err(error("go-door-unsupported-workspace"));
    }
    Ok(canon)
}

fn read_contained_file(
    canon_project: &Path,
    rel: &str,
    total_bytes: &mut u64,
    file_count: &mut usize,
) -> io::Result<Vec<u8>> {
    if !is_safe_rel_path(rel) {
        return Err(error("permission"));
    }
    let norm = normalize_rel(rel);
    if norm.is_empty() || is_reserved_out_rel(&norm) {
        return Err(error("permission"));
    }
    let mut cur = canon_project.to_path_buf();
    for seg in norm.split('/') {
        cur.push(seg);
        let meta = fs::symlink_metadata(&cur).map_err(|_| error("door-hash-mismatch"))?;
        if meta.file_type().is_symlink() {
            return Err(error("permission"));
        }
    }
    let meta = fs::symlink_metadata(&cur).map_err(|_| error("door-hash-mismatch"))?;
    if !meta.is_file() {
        return Err(error("door-hash-mismatch"));
    }
    let canon = strip_windows_verbatim(fs::canonicalize(&cur)?);
    if !canon.starts_with(canon_project) || canon == canon_project {
        return Err(error("permission"));
    }
    if meta.len() > MAX_HASHED_FILE_BYTES {
        return Err(error("door-hash-mismatch"));
    }
    *file_count += 1;
    if *file_count > MAX_HASHED_FILES {
        return Err(error("door-hash-mismatch"));
    }
    *total_bytes = total_bytes.saturating_add(meta.len());
    if *total_bytes > MAX_TOTAL_HASHED_BYTES {
        return Err(error("door-hash-mismatch"));
    }
    fs::read(&canon)
}

fn should_skip_go_walk_dir(name: &str, is_root_child: bool) -> bool {
    if name.starts_with('.') || name.starts_with('_') {
        return true;
    }
    if name == "testdata" || name == "node_modules" {
        return true;
    }
    if is_root_child && matches!(name, "target" | "vendor") {
        return true;
    }
    false
}

fn is_go_compiled_source_file(file_name: &str) -> bool {
    if file_name.starts_with('.') || file_name.starts_with('_') {
        return false;
    }
    if file_name.ends_with("_test.go") {
        return false;
    }
    let lower = file_name.to_ascii_lowercase();
    lower.ends_with(".go")
        || lower.ends_with(".c")
        || lower.ends_with(".h")
        || lower.ends_with(".s")
        || lower.ends_with(".cc")
        || lower.ends_with(".cpp")
        || lower.ends_with(".cxx")
}

fn collect_go_embed_patterns(go_bytes: &[u8]) -> Vec<String> {
    let Ok(text) = std::str::from_utf8(go_bytes) else {
        return Vec::new();
    };
    let mut patterns = Vec::new();
    for line in text.lines() {
        let trimmed = line.trim_start();
        if let Some(rest) = trimmed.strip_prefix("//go:embed") {
            if !rest.is_empty() && !rest.starts_with(|c: char| c.is_whitespace()) {
                continue;
            }
            let tokens = split_go_mod_tokens(rest.trim());
            for tok in tokens {
                if let Some(stripped) = tok.strip_prefix("all:") {
                    if !stripped.is_empty() {
                        patterns.push(stripped.to_owned());
                    }
                } else if !tok.is_empty() {
                    patterns.push(tok);
                }
            }
        }
    }
    patterns
}

fn collect_dir_files_recursive(
    dir: &Path,
    rel_prefix: &str,
    out: &mut BTreeSet<String>,
    depth: usize,
) -> io::Result<()> {
    if depth > 32 {
        return Err(error("permission"));
    }
    let entries = fs::read_dir(dir)?;
    for entry in entries {
        let entry = entry?;
        let path = entry.path();
        let meta = fs::symlink_metadata(&path)?;
        if meta.file_type().is_symlink() {
            return Err(error("permission"));
        }
        let name = entry.file_name();
        let Some(name_str) = name.to_str() else {
            continue;
        };
        let rel = if rel_prefix.is_empty() {
            name_str.to_owned()
        } else {
            format!("{rel_prefix}/{name_str}")
        };
        if meta.is_dir() {
            collect_dir_files_recursive(&path, &rel, out, depth + 1)?;
        } else if meta.is_file() {
            out.insert(normalize_rel(&rel));
        }
    }
    Ok(())
}

fn simple_glob_match(pattern: &str, text: &str) -> bool {
    let p: Vec<char> = pattern.chars().collect();
    let t: Vec<char> = text.chars().collect();
    let mut dp = vec![vec![false; t.len() + 1]; p.len() + 1];
    dp[0][0] = true;
    for i in 1..=p.len() {
        if p[i - 1] == '*' {
            dp[i][0] = dp[i - 1][0];
        }
    }
    for i in 1..=p.len() {
        for j in 1..=t.len() {
            if p[i - 1] == '*' {
                dp[i][j] = dp[i - 1][j] || dp[i][j - 1];
            } else if p[i - 1] == '?' || p[i - 1] == t[j - 1] {
                dp[i][j] = dp[i - 1][j - 1];
            }
        }
    }
    dp[p.len()][t.len()]
}

fn expand_go_embed_pattern(
    canon_project: &Path,
    pkg_rel_dir: &str,
    pattern: &str,
    out: &mut BTreeSet<String>,
) -> io::Result<()> {
    if pattern.is_empty()
        || pattern.contains('\0')
        || pattern.starts_with('/')
        || pattern.starts_with('\\')
        || pattern.split(['/', '\\']).any(|s| s == "..")
    {
        return Err(error("permission"));
    }
    let clean_pat = normalize_rel(pattern);
    let base_dir = if pkg_rel_dir.is_empty() {
        canon_project.to_path_buf()
    } else {
        canon_project.join(pkg_rel_dir)
    };
    if !clean_pat.contains('*') && !clean_pat.contains('?') {
        let target = base_dir.join(&clean_pat);
        if let Ok(meta) = fs::symlink_metadata(&target) {
            if meta.file_type().is_symlink() {
                return Err(error("permission"));
            }
            let full_rel = if pkg_rel_dir.is_empty() {
                clean_pat
            } else {
                format!("{pkg_rel_dir}/{clean_pat}")
            };
            if meta.is_dir() {
                collect_dir_files_recursive(&target, &full_rel, out, 0)?;
            } else if meta.is_file() {
                out.insert(normalize_rel(&full_rel));
            }
        }
        return Ok(());
    }
    let (dir_part, file_pat) = match clean_pat.rsplit_once('/') {
        Some((d, f)) => (d, f),
        None => ("", clean_pat.as_str()),
    };
    let search_dir = if dir_part.is_empty() {
        base_dir
    } else {
        base_dir.join(dir_part)
    };
    let rel_dir = match (pkg_rel_dir.is_empty(), dir_part.is_empty()) {
        (true, true) => String::new(),
        (false, true) => pkg_rel_dir.to_owned(),
        (true, false) => dir_part.to_owned(),
        (false, false) => format!("{pkg_rel_dir}/{dir_part}"),
    };
    if let Ok(entries) = fs::read_dir(&search_dir) {
        for entry in entries {
            let entry = entry?;
            let path = entry.path();
            let meta = fs::symlink_metadata(&path)?;
            let name = entry.file_name();
            let Some(name_str) = name.to_str() else {
                continue;
            };
            if simple_glob_match(file_pat, name_str) {
                if meta.file_type().is_symlink() {
                    return Err(error("permission"));
                }
                let rel = if rel_dir.is_empty() {
                    name_str.to_owned()
                } else {
                    format!("{rel_dir}/{name_str}")
                };
                if meta.is_dir() {
                    collect_dir_files_recursive(&path, &rel, out, 0)?;
                } else if meta.is_file() {
                    out.insert(normalize_rel(&rel));
                }
            }
        }
    }
    Ok(())
}

fn collect_module_go_sources(
    canon_project: &Path,
    mod_rel_dir: &str,
    out_files: &mut BTreeSet<String>,
) -> io::Result<()> {
    let mod_root = if mod_rel_dir.is_empty() {
        canon_project.to_path_buf()
    } else {
        canon_project.join(mod_rel_dir)
    };
    let mut queue = VecDeque::new();
    queue.push_back((mod_root, mod_rel_dir.to_owned(), true));
    while let Some((dir, rel_dir, is_mod_root)) = queue.pop_front() {
        let entries = fs::read_dir(&dir)?;
        for entry in entries {
            let entry = entry?;
            let path = entry.path();
            let meta = fs::symlink_metadata(&path)?;
            let name = entry.file_name();
            let Some(name_str) = name.to_str() else {
                continue;
            };
            if meta.file_type().is_symlink() {
                if should_skip_go_walk_dir(name_str, is_mod_root) {
                    continue;
                }
                return Err(error("permission"));
            }
            let child_rel = if rel_dir.is_empty() {
                name_str.to_owned()
            } else {
                format!("{rel_dir}/{name_str}")
            };
            if meta.is_dir() {
                if should_skip_go_walk_dir(name_str, is_mod_root) {
                    continue;
                }
                if path.join("go.mod").exists() {
                    continue;
                }
                queue.push_back((path, child_rel, false));
            } else if meta.is_file() && is_go_compiled_source_file(name_str) {
                out_files.insert(normalize_rel(&child_rel));
            }
        }
    }
    Ok(())
}

struct VerifiedGoInputs {
    files: BTreeMap<String, Vec<u8>>,
    hashes: BTreeMap<String, String>,
    compiled_files: BTreeSet<String>,
    module_path: String,
    local_modules: BTreeMap<String, String>,
    has_go_mod: bool,
    has_go_sum: bool,
    use_vendor: bool,
}

fn load_and_verify_go_inputs(
    canon_project: &Path,
    setup: &DoorSetup,
) -> io::Result<VerifiedGoInputs> {
    validate_project_go_work(canon_project)?;

    let mut total_bytes = 0u64;
    let mut file_count = 0usize;
    let mut files: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    let mut hashes: BTreeMap<String, String> = BTreeMap::new();
    let mut compiled_files: BTreeSet<String> = BTreeSet::new();
    let mut local_modules: BTreeMap<String, String> = BTreeMap::new();

    let mut read_and_record = |rel: &str| -> io::Result<Vec<u8>> {
        let norm = normalize_rel(rel);
        if let Some(existing) = files.get(&norm) {
            return Ok(existing.clone());
        }
        let bytes = read_contained_file(canon_project, &norm, &mut total_bytes, &mut file_count)?;
        let digest = hex::encode(Sha256::digest(&bytes));
        files.insert(norm.clone(), bytes.clone());
        hashes.insert(norm, digest);
        Ok(bytes)
    };

    let has_go_mod = canon_project.join("go.mod").exists();
    let mut mod_queue: VecDeque<String> = VecDeque::new();
    let module_path = if has_go_mod {
        let go_mod_bytes = read_and_record("go.mod")?;
        compiled_files.insert("go.mod".into());
        let parsed = parse_go_mod(&go_mod_bytes)?;
        mod_queue.push_back(String::new());
        for rep in &parsed.local_replaces {
            let target_dir = resolve_local_replace_dir(canon_project, "", rep)?;
            if !target_dir.is_empty() && !local_modules.contains_key(&target_dir) {
                local_modules.insert(target_dir.clone(), String::new());
                mod_queue.push_back(target_dir);
            }
        }
        parsed.module_path
    } else {
        mod_queue.push_back(String::new());
        "pdd.local/app".to_owned()
    };

    let has_go_sum = canon_project.join("go.sum").exists();
    if has_go_sum {
        read_and_record("go.sum")?;
        compiled_files.insert("go.sum".into());
    }

    let mut visited_mods = BTreeSet::new();
    while let Some(mod_dir) = mod_queue.pop_front() {
        if !visited_mods.insert(mod_dir.clone()) {
            continue;
        }
        if !mod_dir.is_empty() {
            let sub_gomod = format!("{mod_dir}/go.mod");
            let sub_bytes = read_and_record(&sub_gomod)?;
            compiled_files.insert(sub_gomod);
            let sub_parsed = parse_go_mod(&sub_bytes)?;
            local_modules.insert(mod_dir.clone(), sub_parsed.module_path.clone());
            for rep in &sub_parsed.local_replaces {
                let target_dir = resolve_local_replace_dir(canon_project, &mod_dir, rep)?;
                if !target_dir.is_empty() && !local_modules.contains_key(&target_dir) {
                    local_modules.insert(target_dir.clone(), String::new());
                    mod_queue.push_back(target_dir);
                }
            }
            let sub_gosum = format!("{mod_dir}/go.sum");
            if canon_project.join(&sub_gosum).exists() {
                read_and_record(&sub_gosum)?;
                compiled_files.insert(sub_gosum);
            }
        }
        let mut mod_sources = BTreeSet::new();
        collect_module_go_sources(canon_project, &mod_dir, &mut mod_sources)?;
        let mut embed_files = BTreeSet::new();
        for rel in &mod_sources {
            let bytes = read_and_record(rel)?;
            compiled_files.insert(rel.clone());
            if rel.ends_with(".go") {
                let pkg_dir = rel.rsplit_once('/').map(|(d, _)| d).unwrap_or("");
                for pat in collect_go_embed_patterns(&bytes) {
                    expand_go_embed_pattern(canon_project, pkg_dir, &pat, &mut embed_files)?;
                }
            }
        }
        for rel in embed_files {
            read_and_record(&rel)?;
            compiled_files.insert(rel);
        }
    }

    let use_vendor = canon_project.join("vendor/modules.txt").is_file();
    if use_vendor {
        let mut vendor_files = BTreeSet::new();
        collect_dir_files_recursive(
            &canon_project.join("vendor"),
            "vendor",
            &mut vendor_files,
            0,
        )?;
        for rel in vendor_files {
            read_and_record(&rel)?;
            compiled_files.insert(rel);
        }
    }

    let mut setup_referenced: BTreeSet<String> = BTreeSet::new();
    if let Some(f) = setup.file.as_deref() {
        setup_referenced.insert(normalize_rel(f));
    }
    for m in setup.modules.values() {
        setup_referenced.insert(normalize_rel(&m.file));
        for spec in m.errors.values() {
            if let Some((err_file, _)) = spec.split_once('#') {
                setup_referenced.insert(normalize_rel(err_file));
            }
        }
    }
    for rf in &setup_referenced {
        read_and_record(rf)?;
        compiled_files.insert(rf.clone());
    }

    // Fail-closed SHA-256 `file_hashes` verification.
    let mut normalized_expected: BTreeMap<String, String> = BTreeMap::new();
    if let Some(expected_hashes) = &setup.file_hashes {
        if expected_hashes.is_empty() {
            return Err(error("door-hash-mismatch"));
        }
        for (raw_path, expected_hex) in expected_hashes {
            if !is_safe_rel_path(raw_path) {
                return Err(error("door-invalid-setup"));
            }
            let norm = normalize_rel(raw_path);
            let lower = expected_hex.to_ascii_lowercase();
            if let Some(prev) = normalized_expected.insert(norm.clone(), lower.clone()) {
                if prev != lower {
                    return Err(error("door-hash-mismatch"));
                }
            }
            read_and_record(&norm)?;
        }
    }
    drop(read_and_record);
    // Reject case-only path collisions across all collected files and explicit `file_hashes`
    // (protects macOS APFS and Windows NTFS from case-folding ambiguity).
    let mut seen_lower: BTreeMap<String, String> = BTreeMap::new();
    for path in files
        .keys()
        .chain(compiled_files.iter())
        .chain(normalized_expected.keys())
    {
        let lower = path.to_ascii_lowercase();
        if let Some(prev) = seen_lower.insert(lower, path.clone()) {
            if prev != *path {
                return Err(error("door-hash-mismatch"));
            }
        }
    }

    if setup.file_hashes.is_some() {
        for (norm, expected_hex) in &normalized_expected {
            let actual = hashes
                .get(norm)
                .ok_or_else(|| error("door-hash-mismatch"))?;
            if !actual.eq_ignore_ascii_case(expected_hex) {
                return Err(error("door-hash-mismatch"));
            }
        }
        for comp in &compiled_files {
            if !normalized_expected.contains_key(comp) {
                return Err(error("door-hash-mismatch"));
            }
        }
    }

    Ok(VerifiedGoInputs {
        files,
        hashes,
        compiled_files,
        module_path,
        local_modules,
        has_go_mod,
        has_go_sum,
        use_vendor,
    })
}

fn resolve_local_replace_dir(
    canon_project: &Path,
    from_mod_rel: &str,
    raw_target: &str,
) -> io::Result<String> {
    if raw_target.is_empty() || raw_target.contains('\0') {
        return Err(error("permission"));
    }
    let p = Path::new(raw_target);
    // Reject absolute local replace targets (which would point go build at the live workspace
    // instead of the copied, AST-rewritten `out_dir`) and drive-letter prefixes.
    if p.is_absolute()
        || raw_target.starts_with('/')
        || raw_target.starts_with('\\')
        || (raw_target.len() >= 2
            && raw_target.as_bytes()[0].is_ascii_alphabetic()
            && raw_target.as_bytes()[1] == b':')
    {
        return Err(error("permission"));
    }
    // Reject relative bounce paths (e.g. `../<repo_name>/libs/lib`) whose lexical walk ever
    // climbs above the project root — inside `target/pdd-door-go` those would resolve under `target/`.
    let mut depth: isize = from_mod_rel.split('/').filter(|s| !s.is_empty()).count() as isize;
    for seg in raw_target.replace('\\', "/").split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                depth -= 1;
                if depth < 0 {
                    return Err(error("permission"));
                }
            }
            _ => depth += 1,
        }
    }
    let base = if from_mod_rel.is_empty() {
        canon_project.to_path_buf()
    } else {
        canon_project.join(from_mod_rel)
    };
    let candidate = base.join(p);
    let canon =
        strip_windows_verbatim(fs::canonicalize(&candidate).map_err(|_| error("permission"))?);
    if !canon.starts_with(canon_project) {
        return Err(error("permission"));
    }
    if !canon.is_dir() || !canon.join("go.mod").is_file() {
        return Err(error("door-invalid-setup"));
    }
    let rel = canon
        .strip_prefix(canon_project)
        .map_err(|_| error("permission"))?;
    let norm_rel = normalize_rel(&rel.to_string_lossy());
    if norm_rel.is_empty() || is_reserved_out_rel(&norm_rel) {
        return Err(error("permission"));
    }
    Ok(norm_rel)
}

fn patch_go_mod_with_doorrt(bytes: &[u8], rel_to_rt: &str) -> io::Result<Vec<u8>> {
    let text = std::str::from_utf8(bytes).map_err(|_| error("door-invalid-setup"))?;
    let mut out = text.to_owned();
    if !out.ends_with('\n') {
        out.push('\n');
    }
    out.push_str("\nrequire pdd.local/doorrt v0.0.0\n");
    out.push_str(&format!("\nreplace pdd.local/doorrt => {rel_to_rt}\n"));
    Ok(out.into_bytes())
}

fn patch_vendor_modules_txt(bytes: &[u8]) -> io::Result<Vec<u8>> {
    let text = std::str::from_utf8(bytes).map_err(|_| error("door-invalid-setup"))?;
    let mut out = text.to_owned();
    if !out.ends_with('\n') {
        out.push('\n');
    }
    out.push_str(
        "# pdd.local/doorrt v0.0.0 => ./.pdd-rt\n## explicit; go 1.17\npdd.local/doorrt\npdd.local/doorrt/wireinit\n",
    );
    Ok(out.into_bytes())
}

fn rel_path_to_pdd_rt(mod_rel_dir: &str) -> String {
    if mod_rel_dir.is_empty() {
        "./.pdd-rt".to_owned()
    } else {
        let depth = mod_rel_dir.split('/').filter(|s| !s.is_empty()).count();
        let mut s = String::new();
        for _ in 0..depth {
            s.push_str("../");
        }
        s.push_str(".pdd-rt");
        s
    }
}

// ============================================================================
// Setup Fingerprint (Matches `door_rust.rs` Canonicalization 1:1)
// ============================================================================

pub(crate) fn build_setup_fingerprint(setup: &DoorSetup) -> String {
    let val = serde_json::to_value(setup).unwrap_or(Value::Null);
    let canonical = canonicalize_build_setup_value(&val, setup.file_hashes.is_some());
    hex::encode(Sha256::digest(canonical.as_bytes()))
}

fn canonicalize_build_setup_value(setup_val: &Value, pinned: bool) -> String {
    let Some(obj) = setup_val.as_object() else {
        return "{}".into();
    };
    let mut norm = Map::new();
    norm.insert("pinned".into(), json!(pinned));
    if let Some(mods) = obj.get("modules").and_then(Value::as_object) {
        if !mods.is_empty() {
            let mut norm_mods = Map::new();
            for (k, v) in mods {
                if let Some(mo) = v.as_object() {
                    let mut nm = Map::new();
                    if let Some(f) = mo.get("file").and_then(Value::as_str) {
                        nm.insert("file".into(), json!(f));
                    }
                    if let Some(ops) = mo.get("operations").and_then(Value::as_object) {
                        if !ops.is_empty() {
                            nm.insert("operations".into(), Value::Object(ops.clone()));
                        }
                    }
                    if let Some(sw) = mo.get("swap").and_then(Value::as_object) {
                        let mut nsw = Map::new();
                        if let Some(kind) = sw.get("kind").and_then(Value::as_str) {
                            nsw.insert("kind".into(), json!(kind));
                        }
                        if let Some(p) = sw.get("prompt").and_then(Value::as_str) {
                            nsw.insert("prompt".into(), json!(p));
                        }
                        if let Some(r) = sw.get("resource").and_then(Value::as_str) {
                            nsw.insert("resource".into(), json!(r));
                        }
                        nm.insert("swap".into(), Value::Object(nsw));
                    }
                    if let Some(errs) = mo.get("errors").and_then(Value::as_object) {
                        if !errs.is_empty() {
                            nm.insert("errors".into(), Value::Object(errs.clone()));
                        }
                    }
                    norm_mods.insert(k.clone(), Value::Object(nm));
                }
            }
            norm.insert("modules".into(), Value::Object(norm_mods));
        }
    }
    if let Some(f) = obj.get("file").and_then(Value::as_str) {
        norm.insert("file".into(), json!(f));
    }
    if let Some(e) = obj.get("export").and_then(Value::as_str) {
        norm.insert("export".into(), json!(e));
    }
    if let Some(ps) = obj.get("params").and_then(Value::as_array) {
        if !ps.is_empty() {
            norm.insert("params".into(), Value::Array(ps.clone()));
        }
    }
    if let Some(imps) = obj.get("imports").and_then(Value::as_object) {
        if !imps.is_empty() {
            norm.insert("imports".into(), Value::Object(imps.clone()));
        }
    }
    if let Some(subs) = obj.get("substitutions").and_then(Value::as_object) {
        if !subs.is_empty() {
            let mut nsubs = Map::new();
            for (k, v) in subs {
                if let Some(sw) = v.as_object() {
                    let mut nsw = Map::new();
                    if let Some(kind) = sw.get("kind").and_then(Value::as_str) {
                        nsw.insert("kind".into(), json!(kind));
                    }
                    if let Some(p) = sw.get("prompt").and_then(Value::as_str) {
                        nsw.insert("prompt".into(), json!(p));
                    }
                    if let Some(r) = sw.get("resource").and_then(Value::as_str) {
                        nsw.insert("resource".into(), json!(r));
                    }
                    nsubs.insert(k.clone(), Value::Object(nsw));
                }
            }
            norm.insert("substitutions".into(), Value::Object(nsubs));
        }
    }
    canonical_json_string(&Value::Object(norm))
}

fn canonical_json_string(v: &Value) -> String {
    match v {
        Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => {
            serde_json::to_string(v).unwrap_or_default()
        }
        Value::Array(arr) => {
            let items: Vec<String> = arr.iter().map(canonical_json_string).collect();
            format!("[{}]", items.join(","))
        }
        Value::Object(map) => {
            let mut keys: Vec<&String> = map.keys().collect();
            keys.sort();
            let items: Vec<String> = keys
                .into_iter()
                .map(|k| {
                    format!(
                        "{}:{}",
                        serde_json::to_string(k).unwrap_or_default(),
                        canonical_json_string(&map[k])
                    )
                })
                .collect();
            format!("{{{}}}", items.join(","))
        }
    }
}

// ============================================================================
// Incremental File Sync & Stale File Pruning
// ============================================================================

fn write_safe_rel_if_changed(canon_out: &Path, rel: &str, bytes: &[u8]) -> io::Result<bool> {
    if !is_safe_rel_path(rel) {
        return Err(error("permission"));
    }
    let norm = normalize_rel(rel);
    let mut cur = canon_out.to_path_buf();
    let parts: Vec<&str> = norm.split('/').collect();
    for seg in &parts[..parts.len().saturating_sub(1)] {
        cur.push(seg);
        if let Ok(meta) = fs::symlink_metadata(&cur) {
            if meta.file_type().is_symlink() || !meta.is_dir() {
                return Err(error("permission"));
            }
        } else {
            fs::create_dir(&cur)?;
        }
    }
    let file_path = canon_out.join(&norm);
    if let Ok(meta) = fs::symlink_metadata(&file_path) {
        if meta.file_type().is_symlink() || !meta.is_file() {
            return Err(error("permission"));
        }
        if let Ok(existing) = fs::read(&file_path) {
            if existing == bytes {
                return Ok(false);
            }
        }
    }
    fs::write(&file_path, bytes)?;
    Ok(true)
}

fn prune_stale_files(
    dir: &Path,
    rel_prefix: &str,
    keep_files: &BTreeSet<String>,
    preserve_top_dirs: &[&str],
) -> io::Result<()> {
    let entries = match fs::read_dir(dir) {
        Ok(e) => e,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(e),
    };
    for entry in entries {
        let entry = entry?;
        let path = entry.path();
        let meta = fs::symlink_metadata(&path)?;
        if meta.file_type().is_symlink() {
            return Err(error("permission"));
        }
        let name = entry.file_name();
        let Some(name_str) = name.to_str() else {
            continue;
        };
        if rel_prefix.is_empty()
            && (name_str == MANAGED_MARKER_FILE
                || name_str == OUT_DIR_GITIGNORE_FILE
                || preserve_top_dirs.contains(&name_str))
        {
            continue;
        }
        let rel = if rel_prefix.is_empty() {
            name_str.to_owned()
        } else {
            format!("{rel_prefix}/{name_str}")
        };
        if meta.is_dir() {
            prune_stale_files(&path, &rel, keep_files, preserve_top_dirs)?;
            if fs::read_dir(&path)?.next().is_none() {
                let _ = fs::remove_dir(&path);
            }
        } else if !keep_files.contains(&rel) {
            fs::remove_file(&path)?;
        }
    }
    Ok(())
}

// ============================================================================
// Prepare & Build Go Door
// ============================================================================

/// Prepares the transformed Go module in `out_dir` without compiling the final `pdd_door` binary.
/// Writes only changed files so `go build` reuses its isolated `GOCACHE` for unchanged packages.
pub fn prepare_go_door(
    project_dir: &Path,
    setup: &DoorSetup,
    out_dir: &Path,
) -> io::Result<GoDoorPrepared> {
    validate_setup(setup, None)?;
    if !setup.imports.is_empty() {
        return Err(error("door-invalid-setup"));
    }
    let canon_project = strip_windows_verbatim(fs::canonicalize(project_dir)?);
    if !canon_project.is_dir() {
        return Err(error("door-invalid-setup"));
    }
    let (canon_out, _lock) = acquire_out_dir_lock(&canon_project, out_dir)?;
    prepare_go_door_locked(&canon_project, &canon_out, setup)
}

/// Prepares and compiles the persistent Go `pdd_door` binary in `out_dir/bin/pdd_door[.exe]`.
pub fn build_go_door(project_dir: &Path, setup: &DoorSetup, out_dir: &Path) -> io::Result<PathBuf> {
    validate_setup(setup, None)?;
    if !setup.imports.is_empty() {
        return Err(error("door-invalid-setup"));
    }
    let canon_project = strip_windows_verbatim(fs::canonicalize(project_dir)?);
    if !canon_project.is_dir() {
        return Err(error("door-invalid-setup"));
    }
    let (canon_out, _lock) = acquire_out_dir_lock(&canon_project, out_dir)?;
    let prepared = prepare_go_door_locked(&canon_project, &canon_out, setup)?;

    let go_bin = find_go_binary().ok_or_else(|| error("go-toolchain-missing"))?;
    let bin_dir = prepared.out_dir.join("bin");
    fs::create_dir_all(&bin_dir)?;
    let gocache = prepared.out_dir.join(".gocache");
    fs::create_dir_all(&gocache)?;

    let tmp_name = format!(
        "pdd_door.tmp.{}{}",
        std::process::id(),
        if cfg!(windows) { ".exe" } else { "" }
    );
    let tmp_bin = bin_dir.join(tmp_name);
    let _ = fs::remove_file(&tmp_bin);

    let mut args: Vec<String> = vec!["build".into(), "-trimpath".into()];
    if prepared.use_vendor {
        args.push("-mod=vendor".into());
    } else if prepared.has_go_sum || prepared.pinned {
        args.push("-mod=readonly".into());
    }
    args.push("-o".into());
    args.push(tmp_bin.to_string_lossy().into_owned());
    args.push(prepared.main_pkg_rel.clone());

    let mut cmd = Command::new(&go_bin);
    cmd.args(&args)
        .current_dir(&prepared.out_dir)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .env("GOCACHE", &gocache)
        .env("GOENV", "off")
        .env("GOFLAGS", "")
        .env("GOWORK", "off")
        .env("GOTOOLCHAIN", "local")
        .env("GOTELEMETRY", "off");
    if env::var("PDD_DOOR_ALLOW_NETWORK").as_deref() != Ok("1") {
        cmd.env("GOPROXY", "off")
            .env("GOSUMDB", "off")
            .env("GOPRIVATE", "")
            .env("GONOPROXY", "")
            .env("GONOSUMDB", "");
    }

    let output = cmd.output().map_err(|_| error("build-failed"))?;
    if !output.status.success() {
        let _ = fs::remove_file(&tmp_bin);
        let stderr = String::from_utf8_lossy(&output.stderr);
        let stdout = String::from_utf8_lossy(&output.stdout);
        return Err(io::Error::other(format!(
            "build-failed: go build failed:\n{stdout}\n{stderr}"
        )));
    }

    let tmp_meta = fs::symlink_metadata(&tmp_bin).map_err(|_| error("build-failed"))?;
    if tmp_meta.file_type().is_symlink() || !tmp_meta.is_file() {
        let _ = fs::remove_file(&tmp_bin);
        return Err(error("permission"));
    }
    let canon_tmp =
        strip_windows_verbatim(fs::canonicalize(&tmp_bin).map_err(|_| error("build-failed"))?);
    if !canon_tmp.starts_with(&prepared.out_dir) {
        let _ = fs::remove_file(&tmp_bin);
        return Err(error("permission"));
    }

    #[cfg(windows)]
    {
        let _ = fs::remove_file(&prepared.binary_path);
    }
    fs::rename(&tmp_bin, &prepared.binary_path).map_err(|_| error("build-failed"))?;

    let bin_meta =
        fs::symlink_metadata(&prepared.binary_path).map_err(|_| error("build-failed"))?;
    if bin_meta.file_type().is_symlink() || !bin_meta.is_file() {
        return Err(error("permission"));
    }
    let canon_bin = strip_windows_verbatim(
        fs::canonicalize(&prepared.binary_path).map_err(|_| error("build-failed"))?,
    );
    if !canon_bin.starts_with(&prepared.out_dir) {
        return Err(error("permission"));
    }

    Ok(prepared.binary_path)
}

fn prepare_go_door_locked(
    canon_project: &Path,
    canon_out: &Path,
    setup: &DoorSetup,
) -> io::Result<GoDoorPrepared> {
    let inputs = load_and_verify_go_inputs(canon_project, setup)?;
    let fingerprint = build_setup_fingerprint(setup);
    let mut rewritten_files = Vec::new();
    let mut synced_files: BTreeSet<String> = BTreeSet::new();

    // 1. Write embedded `pdd.local/doorrt` module under `.pdd-rt/`.
    let rt_files: &[(&str, &str)] = &[
        (".pdd-rt/go.mod", DOORRT_GO_MOD),
        (".pdd-rt/doorrt.go", DOORRT_GO),
        (".pdd-rt/sqldriver.go", SQLDRIVER_GO),
        (".pdd-rt/wireinit/wireinit.go", WIREINIT_GO),
        (".pdd-rt/wireinit/dup_linux.go", DUP_LINUX_GO),
        (".pdd-rt/wireinit/dup_unix.go", DUP_UNIX_GO),
        (".pdd-rt/wireinit/dup_windows.go", DUP_WINDOWS_GO),
    ];
    for (rel, content) in rt_files {
        if write_safe_rel_if_changed(canon_out, rel, content.as_bytes())? {
            rewritten_files.push((*rel).to_owned());
        }
        synced_files.insert((*rel).to_owned());
    }

    // 2. Write non-`.go` mirrored inputs directly; stage verified `.go` files in a private temp dir
    //    so raw source copies never linger in `out_dir` while the AST tool writes only changed outputs.
    let stage_tmp = tempfile::tempdir()?;
    let stage_dir = stage_tmp.path().to_path_buf();
    let mut staged_go_files: Vec<String> = Vec::new();

    if inputs.has_go_mod {
        let orig_mod = inputs
            .files
            .get("go.mod")
            .ok_or_else(|| error("door-invalid-setup"))?;
        let patched = patch_go_mod_with_doorrt(orig_mod, "./.pdd-rt")?;
        if write_safe_rel_if_changed(canon_out, "go.mod", &patched)? {
            rewritten_files.push("go.mod".into());
        }
        synced_files.insert("go.mod".into());
    } else {
        let synth = format!(
            "module {}\n\ngo 1.19\n\nrequire pdd.local/doorrt v0.0.0\n\nreplace pdd.local/doorrt => ./.pdd-rt\n",
            inputs.module_path
        );
        if write_safe_rel_if_changed(canon_out, "go.mod", synth.as_bytes())? {
            rewritten_files.push("go.mod".into());
        }
        synced_files.insert("go.mod".into());
    }

    let local_mod_gomods: BTreeSet<String> = inputs
        .local_modules
        .keys()
        .map(|d| format!("{d}/go.mod"))
        .collect();

    for (rel, bytes) in &inputs.files {
        if rel.eq_ignore_ascii_case("go.mod") || rel.eq_ignore_ascii_case(OUT_DIR_GITIGNORE_FILE) {
            continue;
        }
        if local_mod_gomods.contains(rel) {
            let mod_dir = rel.strip_suffix("/go.mod").unwrap_or("");
            let patched = patch_go_mod_with_doorrt(bytes, &rel_path_to_pdd_rt(mod_dir))?;
            if write_safe_rel_if_changed(canon_out, rel, &patched)? {
                rewritten_files.push(rel.clone());
            }
            synced_files.insert(rel.clone());
            continue;
        }
        if inputs.use_vendor && rel.eq_ignore_ascii_case("vendor/modules.txt") {
            let patched = patch_vendor_modules_txt(bytes)?;
            if write_safe_rel_if_changed(canon_out, rel, &patched)? {
                rewritten_files.push(rel.clone());
            }
            synced_files.insert(rel.clone());
            continue;
        }
        if rel.ends_with(".go") && !rel.to_ascii_lowercase().starts_with("vendor/") {
            write_safe_rel_if_changed(&stage_dir, rel, bytes)?;
            staged_go_files.push(rel.clone());
            synced_files.insert(rel.clone());
        } else {
            if write_safe_rel_if_changed(canon_out, rel, bytes)? {
                rewritten_files.push(rel.clone());
            }
            synced_files.insert(rel.clone());
        }
    }

    if inputs.use_vendor {
        for (rel, content) in rt_files {
            if let Some(sub) = rel.strip_prefix(".pdd-rt/") {
                if sub == "go.mod" {
                    continue;
                }
                let vend_rel = format!("vendor/pdd.local/doorrt/{sub}");
                if write_safe_rel_if_changed(canon_out, &vend_rel, content.as_bytes())? {
                    rewritten_files.push(vend_rel.clone());
                }
                synced_files.insert(vend_rel);
            }
        }
    }

    // 3. Run the cached stdlib Go AST rewriter & bridge generator on the staged `.go` sources.
    let go_bin = find_go_binary().ok_or_else(|| error("go-toolchain-missing"))?;
    let ast_tool = ensure_ast_tool_binary(&go_bin, canon_out)?;

    let pinned_files: BTreeMap<String, String> = if setup.file_hashes.is_some() {
        inputs
            .compiled_files
            .iter()
            .filter_map(|f| inputs.hashes.get(f).map(|h| (f.clone(), h.clone())))
            .collect()
    } else {
        BTreeMap::new()
    };

    let plan = json!({
        "out_dir": canon_out.to_string_lossy(),
        "stage_dir": stage_dir.to_string_lossy(),
        "project_root": canon_project.to_string_lossy(),
        "module_path": inputs.module_path,
        "local_modules": inputs.local_modules,
        "build_setup_fingerprint": fingerprint,
        "pinned": setup.file_hashes.is_some(),
        "pinned_files": pinned_files,
        "go_files": staged_go_files,
        "setup": setup,
    });
    let plan_path = stage_tmp.path().join("plan.json");
    fs::write(&plan_path, serde_json::to_vec(&plan).unwrap())?;

    let mut ast_cmd = Command::new(&ast_tool);
    ast_cmd
        .arg(&plan_path)
        .current_dir(canon_out)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if let Some(cgo) = detect_go_cgo_enabled(&go_bin) {
        ast_cmd.env("CGO_ENABLED", cgo);
    }
    let out = ast_cmd.output().map_err(|_| error("build-failed"))?;

    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr).trim().to_owned();
        if let Some(code) = stderr
            .lines()
            .rev()
            .find_map(|line| line.strip_prefix("PDD_DOOR_ERR:"))
        {
            return Err(error(code.trim()));
        }
        return Err(io::Error::other(format!(
            "door-invalid-setup: go AST generator failed: {stderr}"
        )));
    }

    let report: Value = serde_json::from_slice(&out.stdout).map_err(|_| error("build-failed"))?;
    let main_pkg_rel = report
        .get("main_pkg_rel")
        .and_then(Value::as_str)
        .ok_or_else(|| error("build-failed"))?
        .to_owned();
    if let Some(arr) = report.get("rewritten_files").and_then(Value::as_array) {
        for v in arr {
            if let Some(s) = v.as_str() {
                rewritten_files.push(s.to_owned());
            }
        }
    }
    if let Some(arr) = report.get("generated_files").and_then(Value::as_array) {
        for v in arr {
            if let Some(s) = v.as_str() {
                synced_files.insert(normalize_rel(s));
            }
        }
    }

    // 4. Prune stale mirrored/generated files while preserving caches, runtime, and binary.
    prune_stale_files(
        canon_out,
        "",
        &synced_files,
        &[".gocache", ".pdd-gen", ".pdd-rt", "bin"],
    )?;
    drop(stage_tmp);

    let binary_path = canon_out.join("bin").join(if cfg!(windows) {
        "pdd_door.exe"
    } else {
        "pdd_door"
    });

    Ok(GoDoorPrepared {
        out_dir: canon_out.to_path_buf(),
        binary_path,
        module_path: inputs.module_path,
        main_pkg_rel,
        rewritten_files,
        use_vendor: inputs.use_vendor,
        has_go_sum: inputs.has_go_sum,
        pinned: setup.file_hashes.is_some(),
    })
}

fn detect_go_cgo_enabled(go_bin: &Path) -> Option<String> {
    if let Ok(v) = env::var("CGO_ENABLED") {
        if v == "0" || v == "1" {
            return Some(v);
        }
    }
    let out = Command::new(go_bin)
        .args(["env", "CGO_ENABLED"])
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .env("GOENV", "off")
        .env("GOFLAGS", "")
        .env("GOWORK", "off")
        .env("GOTOOLCHAIN", "local")
        .env("GOTELEMETRY", "off")
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let s = String::from_utf8_lossy(&out.stdout).trim().to_owned();
    if s == "0" || s == "1" {
        Some(s)
    } else {
        None
    }
}

fn ensure_ast_tool_binary(go_bin: &Path, canon_out: &Path) -> io::Result<PathBuf> {
    // Store the compiled AST tool in our private per-UID lock/cache root OUTSIDE `out_dir`
    // so project files can never overwrite or spoof the host-side build helper binary.
    let tool_root = stable_lock_root()?.join("ast-tools");
    fs::create_dir_all(&tool_root)?;
    let build_lock_file = fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .read(true)
        .write(true)
        .open(tool_root.join("build.lock"))?;
    lock_file_exclusive(&build_lock_file)?;

    let src_hash = hex::encode(Sha256::digest(GO_AST_TOOL_GO.as_bytes()));
    let short = &src_hash[..24];
    let bin_name = if cfg!(windows) {
        format!("pdd_door_gen_{short}.exe")
    } else {
        format!("pdd_door_gen_{short}")
    };
    let bin_path = tool_root.join(&bin_name);
    let sha_path = tool_root.join(format!("pdd_door_gen_{short}.sha256"));
    if let Ok(meta) = fs::symlink_metadata(&bin_path) {
        if !meta.file_type().is_symlink() && meta.is_file() {
            if let (Ok(expected_sha), Ok(bin_bytes)) =
                (fs::read_to_string(&sha_path), fs::read(&bin_path))
            {
                let actual_sha = hex::encode(Sha256::digest(&bin_bytes));
                if actual_sha.eq_ignore_ascii_case(expected_sha.trim()) {
                    return Ok(bin_path);
                }
            }
        }
    }
    let src_tmp = tempfile::tempdir_in(&tool_root)?;
    fs::write(
        src_tmp.path().join("go.mod"),
        "module pdd.local/asttool\n\ngo 1.19\n",
    )?;
    fs::write(src_tmp.path().join("main.go"), GO_AST_TOOL_GO)?;

    let gocache = canon_out.join(".gocache");
    fs::create_dir_all(&gocache)?;
    let tmp_bin = tool_root.join(format!(
        "gen.tmp.{}{}",
        std::process::id(),
        if cfg!(windows) { ".exe" } else { "" }
    ));
    let _ = fs::remove_file(&tmp_bin);

    let out = Command::new(go_bin)
        .args(["build", "-trimpath", "-o"])
        .arg(&tmp_bin)
        .arg(".")
        .current_dir(src_tmp.path())
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .env("CGO_ENABLED", "0")
        .env("GOCACHE", &gocache)
        .env("GOENV", "off")
        .env("GOFLAGS", "")
        .env("GOPROXY", "off")
        .env("GOSUMDB", "off")
        .env("GOPRIVATE", "")
        .env("GONOPROXY", "")
        .env("GONOSUMDB", "")
        .env("GOWORK", "off")
        .env("GOTOOLCHAIN", "local")
        .env("GOTELEMETRY", "off")
        .output()
        .map_err(|_| error("build-failed"))?;

    if !out.status.success() {
        let _ = fs::remove_file(&tmp_bin);
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(io::Error::other(format!(
            "build-failed: failed to compile pdd Go AST tool:\n{stderr}"
        )));
    }
    let built_bytes = fs::read(&tmp_bin)?;
    let built_sha = hex::encode(Sha256::digest(&built_bytes));
    #[cfg(windows)]
    {
        let _ = fs::remove_file(&bin_path);
    }
    fs::rename(&tmp_bin, &bin_path)?;
    fs::write(&sha_path, built_sha)?;
    Ok(bin_path)
}

// ============================================================================
// Embedded Go Runtime Module (`pdd.local/doorrt`)
// ============================================================================

const DOORRT_GO_MOD: &str = "module pdd.local/doorrt\n\ngo 1.17\n";

const WIREINIT_GO: &str = r#"package wireinit

import "os"

var (
	WireIn      *os.File
	WireOut     *os.File
	keptDevNull *os.File
)

func init() {
	WireIn, WireOut = isolateWire()
}
"#;

const DUP_LINUX_GO: &str = r#"//go:build linux

package wireinit

import (
	"os"
	"syscall"
)

func isolateWire() (*os.File, *os.File) {
	inFD, err := syscall.Dup(0)
	if err != nil {
		os.Exit(2)
	}
	syscall.CloseOnExec(inFD)
	outFD, err := syscall.Dup(1)
	if err != nil {
		os.Exit(2)
	}
	syscall.CloseOnExec(outFD)

	_ = syscall.Dup3(2, 1, 0)
	os.Stdout = os.Stderr

	devNull, err := os.Open(os.DevNull)
	if err != nil {
		os.Exit(2)
	}
	keptDevNull = devNull
	_ = syscall.Dup3(int(devNull.Fd()), 0, 0)
	os.Stdin = devNull
	return os.NewFile(uintptr(inFD), "pdd-wire-in"), os.NewFile(uintptr(outFD), "pdd-wire-out")
}
"#;

const DUP_UNIX_GO: &str = r#"//go:build darwin || freebsd || openbsd || netbsd || dragonfly

package wireinit

import (
	"os"
	"syscall"
)

func isolateWire() (*os.File, *os.File) {
	inFD, err := syscall.Dup(0)
	if err != nil {
		os.Exit(2)
	}
	syscall.CloseOnExec(inFD)
	outFD, err := syscall.Dup(1)
	if err != nil {
		os.Exit(2)
	}
	syscall.CloseOnExec(outFD)

	_ = syscall.Dup2(2, 1)
	os.Stdout = os.Stderr

	devNull, err := os.Open(os.DevNull)
	if err != nil {
		os.Exit(2)
	}
	keptDevNull = devNull
	_ = syscall.Dup2(int(devNull.Fd()), 0)
	os.Stdin = devNull
	return os.NewFile(uintptr(inFD), "pdd-wire-in"), os.NewFile(uintptr(outFD), "pdd-wire-out")
}
"#;

const DUP_WINDOWS_GO: &str = r#"//go:build windows

package wireinit

import (
	"os"
	"syscall"
)

func isolateWire() (*os.File, *os.File) {
	proc, err := syscall.GetCurrentProcess()
	if err != nil {
		os.Exit(2)
	}
	var dupIn, dupOut syscall.Handle
	if err := syscall.DuplicateHandle(proc, syscall.Stdin, proc, &dupIn, 0, false, syscall.DUPLICATE_SAME_ACCESS); err != nil {
		os.Exit(2)
	}
	if err := syscall.DuplicateHandle(proc, syscall.Stdout, proc, &dupOut, 0, false, syscall.DUPLICATE_SAME_ACCESS); err != nil {
		os.Exit(2)
	}

	k32 := syscall.NewLazyDLL("kernel32.dll")
	setStd := k32.NewProc("SetStdHandle")
	const stdInputHandle = ^uintptr(10 - 1)  // -10
	const stdOutputHandle = ^uintptr(11 - 1) // -11
	_, _, _ = setStd.Call(stdOutputHandle, uintptr(syscall.Stderr))
	os.Stdout = os.Stderr

	devNull, err := os.Open(os.DevNull)
	if err != nil {
		os.Exit(2)
	}
	keptDevNull = devNull
	_, _, _ = setStd.Call(stdInputHandle, devNull.Fd())
	os.Stdin = devNull
	return os.NewFile(uintptr(dupIn), "pdd-wire-in"), os.NewFile(uintptr(dupOut), "pdd-wire-out")
}
"#;

const DOORRT_GO: &str = r#"package doorrt

import (
	"bufio"
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"reflect"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"

	"pdd.local/doorrt/wireinit"
)

const (
	Version            = "pdd.door.v2"
	maxFrameBytes      = 16 * 1024 * 1024
	maxSafeInt         = int64(9007199254740991)
	maxHashedFileBytes = 16 * 1024 * 1024
	maxTotalHashed     = 32 * 1024 * 1024
	maxHashedFiles     = 512
	maxJSONDepth       = 64
)

type ReplyError struct {
	Code             string
	Message          string
	Details          interface{}
	ExplicitDeclared bool
}

type CodedError struct {
	Code     string
	Message  string
	Declared bool
	Details  interface{}
}

func (e *CodedError) Error() string {
	if e.Message != "" {
		return e.Message
	}
	return e.Code
}

func (e *CodedError) ErrorCode() string {
	return e.Code
}

type UndeclaredPanic struct {
	Cause error
}

func PanicUndeclared(err error) {
	panic(UndeclaredPanic{Cause: err})
}

func WrapSentinel(sentinel error, msg string) error {
	if msg == "" {
		return sentinel
	}
	return fmt.Errorf("%w: %s", sentinel, msg)
}

type Handler func(rawInput json.RawMessage) (interface{}, *ReplyError)

type ServeConfig struct {
	ProjectRoot           string
	BuildSetupFingerprint string
	PinnedAtBuild         bool
	BuildPinnedFiles      map[string]string
	Handlers              map[string]map[string]Handler
	DefaultPrompt         string
}

type callFrame struct {
	id               int64
	undeclaredFailed bool
}

type runtimeState struct {
	mu                   sync.Mutex
	wireMu               sync.Mutex
	cfg                  ServeConfig
	reader               *bufio.Reader
	writer               *os.File
	fixedTimeSet         bool
	fixedTime            time.Time
	fixedTimeStr         string
	declaredErrors       map[string]bool
	moduleDeclaredErrors map[string]map[string]bool
	callStack            []callFrame
	lastCallID           int64
}

var rt = &runtimeState{
	declaredErrors:       map[string]bool{},
	moduleDeclaredErrors: map[string]map[string]bool{},
}

func Now() time.Time {
	rt.mu.Lock()
	defer rt.mu.Unlock()
	if rt.fixedTimeSet {
		return rt.fixedTime
	}
	return time.Now().UTC()
}

func ClockNow() (string, error) {
	raw, err := Port("clock.now", map[string]interface{}{})
	if err != nil {
		return "", err
	}
	var s string
	if err := json.Unmarshal(raw, &s); err != nil {
		return "", err
	}
	return s, nil
}

func protocolFail(code string) {
	sendFrame(map[string]interface{}{
		"v":     Version,
		"error": map[string]interface{}{"code": code},
	})
	os.Exit(1)
}

func sendFrame(v interface{}) {
	b, err := json.Marshal(v)
	if err != nil || len(b) > maxFrameBytes {
		b = []byte(`{"v":"pdd.door.v2","error":{"code":"door-application-error"}}`)
	}
	b = append(b, '\n')
	_, _ = rt.writer.Write(b)
}

func sendCallReply(id int64, v interface{}) {
	b, err := json.Marshal(v)
	if err != nil || len(b) > maxFrameBytes {
		b, _ = json.Marshal(map[string]interface{}{
			"id":    id,
			"error": map[string]interface{}{"code": "door-application-error"},
		})
	}
	b = append(b, '\n')
	_, _ = rt.writer.Write(b)
}

func marshalNoHTML(v interface{}) string {
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	_ = enc.Encode(v)
	return strings.TrimSuffix(buf.String(), "\n")
}

func receiveFrame() (map[string]interface{}, bool) {
	var buf bytes.Buffer
	for {
		chunk, isPrefix, err := rt.reader.ReadLine()
		if err != nil {
			if err == io.EOF && buf.Len() == 0 {
				return nil, false
			}
			protocolFail("door-invalid-frame")
		}
		if buf.Len()+len(chunk) > maxFrameBytes {
			protocolFail("door-invalid-frame")
		}
		buf.Write(chunk)
		if !isPrefix {
			break
		}
	}
	raw := bytes.TrimSpace(buf.Bytes())
	if len(raw) == 0 {
		protocolFail("door-invalid-frame")
	}
	dec := json.NewDecoder(bytes.NewReader(raw))
	dec.UseNumber()
	var obj map[string]interface{}
	if err := dec.Decode(&obj); err != nil || obj == nil {
		protocolFail("door-invalid-frame")
	}
	var trailing interface{}
	if err := dec.Decode(&trailing); err != io.EOF {
		protocolFail("door-invalid-frame")
	}
	return obj, true
}

func parsePositiveSafeInt(v interface{}) (int64, bool) {
	num, ok := v.(json.Number)
	if !ok {
		return 0, false
	}
	s := num.String()
	if strings.ContainsAny(s, ".eE+-") {
		return 0, false
	}
	n, err := strconv.ParseInt(s, 10, 64)
	if err != nil || n <= 0 || n > maxSafeInt {
		return 0, false
	}
	return n, true
}

func isValidErrorCode(code string) bool {
	if len(code) == 0 || len(code) > 128 {
		return false
	}
	for i := 0; i < len(code); i++ {
		c := code[i]
		ok := (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_' || c == '-' || c == '.'
		if !ok {
			return false
		}
	}
	return true
}

func isDisallowedSystemCode(code string) bool {
	if strings.HasPrefix(code, "door-") ||
		strings.HasPrefix(code, "ERR_") ||
		strings.HasPrefix(code, "UV_") ||
		strings.HasPrefix(code, "EAI_") ||
		strings.HasPrefix(code, "SQLITE_") {
		return true
	}
	switch code {
	case "E2BIG", "EACCES", "EADDRINUSE", "EADDRNOTAVAIL", "EAFNOSUPPORT", "EAGAIN",
		"EALREADY", "EBADF", "EBADMSG", "EBUSY", "ECANCELED", "ECHILD",
		"ECONNABORTED", "ECONNREFUSED", "ECONNRESET", "EDEADLK", "EDESTADDRREQ",
		"EDOM", "EDQUOT", "EEXIST", "EFAULT", "EFBIG", "EHOSTDOWN",
		"EHOSTUNREACH", "EIDRM", "EILSEQ", "EINPROGRESS", "EINTR", "EINVAL",
		"EIO", "EISCONN", "EISDIR", "ELOOP", "EMFILE", "EMLINK", "EMSGSIZE",
		"EMULTIHOP", "ENAMETOOLONG", "ENETDOWN", "ENETRESET", "ENETUNREACH",
		"ENFILE", "ENOBUFS", "ENODATA", "ENODEV", "ENOENT", "ENOEXEC",
		"ENOLCK", "ENOLINK", "ENOMEM", "ENOMSG", "ENOPROTOOPT", "ENOSPC",
		"ENOSR", "ENOSTR", "ENOSYS", "ENOTBLK", "ENOTCONN", "ENOTDIR",
		"ENOTEMPTY", "ENOTRECOVERABLE", "ENOTSOCK", "ENOTSUP", "ENOTTY",
		"ENXIO", "EOPNOTSUPP", "EOVERFLOW", "EOWNERDEAD", "EPERM",
		"EPFNOSUPPORT", "EPIPE", "EPROTO", "EPROTONOSUPPORT", "EPROTOTYPE",
		"ERANGE", "EREMOTE", "EROFS", "ESHUTDOWN", "ESOCKTNOSUPPORT", "ESPIPE",
		"ESRCH", "ESTALE", "ETIME", "ETIMEDOUT", "ETOOMANYREFS", "ETXTBSY",
		"EUSERS", "EWOULDBLOCK", "EXDEV", "MODULE_NOT_FOUND":
		return true
	}
	return false
}

func isSafeRelPath(p string) bool {
	if len(p) == 0 || len(p) > 1024 || strings.ContainsRune(p, 0) {
		return false
	}
	if strings.HasPrefix(p, "/") || strings.HasPrefix(p, `\`) {
		return false
	}
	if len(p) >= 2 && ((p[0] >= 'a' && p[0] <= 'z') || (p[0] >= 'A' && p[0] <= 'Z')) && p[1] == ':' {
		return false
	}
	for _, seg := range strings.FieldsFunc(p, func(r rune) bool { return r == '/' || r == '\\' }) {
		if seg == ".." {
			return false
		}
	}
	return true
}

func normalizeRel(raw string) string {
	s := strings.ReplaceAll(raw, `\`, "/")
	s = strings.TrimPrefix(s, "./")
	parts := strings.Split(s, "/")
	out := make([]string, 0, len(parts))
	for _, p := range parts {
		if p != "" && p != "." {
			out = append(out, p)
		}
	}
	return strings.Join(out, "/")
}

func isHex64(s string) bool {
	if len(s) != 64 {
		return false
	}
	for i := 0; i < len(s); i++ {
		c := s[i]
		ok := (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F')
		if !ok {
			return false
		}
	}
	return true
}

func checkJSONDepth(v interface{}, depth int) bool {
	if depth > maxJSONDepth {
		return false
	}
	switch x := v.(type) {
	case map[string]interface{}:
		for _, val := range x {
			if !checkJSONDepth(val, depth+1) {
				return false
			}
		}
	case []interface{}:
		for _, val := range x {
			if !checkJSONDepth(val, depth+1) {
				return false
			}
		}
	}
	return true
}

func canonicalJSONString(v interface{}) string {
	switch x := v.(type) {
	case nil, bool, string, json.Number, float64, int, int64:
		return marshalNoHTML(x)
	case []interface{}:
		items := make([]string, len(x))
		for i, el := range x {
			items[i] = canonicalJSONString(el)
		}
		return "[" + strings.Join(items, ",") + "]"
	case map[string]interface{}:
		keys := make([]string, 0, len(x))
		for k := range x {
			keys = append(keys, k)
		}
		sort.Strings(keys)
		items := make([]string, 0, len(keys))
		for _, k := range keys {
			items = append(items, marshalNoHTML(k)+":"+canonicalJSONString(x[k]))
		}
		return "{" + strings.Join(items, ",") + "}"
	default:
		return marshalNoHTML(x)
	}
}

func runtimeBuildSetupFingerprint(setup map[string]interface{}) string {
	_, pinned := setup["file_hashes"]
	if pinned && setup["file_hashes"] == nil {
		pinned = false
	}
	norm := map[string]interface{}{
		"pinned": pinned,
	}
	if mods, ok := setup["modules"].(map[string]interface{}); ok && len(mods) > 0 {
		normMods := map[string]interface{}{}
		for k, mv := range mods {
			mo, ok := mv.(map[string]interface{})
			if !ok {
				continue
			}
			nm := map[string]interface{}{}
			if f, ok := mo["file"].(string); ok {
				nm["file"] = f
			}
			if ops, ok := mo["operations"].(map[string]interface{}); ok && len(ops) > 0 {
				nm["operations"] = ops
			}
			if sw, ok := mo["swap"].(map[string]interface{}); ok {
				nsw := map[string]interface{}{}
				if kind, ok := sw["kind"].(string); ok {
					nsw["kind"] = kind
				}
				if p, ok := sw["prompt"].(string); ok {
					nsw["prompt"] = p
				}
				if r, ok := sw["resource"].(string); ok {
					nsw["resource"] = r
				}
				nm["swap"] = nsw
			}
			if errs, ok := mo["errors"].(map[string]interface{}); ok && len(errs) > 0 {
				nm["errors"] = errs
			}
			normMods[k] = nm
		}
		norm["modules"] = normMods
	}
	if f, ok := setup["file"].(string); ok {
		norm["file"] = f
	}
	if e, ok := setup["export"].(string); ok {
		norm["export"] = e
	}
	if ps, ok := setup["params"].([]interface{}); ok && len(ps) > 0 {
		norm["params"] = ps
	}
	if imps, ok := setup["imports"].(map[string]interface{}); ok && len(imps) > 0 {
		norm["imports"] = imps
	}
	if subs, ok := setup["substitutions"].(map[string]interface{}); ok && len(subs) > 0 {
		nsubs := map[string]interface{}{}
		for k, sv := range subs {
			sw, ok := sv.(map[string]interface{})
			if !ok {
				continue
			}
			nsw := map[string]interface{}{}
			if kind, ok := sw["kind"].(string); ok {
				nsw["kind"] = kind
			}
			if p, ok := sw["prompt"].(string); ok {
				nsw["prompt"] = p
			}
			if r, ok := sw["resource"].(string); ok {
				nsw["resource"] = r
			}
			nsubs[k] = nsw
		}
		norm["substitutions"] = nsubs
	}
	sum := sha256.Sum256([]byte(canonicalJSONString(norm)))
	return hex.EncodeToString(sum[:])
}

func validateRuntimeSetupStructure(setup map[string]interface{}) {
	for k := range setup {
		switch k {
		case "modules", "file", "export", "params", "imports", "substitutions",
			"file_hashes", "fixed_time", "record", "declared_errors":
		default:
			protocolFail("door-invalid-frame")
		}
	}
	if v, exists := setup["file"]; exists && v != nil {
		s, ok := v.(string)
		if !ok || !isSafeRelPath(s) {
			protocolFail("door-invalid-frame")
		}
	}
	if v, exists := setup["export"]; exists && v != nil {
		s, ok := v.(string)
		if !ok || len(s) == 0 || len(s) > 256 || strings.ContainsRune(s, 0) {
			protocolFail("door-invalid-frame")
		}
	}
	if v, exists := setup["params"]; exists && v != nil {
		arr, ok := v.([]interface{})
		if !ok || len(arr) > 64 {
			protocolFail("door-invalid-frame")
		}
		for _, el := range arr {
			s, ok := el.(string)
			if !ok || len(s) == 0 || len(s) > 256 || strings.ContainsRune(s, 0) {
				protocolFail("door-invalid-frame")
			}
		}
	}
	if v, exists := setup["record"]; exists && v != nil {
		if _, ok := v.(bool); !ok {
			protocolFail("door-invalid-frame")
		}
	}
	if v, exists := setup["imports"]; exists && v != nil {
		if _, ok := v.(map[string]interface{}); !ok {
			protocolFail("door-invalid-frame")
		}
	}
	if v, exists := setup["substitutions"]; exists && v != nil {
		subs, ok := v.(map[string]interface{})
		if !ok {
			protocolFail("door-invalid-frame")
		}
		for spec, sv := range subs {
			if spec == "" || strings.ContainsRune(spec, 0) {
				protocolFail("door-invalid-frame")
			}
			sw, ok := sv.(map[string]interface{})
			if !ok {
				protocolFail("door-invalid-frame")
			}
			kind, _ := sw["kind"].(string)
			if kind != "prompt" && kind != "database" {
				protocolFail("door-invalid-frame")
			}
		}
	}
	if v, exists := setup["modules"]; exists && v != nil {
		mods, ok := v.(map[string]interface{})
		if !ok || len(mods) > 256 {
			protocolFail("door-invalid-frame")
		}
		for pk, mv := range mods {
			if !isSafeRelPath(pk) {
				protocolFail("door-invalid-frame")
			}
			mo, ok := mv.(map[string]interface{})
			if !ok {
				protocolFail("door-invalid-frame")
			}
			f, ok := mo["file"].(string)
			if !ok || !isSafeRelPath(f) {
				protocolFail("door-invalid-frame")
			}
			if errsVal, hasErrs := mo["errors"]; hasErrs && errsVal != nil {
				errsMap, ok := errsVal.(map[string]interface{})
				if !ok || len(errsMap) > 256 {
					protocolFail("door-invalid-frame")
				}
				for code, specVal := range errsMap {
					spec, ok := specVal.(string)
					if !ok || !isValidErrorCode(code) || strings.HasPrefix(code, "door-") || spec == "" || strings.ContainsRune(spec, 0) {
						protocolFail("door-invalid-frame")
					}
				}
			}
		}
	}
}

func verifyRuntimeFileHashes(projectRoot string, hashes map[string]interface{}, buildPinned map[string]string) bool {
	if len(hashes) == 0 || len(hashes) > maxHashedFiles {
		return false
	}
	canonRoot, err := filepath.EvalSymlinks(projectRoot)
	if err != nil {
		return false
	}
	canonRoot = filepath.Clean(canonRoot)
	var total int64
	verified := make(map[string]string, len(hashes))
	seenLower := make(map[string]string, len(hashes)+len(buildPinned))
	for rawPath, rawExpected := range hashes {
		expected, ok := rawExpected.(string)
		if !ok || !isSafeRelPath(rawPath) || !isHex64(expected) {
			return false
		}
		norm := normalizeRel(rawPath)
		lowerNorm := strings.ToLower(norm)
		if prevPath, exists := seenLower[lowerNorm]; exists && prevPath != norm {
			return false
		}
		seenLower[lowerNorm] = norm
		if prev, dup := verified[norm]; dup {
			if !strings.EqualFold(prev, expected) {
				return false
			}
			continue
		}
		cur := canonRoot
		for _, seg := range strings.Split(norm, "/") {
			cur = filepath.Join(cur, seg)
			fi, err := os.Lstat(cur)
			if err != nil || fi.Mode()&os.ModeSymlink != 0 {
				return false
			}
		}
		fi, err := os.Lstat(cur)
		if err != nil || !fi.Mode().IsRegular() || fi.Size() > maxHashedFileBytes {
			return false
		}
		total += fi.Size()
		if total > maxTotalHashed {
			return false
		}
		data, err := os.ReadFile(cur)
		if err != nil {
			return false
		}
		sum := sha256.Sum256(data)
		actual := hex.EncodeToString(sum[:])
		if !strings.EqualFold(actual, expected) {
			return false
		}
		if built, hasBuilt := buildPinned[norm]; hasBuilt {
			if !strings.EqualFold(actual, built) {
				return false
			}
		}
		verified[norm] = strings.ToLower(actual)
	}
	for builtPath, builtHash := range buildPinned {
		lowerBuilt := strings.ToLower(builtPath)
		if prevPath, exists := seenLower[lowerBuilt]; exists && prevPath != builtPath {
			return false
		}
		got, ok := verified[builtPath]
		if !ok || !strings.EqualFold(got, builtHash) {
			return false
		}
	}
	return true
}

func parseFixedUTC(ts string) (time.Time, bool) {
	if !strings.HasSuffix(ts, "Z") && !strings.HasSuffix(ts, "+00:00") && !strings.HasSuffix(ts, "-00:00") {
		return time.Time{}, false
	}
	t, err := time.Parse(time.RFC3339Nano, ts)
	if err != nil {
		return time.Time{}, false
	}
	return t.UTC(), true
}

func truncateUTF8Bytes(s string, maxBytes int) string {
	if len(s) <= maxBytes {
		return s
	}
	end := maxBytes
	for end > 0 && (s[end]&0xC0) == 0x80 {
		end--
	}
	return s[:end]
}

func sanitizeError(prompt string, err *ReplyError) map[string]interface{} {
	if err == nil || !isValidErrorCode(err.Code) || strings.HasPrefix(err.Code, "door-") {
		return map[string]interface{}{"code": "door-application-error"}
	}
	allowed := false
	if err.ExplicitDeclared {
		allowed = true
	} else if !isDisallowedSystemCode(err.Code) {
		rt.mu.Lock()
		if rt.declaredErrors[err.Code] {
			allowed = true
		} else if mods, ok := rt.moduleDeclaredErrors[prompt]; ok && mods[err.Code] {
			allowed = true
		}
		rt.mu.Unlock()
	}
	if !allowed {
		return map[string]interface{}{"code": "door-application-error"}
	}
	out := map[string]interface{}{"code": err.Code}
	msg := truncateUTF8Bytes(strings.ReplaceAll(err.Message, "\x00", ""), 1024)
	if msg != "" && msg != err.Code {
		out["message"] = msg
	}
	if err.Details != nil && checkJSONDepth(err.Details, 0) {
		if b, merr := json.Marshal(err.Details); merr == nil && len(b) <= 32*1024 {
			out["details"] = err.Details
		}
	}
	return out
}

func ClassifyFallbackError(prompt string, err error) *ReplyError {
	if err == nil {
		return nil
	}
	var coded *CodedError
	if errors.As(err, &coded) {
		if coded.Declared && isValidErrorCode(coded.Code) && !isDisallowedSystemCode(coded.Code) {
			return &ReplyError{
				Code:             coded.Code,
				Message:          coded.Message,
				Details:          coded.Details,
				ExplicitDeclared: false,
			}
		}
		return &ReplyError{Code: "door-application-error"}
	}
	var ec interface{ ErrorCode() string }
	if errors.As(err, &ec) {
		code := ec.ErrorCode()
		if isValidErrorCode(code) && !isDisallowedSystemCode(code) {
			return &ReplyError{Code: code, Message: err.Error()}
		}
	}
	var c interface{ Code() string }
	if errors.As(err, &c) {
		code := c.Code()
		if isValidErrorCode(code) && !isDisallowedSystemCode(code) {
			return &ReplyError{Code: code, Message: err.Error()}
		}
	}
	msg := err.Error()
	if isValidErrorCode(msg) && !isDisallowedSystemCode(msg) {
		return &ReplyError{Code: msg}
	}
	return &ReplyError{Code: "door-application-error"}
}

func activeCallID() (int64, error) {
	rt.mu.Lock()
	defer rt.mu.Unlock()
	if len(rt.callStack) == 0 {
		return 0, errors.New("no active door call")
	}
	return rt.callStack[len(rt.callStack)-1].id, nil
}

func markActiveCallUndeclaredFailed() {
	rt.mu.Lock()
	if len(rt.callStack) > 0 {
		rt.callStack[len(rt.callStack)-1].undeclaredFailed = true
	}
	rt.mu.Unlock()
}

func Invoke(targetPrompt, op string, input map[string]interface{}) (json.RawMessage, *CodedError) {
	cid, err := activeCallID()
	if err != nil {
		return nil, &CodedError{Code: "door-application-error", Message: err.Error()}
	}
	if input == nil {
		input = map[string]interface{}{}
	}
	rt.wireMu.Lock()
	sendFrame(map[string]interface{}{
		"id": cid,
		"invoke": map[string]interface{}{
			"prompt": targetPrompt,
			"op":     op,
			"input":  input,
		},
	})
	for {
		frame, ok := receiveFrame()
		if !ok {
			rt.wireMu.Unlock()
			return nil, &CodedError{Code: "door-application-error", Message: "wire eof"}
		}
		if _, isSetup := frame["setup"]; isSetup {
			rt.wireMu.Unlock()
			protocolFail("door-invalid-frame")
		}
		if _, isCall := frame["call"]; isCall {
			rt.wireMu.Unlock()
			serveCallFrame(frame)
			rt.wireMu.Lock()
			continue
		}
		replyID, ok := parsePositiveSafeInt(frame["id"])
		if !ok || replyID != cid {
			rt.wireMu.Unlock()
			protocolFail("door-invalid-frame")
		}
		if errVal, hasErr := frame["error"]; hasErr {
			rt.wireMu.Unlock()
			em, ok := errVal.(map[string]interface{})
			if !ok {
				protocolFail("door-invalid-frame")
			}
			code, ok := em["code"].(string)
			if !ok || !isValidErrorCode(code) {
				protocolFail("door-invalid-frame")
			}
			msg, _ := em["message"].(string)
			decl, _ := em["declared"].(bool)
			details := em["details"]
			if !decl {
				markActiveCallUndeclaredFailed()
			}
			return nil, &CodedError{Code: code, Message: msg, Declared: decl, Details: details}
		}
		resVal, hasRes := frame["invoke_result"]
		if !hasRes {
			rt.wireMu.Unlock()
			protocolFail("door-invalid-frame")
		}
		rt.wireMu.Unlock()
		b, merr := json.Marshal(resVal)
		if merr != nil {
			return nil, &CodedError{Code: "door-application-error", Message: merr.Error()}
		}
		return json.RawMessage(b), nil
	}
}

func Port(op string, args map[string]interface{}) (json.RawMessage, error) {
	cid, err := activeCallID()
	if err != nil {
		return nil, err
	}
	if args == nil {
		args = map[string]interface{}{}
	}
	rt.wireMu.Lock()
	sendFrame(map[string]interface{}{
		"id": cid,
		"port": map[string]interface{}{
			"op":   op,
			"args": args,
		},
	})
	for {
		frame, ok := receiveFrame()
		if !ok {
			rt.wireMu.Unlock()
			return nil, errors.New("wire eof")
		}
		if _, isSetup := frame["setup"]; isSetup {
			rt.wireMu.Unlock()
			protocolFail("door-invalid-frame")
		}
		if _, isCall := frame["call"]; isCall {
			rt.wireMu.Unlock()
			serveCallFrame(frame)
			rt.wireMu.Lock()
			continue
		}
		replyID, ok := parsePositiveSafeInt(frame["id"])
		if !ok || replyID != cid {
			rt.wireMu.Unlock()
			protocolFail("door-invalid-frame")
		}
		if errVal, hasErr := frame["error"]; hasErr {
			rt.wireMu.Unlock()
			em, ok := errVal.(map[string]interface{})
			if !ok {
				protocolFail("door-invalid-frame")
			}
			code, ok := em["code"].(string)
			if !ok || !isValidErrorCode(code) {
				protocolFail("door-invalid-frame")
			}
			msg, _ := em["message"].(string)
			return nil, &CodedError{Code: code, Message: msg}
		}
		resVal, hasRes := frame["reply"]
		if !hasRes {
			rt.wireMu.Unlock()
			protocolFail("door-invalid-frame")
		}
		rt.wireMu.Unlock()
		b, merr := json.Marshal(resVal)
		if merr != nil {
			return nil, merr
		}
		return json.RawMessage(b), nil
	}
}

func normalizeSQLParams(params interface{}) interface{} {
	if params == nil {
		return []interface{}{}
	}
	rv := reflect.ValueOf(params)
	switch rv.Kind() {
	case reflect.Slice:
		if rv.IsNil() {
			return []interface{}{}
		}
	case reflect.Map:
		if rv.IsNil() {
			return map[string]interface{}{}
		}
	}
	return params
}

func SqlLocalQuery(resource, sqlStr string, params interface{}) (json.RawMessage, error) {
	return Port("sql.local_query", map[string]interface{}{
		"resource": resource,
		"sql":      sqlStr,
		"params":   normalizeSQLParams(params),
	})
}

func SqlExecute(resource, statement string, params interface{}) (json.RawMessage, error) {
	args := map[string]interface{}{
		"statement": statement,
		"params":    normalizeSQLParams(params),
	}
	if resource != "" {
		args["resource"] = resource
	}
	return Port("sql.execute", args)
}

func serveCallFrame(frame map[string]interface{}) {
	if len(frame) != 3 {
		protocolFail("door-invalid-frame")
	}
	if v, _ := frame["v"].(string); v != Version {
		protocolFail("door-invalid-frame")
	}
	id, ok := parsePositiveSafeInt(frame["id"])
	if !ok {
		protocolFail("door-invalid-frame")
	}
	callObj, ok := frame["call"].(map[string]interface{})
	if !ok {
		protocolFail("door-invalid-frame")
	}
	promptName, ok1 := callObj["prompt"].(string)
	opName, ok2 := callObj["op"].(string)
	if !ok1 || !ok2 || promptName == "" || opName == "" {
		protocolFail("door-invalid-frame")
	}
	rawInputBytes, err := json.Marshal(callObj["input"])
	if err != nil {
		protocolFail("door-invalid-frame")
	}

	rt.mu.Lock()
	if id <= rt.lastCallID {
		rt.mu.Unlock()
		protocolFail("door-invalid-frame")
	}
	rt.lastCallID = id
	rt.callStack = append(rt.callStack, callFrame{id: id})
	ops := rt.cfg.Handlers[promptName]
	var handler Handler
	if ops != nil {
		handler = ops[opName]
	}
	if handler == nil && rt.cfg.DefaultPrompt != "" {
		if defOps := rt.cfg.Handlers[rt.cfg.DefaultPrompt]; defOps != nil {
			handler = defOps[opName]
		}
	}
	rt.mu.Unlock()

	defer func() {
		rt.mu.Lock()
		if len(rt.callStack) > 0 {
			rt.callStack = rt.callStack[:len(rt.callStack)-1]
		}
		rt.mu.Unlock()
	}()

	if handler == nil {
		rt.wireMu.Lock()
		sendCallReply(id, map[string]interface{}{
			"id":    id,
			"error": map[string]interface{}{"code": "door-application-error"},
		})
		rt.wireMu.Unlock()
		return
	}

	var result interface{}
	var replyErr *ReplyError
	func() {
		defer func() {
			if rec := recover(); rec != nil {
				replyErr = &ReplyError{Code: "door-application-error"}
			}
		}()
		result, replyErr = handler(json.RawMessage(rawInputBytes))
	}()

	// Defense-in-depth: even if user code caught an UndeclaredPanic via recover(),
	// fail closed whenever an undeclared nested invoke error occurred during this call.
	rt.mu.Lock()
	undeclaredHit := len(rt.callStack) > 0 && rt.callStack[len(rt.callStack)-1].undeclaredFailed
	rt.mu.Unlock()
	if undeclaredHit {
		replyErr = &ReplyError{Code: "door-application-error"}
	}

	rt.wireMu.Lock()
	defer rt.wireMu.Unlock()
	if replyErr != nil {
		sendCallReply(id, map[string]interface{}{
			"id":    id,
			"error": sanitizeError(promptName, replyErr),
		})
		return
	}
	sendCallReply(id, map[string]interface{}{
		"id":     id,
		"result": result,
	})
}

func Serve(cfg ServeConfig) {
	rt.mu.Lock()
	rt.cfg = cfg
	rt.reader = bufio.NewReaderSize(wireinit.WireIn, 64*1024)
	rt.writer = wireinit.WireOut
	rt.mu.Unlock()

	first, ok := receiveFrame()
	if !ok {
		return
	}
	if len(first) != 2 {
		protocolFail("door-invalid-frame")
	}
	if v, _ := first["v"].(string); v != Version {
		protocolFail("door-invalid-frame")
	}
	setup, ok := first["setup"].(map[string]interface{})
	if !ok {
		protocolFail("door-invalid-frame")
	}
	validateRuntimeSetupStructure(setup)

	if ftVal, exists := setup["fixed_time"]; exists && ftVal != nil {
		ftStr, ok := ftVal.(string)
		if !ok {
			protocolFail("door-invalid-frame")
		}
		parsed, ok := parseFixedUTC(ftStr)
		if !ok {
			protocolFail("door-invalid-frame")
		}
		rt.mu.Lock()
		rt.fixedTime = parsed
		rt.fixedTimeStr = ftStr
		rt.fixedTimeSet = true
		rt.mu.Unlock()
	}

	if deVal, exists := setup["declared_errors"]; exists && deVal != nil {
		arr, ok := deVal.([]interface{})
		if !ok || len(arr) > 256 {
			protocolFail("door-invalid-frame")
		}
		rt.mu.Lock()
		for _, el := range arr {
			code, ok := el.(string)
			if !ok || !isValidErrorCode(code) || strings.HasPrefix(code, "door-") {
				rt.mu.Unlock()
				protocolFail("door-invalid-frame")
			}
			rt.declaredErrors[code] = true
		}
		rt.mu.Unlock()
	}

	if mods, ok := setup["modules"].(map[string]interface{}); ok {
		rt.mu.Lock()
		for pk, mv := range mods {
			if mo, ok := mv.(map[string]interface{}); ok {
				if errs, ok := mo["errors"].(map[string]interface{}); ok {
					m := map[string]bool{}
					for code := range errs {
						if isValidErrorCode(code) && !strings.HasPrefix(code, "door-") {
							m[code] = true
						}
					}
					if len(m) > 0 {
						rt.moduleDeclaredErrors[pk] = m
					}
				}
			}
		}
		rt.mu.Unlock()
	}

	if runtimeBuildSetupFingerprint(setup) != cfg.BuildSetupFingerprint {
		sendFrame(map[string]interface{}{
			"v":     Version,
			"error": map[string]interface{}{"code": "door-hash-mismatch"},
		})
		return
	}

	if hashesVal, hasHashes := setup["file_hashes"]; hasHashes && hashesVal != nil {
		hashes, ok := hashesVal.(map[string]interface{})
		if !ok || !verifyRuntimeFileHashes(cfg.ProjectRoot, hashes, cfg.BuildPinnedFiles) {
			sendFrame(map[string]interface{}{
				"v":     Version,
				"error": map[string]interface{}{"code": "door-hash-mismatch"},
			})
			return
		}
	} else if cfg.PinnedAtBuild {
		sendFrame(map[string]interface{}{
			"v":     Version,
			"error": map[string]interface{}{"code": "door-hash-mismatch"},
		})
		return
	}

	sendFrame(map[string]interface{}{
		"v":        Version,
		"setup_ok": true,
	})

	for {
		frame, ok := receiveFrame()
		if !ok {
			return
		}
		if _, isSetup := frame["setup"]; isSetup {
			protocolFail("door-invalid-frame")
		}
		serveCallFrame(frame)
	}
}
"#;

const SQLDRIVER_GO: &str = r#"package doorrt

import (
	"bytes"
	"context"
	"database/sql"
	"database/sql/driver"
	"encoding/json"
	"errors"
	"io"
	"time"
)

func init() {
	sql.Register("pdd-door", &pddSQLDriver{})
}

func OpenSQLDB(resource string) (*sql.DB, error) {
	if resource == "" {
		return nil, errors.New("empty database resource")
	}
	return sql.OpenDB(&pddSQLConnector{resource: resource}), nil
}

func MustOpenSQLDB(resource string) *sql.DB {
	db, err := OpenSQLDB(resource)
	if err != nil {
		PanicUndeclared(err)
	}
	return db
}

type pddSQLDriver struct{}

func (d *pddSQLDriver) Open(name string) (driver.Conn, error) {
	return &pddSQLConn{resource: name}, nil
}

func (d *pddSQLDriver) OpenConnector(name string) (driver.Connector, error) {
	return &pddSQLConnector{resource: name}, nil
}

type pddSQLConnector struct {
	resource string
}

func (c *pddSQLConnector) Connect(_ context.Context) (driver.Conn, error) {
	return &pddSQLConn{resource: c.resource}, nil
}

func (c *pddSQLConnector) Driver() driver.Driver {
	return &pddSQLDriver{}
}

type pddSQLConn struct {
	resource string
	activeTx *pddSQLTx
}

func (c *pddSQLConn) Prepare(query string) (driver.Stmt, error) {
	return &pddSQLStmt{conn: c, query: query}, nil
}

func (c *pddSQLConn) PrepareContext(_ context.Context, query string) (driver.Stmt, error) {
	return &pddSQLStmt{conn: c, query: query}, nil
}

func (c *pddSQLConn) Close() error {
	return nil
}

func (c *pddSQLConn) Begin() (driver.Tx, error) {
	tx := &pddSQLTx{conn: c}
	c.activeTx = tx
	return tx, nil
}

func (c *pddSQLConn) BeginTx(_ context.Context, _ driver.TxOptions) (driver.Tx, error) {
	tx := &pddSQLTx{conn: c}
	c.activeTx = tx
	return tx, nil
}

func convertDriverValue(v driver.Value) interface{} {
	switch x := v.(type) {
	case nil:
		return nil
	case time.Time:
		return x.UTC().Format(time.RFC3339Nano)
	case []byte:
		return string(x)
	default:
		return x
	}
}

func namedValuesToParams(args []driver.NamedValue) interface{} {
	if len(args) == 0 {
		return []interface{}{}
	}
	hasNamed := false
	for _, a := range args {
		if a.Name != "" {
			hasNamed = true
			break
		}
	}
	if hasNamed {
		m := make(map[string]interface{}, len(args))
		for _, a := range args {
			m[a.Name] = convertDriverValue(a.Value)
		}
		return m
	}
	arr := make([]interface{}, len(args))
	for i, a := range args {
		arr[i] = convertDriverValue(a.Value)
	}
	return arr
}

type sqlQueryWireResp struct {
	Columns      []string        `json:"columns"`
	Rows         [][]interface{} `json:"rows"`
	RowCount     int64           `json:"rowCount"`
	AffectedRows int64           `json:"affectedRows"`
	LastInsertID *int64          `json:"lastInsertId"`
}

func decodeSQLWireResp(raw json.RawMessage) (*sqlQueryWireResp, error) {
	dec := json.NewDecoder(bytes.NewReader(raw))
	dec.UseNumber()
	var resp sqlQueryWireResp
	if err := dec.Decode(&resp); err != nil {
		return nil, err
	}
	return &resp, nil
}

func jsonCellToDriverValue(cell interface{}) driver.Value {
	switch x := cell.(type) {
	case nil:
		return nil
	case json.Number:
		if i, err := x.Int64(); err == nil {
			return i
		}
		if f, err := x.Float64(); err == nil {
			return f
		}
		return x.String()
	case bool:
		return x
	case string:
		return x
	case float64:
		return x
	case int64:
		return x
	default:
		b, _ := json.Marshal(x)
		return string(b)
	}
}

func (c *pddSQLConn) ExecContext(_ context.Context, query string, args []driver.NamedValue) (driver.Result, error) {
	raw, err := SqlLocalQuery(c.resource, query, namedValuesToParams(args))
	if err != nil {
		return nil, err
	}
	resp, err := decodeSQLWireResp(raw)
	if err != nil {
		return nil, err
	}
	if c.activeTx != nil {
		c.activeTx.dirty = true
	}
	return &pddSQLResult{
		lastInsertID: resp.LastInsertID,
		affectedRows: resp.AffectedRows,
	}, nil
}

func (c *pddSQLConn) QueryContext(_ context.Context, query string, args []driver.NamedValue) (driver.Rows, error) {
	raw, err := SqlLocalQuery(c.resource, query, namedValuesToParams(args))
	if err != nil {
		return nil, err
	}
	resp, err := decodeSQLWireResp(raw)
	if err != nil {
		return nil, err
	}
	if c.activeTx != nil && (resp.AffectedRows > 0 || resp.LastInsertID != nil) {
		c.activeTx.dirty = true
	}
	return &pddSQLRows{
		columns: resp.Columns,
		rows:    resp.Rows,
		idx:     0,
	}, nil
}

type pddSQLStmt struct {
	conn  *pddSQLConn
	query string
}

func (s *pddSQLStmt) Close() error  { return nil }
func (s *pddSQLStmt) NumInput() int { return -1 }

func (s *pddSQLStmt) Exec(args []driver.Value) (driver.Result, error) {
	named := make([]driver.NamedValue, len(args))
	for i, v := range args {
		named[i] = driver.NamedValue{Ordinal: i + 1, Value: v}
	}
	return s.conn.ExecContext(context.Background(), s.query, named)
}

func (s *pddSQLStmt) Query(args []driver.Value) (driver.Rows, error) {
	named := make([]driver.NamedValue, len(args))
	for i, v := range args {
		named[i] = driver.NamedValue{Ordinal: i + 1, Value: v}
	}
	return s.conn.QueryContext(context.Background(), s.query, named)
}

func (s *pddSQLStmt) ExecContext(ctx context.Context, args []driver.NamedValue) (driver.Result, error) {
	return s.conn.ExecContext(ctx, s.query, args)
}

func (s *pddSQLStmt) QueryContext(ctx context.Context, args []driver.NamedValue) (driver.Rows, error) {
	return s.conn.QueryContext(ctx, s.query, args)
}

type pddSQLResult struct {
	lastInsertID *int64
	affectedRows int64
}

func (r *pddSQLResult) LastInsertId() (int64, error) {
	if r.lastInsertID == nil {
		return 0, errors.New("no last insert id")
	}
	return *r.lastInsertID, nil
}

func (r *pddSQLResult) RowsAffected() (int64, error) {
	return r.affectedRows, nil
}

type pddSQLRows struct {
	columns []string
	rows    [][]interface{}
	idx     int
}

func (r *pddSQLRows) Columns() []string { return r.columns }
func (r *pddSQLRows) Close() error      { return nil }

func (r *pddSQLRows) Next(dest []driver.Value) error {
	if r.idx >= len(r.rows) {
		return io.EOF
	}
	row := r.rows[r.idx]
	r.idx++
	for i := range dest {
		if i < len(row) {
			dest[i] = jsonCellToDriverValue(row[i])
		} else {
			dest[i] = nil
		}
	}
	return nil
}

type pddSQLTx struct {
	conn  *pddSQLConn
	dirty bool
	done  bool
}

func (t *pddSQLTx) Commit() error {
	if t.done {
		return sql.ErrTxDone
	}
	t.done = true
	if t.conn != nil && t.conn.activeTx == t {
		t.conn.activeTx = nil
	}
	return nil
}

func (t *pddSQLTx) Rollback() error {
	if t.done {
		return sql.ErrTxDone
	}
	t.done = true
	if t.conn != nil && t.conn.activeTx == t {
		t.conn.activeTx = nil
	}
	if t.dirty {
		return errors.New("pdd-door: sql.Tx rollback after write is unsupported")
	}
	return nil
}
"#;

// ============================================================================
// Embedded Stdlib Go AST Rewriter & Dispatch Codegen Tool
// ============================================================================

const GO_AST_TOOL_GO: &str = r##"package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/build"
	"go/format"
	"go/parser"
	"go/token"
	"os"
	"path"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
)

type Substitution struct {
	Kind     string `json:"kind"`
	Prompt   string `json:"prompt,omitempty"`
	Resource string `json:"resource,omitempty"`
}

type DoorModule struct {
	File       string              `json:"file"`
	Operations map[string][]string `json:"operations"`
	Swap       *Substitution       `json:"swap,omitempty"`
	Errors     map[string]string   `json:"errors"`
}

type DoorSetup struct {
	Modules        map[string]DoorModule   `json:"modules"`
	File           string                  `json:"file,omitempty"`
	Export         string                  `json:"export,omitempty"`
	Params         []string                `json:"params"`
	Substitutions  map[string]Substitution `json:"substitutions"`
	DeclaredErrors []string                `json:"declared_errors"`
}

type Plan struct {
	OutDir                string            `json:"out_dir"`
	StageDir              string            `json:"stage_dir"`
	ProjectRoot           string            `json:"project_root"`
	ModulePath            string            `json:"module_path"`
	LocalModules          map[string]string `json:"local_modules"`
	BuildSetupFingerprint string            `json:"build_setup_fingerprint"`
	Pinned                bool              `json:"pinned"`
	PinnedFiles           map[string]string `json:"pinned_files"`
	GoFiles               []string          `json:"go_files"`
	Setup                 DoorSetup         `json:"setup"`
}

type Report struct {
	MainPkgRel     string   `json:"main_pkg_rel"`
	RewrittenFiles []string `json:"rewritten_files"`
	GeneratedFiles []string `json:"generated_files"`
}

type parsedFile struct {
	rel     string
	dir     string
	pkgName string
	impPath string
	fset    *token.FileSet
	file    *ast.File
	src     []byte
}

type errSymbolInfo struct {
	fileRel   string
	pkgDir    string
	pkgName   string
	impPath   string
	symName   string
	kind      string // "var", "struct", "string_type", "other_type"
	ptrRecv   bool
	msgField  string
	codeField string
}

type paramInfo struct {
	name       string
	typeExpr   string
	rawType    ast.Expr
	isContext  bool
	isVariadic bool
}

type funcTarget struct {
	fileRel     string
	pkgDir      string
	pkgName     string
	impPath     string
	goName      string
	recvType    string
	recvPtr     bool
	isFuncVar   bool
	params      []paramInfo
	retTypes    []string
	hasErrorRet bool
	rawFuncType *ast.FuncType
	funcDecl    *ast.FuncDecl
	varLit      *ast.FuncLit
}

func fail(code string) {
	fmt.Fprintf(os.Stderr, "PDD_DOOR_ERR:%s\n", code)
	os.Exit(1)
}

func normRel(p string) string {
	s := strings.ReplaceAll(p, `\`, "/")
	s = strings.TrimPrefix(s, "./")
	parts := strings.Split(s, "/")
	out := make([]string, 0, len(parts))
	for _, seg := range parts {
		if seg != "" && seg != "." {
			out = append(out, seg)
		}
	}
	return strings.Join(out, "/")
}

func pkgDirOf(rel string) string {
	idx := strings.LastIndex(rel, "/")
	if idx < 0 {
		return ""
	}
	return rel[:idx]
}

func exprString(fset *token.FileSet, e ast.Node) string {
	var buf bytes.Buffer
	_ = format.Node(&buf, fset, e)
	return buf.String()
}

func toPascalCase(s string) string {
	parts := strings.FieldsFunc(s, func(r rune) bool { return r == '_' || r == '-' })
	var b strings.Builder
	for _, p := range parts {
		if p == "" {
			continue
		}
		b.WriteString(strings.ToUpper(p[:1]))
		if len(p) > 1 {
			b.WriteString(p[1:])
		}
	}
	return b.String()
}

func isExportedName(name string) bool {
	if name == "" {
		return false
	}
	c := name[0]
	return c >= 'A' && c <= 'Z'
}

func writeIfChanged(baseDir, rel string, data []byte) (bool, error) {
	full := filepath.Join(baseDir, filepath.FromSlash(rel))
	if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
		return false, err
	}
	if old, err := os.ReadFile(full); err == nil && bytes.Equal(old, data) {
		return false, nil
	}
	if err := os.WriteFile(full, data, 0o644); err != nil {
		return false, err
	}
	return true, nil
}

func collectImportsMap(f *ast.File, pkgNameByImpPath map[string]string) map[string]string {
	m := map[string]string{}
	for _, imp := range f.Imports {
		p, err := strconv.Unquote(imp.Path.Value)
		if err != nil {
			continue
		}
		var name string
		if imp.Name != nil {
			name = imp.Name.Name
		} else if known, ok := pkgNameByImpPath[p]; ok {
			name = known
		} else {
			base := path.Base(p)
			if len(base) >= 2 && base[0] == 'v' {
				if _, err := strconv.Atoi(base[1:]); err == nil {
					base = path.Base(path.Dir(p))
				}
			}
			name = base
		}
		m[name] = p
	}
	return m
}

func isContextType(imports map[string]string, t ast.Expr) bool {
	sel, ok := t.(*ast.SelectorExpr)
	if !ok || sel.Sel.Name != "Context" {
		return false
	}
	id, ok := sel.X.(*ast.Ident)
	if !ok {
		return false
	}
	return imports[id.Name] == "context"
}

func isSQLDBType(imports map[string]string, t ast.Expr) bool {
	star, ok := t.(*ast.StarExpr)
	if !ok {
		return false
	}
	sel, ok := star.X.(*ast.SelectorExpr)
	if !ok || sel.Sel.Name != "DB" {
		return false
	}
	id, ok := sel.X.(*ast.Ident)
	if !ok {
		return false
	}
	return imports[id.Name] == "database/sql"
}

func isErrorType(t ast.Expr) bool {
	id, ok := t.(*ast.Ident)
	return ok && id.Name == "error"
}

func rewriteTypeQualifiers(
	fset *token.FileSet,
	t ast.Expr,
	fileImports map[string]string,
	extraImports map[string]string,
) string {
	// Parse a fresh copy of the type expression and remap any package selector to a
	// collision-free alias registered in `extraImports`.
	raw := exprString(fset, t)
	wrapper := "package p\ntype _ " + raw + "\n"
	fs := token.NewFileSet()
	f, err := parser.ParseFile(fs, "t.go", wrapper, 0)
	if err != nil {
		return raw
	}
	ts := f.Decls[0].(*ast.GenDecl).Specs[0].(*ast.TypeSpec)
	ast.Inspect(ts.Type, func(n ast.Node) bool {
		if sel, ok := n.(*ast.SelectorExpr); ok {
			if id, ok := sel.X.(*ast.Ident); ok {
				if impPath, exists := fileImports[id.Name]; exists {
					alias, ok := extraImports[impPath]
					if !ok {
						alias = fmt.Sprintf("__pdd_tp_%d", len(extraImports))
						extraImports[impPath] = alias
					}
					id.Name = alias
				}
			}
		}
		return true
	})
	return exprString(fs, ts.Type)
}

func extractFuncInfo(
	pf *parsedFile,
	pkgNameByImpPath map[string]string,
	goName, recvType string,
	recvPtr, isFuncVar bool,
	ft *ast.FuncType,
	fd *ast.FuncDecl,
	fl *ast.FuncLit,
) *funcTarget {
	imports := collectImportsMap(pf.file, pkgNameByImpPath)
	params := []paramInfo{}
	paramIdx := 0
	if ft.Params != nil {
		for _, field := range ft.Params.List {
			isVar := false
			tExpr := field.Type
			if ell, ok := tExpr.(*ast.Ellipsis); ok {
				isVar = true
				tExpr = ell.Elt
			}
			ts := exprString(pf.fset, tExpr)
			isCtx := !isVar && isContextType(imports, tExpr)
			if len(field.Names) == 0 {
				params = append(params, paramInfo{
					name:       fmt.Sprintf("__pdd_arg_%d", paramIdx),
					typeExpr:   ts,
					rawType:    tExpr,
					isContext:  isCtx,
					isVariadic: isVar,
				})
				paramIdx++
			} else {
				for _, n := range field.Names {
					name := n.Name
					if name == "_" {
						name = fmt.Sprintf("__pdd_arg_%d", paramIdx)
					}
					params = append(params, paramInfo{
						name:       name,
						typeExpr:   ts,
						rawType:    tExpr,
						isContext:  isCtx,
						isVariadic: isVar,
					})
					paramIdx++
				}
			}
		}
	}
	var retTypes []string
	hasErr := false
	if ft.Results != nil {
		var flat []ast.Expr
		for _, field := range ft.Results.List {
			n := len(field.Names)
			if n == 0 {
				n = 1
			}
			for i := 0; i < n; i++ {
				flat = append(flat, field.Type)
			}
		}
		if len(flat) > 0 && isErrorType(flat[len(flat)-1]) {
			hasErr = true
			flat = flat[:len(flat)-1]
		}
		for _, r := range flat {
			retTypes = append(retTypes, exprString(pf.fset, r))
		}
	}
	return &funcTarget{
		fileRel:     pf.rel,
		pkgDir:      pf.dir,
		pkgName:     pf.pkgName,
		impPath:     pf.impPath,
		goName:      goName,
		recvType:    recvType,
		recvPtr:     recvPtr,
		isFuncVar:   isFuncVar,
		params:      params,
		retTypes:    retTypes,
		hasErrorRet: hasErr,
		rawFuncType: ft,
		funcDecl:    fd,
		varLit:      fl,
	}
}

func listFuncsInFile(pf *parsedFile, pkgNameByImpPath map[string]string) []*funcTarget {
	var out []*funcTarget
	for _, decl := range pf.file.Decls {
		switch d := decl.(type) {
		case *ast.FuncDecl:
			if d.Name.Name == "init" {
				continue
			}
			recvType := ""
			recvPtr := false
			if d.Recv != nil && len(d.Recv.List) > 0 {
				rt := d.Recv.List[0].Type
				if star, ok := rt.(*ast.StarExpr); ok {
					recvPtr = true
					rt = star.X
				}
				if id, ok := rt.(*ast.Ident); ok {
					recvType = id.Name
				} else if idx, ok := rt.(*ast.IndexExpr); ok {
					if id, ok := idx.X.(*ast.Ident); ok {
						recvType = id.Name
					}
				}
			}
			out = append(out, extractFuncInfo(pf, pkgNameByImpPath, d.Name.Name, recvType, recvPtr, false, d.Type, d, nil))
		case *ast.GenDecl:
			if d.Tok != token.VAR {
				continue
			}
			for _, spec := range d.Specs {
				vs, ok := spec.(*ast.ValueSpec)
				if !ok || len(vs.Names) != len(vs.Values) {
					continue
				}
				for i, n := range vs.Names {
					if fl, ok := vs.Values[i].(*ast.FuncLit); ok {
						out = append(out, extractFuncInfo(pf, pkgNameByImpPath, n.Name, "", false, true, fl.Type, nil, fl))
					}
				}
			}
		}
	}
	return out
}

func resolveOpTarget(funcs []*funcTarget, op string) (*funcTarget, bool) {
	if strings.Contains(op, ".") {
		parts := strings.SplitN(op, ".", 2)
		pascalMeth := toPascalCase(parts[1])
		var matches []*funcTarget
		for _, fn := range funcs {
			if fn.recvType == parts[0] && (fn.goName == parts[1] || fn.goName == pascalMeth || strings.EqualFold(fn.goName, pascalMeth)) {
				matches = append(matches, fn)
			}
		}
		if len(matches) == 1 {
			return matches[0], true
		}
		return nil, false
	}
	for _, fn := range funcs {
		if fn.recvType == "" && fn.goName == op {
			return fn, true
		}
	}
	pascal := toPascalCase(op)
	var topMatches []*funcTarget
	for _, fn := range funcs {
		if fn.recvType == "" && (fn.goName == pascal || strings.EqualFold(fn.goName, op) || strings.EqualFold(fn.goName, pascal)) {
			topMatches = append(topMatches, fn)
		}
	}
	if len(topMatches) == 1 {
		return topMatches[0], true
	}
	if len(topMatches) > 1 {
		return nil, false
	}
	var methMatches []*funcTarget
	for _, fn := range funcs {
		if fn.recvType != "" && (fn.goName == op || fn.goName == pascal || strings.EqualFold(fn.goName, pascal)) {
			methMatches = append(methMatches, fn)
		}
	}
	if len(methMatches) == 1 {
		return methMatches[0], true
	}
	return nil, false
}

func resolveErrorSymbol(filesByRel map[string]*parsedFile, pkgFiles map[string][]*parsedFile, spec string) (*errSymbolInfo, error) {
	parts := strings.SplitN(spec, "#", 2)
	if len(parts) != 2 {
		return nil, fmt.Errorf("invalid error spec %q", spec)
	}
	rel := normRel(parts[0])
	sym := parts[1]
	pf, ok := filesByRel[rel]
	if !ok {
		return nil, fmt.Errorf("missing error file %q", rel)
	}
	for _, decl := range pf.file.Decls {
		gd, ok := decl.(*ast.GenDecl)
		if !ok {
			continue
		}
		if gd.Tok == token.VAR || gd.Tok == token.CONST {
			for _, sp := range gd.Specs {
				vs := sp.(*ast.ValueSpec)
				for _, n := range vs.Names {
					if n.Name == sym {
						return &errSymbolInfo{
							fileRel: rel,
							pkgDir:  pf.dir,
							pkgName: pf.pkgName,
							impPath: pf.impPath,
							symName: sym,
							kind:    "var",
						}, nil
					}
				}
			}
		}
		if gd.Tok == token.TYPE {
			for _, sp := range gd.Specs {
				ts := sp.(*ast.TypeSpec)
				if ts.Name.Name != sym {
					continue
				}
				info := &errSymbolInfo{
					fileRel: rel,
					pkgDir:  pf.dir,
					pkgName: pf.pkgName,
					impPath: pf.impPath,
					symName: sym,
					kind:    "other_type",
				}
				switch ut := ts.Type.(type) {
				case *ast.StructType:
					info.kind = "struct"
					if ut.Fields != nil {
						for _, field := range ut.Fields.List {
							id, isStr := field.Type.(*ast.Ident)
							if !isStr || id.Name != "string" {
								continue
							}
							for _, fn := range field.Names {
								lower := strings.ToLower(fn.Name)
								if isExportedName(fn.Name) {
									if info.msgField == "" && (lower == "message" || lower == "msg" || lower == "detail" || lower == "sku" || lower == "reason") {
										info.msgField = fn.Name
									}
									if info.codeField == "" && lower == "code" {
										info.codeField = fn.Name
									}
								}
							}
						}
					}
				case *ast.Ident:
					if ut.Name == "string" {
						info.kind = "string_type"
					}
				}
				for _, sib := range pkgFiles[pf.dir] {
					for _, sdecl := range sib.file.Decls {
						fd, ok := sdecl.(*ast.FuncDecl)
						if !ok || fd.Name.Name != "Error" || fd.Recv == nil || len(fd.Recv.List) == 0 {
							continue
						}
						rt := fd.Recv.List[0].Type
						if star, ok := rt.(*ast.StarExpr); ok {
							if id, ok := star.X.(*ast.Ident); ok && id.Name == sym {
								info.ptrRecv = true
							}
						}
					}
				}
				return info, nil
			}
		}
	}
	return nil, fmt.Errorf("error symbol %q not found in %q", sym, rel)
}

// ============================================================================
// Scope-Aware `time.Now()` / `time.Since()` / `time.Until()` Rewriter
// ============================================================================

type scopeStack []map[string]bool

func (s *scopeStack) push() {
	*s = append(*s, map[string]bool{})
}

func (s *scopeStack) pop() {
	*s = (*s)[:len(*s)-1]
}

func (s *scopeStack) declare(name string) {
	if name == "" || name == "_" || len(*s) == 0 {
		return
	}
	(*s)[len(*s)-1][name] = true
}

func (s *scopeStack) isShadowed(name string) bool {
	for i := len(*s) - 1; i >= 0; i-- {
		if (*s)[i][name] {
			return true
		}
	}
	return false
}

type timeRewriter struct {
	aliases  map[string]bool
	isDot    bool
	rewrote  bool
	otherRef map[string]bool
	scopes   scopeStack
}

func rewriteTimeCalls(pf *parsedFile) bool {
	aliases := map[string]bool{}
	isDot := false
	for _, imp := range pf.file.Imports {
		p, err := strconv.Unquote(imp.Path.Value)
		if err != nil || p != "time" {
			continue
		}
		if imp.Name != nil {
			if imp.Name.Name == "_" {
				continue
			}
			if imp.Name.Name == "." {
				isDot = true
			} else {
				aliases[imp.Name.Name] = true
			}
		} else {
			aliases["time"] = true
		}
	}
	if len(aliases) == 0 && !isDot {
		return false
	}

	rw := &timeRewriter{
		aliases:  aliases,
		isDot:    isDot,
		otherRef: map[string]bool{},
	}
	rw.scopes.push()
	for _, decl := range pf.file.Decls {
		switch d := decl.(type) {
		case *ast.FuncDecl:
			if d.Recv == nil {
				rw.scopes.declare(d.Name.Name)
			}
		case *ast.GenDecl:
			for _, sp := range d.Specs {
				switch s := sp.(type) {
				case *ast.ValueSpec:
					for _, n := range s.Names {
						rw.scopes.declare(n.Name)
					}
				case *ast.TypeSpec:
					rw.scopes.declare(s.Name.Name)
				}
			}
		}
	}

	for _, decl := range pf.file.Decls {
		rw.walkDecl(decl)
	}
	rw.scopes.pop()

	if !rw.rewrote {
		return false
	}

	ensureImport(pf.file, "__pdd_doorrt", "pdd.local/doorrt")
	if isDot {
		pf.file.Decls = append(pf.file.Decls, &ast.GenDecl{
			Tok: token.VAR,
			Specs: []ast.Spec{
				&ast.ValueSpec{
					Names: []*ast.Ident{ast.NewIdent("_")},
					Type:  ast.NewIdent("Duration"),
				},
			},
		})
	}
	for alias := range aliases {
		if !rw.otherRef[alias] {
			removeNamedImport(pf.file, alias, "time")
		}
	}
	return true
}

func (rw *timeRewriter) scanTypeForTimeRefs(t ast.Expr) {
	if t == nil {
		return
	}
	ast.Inspect(t, func(n ast.Node) bool {
		if sel, ok := n.(*ast.SelectorExpr); ok {
			if id, ok := sel.X.(*ast.Ident); ok && rw.aliases[id.Name] && !rw.scopes.isShadowed(id.Name) {
				rw.otherRef[id.Name] = true
			}
		}
		return true
	})
}

func (rw *timeRewriter) scanFieldListTypes(fl *ast.FieldList) {
	if fl == nil {
		return
	}
	for _, f := range fl.List {
		rw.scanTypeForTimeRefs(f.Type)
	}
}

func (rw *timeRewriter) declareFieldList(fl *ast.FieldList) {
	if fl == nil {
		return
	}
	for _, f := range fl.List {
		for _, n := range f.Names {
			rw.scopes.declare(n.Name)
		}
	}
}

func (rw *timeRewriter) walkDecl(decl ast.Decl) {
	switch d := decl.(type) {
	case *ast.FuncDecl:
		rw.scopes.push()
		rw.scanFieldListTypes(d.Recv)
		rw.declareFieldList(d.Recv)
		if d.Type != nil {
			rw.scanFieldListTypes(d.Type.TypeParams)
			rw.declareFieldList(d.Type.TypeParams)
			rw.scanFieldListTypes(d.Type.Params)
			rw.scanFieldListTypes(d.Type.Results)
			rw.declareFieldList(d.Type.Params)
			rw.declareFieldList(d.Type.Results)
		}
		if d.Body != nil {
			rw.walkBlock(d.Body, false)
		}
		rw.scopes.pop()
	case *ast.GenDecl:
		for _, sp := range d.Specs {
			switch s := sp.(type) {
			case *ast.ValueSpec:
				rw.scanTypeForTimeRefs(s.Type)
				for i, v := range s.Values {
					s.Values[i] = rw.walkExpr(v)
				}
			case *ast.TypeSpec:
				rw.scopes.push()
				rw.scanFieldListTypes(s.TypeParams)
				rw.declareFieldList(s.TypeParams)
				rw.scanTypeForTimeRefs(s.Type)
				rw.scopes.pop()
			}
		}
	}
}

func (rw *timeRewriter) walkBlock(b *ast.BlockStmt, pushScope bool) {
	if b == nil {
		return
	}
	if pushScope {
		rw.scopes.push()
		defer rw.scopes.pop()
	}
	for i, st := range b.List {
		b.List[i] = rw.walkStmt(st)
	}
}

func (rw *timeRewriter) walkStmt(st ast.Stmt) ast.Stmt {
	if st == nil {
		return nil
	}
	switch s := st.(type) {
	case *ast.BlockStmt:
		rw.walkBlock(s, true)
	case *ast.DeclStmt:
		if gd, ok := s.Decl.(*ast.GenDecl); ok {
			for _, sp := range gd.Specs {
				switch sp := sp.(type) {
				case *ast.ValueSpec:
					rw.scanTypeForTimeRefs(sp.Type)
					for i, v := range sp.Values {
						sp.Values[i] = rw.walkExpr(v)
					}
					for _, n := range sp.Names {
						rw.scopes.declare(n.Name)
					}
				case *ast.TypeSpec:
					rw.scopes.push()
					rw.scanFieldListTypes(sp.TypeParams)
					rw.declareFieldList(sp.TypeParams)
					rw.scanTypeForTimeRefs(sp.Type)
					rw.scopes.pop()
					rw.scopes.declare(sp.Name.Name)
				}
			}
		}
	case *ast.AssignStmt:
		for i, r := range s.Rhs {
			s.Rhs[i] = rw.walkExpr(r)
		}
		if s.Tok == token.DEFINE {
			for _, l := range s.Lhs {
				if id, ok := l.(*ast.Ident); ok {
					rw.scopes.declare(id.Name)
				}
			}
		} else {
			for i, l := range s.Lhs {
				s.Lhs[i] = rw.walkExpr(l)
			}
		}
	case *ast.ExprStmt:
		s.X = rw.walkExpr(s.X)
	case *ast.GoStmt:
		if ce, ok := rw.walkExpr(s.Call).(*ast.CallExpr); ok {
			s.Call = ce
		}
	case *ast.DeferStmt:
		if ce, ok := rw.walkExpr(s.Call).(*ast.CallExpr); ok {
			s.Call = ce
		}
	case *ast.ReturnStmt:
		for i, r := range s.Results {
			s.Results[i] = rw.walkExpr(r)
		}
	case *ast.SendStmt:
		s.Chan = rw.walkExpr(s.Chan)
		s.Value = rw.walkExpr(s.Value)
	case *ast.IncDecStmt:
		s.X = rw.walkExpr(s.X)
	case *ast.IfStmt:
		rw.scopes.push()
		s.Init = rw.walkStmt(s.Init)
		s.Cond = rw.walkExpr(s.Cond)
		rw.walkBlock(s.Body, true)
		if s.Else != nil {
			s.Else = rw.walkStmt(s.Else)
		}
		rw.scopes.pop()
	case *ast.ForStmt:
		rw.scopes.push()
		s.Init = rw.walkStmt(s.Init)
		s.Cond = rw.walkExpr(s.Cond)
		s.Post = rw.walkStmt(s.Post)
		rw.walkBlock(s.Body, true)
		rw.scopes.pop()
	case *ast.RangeStmt:
		rw.scopes.push()
		s.X = rw.walkExpr(s.X)
		if s.Tok == token.DEFINE {
			if id, ok := s.Key.(*ast.Ident); ok {
				rw.scopes.declare(id.Name)
			}
			if id, ok := s.Value.(*ast.Ident); ok {
				rw.scopes.declare(id.Name)
			}
		} else {
			s.Key = rw.walkExpr(s.Key)
			s.Value = rw.walkExpr(s.Value)
		}
		rw.walkBlock(s.Body, true)
		rw.scopes.pop()
	case *ast.SwitchStmt:
		rw.scopes.push()
		s.Init = rw.walkStmt(s.Init)
		s.Tag = rw.walkExpr(s.Tag)
		rw.walkBlock(s.Body, false)
		rw.scopes.pop()
	case *ast.TypeSwitchStmt:
		rw.scopes.push()
		s.Init = rw.walkStmt(s.Init)
		s.Assign = rw.walkStmt(s.Assign)
		rw.walkBlock(s.Body, false)
		rw.scopes.pop()
	case *ast.CaseClause:
		for i, e := range s.List {
			s.List[i] = rw.walkExpr(e)
		}
		rw.scopes.push()
		for i, b := range s.Body {
			s.Body[i] = rw.walkStmt(b)
		}
		rw.scopes.pop()
	case *ast.SelectStmt:
		rw.walkBlock(s.Body, false)
	case *ast.CommClause:
		rw.scopes.push()
		s.Comm = rw.walkStmt(s.Comm)
		for i, b := range s.Body {
			s.Body[i] = rw.walkStmt(b)
		}
		rw.scopes.pop()
	case *ast.LabeledStmt:
		s.Stmt = rw.walkStmt(s.Stmt)
	}
	return st
}

func makeDoorrtNowCall() *ast.CallExpr {
	return &ast.CallExpr{
		Fun: &ast.SelectorExpr{
			X:   ast.NewIdent("__pdd_doorrt"),
			Sel: ast.NewIdent("Now"),
		},
	}
}

func (rw *timeRewriter) walkExpr(expr ast.Expr) ast.Expr {
	if expr == nil {
		return nil
	}
	switch e := expr.(type) {
	case *ast.CallExpr:
		for i, a := range e.Args {
			e.Args[i] = rw.walkExpr(a)
		}
		if len(rw.aliases) > 0 {
			if sel, ok := e.Fun.(*ast.SelectorExpr); ok {
				if id, ok := sel.X.(*ast.Ident); ok && rw.aliases[id.Name] && !rw.scopes.isShadowed(id.Name) {
					switch sel.Sel.Name {
					case "Now":
						if len(e.Args) == 0 {
							rw.rewrote = true
							return makeDoorrtNowCall()
						}
					case "Since":
						if len(e.Args) == 1 {
							rw.rewrote = true
							return &ast.CallExpr{
								Fun: &ast.SelectorExpr{
									X:   makeDoorrtNowCall(),
									Sel: ast.NewIdent("Sub"),
								},
								Args: []ast.Expr{e.Args[0]},
							}
						}
					case "Until":
						if len(e.Args) == 1 {
							rw.rewrote = true
							return &ast.CallExpr{
								Fun: &ast.SelectorExpr{
									X:   &ast.ParenExpr{X: e.Args[0]},
									Sel: ast.NewIdent("Sub"),
								},
								Args: []ast.Expr{makeDoorrtNowCall()},
							}
						}
					}
				}
			}
		}
		if rw.isDot {
			if id, ok := e.Fun.(*ast.Ident); ok && !rw.scopes.isShadowed(id.Name) {
				switch id.Name {
				case "Now":
					if len(e.Args) == 0 {
						rw.rewrote = true
						return makeDoorrtNowCall()
					}
				case "Since":
					if len(e.Args) == 1 {
						rw.rewrote = true
						return &ast.CallExpr{
							Fun: &ast.SelectorExpr{
								X:   makeDoorrtNowCall(),
								Sel: ast.NewIdent("Sub"),
							},
							Args: []ast.Expr{e.Args[0]},
						}
					}
				case "Until":
					if len(e.Args) == 1 {
						rw.rewrote = true
						return &ast.CallExpr{
							Fun: &ast.SelectorExpr{
								X:   &ast.ParenExpr{X: e.Args[0]},
								Sel: ast.NewIdent("Sub"),
							},
							Args: []ast.Expr{makeDoorrtNowCall()},
						}
					}
				}
			}
		}
		e.Fun = rw.walkExpr(e.Fun)
		return e
	case *ast.SelectorExpr:
		if id, ok := e.X.(*ast.Ident); ok && rw.aliases[id.Name] && !rw.scopes.isShadowed(id.Name) {
			if e.Sel.Name == "Now" {
				rw.rewrote = true
				return &ast.SelectorExpr{
					X:   ast.NewIdent("__pdd_doorrt"),
					Sel: ast.NewIdent("Now"),
				}
			}
			rw.otherRef[id.Name] = true
			return e
		}
		e.X = rw.walkExpr(e.X)
		return e
	case *ast.FuncLit:
		rw.scopes.push()
		if e.Type != nil {
			rw.scanFieldListTypes(e.Type.Params)
			rw.scanFieldListTypes(e.Type.Results)
			rw.declareFieldList(e.Type.Params)
			rw.declareFieldList(e.Type.Results)
		}
		rw.walkBlock(e.Body, false)
		rw.scopes.pop()
		return e
	case *ast.CompositeLit:
		rw.scanTypeForTimeRefs(e.Type)
		for i, el := range e.Elts {
			e.Elts[i] = rw.walkExpr(el)
		}
		return e
	case *ast.KeyValueExpr:
		e.Key = rw.walkExpr(e.Key)
		e.Value = rw.walkExpr(e.Value)
		return e
	case *ast.ParenExpr:
		e.X = rw.walkExpr(e.X)
		return e
	case *ast.UnaryExpr:
		e.X = rw.walkExpr(e.X)
		return e
	case *ast.BinaryExpr:
		e.X = rw.walkExpr(e.X)
		e.Y = rw.walkExpr(e.Y)
		return e
	case *ast.StarExpr:
		e.X = rw.walkExpr(e.X)
		return e
	case *ast.IndexExpr:
		e.X = rw.walkExpr(e.X)
		e.Index = rw.walkExpr(e.Index)
		return e
	case *ast.IndexListExpr:
		e.X = rw.walkExpr(e.X)
		for i, idx := range e.Indices {
			e.Indices[i] = rw.walkExpr(idx)
		}
		return e
	case *ast.SliceExpr:
		e.X = rw.walkExpr(e.X)
		e.Low = rw.walkExpr(e.Low)
		e.High = rw.walkExpr(e.High)
		e.Max = rw.walkExpr(e.Max)
		return e
	case *ast.TypeAssertExpr:
		rw.scanTypeForTimeRefs(e.Type)
		e.X = rw.walkExpr(e.X)
		return e
	case *ast.ArrayType, *ast.MapType, *ast.ChanType, *ast.StructType, *ast.InterfaceType, *ast.FuncType:
		rw.scanTypeForTimeRefs(e)
		return e
	case *ast.Ellipsis:
		rw.scanTypeForTimeRefs(e.Elt)
		return e
	}
	return expr
}

// ============================================================================
// Import Helpers
// ============================================================================

func ensureImport(f *ast.File, alias, impPath string) {
	quoted := strconv.Quote(impPath)
	for _, imp := range f.Imports {
		if imp.Path.Value == quoted {
			if (alias == "" && imp.Name == nil) || (imp.Name != nil && imp.Name.Name == alias) {
				return
			}
		}
	}
	spec := &ast.ImportSpec{
		Path: &ast.BasicLit{Kind: token.STRING, Value: quoted},
	}
	if alias != "" {
		spec.Name = ast.NewIdent(alias)
	}
	// Insert a standalone import GenDecl right after existing imports without mutating
	// existing GenDecl token positions (preserves //go:build and //go:embed comments).
	gd := &ast.GenDecl{
		Tok:   token.IMPORT,
		Specs: []ast.Spec{spec},
	}
	insertAt := 0
	for i, decl := range f.Decls {
		if existing, ok := decl.(*ast.GenDecl); ok && existing.Tok == token.IMPORT {
			insertAt = i + 1
		} else {
			break
		}
	}
	newDecls := make([]ast.Decl, 0, len(f.Decls)+1)
	newDecls = append(newDecls, f.Decls[:insertAt]...)
	newDecls = append(newDecls, gd)
	newDecls = append(newDecls, f.Decls[insertAt:]...)
	f.Decls = newDecls
	f.Imports = append(f.Imports, spec)
}

func collectReferencedIdents(f *ast.File) map[string]bool {
	used := map[string]bool{}
	for _, decl := range f.Decls {
		if gd, ok := decl.(*ast.GenDecl); ok && gd.Tok == token.IMPORT {
			continue
		}
		ast.Inspect(decl, func(n ast.Node) bool {
			if sel, ok := n.(*ast.SelectorExpr); ok {
				if id, ok := sel.X.(*ast.Ident); ok {
					used[id.Name] = true
				}
			}
			return true
		})
	}
	return used
}

func removeNamedImport(f *ast.File, alias, targetPath string) {
	quoted := strconv.Quote(targetPath)
	var newDecls []ast.Decl
	var newImports []*ast.ImportSpec
	for _, decl := range f.Decls {
		gd, ok := decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.IMPORT {
			newDecls = append(newDecls, decl)
			continue
		}
		var kept []ast.Spec
		for _, sp := range gd.Specs {
			imp := sp.(*ast.ImportSpec)
			if imp.Path.Value == quoted {
				impAlias := path.Base(targetPath)
				if imp.Name != nil {
					impAlias = imp.Name.Name
				}
				if impAlias == alias {
					continue
				}
			}
			kept = append(kept, sp)
			newImports = append(newImports, imp)
		}
		if len(kept) > 0 {
			gd.Specs = kept
			newDecls = append(newDecls, gd)
		}
	}
	f.Decls = newDecls
	f.Imports = newImports
}

func pruneAllUnusedImports(f *ast.File, pkgNameByImpPath map[string]string) {
	used := collectReferencedIdents(f)
	var newDecls []ast.Decl
	var newImports []*ast.ImportSpec
	for _, decl := range f.Decls {
		gd, ok := decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.IMPORT {
			newDecls = append(newDecls, decl)
			continue
		}
		var kept []ast.Spec
		for _, sp := range gd.Specs {
			imp := sp.(*ast.ImportSpec)
			p, err := strconv.Unquote(imp.Path.Value)
			if err != nil {
				kept = append(kept, sp)
				newImports = append(newImports, imp)
				continue
			}
			var localName string
			if imp.Name != nil {
				localName = imp.Name.Name
				if localName == "_" || localName == "." {
					kept = append(kept, sp)
					newImports = append(newImports, imp)
					continue
				}
			} else if known, ok := pkgNameByImpPath[p]; ok {
				localName = known
			} else {
				base := path.Base(p)
				if len(base) >= 2 && base[0] == 'v' {
					if _, err := strconv.Atoi(base[1:]); err == nil {
						base = path.Base(path.Dir(p))
					}
				}
				localName = base
			}
			if used[localName] {
				kept = append(kept, sp)
				newImports = append(newImports, imp)
			}
		}
		if len(kept) > 0 {
			gd.Specs = kept
			newDecls = append(newDecls, gd)
		}
	}
	f.Decls = newDecls
	f.Imports = newImports
}

// ============================================================================
// Swapped Function Body Synthesis (`prompt` and `database`)
// ============================================================================

func ensureParamNamesOnFuncType(ft *ast.FuncType) {
	if ft.Params == nil {
		return
	}
	idx := 0
	for _, field := range ft.Params.List {
		if len(field.Names) == 0 {
			field.Names = []*ast.Ident{ast.NewIdent(fmt.Sprintf("__pdd_arg_%d", idx))}
			idx++
		} else {
			for i, n := range field.Names {
				if n.Name == "_" {
					field.Names[i] = ast.NewIdent(fmt.Sprintf("__pdd_arg_%d", idx))
				}
				idx++
			}
		}
	}
}

func parseBlockBody(bodySrc string) (*ast.BlockStmt, error) {
	wrapped := "package p\nfunc _() {\n" + bodySrc + "\n}\n"
	fs := token.NewFileSet()
	f, err := parser.ParseFile(fs, "gen.go", wrapped, 0)
	if err != nil {
		return nil, err
	}
	return f.Decls[0].(*ast.FuncDecl).Body, nil
}

func zeroReturnStmt(retTypes []string, errExpr string) string {
	var parts []string
	var decls strings.Builder
	for i, rt := range retTypes {
		decls.WriteString(fmt.Sprintf("var __pdd_zero_%d %s\n", i, rt))
		parts = append(parts, fmt.Sprintf("__pdd_zero_%d", i))
	}
	if errExpr != "" {
		parts = append(parts, errExpr)
	}
	if len(parts) == 0 {
		return "return\n"
	}
	return decls.String() + "return " + strings.Join(parts, ", ") + "\n"
}

func ensureErrPkgAlias(pf *parsedFile, perFileAliases map[string]map[string]string, impPath string) string {
	m, ok := perFileAliases[pf.rel]
	if !ok {
		m = map[string]string{}
		perFileAliases[pf.rel] = m
	}
	if alias, exists := m[impPath]; exists {
		return alias
	}
	alias := fmt.Sprintf("__pdd_errpkg_%d", len(m))
	m[impPath] = alias
	ensureImport(pf.file, alias, impPath)
	return alias
}

func renderIncomingErrMapping(
	pf *parsedFile,
	perFileAliases map[string]map[string]string,
	errInfos map[string]*errSymbolInfo,
	errVar string,
	retTypes []string,
) string {
	var b strings.Builder
	b.WriteString(fmt.Sprintf("if %s != nil {\n", errVar))
	b.WriteString(fmt.Sprintf("\tif !%s.Declared {\n", errVar))
	b.WriteString(fmt.Sprintf("\t\t__pdd_doorrt.PanicUndeclared(%s)\n", errVar))
	b.WriteString("\t}\n")
	if len(errInfos) > 0 {
		codes := make([]string, 0, len(errInfos))
		for c := range errInfos {
			codes = append(codes, c)
		}
		sort.Strings(codes)
		b.WriteString(fmt.Sprintf("\tswitch %s.Code {\n", errVar))
		for _, code := range codes {
			info := errInfos[code]
			b.WriteString(fmt.Sprintf("\tcase %s:\n", strconv.Quote(code)))
			qual := info.symName
			if info.pkgDir != pf.dir {
				alias := ensureErrPkgAlias(pf, perFileAliases, info.impPath)
				qual = alias + "." + info.symName
			}
			var errExpr string
			switch info.kind {
			case "var":
				errExpr = fmt.Sprintf("__pdd_doorrt.WrapSentinel(%s, %s.Message)", qual, errVar)
			case "struct":
				inits := []string{}
				if info.msgField != "" {
					inits = append(inits, fmt.Sprintf("%s: %s.Message", info.msgField, errVar))
				}
				if info.codeField != "" {
					inits = append(inits, fmt.Sprintf("%s: %s.Code", info.codeField, errVar))
				}
				lit := fmt.Sprintf("%s{%s}", qual, strings.Join(inits, ", "))
				if info.ptrRecv {
					errExpr = "&" + lit
				} else {
					errExpr = lit
				}
			case "string_type":
				errExpr = fmt.Sprintf("%s(%s.Message)", qual, errVar)
			default:
				errExpr = errVar
			}
			b.WriteString(zeroReturnStmt(retTypes, errExpr))
		}
		b.WriteString("\t}\n")
	}
	b.WriteString(zeroReturnStmt(retTypes, errVar))
	b.WriteString("}\n")
	return b.String()
}

func buildPromptSwapBody(
	pf *parsedFile,
	perFileAliases map[string]map[string]string,
	fn *funcTarget,
	targetPrompt string,
	opName string,
	declaredParams []string,
	errInfos map[string]*errSymbolInfo,
) (*ast.BlockStmt, error) {
	ensureParamNamesOnFuncType(fn.rawFuncType)
	ensureImport(pf.file, "__pdd_doorrt", "pdd.local/doorrt")

	nonCtx := []paramInfo{}
	for _, p := range fn.params {
		if !p.isContext {
			nonCtx = append(nonCtx, p)
		}
	}
	var keys []string
	if len(declaredParams) == len(nonCtx) && len(declaredParams) > 0 {
		keys = declaredParams
	} else if len(declaredParams) == len(fn.params) && len(declaredParams) > 0 {
		for i, p := range fn.params {
			if !p.isContext {
				keys = append(keys, declaredParams[i])
			}
		}
	} else {
		for _, p := range nonCtx {
			keys = append(keys, p.name)
		}
	}

	var b strings.Builder
	b.WriteString("__pdd_in := map[string]interface{}{\n")
	for i, p := range nonCtx {
		b.WriteString(fmt.Sprintf("\t%s: %s,\n", strconv.Quote(keys[i]), p.name))
	}
	b.WriteString("}\n")
	b.WriteString(fmt.Sprintf("__pdd_raw, __pdd_err := __pdd_doorrt.Invoke(%s, %s, __pdd_in)\n", strconv.Quote(targetPrompt), strconv.Quote(opName)))

	if fn.hasErrorRet {
		b.WriteString(renderIncomingErrMapping(pf, perFileAliases, errInfos, "__pdd_err", fn.retTypes))
	} else {
		b.WriteString("if __pdd_err != nil {\n\t__pdd_doorrt.PanicUndeclared(__pdd_err)\n}\n")
	}

	if len(fn.retTypes) == 0 {
		b.WriteString("_ = __pdd_raw\n")
		if fn.hasErrorRet {
			b.WriteString("return nil\n")
		} else {
			b.WriteString("return\n")
		}
	} else if len(fn.retTypes) == 1 {
		ensureImport(pf.file, "__pdd_json", "encoding/json")
		b.WriteString(fmt.Sprintf("var __pdd_out %s\n", fn.retTypes[0]))
		b.WriteString("if len(__pdd_raw) > 0 && string(__pdd_raw) != \"null\" {\n")
		b.WriteString("\tif __pdd_uerr := __pdd_json.Unmarshal(__pdd_raw, &__pdd_out); __pdd_uerr != nil {\n")
		if fn.hasErrorRet {
			b.WriteString("\t\treturn __pdd_out, __pdd_uerr\n")
		} else {
			b.WriteString("\t\t__pdd_doorrt.PanicUndeclared(__pdd_uerr)\n")
		}
		b.WriteString("\t}\n}\n")
		if fn.hasErrorRet {
			b.WriteString("return __pdd_out, nil\n")
		} else {
			b.WriteString("return __pdd_out\n")
		}
	} else {
		return nil, fmt.Errorf("unsupported multiple non-error return values in %s", fn.goName)
	}
	return parseBlockBody(b.String())
}

func buildDatabaseSwapBody(
	pf *parsedFile,
	pkgNameByImpPath map[string]string,
	fn *funcTarget,
	resource string,
	opName string,
	declaredParams []string,
) (*ast.BlockStmt, error) {
	ensureParamNamesOnFuncType(fn.rawFuncType)
	ensureImport(pf.file, "__pdd_doorrt", "pdd.local/doorrt")
	imports := collectImportsMap(pf.file, pkgNameByImpPath)

	// Case 1: Function returns `*sql.DB` or `(*sql.DB, error)` -> wire directly to our `"pdd-door"` driver!
	if fn.rawFuncType.Results != nil && len(fn.retTypes) == 1 {
		firstRet := fn.rawFuncType.Results.List[0].Type
		if isSQLDBType(imports, firstRet) {
			var body string
			if fn.hasErrorRet {
				body = fmt.Sprintf("return __pdd_doorrt.OpenSQLDB(%s)\n", strconv.Quote(resource))
			} else {
				body = fmt.Sprintf("return __pdd_doorrt.MustOpenSQLDB(%s)\n", strconv.Quote(resource))
			}
			return parseBlockBody(body)
		}
	}

	nonCtx := []paramInfo{}
	for _, p := range fn.params {
		if !p.isContext {
			nonCtx = append(nonCtx, p)
		}
	}
	if len(nonCtx) == 0 {
		return nil, fmt.Errorf("database swap %s requires sql or statement parameter", fn.goName)
	}

	firstName := strings.ToLower(nonCtx[0].name)
	if len(declaredParams) == len(nonCtx) && len(declaredParams) > 0 {
		firstName = strings.ToLower(declaredParams[0])
	} else if len(declaredParams) == len(fn.params) && len(declaredParams) > 0 {
		for i, p := range fn.params {
			if !p.isContext {
				firstName = strings.ToLower(declaredParams[i])
				break
			}
		}
	}
	isExecStmt := firstName == "statement" || firstName == "stmt" ||
		strings.Contains(strings.ToLower(opName), "statement") ||
		(strings.EqualFold(opName, "execute") && firstName != "sql" && firstName != "query")

	sqlArg := nonCtx[0].name
	paramsArg := "[]interface{}{}"
	if len(nonCtx) >= 2 {
		paramsArg = nonCtx[1].name
	}

	var b strings.Builder
	if isExecStmt {
		b.WriteString(fmt.Sprintf("__pdd_raw, __pdd_err := __pdd_doorrt.SqlExecute(%s, %s, %s)\n", strconv.Quote(resource), sqlArg, paramsArg))
	} else {
		b.WriteString(fmt.Sprintf("__pdd_raw, __pdd_err := __pdd_doorrt.SqlLocalQuery(%s, %s, %s)\n", strconv.Quote(resource), sqlArg, paramsArg))
	}
	if fn.hasErrorRet {
		b.WriteString("if __pdd_err != nil {\n")
		b.WriteString(zeroReturnStmt(fn.retTypes, "__pdd_err"))
		b.WriteString("}\n")
	} else {
		b.WriteString("if __pdd_err != nil {\n\t__pdd_doorrt.PanicUndeclared(__pdd_err)\n}\n")
	}

	if len(fn.retTypes) == 0 {
		b.WriteString("_ = __pdd_raw\n")
		if fn.hasErrorRet {
			b.WriteString("return nil\n")
		} else {
			b.WriteString("return\n")
		}
	} else if len(fn.retTypes) == 1 {
		ensureImport(pf.file, "__pdd_json", "encoding/json")
		b.WriteString(fmt.Sprintf("var __pdd_out %s\n", fn.retTypes[0]))
		b.WriteString("if len(__pdd_raw) > 0 && string(__pdd_raw) != \"null\" {\n")
		b.WriteString("\tif __pdd_uerr := __pdd_json.Unmarshal(__pdd_raw, &__pdd_out); __pdd_uerr != nil {\n")
		if fn.hasErrorRet {
			b.WriteString("\t\treturn __pdd_out, __pdd_uerr\n")
		} else {
			b.WriteString("\t\t__pdd_doorrt.PanicUndeclared(__pdd_uerr)\n")
		}
		b.WriteString("\t}\n}\n")
		if fn.hasErrorRet {
			b.WriteString("return __pdd_out, nil\n")
		} else {
			b.WriteString("return __pdd_out\n")
		}
	} else {
		return nil, fmt.Errorf("unsupported multiple non-error return values in %s", fn.goName)
	}
	return parseBlockBody(b.String())
}

// ============================================================================
// Bridge & Main Entrypoint Generation
// ============================================================================

type dispatchOpEntry struct {
	promptName     string
	opName         string
	bridgeFuncName string
	fn             *funcTarget
	file           *parsedFile
	declaredParams []string
	errInfos       map[string]*errSymbolInfo
}

func renderBridgeFile(
	pkgDir string,
	pkgName string,
	pkgNameByImpPath map[string]string,
	entries []*dispatchOpEntry,
) ([]byte, error) {
	extraImports := map[string]string{}
	needContext := false
	needErrors := false

	// Precompute remapped parameter type strings so cross-package parameter types import cleanly.
	remappedParamTypes := make([][]string, len(entries))
	for ei, e := range entries {
		fileImps := collectImportsMap(e.file.file, pkgNameByImpPath)
		remappedParamTypes[ei] = make([]string, len(e.fn.params))
		for pi, p := range e.fn.params {
			if p.isContext {
				needContext = true
			} else {
				remappedParamTypes[ei][pi] = rewriteTypeQualifiers(e.file.fset, p.rawType, fileImps, extraImports)
			}
		}
		if e.fn.hasErrorRet && len(e.errInfos) > 0 {
			needErrors = true
			for _, info := range e.errInfos {
				if info.pkgDir != pkgDir {
					if _, exists := extraImports[info.impPath]; !exists {
						extraImports[info.impPath] = fmt.Sprintf("__pdd_epkg_%d", len(extraImports))
					}
				}
			}
		}
	}

	var b strings.Builder
	b.WriteString(fmt.Sprintf("package %s\n\n", pkgName))
	b.WriteString("import (\n")
	if needContext {
		b.WriteString("\t__pdd_ctx \"context\"\n")
	}
	b.WriteString("\t__pdd_json \"encoding/json\"\n")
	if needErrors {
		b.WriteString("\t__pdd_errors \"errors\"\n")
	}
	b.WriteString("\t__pdd_doorrt \"pdd.local/doorrt\"\n")
	impPaths := make([]string, 0, len(extraImports))
	for p := range extraImports {
		impPaths = append(impPaths, p)
	}
	sort.Strings(impPaths)
	for _, p := range impPaths {
		b.WriteString(fmt.Sprintf("\t%s %s\n", extraImports[p], strconv.Quote(p)))
	}
	b.WriteString(")\n\n")
	b.WriteString("var _ = __pdd_json.Unmarshal\n\n")

	for ei, e := range entries {
		b.WriteString(fmt.Sprintf("func %s(rawInput __pdd_json.RawMessage) (interface{}, *__pdd_doorrt.ReplyError) {\n", e.bridgeFuncName))
		nonCtx := []paramInfo{}
		for _, p := range e.fn.params {
			if !p.isContext {
				nonCtx = append(nonCtx, p)
			}
		}
		if len(nonCtx) > 0 {
			b.WriteString("\tvar __pdd_map map[string]__pdd_json.RawMessage\n")
			b.WriteString("\tif len(rawInput) > 0 && string(rawInput) != \"null\" {\n")
			b.WriteString("\t\tif err := __pdd_json.Unmarshal(rawInput, &__pdd_map); err != nil {\n")
			b.WriteString("\t\t\treturn nil, &__pdd_doorrt.ReplyError{Code: \"door-application-error\"}\n")
			b.WriteString("\t\t}\n")
			b.WriteString("\t}\n")
		}

		var keys []string
		if len(e.declaredParams) == len(nonCtx) && len(e.declaredParams) > 0 {
			keys = e.declaredParams
		} else if len(e.declaredParams) == len(e.fn.params) && len(e.declaredParams) > 0 {
			for i, p := range e.fn.params {
				if !p.isContext {
					keys = append(keys, e.declaredParams[i])
				}
			}
		} else {
			for _, p := range nonCtx {
				keys = append(keys, p.name)
			}
		}

		var callArgs []string
		nonCtxIdx := 0
		for i, p := range e.fn.params {
			if p.isContext {
				callArgs = append(callArgs, "__pdd_ctx.Background()")
				continue
			}
			varName := fmt.Sprintf("__pdd_p_%d", i)
			key := keys[nonCtxIdx]
			nonCtxIdx++
			tStr := remappedParamTypes[ei][i]
			if p.isVariadic {
				b.WriteString(fmt.Sprintf("\tvar %s []%s\n", varName, tStr))
				b.WriteString(fmt.Sprintf("\tif raw, ok := __pdd_map[%s]; ok && len(raw) > 0 && string(raw) != \"null\" {\n", strconv.Quote(key)))
				b.WriteString(fmt.Sprintf("\t\tif err := __pdd_json.Unmarshal(raw, &%s); err != nil {\n", varName))
				b.WriteString("\t\t\treturn nil, &__pdd_doorrt.ReplyError{Code: \"door-application-error\"}\n")
				b.WriteString("\t\t}\n\t}\n")
				callArgs = append(callArgs, varName+"...")
			} else {
				b.WriteString(fmt.Sprintf("\tvar %s %s\n", varName, tStr))
				b.WriteString(fmt.Sprintf("\tif raw, ok := __pdd_map[%s]; ok && len(raw) > 0 && string(raw) != \"null\" {\n", strconv.Quote(key)))
				b.WriteString(fmt.Sprintf("\t\tif err := __pdd_json.Unmarshal(raw, &%s); err != nil {\n", varName))
				b.WriteString("\t\t\treturn nil, &__pdd_doorrt.ReplyError{Code: \"door-application-error\"}\n")
				b.WriteString("\t\t}\n\t}\n")
				callArgs = append(callArgs, varName)
			}
		}

		callee := e.fn.goName
		if e.fn.recvType != "" {
			b.WriteString(fmt.Sprintf("\tvar __pdd_recv %s\n", e.fn.recvType))
			if e.fn.recvPtr {
				callee = "(&__pdd_recv)." + e.fn.goName
			} else {
				callee = "__pdd_recv." + e.fn.goName
			}
		}

		callExpr := fmt.Sprintf("%s(%s)", callee, strings.Join(callArgs, ", "))
		switch {
		case len(e.fn.retTypes) == 0 && !e.fn.hasErrorRet:
			b.WriteString("\t" + callExpr + "\n")
			b.WriteString("\treturn nil, nil\n")
		case len(e.fn.retTypes) == 0 && e.fn.hasErrorRet:
			b.WriteString("\t__pdd_err := " + callExpr + "\n")
			writeOutgoingErrMapping(&b, e.promptName, pkgDir, e.errInfos, extraImports)
			b.WriteString("\treturn nil, nil\n")
		case len(e.fn.retTypes) == 1 && !e.fn.hasErrorRet:
			b.WriteString("\t__pdd_res := " + callExpr + "\n")
			b.WriteString("\treturn __pdd_res, nil\n")
		case len(e.fn.retTypes) == 1 && e.fn.hasErrorRet:
			b.WriteString("\t__pdd_res, __pdd_err := " + callExpr + "\n")
			writeOutgoingErrMapping(&b, e.promptName, pkgDir, e.errInfos, extraImports)
			b.WriteString("\treturn __pdd_res, nil\n")
		default:
			return nil, fmt.Errorf("unsupported return arity for %s", e.fn.goName)
		}
		b.WriteString("}\n\n")
	}

	formatted, err := format.Source([]byte(b.String()))
	if err != nil {
		return nil, fmt.Errorf("format bridge for %s: %w\n%s", pkgDir, err, b.String())
	}
	return formatted, nil
}

func writeOutgoingErrMapping(
	b *strings.Builder,
	promptName string,
	pkgDir string,
	errInfos map[string]*errSymbolInfo,
	extraImports map[string]string,
) {
	b.WriteString("\tif __pdd_err != nil {\n")
	if len(errInfos) > 0 {
		codes := make([]string, 0, len(errInfos))
		for c := range errInfos {
			codes = append(codes, c)
		}
		sort.Strings(codes)
		for idx, code := range codes {
			info := errInfos[code]
			qual := info.symName
			if info.pkgDir != pkgDir {
				qual = extraImports[info.impPath] + "." + info.symName
			}
			switch info.kind {
			case "var":
				b.WriteString(fmt.Sprintf("\t\tif __pdd_errors.Is(__pdd_err, %s) {\n", qual))
				b.WriteString(fmt.Sprintf("\t\t\treturn nil, &__pdd_doorrt.ReplyError{Code: %s, Message: __pdd_err.Error(), ExplicitDeclared: true}\n", strconv.Quote(code)))
				b.WriteString("\t\t}\n")
			default:
				if info.ptrRecv {
					b.WriteString(fmt.Sprintf("\t\tvar __pdd_et_%d *%s\n", idx, qual))
					b.WriteString(fmt.Sprintf("\t\tif __pdd_errors.As(__pdd_err, &__pdd_et_%d) {\n", idx))
					b.WriteString(fmt.Sprintf("\t\t\treturn nil, &__pdd_doorrt.ReplyError{Code: %s, Message: __pdd_err.Error(), ExplicitDeclared: true}\n", strconv.Quote(code)))
					b.WriteString("\t\t}\n")
				} else {
					b.WriteString(fmt.Sprintf("\t\tvar __pdd_et_%d %s\n", idx, qual))
					b.WriteString(fmt.Sprintf("\t\tif __pdd_errors.As(__pdd_err, &__pdd_et_%d) {\n", idx))
					b.WriteString(fmt.Sprintf("\t\t\treturn nil, &__pdd_doorrt.ReplyError{Code: %s, Message: __pdd_err.Error(), ExplicitDeclared: true}\n", strconv.Quote(code)))
					b.WriteString("\t\t}\n")
					b.WriteString(fmt.Sprintf("\t\tvar __pdd_etp_%d *%s\n", idx, qual))
					b.WriteString(fmt.Sprintf("\t\tif __pdd_errors.As(__pdd_err, &__pdd_etp_%d) {\n", idx))
					b.WriteString(fmt.Sprintf("\t\t\treturn nil, &__pdd_doorrt.ReplyError{Code: %s, Message: __pdd_err.Error(), ExplicitDeclared: true}\n", strconv.Quote(code)))
					b.WriteString("\t\t}\n")
				}
			}
		}
	}
	b.WriteString(fmt.Sprintf("\t\treturn nil, __pdd_doorrt.ClassifyFallbackError(%s, __pdd_err)\n", strconv.Quote(promptName)))
	b.WriteString("\t}\n")
}

func importPathForDir(rootModPath string, localMods map[string]string, dir string) string {
	bestDir := ""
	bestMod := rootModPath
	for ldir, lmod := range localMods {
		if lmod == "" {
			continue
		}
		if dir == ldir || strings.HasPrefix(dir, ldir+"/") {
			if len(ldir) > len(bestDir) {
				bestDir = ldir
				bestMod = lmod
			}
		}
	}
	if bestDir == "" {
		if dir == "" {
			return rootModPath
		}
		return rootModPath + "/" + dir
	}
	if dir == bestDir {
		return bestMod
	}
	return bestMod + "/" + strings.TrimPrefix(dir, bestDir+"/")
}

func stripPromptHeaderComments(src []byte) []byte {
	lines := strings.Split(string(src), "\n")
	changed := false
	for i, line := range lines {
		trimmed := strings.TrimSpace(line)
		if strings.HasPrefix(trimmed, "//") {
			body := strings.TrimSpace(strings.TrimPrefix(trimmed, "//"))
			if len(body) >= 7 && strings.EqualFold(body[:7], "prompt:") {
				lines[i] = "// (pdd-door mirror)"
				changed = true
			}
		} else if strings.HasPrefix(trimmed, "/*") && strings.HasSuffix(trimmed, "*/") {
			body := strings.TrimSpace(strings.TrimSuffix(strings.TrimPrefix(trimmed, "/*"), "*/"))
			if len(body) >= 7 && strings.EqualFold(body[:7], "prompt:") {
				lines[i] = "/* (pdd-door mirror) */"
				changed = true
			}
		}
	}
	if !changed {
		return src
	}
	return []byte(strings.Join(lines, "\n"))
}

func main() {
	if len(os.Args) != 2 {
		fail("door-invalid-setup")
	}
	planBytes, err := os.ReadFile(os.Args[1])
	if err != nil {
		fail("door-invalid-setup")
	}
	var plan Plan
	if err := json.Unmarshal(planBytes, &plan); err != nil {
		fail("door-invalid-setup")
	}

	filesByRel := map[string]*parsedFile{}
	excludedFiles := map[string][]byte{}
	pkgFiles := map[string][]*parsedFile{}
	pkgNameByDir := map[string]string{}
	pkgNameByImpPath := map[string]string{}

	buildCtx := build.Default
	sort.Strings(plan.GoFiles)
	for _, rel := range plan.GoFiles {
		norm := normRel(rel)
		full := filepath.Join(plan.StageDir, filepath.FromSlash(norm))
		src, err := os.ReadFile(full)
		if err != nil {
			fail("door-hash-mismatch")
		}
		match, merr := buildCtx.MatchFile(filepath.Dir(full), filepath.Base(full))
		if merr == nil && !match {
			excludedFiles[norm] = src
			continue
		}
		fset := token.NewFileSet()
		f, err := parser.ParseFile(fset, norm, src, parser.ParseComments)
		if err != nil {
			fmt.Fprintf(os.Stderr, "parse %s: %v\n", norm, err)
			fail("build-failed")
		}
		dir := pkgDirOf(norm)
		impPath := importPathForDir(plan.ModulePath, plan.LocalModules, dir)
		pf := &parsedFile{
			rel:     norm,
			dir:     dir,
			pkgName: f.Name.Name,
			impPath: impPath,
			fset:    fset,
			file:    f,
			src:     src,
		}
		filesByRel[norm] = pf
		pkgFiles[dir] = append(pkgFiles[dir], pf)
		pkgNameByDir[dir] = f.Name.Name
		pkgNameByImpPath[impPath] = f.Name.Name
	}

	effectiveMods := map[string]DoorModule{}
	defaultPrompt := ""
	if len(plan.Setup.Modules) > 0 {
		for k, m := range plan.Setup.Modules {
			m.File = normRel(m.File)
			effectiveMods[k] = m
		}
	} else if plan.Setup.File != "" {
		frel := normRel(plan.Setup.File)
		ops := map[string][]string{}
		if plan.Setup.Export != "" {
			ops[plan.Setup.Export] = plan.Setup.Params
		}
		defaultPrompt = "__pdd_default__"
		effectiveMods[defaultPrompt] = DoorModule{
			File:       frel,
			Operations: ops,
		}
	}

	fileSwaps := map[string]Substitution{}
	for spec, sub := range plan.Setup.Substitutions {
		ns := normRel(spec)
		if _, ok := filesByRel[ns]; ok {
			fileSwaps[ns] = sub
			continue
		}
		matched := false
		for rel, pf := range filesByRel {
			if pf.dir == ns || pf.impPath == spec {
				fileSwaps[rel] = sub
				matched = true
			}
		}
		if !matched {
			fail("door-invalid-setup")
		}
	}

	mainPkgDirs := map[string]bool{}
	for _, m := range effectiveMods {
		pf, ok := filesByRel[m.File]
		if !ok {
			fail("door-invalid-setup")
		}
		if pf.pkgName == "main" {
			mainPkgDirs[pf.dir] = true
		}
	}
	if len(mainPkgDirs) > 1 {
		fail("go-door-multiple-main-packages")
	}
	targetMainDir := ""
	useUserMainPkg := false
	for d := range mainPkgDirs {
		targetMainDir = d
		useUserMainPkg = true
	}

	swappedFilePrompt := map[string]bool{}
	promptKeys := make([]string, 0, len(effectiveMods))
	for pk := range effectiveMods {
		promptKeys = append(promptKeys, pk)
	}
	sort.Strings(promptKeys)

	modErrInfos := map[string]map[string]*errSymbolInfo{}
	for _, pk := range promptKeys {
		m := effectiveMods[pk]
		if len(m.Errors) == 0 {
			continue
		}
		infos := map[string]*errSymbolInfo{}
		for code, spec := range m.Errors {
			info, err := resolveErrorSymbol(filesByRel, pkgFiles, spec)
			if err != nil {
				fmt.Fprintf(os.Stderr, "%v\n", err)
				fail("door-invalid-setup")
			}
			infos[code] = info
		}
		modErrInfos[pk] = infos
	}

	modifiedFiles := map[string]bool{}
	perFileErrAliases := map[string]map[string]string{}

	for _, pk := range promptKeys {
		m := effectiveMods[pk]
		if m.Swap == nil {
			continue
		}
		pf, ok := filesByRel[m.File]
		if !ok {
			fail("door-invalid-setup")
		}
		swappedFilePrompt[m.File] = true
		funcs := listFuncsInFile(pf, pkgNameByImpPath)
		type swapJob struct {
			opName string
			params []string
			fn     *funcTarget
		}
		var jobs []swapJob
		if len(m.Operations) > 0 {
			opNames := make([]string, 0, len(m.Operations))
			for op := range m.Operations {
				opNames = append(opNames, op)
			}
			sort.Strings(opNames)
			for _, op := range opNames {
				fn, ok := resolveOpTarget(funcs, op)
				if !ok {
					fmt.Fprintf(os.Stderr, "swapped op %q not found in %s\n", op, m.File)
					fail("door-invalid-setup")
				}
				jobs = append(jobs, swapJob{opName: op, params: m.Operations[op], fn: fn})
			}
		} else {
			for _, fn := range funcs {
				if isExportedName(fn.goName) {
					jobs = append(jobs, swapJob{opName: fn.goName, fn: fn})
				}
			}
		}
		for _, job := range jobs {
			var newBody *ast.BlockStmt
			var err error
			if m.Swap.Kind == "prompt" {
				newBody, err = buildPromptSwapBody(pf, perFileErrAliases, job.fn, m.Swap.Prompt, job.opName, job.params, modErrInfos[pk])
			} else if m.Swap.Kind == "database" {
				newBody, err = buildDatabaseSwapBody(pf, pkgNameByImpPath, job.fn, m.Swap.Resource, job.opName, job.params)
			} else {
				fail("door-invalid-setup")
			}
			if err != nil {
				fmt.Fprintf(os.Stderr, "swap %s.%s: %v\n", m.File, job.opName, err)
				fail("door-invalid-setup")
			}
			if job.fn.funcDecl != nil {
				job.fn.funcDecl.Body = newBody
			} else if job.fn.varLit != nil {
				job.fn.varLit.Body = newBody
			}
			modifiedFiles[m.File] = true
		}
		if modifiedFiles[m.File] {
			pruneAllUnusedImports(pf.file, pkgNameByImpPath)
		}
	}

	subFiles := make([]string, 0, len(fileSwaps))
	for rf := range fileSwaps {
		if !swappedFilePrompt[rf] {
			subFiles = append(subFiles, rf)
		}
	}
	sort.Strings(subFiles)
	for _, rf := range subFiles {
		sub := fileSwaps[rf]
		pf := filesByRel[rf]
		funcs := listFuncsInFile(pf, pkgNameByImpPath)
		for _, fn := range funcs {
			if !isExportedName(fn.goName) {
				continue
			}
			var newBody *ast.BlockStmt
			var err error
			if sub.Kind == "prompt" {
				newBody, err = buildPromptSwapBody(pf, perFileErrAliases, fn, sub.Prompt, fn.goName, nil, nil)
			} else if sub.Kind == "database" {
				newBody, err = buildDatabaseSwapBody(pf, pkgNameByImpPath, fn, sub.Resource, fn.goName, nil)
			} else {
				fail("door-invalid-setup")
			}
			if err != nil {
				fmt.Fprintf(os.Stderr, "sub %s.%s: %v\n", rf, fn.goName, err)
				fail("door-invalid-setup")
			}
			if fn.funcDecl != nil {
				fn.funcDecl.Body = newBody
			} else if fn.varLit != nil {
				fn.varLit.Body = newBody
			}
			modifiedFiles[rf] = true
		}
		if modifiedFiles[rf] {
			pruneAllUnusedImports(pf.file, pkgNameByImpPath)
		}
	}

	if useUserMainPkg {
		for _, pf := range pkgFiles[targetMainDir] {
			for _, decl := range pf.file.Decls {
				if fd, ok := decl.(*ast.FuncDecl); ok && fd.Recv == nil && fd.Name.Name == "main" {
					fd.Name.Name = "pddDoorOrigMain"
					modifiedFiles[pf.rel] = true
				}
			}
		}
	}

	for _, rel := range plan.GoFiles {
		norm := normRel(rel)
		pf, ok := filesByRel[norm]
		if !ok {
			continue
		}
		if rewriteTimeCalls(pf) {
			modifiedFiles[pf.rel] = true
		}
	}

	var rewrittenFiles []string
	var generatedFiles []string
	for _, rel := range plan.GoFiles {
		norm := normRel(rel)
		var outBytes []byte
		if rawExcluded, isExcl := excludedFiles[norm]; isExcl {
			outBytes = stripPromptHeaderComments(rawExcluded)
		} else {
			pf := filesByRel[norm]
			if modifiedFiles[norm] {
				var buf bytes.Buffer
				if err := format.Node(&buf, pf.fset, pf.file); err != nil {
					fmt.Fprintf(os.Stderr, "format %s: %v\n", norm, err)
					fail("build-failed")
				}
				outBytes = stripPromptHeaderComments(buf.Bytes())
			} else {
				outBytes = stripPromptHeaderComments(pf.src)
			}
		}
		changed, err := writeIfChanged(plan.OutDir, norm, outBytes)
		if err != nil {
			fail("build-failed")
		}
		if changed {
			rewrittenFiles = append(rewrittenFiles, norm)
		}
	}

	// Ensure EVERY active user package transitively imports `pdd.local/doorrt/wireinit` so
	// Go's topological init ordering guarantees FD isolation runs before EVERY user package init().
	allPkgDirs := make([]string, 0, len(pkgNameByDir))
	for d := range pkgNameByDir {
		allPkgDirs = append(allPkgDirs, d)
	}
	sort.Strings(allPkgDirs)
	for _, d := range allPkgDirs {
		pkgName := pkgNameByDir[d]
		if pkgName == "main" {
			continue
		}
		depRel := "pdd_door_wire_dep_gen.go"
		if d != "" {
			depRel = d + "/pdd_door_wire_dep_gen.go"
		}
		depSrc := []byte(fmt.Sprintf("package %s\n\nimport _ \"pdd.local/doorrt/wireinit\"\n", pkgName))
		ch, err := writeIfChanged(plan.OutDir, depRel, depSrc)
		if err != nil {
			fail("build-failed")
		}
		generatedFiles = append(generatedFiles, depRel)
		if ch {
			rewrittenFiles = append(rewrittenFiles, depRel)
		}
	}

	entriesByPkgDir := map[string][]*dispatchOpEntry{}
	bridgeCounter := 0
	for _, pk := range promptKeys {
		m := effectiveMods[pk]
		if m.Swap != nil {
			continue
		}
		pf := filesByRel[m.File]
		funcs := listFuncsInFile(pf, pkgNameByImpPath)
		if len(m.Operations) > 0 {
			opNames := make([]string, 0, len(m.Operations))
			for op := range m.Operations {
				opNames = append(opNames, op)
			}
			sort.Strings(opNames)
			for _, op := range opNames {
				fn, ok := resolveOpTarget(funcs, op)
				if !ok {
					fmt.Fprintf(os.Stderr, "op %q not found in %s\n", op, m.File)
					fail("door-invalid-setup")
				}
				declaredParams := m.Operations[op]
				nonCtxCount := 0
				for _, p := range fn.params {
					if !p.isContext {
						nonCtxCount++
					}
				}
				if len(declaredParams) > 0 && len(declaredParams) != nonCtxCount && len(declaredParams) != len(fn.params) {
					fmt.Fprintf(os.Stderr, "param count mismatch for %s.%s: declared=%d actual=%d\n", m.File, op, len(declaredParams), nonCtxCount)
					fail("door-invalid-setup")
				}
				bridgeCounter++
				entriesByPkgDir[pf.dir] = append(entriesByPkgDir[pf.dir], &dispatchOpEntry{
					promptName:     pk,
					opName:         op,
					bridgeFuncName: fmt.Sprintf("PddDoorOp_%d", bridgeCounter),
					fn:             fn,
					file:           pf,
					declaredParams: declaredParams,
					errInfos:       modErrInfos[pk],
				})
			}
		} else {
			for _, fn := range funcs {
				if !isExportedName(fn.goName) {
					continue
				}
				opName := fn.goName
				if fn.recvType != "" {
					opName = fn.recvType + "." + fn.goName
				}
				bridgeCounter++
				entriesByPkgDir[pf.dir] = append(entriesByPkgDir[pf.dir], &dispatchOpEntry{
					promptName:     pk,
					opName:         opName,
					bridgeFuncName: fmt.Sprintf("PddDoorOp_%d", bridgeCounter),
					fn:             fn,
					file:           pf,
					errInfos:       modErrInfos[pk],
				})
			}
		}
	}

	pkgDirs := make([]string, 0, len(entriesByPkgDir))
	for d := range entriesByPkgDir {
		pkgDirs = append(pkgDirs, d)
	}
	sort.Strings(pkgDirs)

	for _, d := range pkgDirs {
		entries := entriesByPkgDir[d]
		bridgeBytes, err := renderBridgeFile(d, pkgNameByDir[d], pkgNameByImpPath, entries)
		if err != nil {
			fmt.Fprintf(os.Stderr, "%v\n", err)
			fail("build-failed")
		}
		bridgeRel := "pdd_door_bridge_gen.go"
		if d != "" {
			bridgeRel = d + "/pdd_door_bridge_gen.go"
		}
		changed, err := writeIfChanged(plan.OutDir, bridgeRel, bridgeBytes)
		if err != nil {
			fail("build-failed")
		}
		generatedFiles = append(generatedFiles, bridgeRel)
		if changed {
			rewrittenFiles = append(rewrittenFiles, bridgeRel)
		}
	}

	var mainPkgRel string
	var mainBuf bytes.Buffer
	mainBuf.WriteString("package main\n\nimport (\n")
	if !useUserMainPkg {
		mainBuf.WriteString("\t_ \"pdd.local/doorrt/wireinit\"\n")
	}
	mainBuf.WriteString("\t__pdd_doorrt \"pdd.local/doorrt\"\n")
	pkgAliases := map[string]string{}
	for idx, d := range pkgDirs {
		if useUserMainPkg && d == targetMainDir {
			continue
		}
		impPath := importPathForDir(plan.ModulePath, plan.LocalModules, d)
		alias := fmt.Sprintf("__pdd_pkg_%d", idx)
		pkgAliases[d] = alias
		mainBuf.WriteString(fmt.Sprintf("\t%s %s\n", alias, strconv.Quote(impPath)))
	}
	mainBuf.WriteString(")\n\nfunc main() {\n")
	mainBuf.WriteString("\t__pdd_doorrt.Serve(__pdd_doorrt.ServeConfig{\n")
	mainBuf.WriteString(fmt.Sprintf("\t\tProjectRoot: %s,\n", strconv.Quote(plan.ProjectRoot)))
	mainBuf.WriteString(fmt.Sprintf("\t\tBuildSetupFingerprint: %s,\n", strconv.Quote(plan.BuildSetupFingerprint)))
	mainBuf.WriteString(fmt.Sprintf("\t\tPinnedAtBuild: %v,\n", plan.Pinned))
	mainBuf.WriteString("\t\tBuildPinnedFiles: map[string]string{\n")
	pfKeys := make([]string, 0, len(plan.PinnedFiles))
	for k := range plan.PinnedFiles {
		pfKeys = append(pfKeys, k)
	}
	sort.Strings(pfKeys)
	for _, k := range pfKeys {
		mainBuf.WriteString(fmt.Sprintf("\t\t\t%s: %s,\n", strconv.Quote(k), strconv.Quote(plan.PinnedFiles[k])))
	}
	mainBuf.WriteString("\t\t},\n")
	mainBuf.WriteString(fmt.Sprintf("\t\tDefaultPrompt: %s,\n", strconv.Quote(defaultPrompt)))
	mainBuf.WriteString("\t\tHandlers: map[string]map[string]__pdd_doorrt.Handler{\n")

	byPrompt := map[string][]*dispatchOpEntry{}
	for _, d := range pkgDirs {
		for _, e := range entriesByPkgDir[d] {
			byPrompt[e.promptName] = append(byPrompt[e.promptName], e)
		}
	}
	pNames := make([]string, 0, len(byPrompt))
	for p := range byPrompt {
		pNames = append(pNames, p)
	}
	sort.Strings(pNames)
	for _, p := range pNames {
		mainBuf.WriteString(fmt.Sprintf("\t\t\t%s: {\n", strconv.Quote(p)))
		for _, e := range byPrompt[p] {
			ref := e.bridgeFuncName
			if alias, ok := pkgAliases[e.fn.pkgDir]; ok {
				ref = alias + "." + e.bridgeFuncName
			}
			mainBuf.WriteString(fmt.Sprintf("\t\t\t\t%s: %s,\n", strconv.Quote(e.opName), ref))
		}
		mainBuf.WriteString("\t\t\t},\n")
	}
	mainBuf.WriteString("\t\t},\n\t})\n}\n")

	mainFormatted, err := format.Source(mainBuf.Bytes())
	if err != nil {
		fmt.Fprintf(os.Stderr, "format main: %v\n%s\n", err, mainBuf.String())
		fail("build-failed")
	}

	if useUserMainPkg {
		wireRel := "000_pdd_door_wire_init_gen.go"
		mainRel := "pdd_door_main_gen.go"
		if targetMainDir != "" {
			wireRel = targetMainDir + "/" + wireRel
			mainRel = targetMainDir + "/" + mainRel
			mainPkgRel = "./" + targetMainDir
		} else {
			mainPkgRel = "."
		}
		wireSrc := []byte("package main\n\nimport _ \"pdd.local/doorrt/wireinit\"\n")
		ch1, err := writeIfChanged(plan.OutDir, wireRel, wireSrc)
		if err != nil {
			fail("build-failed")
		}
		generatedFiles = append(generatedFiles, wireRel)
		if ch1 {
			rewrittenFiles = append(rewrittenFiles, wireRel)
		}
		ch2, err := writeIfChanged(plan.OutDir, mainRel, mainFormatted)
		if err != nil {
			fail("build-failed")
		}
		generatedFiles = append(generatedFiles, mainRel)
		if ch2 {
			rewrittenFiles = append(rewrittenFiles, mainRel)
		}
	} else {
		mainRel := ".pdd-cmd/main.go"
		mainPkgRel = "./.pdd-cmd"
		ch, err := writeIfChanged(plan.OutDir, mainRel, mainFormatted)
		if err != nil {
			fail("build-failed")
		}
		generatedFiles = append(generatedFiles, mainRel)
		if ch {
			rewrittenFiles = append(rewrittenFiles, mainRel)
		}
	}

	rep := Report{
		MainPkgRel:     mainPkgRel,
		RewrittenFiles: rewrittenFiles,
		GeneratedFiles: generatedFiles,
	}
	enc, _ := json.Marshal(rep)
	_, _ = os.Stdout.Write(enc)
}
"##;

#[cfg(test)]
mod unit_tests {
    use super::*;
    use tempfile::tempdir;

    #[test]
    fn go_mod_parser_extracts_module_and_local_replaces() {
        let raw = br#"
// top comment
module example.com/shop

go 1.22

require (
    example.com/lib v1.0.0
)

replace example.com/lib => ./libs/lib
replace (
    example.com/other v0.1.0 => ./libs/other
    example.com/remote => example.com/fork v1.2.3
)
"#;
        let parsed = parse_go_mod(raw).unwrap();
        assert_eq!(parsed.module_path, "example.com/shop");
        assert_eq!(parsed.local_replaces, vec!["./libs/lib", "./libs/other"]);
    }

    #[test]
    fn go_cli_out_rel_rejects_unsafe_paths() {
        assert!(is_safe_go_cli_out_rel("target/pdd-door-go"));
        assert!(is_safe_go_cli_out_rel("target/pdd-door-go-alt"));
        assert!(is_safe_go_cli_out_rel("target/pdd-door-go/sub"));
        assert!(!is_safe_go_cli_out_rel("target/pdd-door"));
        assert!(!is_safe_go_cli_out_rel("target/debug"));
        assert!(!is_safe_go_cli_out_rel("target/release"));
        assert!(!is_safe_go_cli_out_rel("src"));
        assert!(!is_safe_go_cli_out_rel("../outside"));
        assert!(!is_safe_go_cli_out_rel("/tmp/evil"));
    }

    #[test]
    fn go_setup_fingerprint_ignores_fixed_time_and_record() {
        let mut s1 = DoorSetup {
            file: Some("shop/app.go".into()),
            export: Some("Greet".into()),
            fixed_time: Some("2026-06-15T10:30:00Z".into()),
            record: false,
            ..Default::default()
        };
        let fp1 = build_setup_fingerprint(&s1);
        s1.fixed_time = Some("2027-01-01T00:00:00Z".into());
        s1.record = true;
        s1.declared_errors.push("OUT_OF_STOCK".into());
        assert_eq!(fp1, build_setup_fingerprint(&s1));
        s1.export = Some("Other".into());
        assert_ne!(fp1, build_setup_fingerprint(&s1));
    }

    #[test]
    fn load_and_verify_go_inputs_rejects_hash_mismatch_and_external_replace() {
        let dir = tempdir().unwrap();
        fs::write(
            dir.path().join("go.mod"),
            "module example.com/a\n\ngo 1.21\n",
        )
        .unwrap();
        fs::write(
            dir.path().join("a.go"),
            "package a\nfunc Hi() string { return \"hi\" }\n",
        )
        .unwrap();
        let mod_hash = hex::encode(Sha256::digest(fs::read(dir.path().join("go.mod")).unwrap()));
        let mut hashes = BTreeMap::new();
        hashes.insert("go.mod".into(), mod_hash);
        hashes.insert("a.go".into(), "0".repeat(64));
        let setup = DoorSetup {
            file: Some("a.go".into()),
            file_hashes: Some(hashes),
            ..Default::default()
        };
        let canon = strip_windows_verbatim(fs::canonicalize(dir.path()).unwrap());
        let err = load_and_verify_go_inputs(&canon, &setup).err().unwrap();
        assert_eq!(err.to_string(), "door-hash-mismatch");

        let dir2 = tempdir().unwrap();
        let proj = dir2.path().join("proj");
        let ext = dir2.path().join("ext");
        fs::create_dir_all(&proj).unwrap();
        fs::create_dir_all(&ext).unwrap();
        fs::write(ext.join("go.mod"), "module example.com/ext\n\ngo 1.21\n").unwrap();
        fs::write(
            proj.join("go.mod"),
            "module example.com/proj\n\ngo 1.21\n\nreplace example.com/ext => ../ext\n",
        )
        .unwrap();
        fs::write(proj.join("p.go"), "package proj\nfunc F() {}\n").unwrap();
        let canon2 = strip_windows_verbatim(fs::canonicalize(&proj).unwrap());
        let err2 = load_and_verify_go_inputs(&canon2, &DoorSetup::default())
            .err()
            .unwrap();
        assert_eq!(err2.to_string(), "permission");
    }

    #[test]
    fn go_work_escaping_project_root_is_rejected() {
        let dir = tempdir().unwrap();
        let proj = dir.path().join("proj");
        let outside = dir.path().join("outside");
        fs::create_dir_all(&proj).unwrap();
        fs::create_dir_all(&outside).unwrap();
        fs::write(
            proj.join("go.work"),
            "go 1.21\n\nuse(\n\t.\n\t../outside\n)\n",
        )
        .unwrap();
        let canon = strip_windows_verbatim(fs::canonicalize(&proj).unwrap());
        let err = validate_project_go_work(&canon).unwrap_err();
        assert_eq!(err.to_string(), "go-door-unsupported-workspace");
    }

    #[test]
    fn go_mod_lexer_blocks_glued_parens_doorrt_hijack_and_bounce_replaces() {
        // Glued `replace(` and single-line `replace ( ... )` must both be parsed!
        let glued = br#"
module example.com/shop
go 1.21
replace(
    example.com/a => ../outside
)
replace ( example.com/b => ./libs/b )
"#;
        let parsed = parse_go_mod(glued).unwrap();
        assert_eq!(parsed.local_replaces, vec!["../outside", "./libs/b"]);

        // Version-specific `replace pdd.local/doorrt` hijack (plain, escaped, raw-backtick, glued) must fail closed!
        for bad in [
            "module example.com/shop\ngo 1.21\nreplace pdd.local/doorrt v0.0.0 => ./evil_rt\n",
            "module example.com/shop\ngo 1.21\nreplace \"\\x70dd.local/doorrt\" v0.0.0 => ./evil_rt\n",
            "module example.com/shop\ngo 1.21\nreplace \"\\u0070dd.local/doorrt\" v0.0.0 => ./evil_rt\n",
            "module example.com/shop\ngo 1.21\nreplace \"\\160dd.local/doorrt\" v0.0.0 => ./evil_rt\n",
            "module example.com/shop\ngo 1.21\nreplace`pdd.local/doorrt`v0.0.0=>./evil_rt\n",
            "module \"\\x70dd.local/doorrt\"\ngo 1.21\n",
            "module example.com/shop\ngo 1.21\nreplace \"unterminated\n",
        ] {
            assert_eq!(
                parse_go_mod(bad.as_bytes()).unwrap_err().to_string(),
                "door-invalid-setup",
                "expected fail-closed rejection for: {bad}"
            );
        }

        // Absolute replace and `../<repo>/libs/lib` bounce replace must both fail closed!
        let dir = tempdir().unwrap();
        let proj = dir.path().join("myrepo");
        fs::create_dir_all(proj.join("libs/sub")).unwrap();
        fs::write(
            proj.join("libs/sub/go.mod"),
            "module example.com/sub\n\ngo 1.21\n",
        )
        .unwrap();
        let canon = strip_windows_verbatim(fs::canonicalize(&proj).unwrap());
        let abs_target = canon.join("libs/sub").to_string_lossy().into_owned();
        assert_eq!(
            resolve_local_replace_dir(&canon, "", &abs_target)
                .unwrap_err()
                .to_string(),
            "permission"
        );
        assert_eq!(
            resolve_local_replace_dir(&canon, "", "../myrepo/libs/sub")
                .unwrap_err()
                .to_string(),
            "permission"
        );
        assert_eq!(
            resolve_local_replace_dir(&canon, "", "./libs/sub").unwrap(),
            "libs/sub"
        );
    }

    #[test]
    fn reserved_out_paths_and_case_collisions_fail_closed() {
        assert!(is_reserved_out_rel(".pdd-rt/doorrt.go"));
        assert!(is_reserved_out_rel(".PDD-RT/doorrt.go"));
        assert!(is_reserved_out_rel(".PDD-RT/go.mod"));
        assert!(is_reserved_out_rel(".pdd-gen/pdd_door_gen_1234"));
        assert!(is_reserved_out_rel(".pdd-cmd/main.go"));
        assert!(is_reserved_out_rel(".PDD-CMD/evil.go"));
        assert!(is_reserved_out_rel(".gocache/foo"));
        assert!(is_reserved_out_rel("bin/pdd_door"));
        assert!(is_reserved_out_rel("BIN/pdd_door"));
        assert!(is_reserved_out_rel(".pdd-door-managed"));
        assert!(is_reserved_out_rel(".PDD-DOOR-MANAGED"));
        assert!(is_reserved_out_rel("vendor/pdd.local/doorrt/evil.go"));
        assert!(is_reserved_out_rel("Vendor/PDD.LOCAL/doorrt/evil.go"));
        assert!(is_reserved_out_rel("pkg/pdd_door_bridge_gen.go"));
        assert!(is_reserved_out_rel("pkg/PDD_DOOR_BRIDGE_GEN.GO"));
        assert!(!is_reserved_out_rel("pkg/greeter.go"));

        let dir = tempdir().unwrap();
        fs::write(
            dir.path().join("go.mod"),
            "module example.com/cc\n\ngo 1.21\n",
        )
        .unwrap();
        fs::write(dir.path().join("a.go"), "package cc\nfunc F() {}\n").unwrap();
        let mh = hex::encode(Sha256::digest(fs::read(dir.path().join("go.mod")).unwrap()));
        let ah = hex::encode(Sha256::digest(fs::read(dir.path().join("a.go")).unwrap()));
        let setup = DoorSetup {
            file: Some("a.go".into()),
            file_hashes: Some(BTreeMap::from([
                ("go.mod".into(), mh),
                ("a.go".into(), ah.clone()),
                ("A.go".into(), ah),
            ])),
            ..Default::default()
        };
        let canon = strip_windows_verbatim(fs::canonicalize(dir.path()).unwrap());
        let err = load_and_verify_go_inputs(&canon, &setup).err().unwrap();
        assert_eq!(err.to_string(), "door-hash-mismatch");
    }

    #[cfg(unix)]
    #[test]
    fn symlink_alias_to_protected_project_dir_fails_before_creation() {
        let dir = tempdir().unwrap();
        let proj = dir.path().join("proj");
        fs::create_dir_all(&proj).unwrap();
        let alias = dir.path().join("alias_to_proj");
        std::os::unix::fs::symlink(&proj, &alias).unwrap();
        let canon_proj = strip_windows_verbatim(fs::canonicalize(&proj).unwrap());
        let err = validate_and_claim_out_dir(&canon_proj, &alias.join("target/debug")).unwrap_err();
        assert_eq!(err.to_string(), "permission");
        assert!(
            !proj.join("target/debug").exists(),
            "protected target/debug must never be created through symlink alias"
        );
    }
}

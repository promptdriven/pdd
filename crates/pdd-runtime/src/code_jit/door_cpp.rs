// Prompt: prompts/cli/code-space-jit.prompt.md

//! Temporary-copy C and C++ adapter builder for the shared `pdd.door.v2` Host protocol.
//!
//! Supports both pure C (`.c`/`.h`) and C++ / mixed C+C++ (`.cpp`/`.cc`/`.cxx`/`.hpp`) projects
//! with zero external third-party C/C++ library dependencies:
//! - Auto-detects the available native compiler (`g++`/`clang++`/`c++`/`cl` for C++,
//!   `gcc`/`clang`/`cc`/`cl` for C) and invokes compilers directly (`shell: false`).
//! - Discovers single-file, multi-file, and static `Makefile`/`CMakeLists.txt` include paths,
//!   safe `-D` defines, and language standards without invoking `make`, `cmake`, or any shell.
//! - Establishes output-directory ownership via `.pdd-door-managed` and cross-process/in-process
//!   file locks before writing or pruning, rejecting symlinks and protected directories.
//! - Verifies pinned SHA-256 `file_hashes` fail-closed across compiled sources, transitively
//!   included local headers, error headers, and build manifests at build time AND again inside
//!   the compiled `pdd_door` binary on the runtime `setup` frame.
//! - Caches incremental object builds in `target/pdd-door-cpp/obj` keyed by per-TU source,
//!   transitive header, compiler, and flag hashes; changing only `fixed_time` or `record`
//!   reuses the warm binary without rebuilding.
//! - Provides zero-dependency `pdd_door.h` (C11) and `pdd_door.hpp` (C++17) shims supporting
//!   named parameter binding, `prompt` and `database` substitutions, multi-DB SQL grants,
//!   fixed UTC clock overrides (`time`, `gettimeofday`, `clock_gettime`, `timespec_get`,
//!   `std::chrono::system_clock::now`), persistent multi-step turns over isolated wire FDs
//!   (keeping `stdin`/`stdout` clean), re-entrant nested calls, bidirectional declared error
//!   mapping, and crash/signal/undeclared-exception isolation as `door-application-error`.

use super::door::{validate_setup, DoorModule, DoorSetup, Substitution};
use super::executor::error;
use serde::{Deserialize, Serialize};
use serde_json::{json, Map, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    env, fs, io,
    path::{Component, Path, PathBuf},
    process::{Command, Stdio},
    sync::{Condvar, Mutex, OnceLock},
};

pub const DOOR_BUILD_CPP_ARG: &str = "__pdd-door-build-cpp";
pub const CPP_DOOR_REL_DIR: &str = "target/pdd-door-cpp";
const MANAGED_MARKER_FILE: &str = ".pdd-door-managed";
const MANAGED_MARKER_CONTENT: &[u8] = b"pdd.door.v2.cpp\n";

const MAX_HASHED_FILE_BYTES: u64 = 16 * 1024 * 1024;
const MAX_TOTAL_HASHED_BYTES: u64 = 32 * 1024 * 1024;
const MAX_HASHED_FILES: usize = 256;

pub fn cpp_door_binary_rel_path() -> &'static str {
    if cfg!(windows) {
        "target/pdd-door-cpp/pdd_door.exe"
    } else {
        "target/pdd-door-cpp/pdd_door"
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompilerFlavor {
    GnuOrClang,
    Msvc,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DetectedCompiler {
    pub path: String,
    pub flavor: CompilerFlavor,
}

#[derive(Debug, Clone)]
pub struct CppDoorPrepared {
    pub out_dir: PathBuf,
    pub binary_path: PathBuf,
    pub is_cpp: bool,
    pub c_compiler: Option<String>,
    pub cpp_compiler: Option<String>,
    pub include_dirs: Vec<String>,
    pub defines: Vec<String>,
    pub c_std: Option<String>,
    pub cpp_std: Option<String>,
    pub source_files: Vec<String>,
    pub rewritten_files: Vec<String>,
    pub staged_file_hashes: BTreeMap<String, String>,
    pub tu_header_deps: BTreeMap<String, Vec<String>>,
    pub recompiled_units: Vec<String>,
}

static ACTIVE_CPP_OUT_DIRS: OnceLock<(Mutex<BTreeSet<PathBuf>>, Condvar)> = OnceLock::new();

struct InProcessOutDirLock {
    key: PathBuf,
}

impl InProcessOutDirLock {
    fn acquire(key: PathBuf) -> Self {
        let (mtx, cv) =
            ACTIVE_CPP_OUT_DIRS.get_or_init(|| (Mutex::new(BTreeSet::new()), Condvar::new()));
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
        if let Some((mtx, cv)) = ACTIVE_CPP_OUT_DIRS.get() {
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

fn strip_windows_verbatim(path: PathBuf) -> PathBuf {
    #[cfg(windows)]
    {
        if let Some(s) = path.to_str() {
            if let Some(stripped) = s.strip_prefix(r"\\?\") {
                if !stripped.starts_with(r"UNC\") {
                    return PathBuf::from(stripped);
                }
            }
        }
    }
    path
}

fn normalize_rel(s: &str) -> String {
    let mut norm = s.replace('\\', "/");
    while let Some(rest) = norm.strip_prefix("./") {
        norm = rest.to_owned();
    }
    norm
}

fn is_safe_rel_path(rel: &str) -> bool {
    if rel.is_empty() || rel.len() > 1024 || rel.contains('\0') {
        return false;
    }
    if rel.starts_with('/') || rel.starts_with('\\') || rel.ends_with('/') || rel.ends_with('\\') {
        return false;
    }
    let b = rel.as_bytes();
    if b.len() >= 2 && b[0].is_ascii_alphabetic() && b[1] == b':' {
        return false;
    }
    let mut any = false;
    for seg in rel.split(['/', '\\']) {
        if seg.is_empty() || seg == "." || seg == ".." {
            return false;
        }
        any = true;
    }
    any
}

fn normalize_lexical_path(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}

fn canonicalize_longest_prefix(abs_path: &Path) -> PathBuf {
    let mut cur = abs_path.to_path_buf();
    let mut tail = Vec::new();
    loop {
        if let Ok(canon) = fs::canonicalize(&cur) {
            let mut base = strip_windows_verbatim(canon);
            for part in tail.into_iter().rev() {
                base.push(part);
            }
            return base;
        }
        let Some(name) = cur.file_name() else {
            return abs_path.to_path_buf();
        };
        tail.push(name.to_os_string());
        let Some(parent) = cur.parent() else {
            return abs_path.to_path_buf();
        };
        cur = parent.to_path_buf();
    }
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
        let lock_root = base.join(format!("pdd-door-cpp-locks-uid-{uid}"));
        if let Ok(meta) = fs::symlink_metadata(&lock_root) {
            if meta.file_type().is_symlink() || !meta.is_dir() || meta.uid() != uid {
                return Err(error("permission"));
            }
        } else {
            let mut builder = fs::DirBuilder::new();
            builder.recursive(true).mode(0o700);
            builder.create(&lock_root)?;
            let meta = fs::symlink_metadata(&lock_root)?;
            if meta.file_type().is_symlink() || !meta.is_dir() || meta.uid() != uid {
                return Err(error("permission"));
            }
        }
        Ok(lock_root)
    }
    #[cfg(not(unix))]
    {
        let base = env::var_os("LOCALAPPDATA")
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
            .unwrap_or_else(env::temp_dir);
        let lock_root = base.join("pdd-door-cpp-locks");
        if let Ok(meta) = fs::symlink_metadata(&lock_root) {
            if meta.file_type().is_symlink() || !meta.is_dir() {
                return Err(error("permission"));
            }
        } else {
            fs::create_dir_all(&lock_root)?;
        }
        Ok(lock_root)
    }
}

fn dir_contains_managed_marker(dir: &Path) -> bool {
    let marker = dir.join(MANAGED_MARKER_FILE);
    fs::symlink_metadata(&marker)
        .ok()
        .is_some_and(|m| !m.file_type().is_symlink() && m.is_file())
        && fs::read(&marker).ok().as_deref() == Some(MANAGED_MARKER_CONTENT)
}

fn has_nested_managed_descendant(dir: &Path, depth: usize) -> io::Result<bool> {
    if depth > 64 {
        return Ok(false);
    }
    let Ok(rd) = fs::read_dir(dir) else {
        return Ok(false);
    };
    for entry in rd {
        let entry = entry?;
        let path = entry.path();
        let meta = fs::symlink_metadata(&path)?;
        if meta.file_type().is_symlink() || !meta.is_dir() {
            continue;
        }
        if dir_contains_managed_marker(&path) {
            return Ok(true);
        }
        if has_nested_managed_descendant(&path, depth + 1)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn is_safe_cli_out_rel(raw: &str) -> bool {
    if !is_safe_rel_path(raw) {
        return false;
    }
    let norm = normalize_rel(raw);
    let parts: Vec<&str> = norm.split('/').collect();
    parts.len() >= 2
        && parts[0] == "target"
        && (parts[1] == "pdd-door-cpp" || parts[1].starts_with("pdd-door-cpp-"))
        && parts
            .iter()
            .all(|p| !p.is_empty() && *p != "." && *p != "..")
}

fn resolve_safe_cli_out_dir(canon_project: &Path, out_rel: &str) -> io::Result<PathBuf> {
    if !is_safe_cli_out_rel(out_rel) {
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

fn check_protected_and_ancestors(canon_project: &Path, candidate: &Path) -> io::Result<()> {
    if candidate == canon_project || canon_project.starts_with(candidate) {
        return Err(error("permission"));
    }
    for protected in [
        canon_project.join("src"),
        canon_project.join("include"),
        canon_project.join(".git"),
        canon_project.join("target/debug"),
        canon_project.join("target/release"),
        canon_project.join("target/doc"),
        canon_project.join("target/pdd-door"),
    ] {
        if candidate == protected
            || candidate.starts_with(&protected)
            || protected.starts_with(candidate)
        {
            return Err(error("permission"));
        }
    }
    if let Some(mut anc) = candidate.parent().map(Path::to_path_buf) {
        loop {
            if dir_contains_managed_marker(&anc) {
                return Err(error("permission"));
            }
            let Some(p) = anc.parent() else { break };
            anc = p.to_path_buf();
        }
    }
    Ok(())
}

fn validate_and_claim_out_dir(canon_project: &Path, out_dir: &Path) -> io::Result<PathBuf> {
    if out_dir.as_os_str().is_empty()
        || out_dir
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
    check_protected_and_ancestors(canon_project, &abs_out)?;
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
    if let Ok(meta) = fs::symlink_metadata(&abs_out) {
        if meta.file_type().is_symlink() || !meta.is_dir() {
            return Err(error("permission"));
        }
        let canon_out = strip_windows_verbatim(fs::canonicalize(&abs_out)?);
        check_protected_and_ancestors(canon_project, &canon_out)?;
        let marker = canon_out.join(MANAGED_MARKER_FILE);
        if dir_contains_managed_marker(&canon_out) {
            if has_nested_managed_descendant(&canon_out, 0)? {
                return Err(error("permission"));
            }
            reject_symlinks_under(&canon_out, 0)?;
            return Ok(canon_out);
        }
        let mut rd = fs::read_dir(&canon_out)?;
        if rd.next().is_some() {
            return Err(error("permission"));
        }
        fs::write(&marker, MANAGED_MARKER_CONTENT)?;
        return Ok(canon_out);
    }
    fs::create_dir_all(&abs_out)?;
    let canon_out = strip_windows_verbatim(fs::canonicalize(&abs_out)?);
    check_protected_and_ancestors(canon_project, &canon_out)?;
    let marker = canon_out.join(MANAGED_MARKER_FILE);
    if !dir_contains_managed_marker(&canon_out) {
        let mut rd = fs::read_dir(&canon_out)?;
        if rd.next().is_some() {
            return Err(error("permission"));
        }
        fs::write(&marker, MANAGED_MARKER_CONTENT)?;
    }
    Ok(canon_out)
}

fn reject_symlinks_under(dir: &Path, depth: usize) -> io::Result<()> {
    if depth > 64 {
        return Err(error("permission"));
    }
    for entry in fs::read_dir(dir)? {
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

fn acquire_out_dir_lock(
    canon_project: &Path,
    out_dir: &Path,
) -> io::Result<(PathBuf, OutDirLockGuard)> {
    if out_dir.as_os_str().is_empty()
        || out_dir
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
    let lock_key_path = canonicalize_longest_prefix(&abs_out);
    let proc_lock = InProcessOutDirLock::acquire(lock_key_path.clone());

    let lock_root = stable_lock_root()?;
    let key_hash = format!(
        "{:x}",
        Sha256::digest(lock_key_path.to_string_lossy().as_bytes())
    );
    let lock_path = lock_root.join(format!("{key_hash}.lock"));
    if let Ok(meta) = fs::symlink_metadata(&lock_path) {
        if meta.file_type().is_symlink() || !meta.is_file() {
            return Err(error("permission"));
        }
    }
    let lock_file = fs::OpenOptions::new()
        .create(true)
        .read(true)
        .write(true)
        .truncate(false)
        .open(&lock_path)?;
    lock_file.lock()?;

    let canon_out = {
        static HIERARCHY_MTX: OnceLock<Mutex<()>> = OnceLock::new();
        let _h_proc = HIERARCHY_MTX
            .get_or_init(|| Mutex::new(()))
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let hierarchy_lock_path = lock_root.join("hierarchy.lock");
        if let Ok(meta) = fs::symlink_metadata(&hierarchy_lock_path) {
            if meta.file_type().is_symlink() || !meta.is_file() {
                return Err(error("permission"));
            }
        }
        let h_file = fs::OpenOptions::new()
            .create(true)
            .read(true)
            .write(true)
            .truncate(false)
            .open(&hierarchy_lock_path)?;
        h_file.lock()?;
        validate_and_claim_out_dir(canon_project, out_dir)?
    };

    let marker_path = canon_out.join(MANAGED_MARKER_FILE);
    let marker_file = {
        let mut locked = None;
        for _ in 0..8 {
            let marker_meta = fs::symlink_metadata(&marker_path)?;
            if marker_meta.file_type().is_symlink() || !marker_meta.is_file() {
                return Err(error("permission"));
            }
            let file = fs::OpenOptions::new()
                .read(true)
                .write(true)
                .truncate(false)
                .open(&marker_path)?;
            file.lock()?;
            #[cfg(unix)]
            {
                use std::os::unix::fs::MetadataExt;
                let fd_meta = file.metadata()?;
                let path_meta = fs::symlink_metadata(&marker_path)?;
                if path_meta.file_type().is_symlink() || !path_meta.is_file() {
                    return Err(error("permission"));
                }
                if fd_meta.dev() != path_meta.dev() || fd_meta.ino() != path_meta.ino() {
                    continue;
                }
            }
            locked = Some(file);
            break;
        }
        locked.ok_or_else(|| error("permission"))?
    };

    Ok((
        canon_out,
        OutDirLockGuard {
            _marker_file: marker_file,
            _file: lock_file,
            _proc: proc_lock,
        },
    ))
}

fn write_safe_rel_if_changed(base_dir: &Path, rel: &str, bytes: &[u8]) -> io::Result<bool> {
    if !is_safe_rel_path(rel) {
        return Err(error("permission"));
    }
    let norm = normalize_rel(rel);
    let mut cur = base_dir.to_path_buf();
    let parts: Vec<&str> = norm.split('/').collect();
    for seg in &parts[..parts.len() - 1] {
        cur.push(seg);
        if let Ok(meta) = fs::symlink_metadata(&cur) {
            if meta.file_type().is_symlink() || !meta.is_dir() {
                return Err(error("permission"));
            }
        } else {
            fs::create_dir(&cur)?;
        }
    }
    let file_path = cur.join(parts[parts.len() - 1]);
    if let Ok(meta) = fs::symlink_metadata(&file_path) {
        if meta.file_type().is_symlink() || !meta.is_file() {
            return Err(error("permission"));
        }
        if fs::read(&file_path).ok().as_deref() == Some(bytes) {
            return Ok(false);
        }
    }
    fs::write(&file_path, bytes)?;
    Ok(true)
}

fn prune_stale_files(dir: &Path, expected_rel: &BTreeSet<String>) -> io::Result<()> {
    fn walk(base: &Path, cur: &Path, expected: &BTreeSet<String>, depth: usize) -> io::Result<()> {
        if depth > 64 || !cur.exists() {
            return Ok(());
        }
        for entry in fs::read_dir(cur)? {
            let entry = entry?;
            let path = entry.path();
            let meta = fs::symlink_metadata(&path)?;
            if meta.file_type().is_symlink() {
                return Err(error("permission"));
            }
            if meta.is_dir() {
                walk(base, &path, expected, depth + 1)?;
                if fs::read_dir(&path)?.next().is_none() {
                    let _ = fs::remove_dir(&path);
                }
            } else if meta.is_file() {
                let rel = path
                    .strip_prefix(base)
                    .map_err(|_| error("permission"))?
                    .to_string_lossy()
                    .replace('\\', "/");
                if !expected.contains(&rel) {
                    fs::remove_file(&path)?;
                }
            }
        }
        Ok(())
    }
    walk(dir, dir, expected_rel, 0)
}

/// Entrypoint for `pdd __pdd-door-build-cpp [--out target/pdd-door-cpp[/<subdir>]]`.
/// Reads `DoorSetup` JSON from the path in `PDD_DOOR_SETUP` and builds `pdd_door` in `cwd`.
pub fn run_cpp_door_build_cli(cwd: &Path, args: &[String]) -> io::Result<()> {
    let mut out_rel = CPP_DOOR_REL_DIR.to_owned();
    let mut idx = 0usize;
    while idx < args.len() {
        match args[idx].as_str() {
            "--out" => {
                let Some(val) = args.get(idx + 1) else {
                    return Err(error("door-invalid-setup"));
                };
                if !is_safe_cli_out_rel(val) {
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
    build_cpp_door(&canon_cwd, &setup, &out_dir)?;
    Ok(())
}

// ============================================================================
// Compiler Auto-Detection (Zero Shell Execution)
// ============================================================================

fn compiler_flavor_for(program: &str) -> CompilerFlavor {
    let stem = Path::new(program)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or(program)
        .to_ascii_lowercase();
    if matches!(stem.as_str(), "cl" | "clang-cl") {
        CompilerFlavor::Msvc
    } else {
        CompilerFlavor::GnuOrClang
    }
}

fn is_safe_compiler_token(raw: &str) -> bool {
    if raw.is_empty()
        || raw.len() > 512
        || raw.contains('\0')
        || raw.contains('\n')
        || raw.contains('\r')
    {
        return false;
    }
    let p = Path::new(raw);
    if raw.contains(':') && !p.is_absolute() {
        return false;
    }
    // Allow either an absolute path or a bare executable name (never relative `./tool` paths).
    !((raw.contains('/') || raw.contains('\\')) && !p.is_absolute())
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

fn resolve_compiler_candidates_on_path(candidate: &str) -> Vec<PathBuf> {
    let p = Path::new(candidate);
    if p.is_absolute() {
        return if is_executable_file(p) {
            vec![p.to_path_buf()]
        } else {
            Vec::new()
        };
    }
    let Some(path_var) = env::var_os("PATH") else {
        return Vec::new();
    };
    #[cfg(windows)]
    let exts: Vec<&str> = if p.extension().is_none() {
        vec![".exe"]
    } else {
        vec![""]
    };
    #[cfg(not(windows))]
    let exts: Vec<&str> = vec![""];

    let mut found = Vec::new();
    for dir in env::split_paths(&path_var) {
        if dir.as_os_str().is_empty() || !dir.is_absolute() {
            continue;
        }
        for ext in &exts {
            let full = dir.join(format!("{candidate}{ext}"));
            if is_executable_file(&full) && !found.contains(&full) {
                found.push(full);
            }
        }
    }
    found
}

fn probe_compiler_path(resolved: &Path, flavor: CompilerFlavor) -> Option<DetectedCompiler> {
    let mut cmd = Command::new(resolved);
    cmd.current_dir(env::temp_dir());
    match flavor {
        CompilerFlavor::GnuOrClang => {
            cmd.arg("--version");
        }
        CompilerFlavor::Msvc => {
            cmd.arg("/?");
        }
    }
    let ok = cmd
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|s| s.success());
    if ok {
        Some(DetectedCompiler {
            path: resolved.to_string_lossy().into_owned(),
            flavor,
        })
    } else {
        None
    }
}

fn probe_compiler(candidate: &str) -> Option<DetectedCompiler> {
    if !is_safe_compiler_token(candidate) {
        return None;
    }
    let flavor = compiler_flavor_for(candidate);
    for resolved in resolve_compiler_candidates_on_path(candidate) {
        if let Some(found) = probe_compiler_path(&resolved, flavor) {
            return Some(found);
        }
    }
    None
}

fn detect_c_compiler_for_cpp(cpp_comp: &DetectedCompiler) -> io::Result<DetectedCompiler> {
    for env_key in ["PDD_DOOR_CC", "CC"] {
        if let Ok(val) = env::var(env_key) {
            let trimmed = val.trim();
            if !trimmed.is_empty() {
                let found =
                    probe_compiler(trimmed).ok_or_else(|| error("cpp-door-compiler-not-found"))?;
                if found.flavor != cpp_comp.flavor {
                    return Err(error("cpp-door-compiler-mismatch"));
                }
                return Ok(found);
            }
        }
    }
    if cpp_comp.flavor == CompilerFlavor::Msvc {
        return Ok(cpp_comp.clone());
    }
    let cpp_path = Path::new(&cpp_comp.path);
    let stem = cpp_path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("")
        .to_ascii_lowercase();
    let ext = cpp_path
        .extension()
        .and_then(|s| s.to_str())
        .map(|e| format!(".{e}"))
        .unwrap_or_default();
    let paired_names: &[&str] = if stem.contains("clang++") {
        &["clang"]
    } else if stem.contains("g++") {
        &["gcc"]
    } else {
        &["cc", "gcc", "clang"]
    };
    if let Some(parent) = cpp_path.parent() {
        for base in paired_names {
            let sibling = parent.join(format!("{base}{ext}"));
            if is_executable_file(&sibling) {
                if let Some(found) = probe_compiler_path(&sibling, cpp_comp.flavor) {
                    return Ok(found);
                }
            }
        }
    }
    for base in paired_names {
        if let Some(found) = probe_compiler(base) {
            if found.flavor == cpp_comp.flavor {
                return Ok(found);
            }
        }
    }
    let fallback = detect_c_compiler()?;
    if fallback.flavor != cpp_comp.flavor {
        return Err(error("cpp-door-compiler-mismatch"));
    }
    Ok(fallback)
}

pub fn detect_c_compiler() -> io::Result<DetectedCompiler> {
    for env_key in ["PDD_DOOR_CC", "CC"] {
        if let Ok(val) = env::var(env_key) {
            let trimmed = val.trim();
            if !trimmed.is_empty() {
                if let Some(found) = probe_compiler(trimmed) {
                    return Ok(found);
                }
            }
        }
    }
    let candidates: &[&str] = if cfg!(target_os = "macos") {
        &["clang", "gcc", "cc"]
    } else if cfg!(windows) {
        &["gcc", "clang", "cl"]
    } else {
        &["gcc", "clang", "cc"]
    };
    for cand in candidates {
        if let Some(found) = probe_compiler(cand) {
            return Ok(found);
        }
    }
    Err(error("cpp-door-compiler-not-found"))
}

pub fn detect_cpp_compiler() -> io::Result<DetectedCompiler> {
    for env_key in ["PDD_DOOR_CXX", "CXX"] {
        if let Ok(val) = env::var(env_key) {
            let trimmed = val.trim();
            if !trimmed.is_empty() {
                if let Some(found) = probe_compiler(trimmed) {
                    return Ok(found);
                }
            }
        }
    }
    let candidates: &[&str] = if cfg!(target_os = "macos") {
        &["clang++", "g++", "c++"]
    } else if cfg!(windows) {
        &["g++", "clang++", "cl"]
    } else {
        &["g++", "clang++", "c++"]
    };
    for cand in candidates {
        if let Some(found) = probe_compiler(cand) {
            return Ok(found);
        }
    }
    Err(error("cpp-door-compiler-not-found"))
}

// ============================================================================
// Static Makefile & CMakeLists.txt Hint Discovery (Zero Shell / Safe Subset)
// ============================================================================

#[derive(Debug, Default, Clone)]
struct ProjectBuildHints {
    include_dirs: BTreeSet<String>,
    defines: Vec<String>,
    c_std: Option<String>,
    cpp_std: Option<String>,
}

fn is_safe_define_token(tok: &str) -> bool {
    if tok.is_empty() || tok.len() > 128 {
        return false;
    }
    let (name, val) = match tok.split_once('=') {
        Some((n, v)) => (n, Some(v)),
        None => (tok, None),
    };
    let mut name_chars = name.chars();
    let Some(first) = name_chars.next() else {
        return false;
    };
    // Reject reserved leading `_`, `pdd_` / `PDD_`, or platform/builtin identifiers.
    if !first.is_ascii_alphabetic() {
        return false;
    }
    if !name_chars.all(|c| c.is_ascii_alphanumeric() || c == '_') {
        return false;
    }
    let lower_name = name.to_ascii_lowercase();
    if lower_name.starts_with("pdd_")
        || matches!(
            lower_name.as_str(),
            "pdd" | "win32" | "win64" | "unix" | "linux" | "apple" | "debug" | "ndebug"
        )
    {
        return false;
    }
    // Only allow empty define or numeric/boolean literal values (never identifier-to-identifier
    // macro aliasing such as `-Dpdd_protocol_fail=puts`).
    if let Some(v) = val {
        if v.is_empty() || v.len() > 64 {
            return false;
        }
        let is_bool = matches!(v, "true" | "false");
        let is_num = v.as_bytes()[0].is_ascii_digit()
            && v.chars()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, '.' | '_'));
        if !is_bool && !is_num {
            return false;
        }
    }
    true
}

fn normalize_project_include_dir(canon_project: &Path, raw: &str) -> Option<String> {
    let trimmed = raw.trim().trim_matches('"').trim_matches('\'');
    if trimmed.is_empty() {
        return None;
    }
    let replaced = trimmed
        .replace("${CMAKE_CURRENT_SOURCE_DIR}", ".")
        .replace("${CMAKE_SOURCE_DIR}", ".")
        .replace("${PROJECT_SOURCE_DIR}", ".")
        .replace("$(CURDIR)", ".")
        .replace("${CURDIR}", ".");
    if replaced.contains('$') || replaced.contains('`') || replaced.contains(';') {
        return None;
    }
    let norm = normalize_rel(&replaced);
    if norm == "." || norm.is_empty() {
        return Some(".".to_owned());
    }
    if !is_safe_rel_path(&norm) {
        return None;
    }
    let candidate = canon_project.join(&norm);
    let meta = fs::symlink_metadata(&candidate).ok()?;
    if meta.file_type().is_symlink() || !meta.is_dir() {
        return None;
    }
    let canon = strip_windows_verbatim(fs::canonicalize(&candidate).ok()?);
    if !canon.starts_with(canon_project) {
        return None;
    }
    Some(norm)
}

fn parse_cmake_hints(canon_project: &Path, content: &str, hints: &mut ProjectBuildHints) {
    let mut cleaned = String::with_capacity(content.len());
    for line in content.lines() {
        let code = match line.find('#') {
            Some(idx) => &line[..idx],
            None => line,
        };
        cleaned.push_str(code);
        cleaned.push('\n');
    }
    let bytes = cleaned.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        let start = i;
        while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
            i += 1;
        }
        let cmd = cleaned[start..i].to_ascii_lowercase();
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= bytes.len() || bytes[i] != b'(' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        i += 1;
        let arg_start = i;
        let mut depth = 1usize;
        let mut in_quote = false;
        while i < bytes.len() && depth > 0 {
            let b = bytes[i];
            if b == b'"' && (i == 0 || bytes[i - 1] != b'\\') {
                in_quote = !in_quote;
            } else if !in_quote {
                if b == b'(' {
                    depth += 1;
                } else if b == b')' {
                    depth -= 1;
                }
            }
            i += 1;
        }
        let arg_end = if depth == 0 { i - 1 } else { i };
        let args_str = &cleaned[arg_start..arg_end];
        let tokens = split_cmake_tokens(args_str);
        match cmd.as_str() {
            "include_directories" => {
                for tok in tokens {
                    let upper = tok.to_ascii_uppercase();
                    if matches!(upper.as_str(), "AFTER" | "BEFORE" | "SYSTEM") {
                        continue;
                    }
                    if let Some(dir) = normalize_project_include_dir(canon_project, &tok) {
                        hints.include_dirs.insert(dir);
                    }
                }
            }
            "target_include_directories" => {
                for tok in tokens.into_iter().skip(1) {
                    let upper = tok.to_ascii_uppercase();
                    if matches!(
                        upper.as_str(),
                        "PUBLIC" | "PRIVATE" | "INTERFACE" | "SYSTEM" | "AFTER" | "BEFORE"
                    ) {
                        continue;
                    }
                    if let Some(dir) = normalize_project_include_dir(canon_project, &tok) {
                        hints.include_dirs.insert(dir);
                    }
                }
            }
            "add_compile_definitions" | "target_compile_definitions" => {
                let skip = usize::from(cmd == "target_compile_definitions");
                for tok in tokens.into_iter().skip(skip) {
                    let upper = tok.to_ascii_uppercase();
                    if matches!(upper.as_str(), "PUBLIC" | "PRIVATE" | "INTERFACE") {
                        continue;
                    }
                    let stripped = tok.strip_prefix("-D").unwrap_or(&tok);
                    if is_safe_define_token(stripped)
                        && !hints.defines.iter().any(|d| d == stripped)
                    {
                        hints.defines.push(stripped.to_owned());
                    }
                }
            }
            "set" => {
                if tokens.len() >= 2 {
                    match tokens[0].as_str() {
                        "CMAKE_CXX_STANDARD" => {
                            if matches!(tokens[1].as_str(), "17" | "20") {
                                hints.cpp_std = Some(format!("c++{}", tokens[1]));
                            }
                        }
                        "CMAKE_C_STANDARD" => {
                            if matches!(tokens[1].as_str(), "99" | "11" | "17") {
                                hints.c_std = Some(format!("c{}", tokens[1]));
                            }
                        }
                        _ => {}
                    }
                }
            }
            "target_compile_features" => {
                for tok in tokens {
                    match tok.as_str() {
                        "cxx_std_17" => hints.cpp_std = Some("c++17".into()),
                        "cxx_std_20" => hints.cpp_std = Some("c++20".into()),
                        "c_std_99" => hints.c_std = Some("c99".into()),
                        "c_std_11" => hints.c_std = Some("c11".into()),
                        "c_std_17" => hints.c_std = Some("c17".into()),
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
}

fn split_cmake_tokens(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut in_quote = false;
    for c in s.chars() {
        if c == '"' {
            in_quote = !in_quote;
        } else if !in_quote && c.is_ascii_whitespace() {
            if !cur.is_empty() {
                out.push(std::mem::take(&mut cur));
            }
        } else {
            cur.push(c);
        }
    }
    if !cur.is_empty() {
        out.push(cur);
    }
    out
}

fn parse_makefile_hints(canon_project: &Path, content: &str, hints: &mut ProjectBuildHints) {
    let mut joined_lines = Vec::new();
    let mut acc = String::new();
    for raw_line in content.lines() {
        let code = match raw_line.find('#') {
            Some(idx) => &raw_line[..idx],
            None => raw_line,
        };
        if let Some(stripped) = code.trim_end().strip_suffix('\\') {
            acc.push_str(stripped);
            acc.push(' ');
        } else {
            acc.push_str(code);
            joined_lines.push(std::mem::take(&mut acc));
        }
    }
    if !acc.is_empty() {
        joined_lines.push(acc);
    }
    for line in joined_lines {
        if line.starts_with('\t') {
            continue;
        }
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let Some((lhs, rhs)) = split_makefile_assignment(trimmed) else {
            continue;
        };
        let var = lhs.trim();
        if !matches!(
            var,
            "CFLAGS" | "CXXFLAGS" | "CPPFLAGS" | "INCLUDES" | "INC" | "INCDIR" | "INCDIRS"
        ) {
            continue;
        }
        let toks: Vec<&str> = rhs.split_whitespace().collect();
        let mut idx = 0usize;
        while idx < toks.len() {
            let tok = toks[idx];
            if tok == "-I" || tok == "-isystem" {
                if let Some(dir_raw) = toks.get(idx + 1) {
                    if let Some(dir) = normalize_project_include_dir(canon_project, dir_raw) {
                        hints.include_dirs.insert(dir);
                    }
                    idx += 2;
                    continue;
                }
            } else if let Some(dir_raw) = tok.strip_prefix("-I") {
                if let Some(dir) = normalize_project_include_dir(canon_project, dir_raw) {
                    hints.include_dirs.insert(dir);
                }
            } else if tok == "-D" {
                if let Some(def_raw) = toks.get(idx + 1) {
                    if is_safe_define_token(def_raw) && !hints.defines.iter().any(|d| d == def_raw)
                    {
                        hints.defines.push((*def_raw).to_owned());
                    }
                    idx += 2;
                    continue;
                }
            } else if let Some(def_raw) = tok.strip_prefix("-D") {
                if is_safe_define_token(def_raw) && !hints.defines.iter().any(|d| d == def_raw) {
                    hints.defines.push(def_raw.to_owned());
                }
            } else if let Some(std_val) = tok.strip_prefix("-std=") {
                match std_val {
                    "c99" | "c11" | "c17" | "gnu99" | "gnu11" | "gnu17" => {
                        hints.c_std = Some(std_val.to_owned());
                    }
                    "c++17" | "c++20" | "gnu++17" | "gnu++20" => {
                        hints.cpp_std = Some(std_val.to_owned());
                    }
                    _ => {}
                }
            }
            idx += 1;
        }
    }
}

fn split_makefile_assignment(line: &str) -> Option<(&str, &str)> {
    for op in [":=", "+=", "?=", "="] {
        if let Some((l, r)) = line.split_once(op) {
            let lhs = l.trim();
            if !lhs.is_empty() && lhs.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                return Some((lhs, r));
            }
        }
    }
    None
}

// ============================================================================
// Project Discovery & Fail-Closed SHA-256 Pinning
// ============================================================================

fn is_c_source_rel(rel: &str) -> bool {
    Path::new(rel)
        .extension()
        .and_then(|s| s.to_str())
        .is_some_and(|e| e.eq_ignore_ascii_case("c"))
}

fn is_cpp_source_rel(rel: &str) -> bool {
    Path::new(rel)
        .extension()
        .and_then(|s| s.to_str())
        .is_some_and(|e| matches!(e.to_ascii_lowercase().as_str(), "cpp" | "cc" | "cxx"))
}

fn is_source_rel(rel: &str) -> bool {
    is_c_source_rel(rel) || is_cpp_source_rel(rel)
}

fn is_header_rel(rel: &str) -> bool {
    Path::new(rel)
        .extension()
        .and_then(|s| s.to_str())
        .is_some_and(|e| matches!(e.to_ascii_lowercase().as_str(), "h" | "hpp" | "hh" | "hxx"))
}

fn is_cpp_header_rel(rel: &str) -> bool {
    Path::new(rel)
        .extension()
        .and_then(|s| s.to_str())
        .is_some_and(|e| matches!(e.to_ascii_lowercase().as_str(), "hpp" | "hh" | "hxx"))
}

fn read_contained_file(
    canon_project: &Path,
    rel: &str,
    total_bytes: &mut u64,
    cache: &mut BTreeMap<String, Vec<u8>>,
) -> io::Result<Vec<u8>> {
    if !is_safe_rel_path(rel) {
        return Err(error("door-hash-mismatch"));
    }
    let norm = normalize_rel(rel);
    if let Some(existing) = cache.get(&norm) {
        return Ok(existing.clone());
    }
    if cache.len() >= MAX_HASHED_FILES {
        return Err(error("door-hash-mismatch"));
    }
    let mut cur = canon_project.to_path_buf();
    for seg in norm.split('/') {
        cur.push(seg);
        let meta = fs::symlink_metadata(&cur).map_err(|_| error("door-hash-mismatch"))?;
        if meta.file_type().is_symlink() {
            return Err(error("door-hash-mismatch"));
        }
    }
    let canon =
        strip_windows_verbatim(fs::canonicalize(&cur).map_err(|_| error("door-hash-mismatch"))?);
    if !canon.starts_with(canon_project) || canon == canon_project {
        return Err(error("door-hash-mismatch"));
    }
    let meta = fs::metadata(&canon).map_err(|_| error("door-hash-mismatch"))?;
    if !meta.is_file() || meta.len() > MAX_HASHED_FILE_BYTES {
        return Err(error("door-hash-mismatch"));
    }
    let next_total = total_bytes
        .checked_add(meta.len())
        .ok_or_else(|| error("door-hash-mismatch"))?;
    if next_total > MAX_TOTAL_HASHED_BYTES {
        return Err(error("door-hash-mismatch"));
    }
    let bytes = fs::read(&canon).map_err(|_| error("door-hash-mismatch"))?;
    if bytes.len() as u64 > MAX_HASHED_FILE_BYTES {
        return Err(error("door-hash-mismatch"));
    }
    *total_bytes = next_total;
    cache.insert(norm, bytes.clone());
    Ok(bytes)
}

fn find_raw_string_prefix_end(ub: &[u8], j: usize) -> Option<usize> {
    // Match `R"`, `LR"`, `uR"`, `UR"`, or `u8R"` when not preceded by an identifier character.
    let not_ident_before = |idx: usize| -> bool {
        idx == 0 || !(ub[idx - 1].is_ascii_alphanumeric() || ub[idx - 1] == b'_')
    };
    if !not_ident_before(j) {
        return None;
    }
    if j + 1 < ub.len() && ub[j] == b'R' && ub[j + 1] == b'"' {
        return Some(j + 2);
    }
    if j + 2 < ub.len()
        && matches!(ub[j], b'L' | b'u' | b'U')
        && ub[j + 1] == b'R'
        && ub[j + 2] == b'"'
    {
        return Some(j + 3);
    }
    if j + 3 < ub.len()
        && ub[j] == b'u'
        && ub[j + 1] == b'8'
        && ub[j + 2] == b'R'
        && ub[j + 3] == b'"'
    {
        return Some(j + 4);
    }
    None
}

fn find_bytes(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    if needle.is_empty() || needle.len() > haystack.len() {
        return None;
    }
    haystack.windows(needle.len()).position(|w| w == needle)
}

fn unfold_and_strip_comments_for_directives(content: &str, decode_trigraphs: bool) -> String {
    // Phase 1: optionally decode standard ISO C trigraphs (`??=`, `??/`, etc.) on raw bytes
    // (UTF-8 safe). `scan_includes_fail_closed` runs both `false` (C++17) and `true` (C11) when
    // `??` appears so neither C11 trigraphs nor C++17 non-trigraph `"a??/"` can hide directives.
    let raw = content.as_bytes();
    let trigraphed_owned: Vec<u8>;
    let trigraphed: &[u8] = if decode_trigraphs {
        let mut buf = Vec::with_capacity(raw.len());
        let mut t = 0usize;
        while t < raw.len() {
            if t + 2 < raw.len() && raw[t] == b'?' && raw[t + 1] == b'?' {
                let mapped = match raw[t + 2] {
                    b'=' => Some(b'#'),
                    b'/' => Some(b'\\'),
                    b'\'' => Some(b'^'),
                    b'(' => Some(b'['),
                    b')' => Some(b']'),
                    b'!' => Some(b'|'),
                    b'<' => Some(b'{'),
                    b'>' => Some(b'}'),
                    b'-' => Some(b'~'),
                    _ => None,
                };
                if let Some(ch) = mapped {
                    buf.push(ch);
                    t += 3;
                    continue;
                }
            }
            buf.push(raw[t]);
            t += 1;
        }
        trigraphed_owned = buf;
        &trigraphed_owned
    } else {
        raw
    };

    // Phase 2: unfold backslash-newline line continuations.
    let mut unfolded: Vec<u8> = Vec::with_capacity(trigraphed.len());
    let mut i = 0usize;
    while i < trigraphed.len() {
        if trigraphed[i] == b'\\' && i + 1 < trigraphed.len() && trigraphed[i + 1] == b'\n' {
            i += 2;
            continue;
        }
        if trigraphed[i] == b'\\'
            && i + 2 < trigraphed.len()
            && trigraphed[i + 1] == b'\r'
            && trigraphed[i + 2] == b'\n'
        {
            i += 3;
            continue;
        }
        unfolded.push(trigraphed[i]);
        i += 1;
    }

    // Phase 3: strip `/* ... */` and `// ...` comments while preserving newlines, UTF-8 bytes,
    // C++11 raw strings (`R"`, `LR"`, `uR"`, `UR"`, `u8R"`), C++14 pp-numbers with digit
    // separators (`1'000`), and regular/wide string & char literals (`L'x'`, `u8'x'`, etc.).
    let ub = &unfolded;
    let mut out: Vec<u8> = Vec::with_capacity(ub.len());
    let mut j = 0usize;
    while j < ub.len() {
        if let Some(delim_start) = find_raw_string_prefix_end(ub, j) {
            let mut k = delim_start;
            while k < ub.len()
                && k - delim_start <= 16
                && ub[k] != b'('
                && !ub[k].is_ascii_whitespace()
                && ub[k] != b')'
                && ub[k] != b'\\'
            {
                k += 1;
            }
            if k < ub.len() && ub[k] == b'(' {
                let mut end_marker = Vec::with_capacity((k - delim_start) + 2);
                end_marker.push(b')');
                end_marker.extend_from_slice(&ub[delim_start..k]);
                end_marker.push(b'"');
                let body_start = k + 1;
                let end_pos = find_bytes(&ub[body_start..], &end_marker)
                    .map(|p| body_start + p + end_marker.len())
                    .unwrap_or(ub.len());
                out.extend_from_slice(&ub[j..end_pos]);
                j = end_pos;
                continue;
            }
        }
        // Lex pp-numbers explicitly so C++14 digit separators (`1'000`, `0xFF'AA`) never confuse
        // character literal lexing, while wide/UTF char literals (`L'x'`, `u'x'`, `U'x'`, `u8'x'`)
        // are NEVER misclassified as digit separators!
        let starts_number = (ub[j].is_ascii_digit()
            && (j == 0 || !(ub[j - 1].is_ascii_alphanumeric() || ub[j - 1] == b'_')))
            || (ub[j] == b'.' && j + 1 < ub.len() && ub[j + 1].is_ascii_digit());
        if starts_number {
            out.push(ub[j]);
            j += 1;
            while j < ub.len() {
                let c = ub[j];
                if matches!(c, b'e' | b'E' | b'p' | b'P')
                    && j + 1 < ub.len()
                    && matches!(ub[j + 1], b'+' | b'-')
                {
                    out.push(c);
                    out.push(ub[j + 1]);
                    j += 2;
                    continue;
                }
                if c == b'\'' && j + 1 < ub.len() && ub[j + 1].is_ascii_alphanumeric() {
                    out.push(c);
                    out.push(ub[j + 1]);
                    j += 2;
                    continue;
                }
                if c.is_ascii_alphanumeric() || c == b'_' || c == b'.' {
                    out.push(c);
                    j += 1;
                    continue;
                }
                break;
            }
            continue;
        }
        if ub[j] == b'"' {
            out.push(b'"');
            j += 1;
            while j < ub.len() {
                let c = ub[j];
                out.push(c);
                j += 1;
                if c == b'\\' && j < ub.len() {
                    out.push(ub[j]);
                    j += 1;
                } else if c == b'"' || c == b'\n' {
                    break;
                }
            }
            continue;
        }
        if ub[j] == b'\'' {
            out.push(b'\'');
            j += 1;
            while j < ub.len() {
                let c = ub[j];
                out.push(c);
                j += 1;
                if c == b'\\' && j < ub.len() {
                    out.push(ub[j]);
                    j += 1;
                } else if c == b'\'' || c == b'\n' {
                    break;
                }
            }
            continue;
        }
        if ub[j] == b'/' && j + 1 < ub.len() && ub[j + 1] == b'/' {
            j += 2;
            while j < ub.len() && ub[j] != b'\n' {
                j += 1;
            }
            continue;
        }
        if ub[j] == b'/' && j + 1 < ub.len() && ub[j + 1] == b'*' {
            j += 2;
            out.push(b' ');
            while j + 1 < ub.len() && !(ub[j] == b'*' && ub[j + 1] == b'/') {
                if ub[j] == b'\n' {
                    out.push(b'\n');
                }
                j += 1;
            }
            j = (j + 2).min(ub.len());
            continue;
        }
        out.push(ub[j]);
        j += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}

struct ScannedIncludes {
    quoted: Vec<String>,
    angled: Vec<String>,
}

fn scan_directives_once(cleaned: &str, pinned: bool) -> io::Result<ScannedIncludes> {
    let mut quoted = Vec::new();
    let mut angled = Vec::new();
    for raw_line in cleaned.lines() {
        let trimmed = raw_line.trim_start();
        let Some(rest) = trimmed
            .strip_prefix('#')
            .or_else(|| trimmed.strip_prefix("%:"))
        else {
            continue;
        };
        let rest = rest.trim_start();
        let dir_end = rest
            .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .unwrap_or(rest.len());
        let directive = &rest[..dir_end];
        if matches!(directive, "include_next" | "import" | "embed") {
            return Err(error("door-hash-mismatch"));
        }
        if directive != "include" {
            continue;
        }
        let arg = rest[dir_end..].trim();
        if let Some(after_q) = arg.strip_prefix('"') {
            let Some(end_q) = after_q.find('"') else {
                return Err(error("door-hash-mismatch"));
            };
            let inc = &after_q[..end_q];
            if inc.is_empty()
                || inc.contains('\0')
                || Path::new(inc).is_absolute()
                || inc.starts_with(['/', '\\'])
                || (inc.len() >= 2
                    && inc.as_bytes()[0].is_ascii_alphabetic()
                    && inc.as_bytes()[1] == b':')
            {
                return Err(error("door-hash-mismatch"));
            }
            if !matches!(inc, "pdd_door.h" | "pdd_door.hpp") {
                quoted.push(inc.to_owned());
            }
        } else if let Some(after_lt) = arg.strip_prefix('<') {
            let Some(end_gt) = after_lt.find('>') else {
                return Err(error("door-hash-mismatch"));
            };
            let inc = &after_lt[..end_gt];
            if inc.is_empty()
                || inc.contains('\0')
                || inc.starts_with(['/', '\\'])
                || inc.contains('\\')
                || inc.split('/').any(|seg| seg == "..")
                || (inc.len() >= 2
                    && inc.as_bytes()[0].is_ascii_alphabetic()
                    && inc.as_bytes()[1] == b':')
            {
                return Err(error("door-hash-mismatch"));
            }
            if !matches!(inc, "pdd_door.h" | "pdd_door.hpp") {
                angled.push(inc.to_owned());
            }
        } else if pinned {
            // Macro-computed `#include MACRO` cannot be verified fail-closed when pinned.
            return Err(error("door-hash-mismatch"));
        }
    }
    Ok(ScannedIncludes { quoted, angled })
}

fn scan_includes_fail_closed(content: &str, pinned: bool) -> io::Result<ScannedIncludes> {
    let mut res = scan_directives_once(
        &unfold_and_strip_comments_for_directives(content, false),
        pinned,
    )?;
    if content.contains("??") {
        let tri = scan_directives_once(
            &unfold_and_strip_comments_for_directives(content, true),
            pinned,
        )?;
        for q in tri.quoted {
            if !res.quoted.contains(&q) {
                res.quoted.push(q);
            }
        }
        for a in tri.angled {
            if !res.angled.contains(&a) {
                res.angled.push(a);
            }
        }
    }
    Ok(res)
}

/// Joins `base` and `inc` inside the project root, failing immediately (`None`) whenever a `..`
/// segment would pop above the project root rather than silently discarding `..`.
fn join_rel_contained(base: &Path, inc: &str) -> Option<String> {
    let mut stack: Vec<String> = Vec::new();
    for comp in base.components().chain(Path::new(inc).components()) {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                stack.pop()?;
            }
            Component::Normal(seg) => {
                let s = seg.to_str()?;
                if s.is_empty() || s == "." || s == ".." {
                    return None;
                }
                stack.push(s.to_owned());
            }
            Component::RootDir | Component::Prefix(_) => return None,
        }
    }
    if stack.is_empty() {
        return None;
    }
    let rel = stack.join("/");
    is_safe_rel_path(&rel).then_some(rel)
}

fn resolve_local_include(
    canon_project: &Path,
    from_rel: &str,
    inc: &str,
    include_dirs: &BTreeSet<String>,
) -> Option<String> {
    if inc.contains('\0') || Path::new(inc).is_absolute() || inc.starts_with(['/', '\\']) {
        return None;
    }
    // Fail closed immediately if resolving relative to the including file pops above project root
    // (prevents `#include "../../../../../evil.h"` from matching a decoy `evil.h` at project root!).
    let mut search_bases: Vec<PathBuf> = Vec::new();
    if let Some(parent) = Path::new(from_rel).parent() {
        join_rel_contained(parent, inc)?;
        search_bases.push(parent.to_path_buf());
    }
    search_bases.push(PathBuf::new());
    for dir in include_dirs {
        if dir == "." {
            search_bases.push(PathBuf::new());
        } else {
            search_bases.push(PathBuf::from(dir));
        }
    }
    for base in search_bases {
        let Some(rel) = join_rel_contained(&base, inc) else {
            continue;
        };
        let full = canon_project.join(&rel);
        if let Ok(meta) = fs::symlink_metadata(&full) {
            if meta.file_type().is_symlink() || meta.is_file() {
                return Some(rel);
            }
        }
    }
    None
}

/// Resolves `#include <...>` against `-I` search directories ONLY (never `from_rel.parent()`),
/// matching exact compiler `include_abs` order (`project_stage`, then `include_dirs` in sorted order).
fn resolve_angled_include(
    canon_project: &Path,
    inc: &str,
    include_dirs: &BTreeSet<String>,
) -> Option<String> {
    if inc.contains('\0') || Path::new(inc).is_absolute() || inc.starts_with(['/', '\\']) {
        return None;
    }
    let mut search_bases: Vec<PathBuf> = vec![PathBuf::new()];
    for dir in include_dirs {
        let base = if dir == "." {
            PathBuf::new()
        } else {
            PathBuf::from(dir)
        };
        if !search_bases.contains(&base) {
            search_bases.push(base);
        }
    }
    for base in search_bases {
        let Some(rel) = join_rel_contained(&base, inc) else {
            continue;
        };
        let full = canon_project.join(&rel);
        if let Ok(meta) = fs::symlink_metadata(&full) {
            if meta.file_type().is_symlink() || meta.is_file() {
                return Some(rel);
            }
        }
    }
    None
}

fn discover_companion_project_files(canon_project: &Path) -> io::Result<Vec<String>> {
    fn walk(root: &Path, dir: &Path, out: &mut Vec<String>, depth: usize) -> io::Result<()> {
        if depth > 16 {
            return Ok(());
        }
        let Ok(rd) = fs::read_dir(dir) else {
            return Ok(());
        };
        for entry in rd {
            let entry = entry?;
            let name = entry.file_name();
            let name_str = name.to_string_lossy();
            if matches!(
                name_str.as_ref(),
                ".git"
                    | ".pdd"
                    | "target"
                    | "build"
                    | "node_modules"
                    | "tests"
                    | "test"
                    | "user_stories"
                    | "prompts"
            ) || name_str.starts_with('.')
            {
                continue;
            }
            let path = entry.path();
            let meta = fs::symlink_metadata(&path)?;
            if meta.file_type().is_symlink() {
                continue;
            }
            if meta.is_dir() {
                walk(root, &path, out, depth + 1)?;
            } else if meta.is_file() {
                let rel = normalize_rel(
                    &path
                        .strip_prefix(root)
                        .map_err(|_| error("permission"))?
                        .to_string_lossy(),
                );
                if is_source_rel(&rel) || is_header_rel(&rel) {
                    out.push(rel);
                }
            }
        }
        Ok(())
    }
    let mut out = Vec::new();
    walk(canon_project, canon_project, &mut out, 0)?;
    out.sort();
    Ok(out)
}

fn build_setup_fingerprint(setup: &DoorSetup) -> String {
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

fn c_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for b in s.bytes() {
        match b {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            b'\t' => out.push_str("\\t"),
            0x20..=0x7e => out.push(b as char),
            _ => {
                use std::fmt::Write as _;
                let _ = write!(out, "\\{:03o}", b);
            }
        }
    }
    out.push('"');
    out
}

fn is_valid_cpp_symbol(sym: &str) -> bool {
    if sym.is_empty() || sym.len() > 256 {
        return false;
    }
    for part in sym.split("::") {
        let mut chars = part.chars();
        let Some(first) = chars.next() else {
            return false;
        };
        if !(first.is_ascii_alphabetic() || first == '_') {
            return false;
        }
        if !chars.all(|c| c.is_ascii_alphanumeric() || c == '_') {
            return false;
        }
    }
    true
}

fn parse_error_spec(spec: &str) -> io::Result<(String, String)> {
    let Some((file_raw, sym)) = spec.split_once('#') else {
        return Err(error("door-invalid-setup"));
    };
    if !is_safe_rel_path(file_raw) || !is_valid_cpp_symbol(sym) {
        return Err(error("door-invalid-setup"));
    }
    Ok((normalize_rel(file_raw), sym.to_owned()))
}

// ============================================================================
// C / C++ Lexer, Function Parser & Surgical Source Transformer
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum TokKind {
    Ident,
    Number,
    StringLit,
    CharLit,
    Punct,
}

#[derive(Debug, Clone)]
struct Tok {
    kind: TokKind,
    start: usize,
    end: usize,
    text: String,
}

fn tokenize_cpp(src: &str) -> Vec<Tok> {
    let bytes = src.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;
    let mut out = Vec::new();
    let mut at_line_start = true;

    while i < n {
        let b = bytes[i];
        if b == b'\n' {
            at_line_start = true;
            i += 1;
            continue;
        }
        if b == b' ' || b == b'\t' || b == b'\r' || b == 0x0c {
            i += 1;
            continue;
        }
        // Line comment
        if b == b'/' && i + 1 < n && bytes[i + 1] == b'/' {
            i += 2;
            while i < n && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Block comment
        if b == b'/' && i + 1 < n && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < n && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                if bytes[i] == b'\n' {
                    at_line_start = true;
                }
                i += 1;
            }
            i = (i + 2).min(n);
            continue;
        }
        // Preprocessor directive
        if at_line_start && b == b'#' {
            i += 1;
            while i < n {
                if bytes[i] == b'\\' && i + 1 < n && bytes[i + 1] == b'\n' {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'\\' && i + 2 < n && bytes[i + 1] == b'\r' && bytes[i + 2] == b'\n'
                {
                    i += 3;
                    continue;
                }
                if bytes[i] == b'\n' {
                    break;
                }
                i += 1;
            }
            continue;
        }
        at_line_start = false;

        // C++11 raw string literal R"delim(...)delim"
        if b == b'R' && i + 1 < n && bytes[i + 1] == b'"' {
            let start = i;
            i += 2;
            let delim_start = i;
            while i < n && bytes[i] != b'(' && !bytes[i].is_ascii_whitespace() {
                i += 1;
            }
            if i < n && bytes[i] == b'(' {
                let delim = &src[delim_start..i];
                i += 1;
                let end_marker = format!("){delim}\"");
                if let Some(pos) = src[i..].find(&end_marker) {
                    i += pos + end_marker.len();
                } else {
                    i = n;
                }
                out.push(Tok {
                    kind: TokKind::StringLit,
                    start,
                    end: i,
                    text: src[start..i].to_owned(),
                });
                continue;
            } else {
                i = start;
            }
        }

        // Regular string literal
        if b == b'"' {
            let start = i;
            i += 1;
            while i < n {
                if bytes[i] == b'\\' && i + 1 < n {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            out.push(Tok {
                kind: TokKind::StringLit,
                start,
                end: i,
                text: src[start..i].to_owned(),
            });
            continue;
        }

        // Char literal
        if b == b'\'' {
            let start = i;
            i += 1;
            while i < n {
                if bytes[i] == b'\\' && i + 1 < n {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'\'' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            out.push(Tok {
                kind: TokKind::CharLit,
                start,
                end: i,
                text: src[start..i].to_owned(),
            });
            continue;
        }

        // Identifier
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            i += 1;
            while i < n && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            out.push(Tok {
                kind: TokKind::Ident,
                start,
                end: i,
                text: src[start..i].to_owned(),
            });
            continue;
        }

        // Number
        if b.is_ascii_digit() {
            let start = i;
            i += 1;
            while i < n
                && (bytes[i].is_ascii_alphanumeric()
                    || bytes[i] == b'_'
                    || bytes[i] == b'.'
                    || bytes[i] == b'\'')
            {
                i += 1;
            }
            out.push(Tok {
                kind: TokKind::Number,
                start,
                end: i,
                text: src[start..i].to_owned(),
            });
            continue;
        }

        // Two-char punctuators `::`, `->`, `<<`, `>>`, `<=`, `>=`, `==`, `!=`, `&&`, `||`
        if i + 1 < n {
            let pair = &src[i..i + 2];
            if matches!(
                pair,
                "::" | "->" | "<<" | ">>" | "<=" | ">=" | "==" | "!=" | "&&" | "||"
            ) {
                out.push(Tok {
                    kind: TokKind::Punct,
                    start: i,
                    end: i + 2,
                    text: pair.to_owned(),
                });
                i += 2;
                continue;
            }
        }

        out.push(Tok {
            kind: TokKind::Punct,
            start: i,
            end: i + 1,
            text: src[i..i + 1].to_owned(),
        });
        i += 1;
    }
    out
}

#[derive(Debug, Clone)]
struct ParsedParam {
    raw_type: String,
    name: String,
    default_expr: Option<String>,
}

#[derive(Debug, Clone)]
struct ParsedFn {
    namespaces: Vec<String>,
    return_type: String,
    name: String,
    qualified_name: String,
    params: Vec<ParsedParam>,
    name_start: usize,
    name_end: usize,
    body_open: usize,
    body_close: usize,
    is_static: bool,
    is_extern_c: bool,
}

fn find_matching_delim(toks: &[Tok], open_idx: usize, open: &str, close: &str) -> Option<usize> {
    let mut depth = 0usize;
    for (idx, t) in toks.iter().enumerate().skip(open_idx) {
        if t.kind == TokKind::Punct {
            if t.text == open {
                depth += 1;
            } else if t.text == close {
                depth -= 1;
                if depth == 0 {
                    return Some(idx);
                }
            }
        }
    }
    None
}

fn parse_param_list(src: &str, toks: &[Tok], lparen: usize, rparen: usize) -> Vec<ParsedParam> {
    if lparen + 1 >= rparen {
        return Vec::new();
    }
    let slice = &toks[lparen + 1..rparen];
    if slice.len() == 1 && slice[0].kind == TokKind::Ident && slice[0].text == "void" {
        return Vec::new();
    }
    // Split on top-level commas (respecting `<>`, `()`, `[]`, `{}`).
    let mut groups: Vec<&[Tok]> = Vec::new();
    let mut start = 0usize;
    let mut angle = 0usize;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    for (i, t) in slice.iter().enumerate() {
        if t.kind == TokKind::Punct {
            match t.text.as_str() {
                "<" => angle += 1,
                ">" => angle = angle.saturating_sub(1),
                ">>" => angle = angle.saturating_sub(2),
                "(" => paren += 1,
                ")" => paren = paren.saturating_sub(1),
                "[" => bracket += 1,
                "]" => bracket = bracket.saturating_sub(1),
                "{" => brace += 1,
                "}" => brace = brace.saturating_sub(1),
                "," if angle == 0 && paren == 0 && bracket == 0 && brace == 0 => {
                    groups.push(&slice[start..i]);
                    start = i + 1;
                }
                _ => {}
            }
        }
    }
    if start < slice.len() {
        groups.push(&slice[start..]);
    }

    let mut params = Vec::new();
    for (pidx, grp) in groups.into_iter().enumerate() {
        if grp.is_empty() {
            continue;
        }
        // Split optional `= default_expr` at top level.
        let mut eq_pos = None;
        let mut a = 0usize;
        let mut p = 0usize;
        let mut br = 0usize;
        for (i, t) in grp.iter().enumerate() {
            if t.kind == TokKind::Punct {
                match t.text.as_str() {
                    "<" => a += 1,
                    ">" => a = a.saturating_sub(1),
                    ">>" => a = a.saturating_sub(2),
                    "(" => p += 1,
                    ")" => p = p.saturating_sub(1),
                    "{" => br += 1,
                    "}" => br = br.saturating_sub(1),
                    "=" if a == 0 && p == 0 && br == 0 => {
                        eq_pos = Some(i);
                        break;
                    }
                    _ => {}
                }
            }
        }
        let (decl, default_expr) = match eq_pos {
            Some(eq) => {
                let expr = if eq + 1 < grp.len() {
                    Some(
                        src[grp[eq + 1].start..grp[grp.len() - 1].end]
                            .trim()
                            .to_owned(),
                    )
                } else {
                    None
                };
                (&grp[..eq], expr)
            }
            None => (grp, None),
        };
        if decl.is_empty() {
            continue;
        }
        // Last token is usually the parameter identifier (possibly followed by `[]`).
        let mut end_idx = decl.len();
        while end_idx >= 2 && decl[end_idx - 1].text == "]" && decl[end_idx - 2].text == "[" {
            end_idx -= 2;
        }
        let (raw_type, name) = if end_idx >= 2 && decl[end_idx - 1].kind == TokKind::Ident {
            let name_tok = &decl[end_idx - 1];
            let ty_str = src[decl[0].start..decl[end_idx - 2].end].trim().to_owned();
            (ty_str, name_tok.text.clone())
        } else {
            let ty_str = src[decl[0].start..decl[decl.len() - 1].end]
                .trim()
                .to_owned();
            (ty_str, format!("arg{pidx}"))
        };
        params.push(ParsedParam {
            raw_type,
            name,
            default_expr,
        });
    }
    params
}

fn parse_top_level_functions(src: &str, is_c_file: bool) -> Vec<ParsedFn> {
    let toks = tokenize_cpp(src);
    let mut fns = Vec::new();
    let mut ns_stack: Vec<String> = Vec::new();
    parse_scope_functions(
        src,
        &toks,
        0,
        toks.len(),
        &mut ns_stack,
        is_c_file,
        &mut fns,
    );
    fns
}

fn parse_scope_functions(
    src: &str,
    toks: &[Tok],
    start: usize,
    end: usize,
    ns_stack: &mut Vec<String>,
    in_extern_c: bool,
    out: &mut Vec<ParsedFn>,
) {
    let mut i = start;
    let mut decl_start = start;
    let mut paren_depth = 0usize;

    while i < end {
        let t = &toks[i];
        if t.kind == TokKind::Punct {
            if t.text == "(" {
                paren_depth += 1;
            } else if t.text == ")" {
                paren_depth = paren_depth.saturating_sub(1);
            }
        }
        // Handle `namespace foo::bar { ... }`
        if t.kind == TokKind::Ident && t.text == "namespace" && i == decl_start {
            let mut j = i + 1;
            let mut pushed = 0usize;
            while j < end && toks[j].text != "{" && toks[j].text != ";" && toks[j].text != "=" {
                if toks[j].kind == TokKind::Ident {
                    ns_stack.push(toks[j].text.clone());
                    pushed += 1;
                }
                j += 1;
            }
            if j < end && toks[j].text == "{" {
                if let Some(close) = find_matching_delim(toks, j, "{", "}") {
                    parse_scope_functions(src, toks, j + 1, close, ns_stack, in_extern_c, out);
                    for _ in 0..pushed {
                        ns_stack.pop();
                    }
                    i = close + 1;
                    decl_start = i;
                    continue;
                }
            }
            for _ in 0..pushed {
                ns_stack.pop();
            }
        }

        // Handle `extern "C" { ... }`
        if t.kind == TokKind::Ident
            && t.text == "extern"
            && i == decl_start
            && i + 2 < end
            && toks[i + 1].kind == TokKind::StringLit
            && toks[i + 1].text == "\"C\""
            && toks[i + 2].text == "{"
        {
            if let Some(close) = find_matching_delim(toks, i + 2, "{", "}") {
                parse_scope_functions(src, toks, i + 3, close, ns_stack, true, out);
                i = close + 1;
                decl_start = i;
                continue;
            }
        }

        // Skip class / struct / union / enum definitions at scope level (never inside `(...)`
        // parameter lists like `int handle(enum StockError err) { ... }`!).
        if paren_depth == 0
            && t.kind == TokKind::Ident
            && matches!(t.text.as_str(), "class" | "struct" | "union" | "enum")
        {
            // Only treat as aggregate definition if followed (before `(`, `)`, or `;`) by `{`.
            let mut k = i + 1;
            while k < end && !matches!(toks[k].text.as_str(), "{" | ";" | "(" | ")") {
                k += 1;
            }
            if k < end && toks[k].text == "{" {
                if let Some(close) = find_matching_delim(toks, k, "{", "}") {
                    i = close + 1;
                    while i < end && toks[i].text != ";" {
                        i += 1;
                    }
                    if i < end {
                        i += 1;
                    }
                    decl_start = i;
                    paren_depth = 0;
                    continue;
                }
            }
        }

        // Skip `template <...>` functions (not directly callable from JSON without concrete instantiation).
        if t.kind == TokKind::Ident && t.text == "template" && i == decl_start {
            while i < end && !matches!(toks[i].text.as_str(), "{" | ";") {
                i += 1;
            }
            if i < end && toks[i].text == "{" {
                if let Some(close) = find_matching_delim(toks, i, "{", "}") {
                    i = close + 1;
                } else {
                    i += 1;
                }
            } else if i < end {
                i += 1;
            }
            decl_start = i;
            continue;
        }

        if t.kind == TokKind::Punct && t.text == ";" {
            i += 1;
            decl_start = i;
            continue;
        }

        if t.kind == TokKind::Punct && t.text == "{" {
            if let Some(close) = find_matching_delim(toks, i, "{", "}") {
                // Check if the tokens in `decl_start..i` form a function definition:
                // `<return_type> <name>(<params>) [qualifiers...] {`
                if let Some(parsed) =
                    try_parse_fn_header(src, toks, decl_start, i, close, ns_stack, in_extern_c)
                {
                    out.push(parsed);
                }
                i = close + 1;
                decl_start = i;
                continue;
            }
        }

        i += 1;
    }
}

fn try_parse_fn_header(
    src: &str,
    toks: &[Tok],
    decl_start: usize,
    brace_open: usize,
    brace_close: usize,
    ns_stack: &[String],
    in_extern_c: bool,
) -> Option<ParsedFn> {
    if decl_start >= brace_open {
        return None;
    }
    // Find the last `)` before `{`, allowing trailing qualifiers like `noexcept`, `const`, `override`.
    let mut rparen = None;
    let mut k = brace_open;
    while k > decl_start {
        k -= 1;
        if toks[k].kind == TokKind::Punct && toks[k].text == ")" {
            rparen = Some(k);
            break;
        }
        if toks[k].kind == TokKind::Punct && toks[k].text == "=" {
            return None;
        }
    }
    let rparen = rparen?;
    // Match back to `(`.
    let mut depth = 0usize;
    let mut lparen = None;
    let mut j = rparen + 1;
    while j > decl_start {
        j -= 1;
        if toks[j].kind == TokKind::Punct {
            if toks[j].text == ")" {
                depth += 1;
            } else if toks[j].text == "(" {
                depth -= 1;
                if depth == 0 {
                    lparen = Some(j);
                    break;
                }
            }
        }
    }
    let lparen = lparen?;
    if lparen <= decl_start {
        return None;
    }
    // Check for `extern "C"` prefix on this declaration itself.
    let mut eff_start = decl_start;
    let mut is_extern_c = in_extern_c;
    if eff_start + 1 < lparen
        && toks[eff_start].kind == TokKind::Ident
        && toks[eff_start].text == "extern"
        && toks[eff_start + 1].kind == TokKind::StringLit
        && toks[eff_start + 1].text == "\"C\""
    {
        is_extern_c = true;
        eff_start += 2;
    }
    // Function name is immediately before `(`.
    let name_idx = lparen - 1;
    if toks[name_idx].kind != TokKind::Ident {
        return None;
    }
    let fn_name = toks[name_idx].text.clone();
    if matches!(
        fn_name.as_str(),
        "if" | "for" | "while" | "switch" | "catch" | "return" | "sizeof" | "alignof" | "decltype"
    ) {
        return None;
    }
    // Support qualified out-of-line names like `shop::checkout`.
    let mut qual_start = name_idx;
    let mut explicit_ns = Vec::new();
    while qual_start >= eff_start + 2
        && toks[qual_start - 1].text == "::"
        && toks[qual_start - 2].kind == TokKind::Ident
    {
        explicit_ns.push(toks[qual_start - 2].text.clone());
        qual_start -= 2;
    }
    explicit_ns.reverse();

    if qual_start <= eff_start {
        // Constructor/destructor without return type — skip.
        return None;
    }

    let mut is_static = false;
    let mut ret_tokens = Vec::new();
    for tok in &toks[eff_start..qual_start] {
        if tok.kind == TokKind::Ident && tok.text == "static" {
            is_static = true;
            continue;
        }
        if tok.kind == TokKind::Ident
            && matches!(tok.text.as_str(), "inline" | "extern" | "constexpr")
        {
            continue;
        }
        ret_tokens.push(tok);
    }
    if ret_tokens.is_empty() {
        return None;
    }
    let return_type = src[ret_tokens[0].start..ret_tokens[ret_tokens.len() - 1].end]
        .trim()
        .to_owned();
    if return_type.is_empty() || return_type.contains('=') {
        return None;
    }

    let mut full_ns = ns_stack.to_vec();
    full_ns.extend(explicit_ns);
    let qualified_name = if full_ns.is_empty() {
        fn_name.clone()
    } else {
        format!("{}::{}", full_ns.join("::"), fn_name)
    };
    let params = parse_param_list(src, toks, lparen, rparen);
    Some(ParsedFn {
        namespaces: full_ns,
        return_type,
        name: fn_name,
        qualified_name,
        params,
        name_start: toks[name_idx].start,
        name_end: toks[name_idx].end,
        body_open: toks[brace_open].start,
        body_close: toks[brace_close].end,
        is_static,
        is_extern_c,
    })
}

fn strip_cpp_type_qualifiers(raw: &str) -> String {
    let mut s = raw.trim().to_owned();
    // Strip trailing `&` / `&&`
    while s.ends_with('&') {
        s.pop();
        s = s.trim_end().to_owned();
    }
    // Strip leading `const `
    if let Some(rest) = s.strip_prefix("const ") {
        s = rest.trim().to_owned();
    }
    // Strip trailing ` const`
    if let Some(rest) = s.strip_suffix(" const") {
        s = rest.trim().to_owned();
    }
    s
}

fn is_cpp_optional_type(raw: &str) -> Option<String> {
    let base = strip_cpp_type_qualifiers(raw);
    let inner = base
        .strip_prefix("std::optional<")
        .or_else(|| base.strip_prefix("::std::optional<"))
        .or_else(|| base.strip_prefix("optional<"))?;
    let inner = inner.strip_suffix('>')?.trim();
    if inner.is_empty() {
        None
    } else {
        Some(inner.to_owned())
    }
}

fn is_c_string_type(raw: &str) -> bool {
    let compact: String = raw.chars().filter(|c| !c.is_ascii_whitespace()).collect();
    matches!(compact.as_str(), "constchar*" | "charconst*" | "char*")
}

fn is_c_json_ptr_type(raw: &str) -> bool {
    let compact: String = raw.chars().filter(|c| !c.is_ascii_whitespace()).collect();
    matches!(
        compact.as_str(),
        "pdd_json_t*" | "constpdd_json_t*" | "pdd_json_tconst*"
    )
}

fn is_c_void_type(raw: &str) -> bool {
    raw.trim() == "void"
}

fn is_c_bool_type(raw: &str) -> bool {
    matches!(raw.trim(), "bool" | "_Bool")
}

fn is_c_float_type(raw: &str) -> bool {
    matches!(raw.trim(), "double" | "float")
}

fn is_cpp_json_type(raw: &str) -> bool {
    let base = strip_cpp_type_qualifiers(raw);
    matches!(base.as_str(), "pdd::Json" | "::pdd::Json" | "Json")
}

#[derive(Debug, Clone)]
struct ErrorBinding {
    code: String,
    symbol: String,
}

fn rewrite_clock_calls(src: &str, is_cpp_file: bool) -> (String, bool) {
    let toks = tokenize_cpp(src);
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    let n = toks.len();
    let mut i = 0usize;
    while i < n {
        // Match `std::chrono::system_clock::now(` or `::std::chrono::system_clock::now(`
        if is_cpp_file
            && i + 7 < n
            && toks[i].text == "std"
            && toks[i + 1].text == "::"
            && toks[i + 2].text == "chrono"
            && toks[i + 3].text == "::"
            && toks[i + 4].text == "system_clock"
            && toks[i + 5].text == "::"
            && toks[i + 6].text == "now"
            && toks[i + 7].text == "("
        {
            let start = if i > 0 && toks[i - 1].text == "::" {
                toks[i - 1].start
            } else {
                toks[i].start
            };
            edits.push((start, toks[i + 6].end, "::pdd::system_clock_now".into()));
            i += 7;
            continue;
        }
        // Match `chrono::system_clock::now(`
        if is_cpp_file
            && i + 5 < n
            && toks[i].text == "chrono"
            && toks[i + 1].text == "::"
            && toks[i + 2].text == "system_clock"
            && toks[i + 3].text == "::"
            && toks[i + 4].text == "now"
            && toks[i + 5].text == "("
            && (i == 0 || toks[i - 1].text != "::")
        {
            edits.push((
                toks[i].start,
                toks[i + 4].end,
                "::pdd::system_clock_now".into(),
            ));
            i += 5;
            continue;
        }
        // Match unqualified `system_clock::now(` (e.g. `using namespace std::chrono;`)
        if is_cpp_file
            && i + 3 < n
            && toks[i].text == "system_clock"
            && toks[i + 1].text == "::"
            && toks[i + 2].text == "now"
            && toks[i + 3].text == "("
            && (i == 0 || toks[i - 1].text != "::")
        {
            edits.push((
                toks[i].start,
                toks[i + 2].end,
                "::pdd::system_clock_now".into(),
            ));
            i += 3;
            continue;
        }
        // Match `std::time(` or `std::timespec_get(`
        if is_cpp_file
            && i + 3 < n
            && toks[i].text == "std"
            && toks[i + 1].text == "::"
            && matches!(toks[i + 2].text.as_str(), "time" | "timespec_get")
            && toks[i + 3].text == "("
        {
            let start = if i > 0 && toks[i - 1].text == "::" {
                toks[i - 1].start
            } else {
                toks[i].start
            };
            let rep = if toks[i + 2].text == "time" {
                "::pdd_door_time"
            } else {
                "::pdd_door_timespec_get"
            };
            edits.push((start, toks[i + 2].end, rep.into()));
            i += 3;
            continue;
        }
        // Match global-qualified `::time(`, `::gettimeofday(`, `::clock_gettime(`, `::timespec_get(`
        if is_cpp_file
            && i + 2 < n
            && toks[i].text == "::"
            && (i == 0 || toks[i - 1].kind != TokKind::Ident)
            && toks[i + 1].kind == TokKind::Ident
            && toks[i + 2].text == "("
            && matches!(
                toks[i + 1].text.as_str(),
                "time" | "gettimeofday" | "clock_gettime" | "timespec_get"
            )
        {
            let rep = match toks[i + 1].text.as_str() {
                "time" => Some("::pdd_door_time"),
                "timespec_get" => Some("::pdd_door_timespec_get"),
                #[cfg(unix)]
                "gettimeofday" => Some("::pdd_door_gettimeofday"),
                #[cfg(unix)]
                "clock_gettime" => Some("::pdd_door_clock_gettime"),
                _ => None,
            };
            if let Some(r) = rep {
                edits.push((toks[i].start, toks[i + 1].end, r.to_owned()));
                i += 2;
                continue;
            }
        }
        // Match unqualified C clock functions `time(`, `gettimeofday(`, `clock_gettime(`, `timespec_get(`
        if toks[i].kind == TokKind::Ident
            && i + 1 < n
            && toks[i + 1].text == "("
            && matches!(
                toks[i].text.as_str(),
                "time" | "gettimeofday" | "clock_gettime" | "timespec_get"
            )
        {
            let prev_is_member = i > 0
                && matches!(
                    toks[i - 1].text.as_str(),
                    "." | "->" | "::" | ":" | "struct" | "enum" | "typedef"
                );
            // Also avoid rewriting a function declaration/definition return-type + name.
            let prev_is_type_word = i > 0
                && toks[i - 1].kind == TokKind::Ident
                && !matches!(toks[i - 1].text.as_str(), "return" | "else" | "do" | "case");
            if !prev_is_member && !prev_is_type_word {
                let replacement = match toks[i].text.as_str() {
                    "time" => Some("pdd_door_time"),
                    "timespec_get" => Some("pdd_door_timespec_get"),
                    #[cfg(unix)]
                    "gettimeofday" => Some("pdd_door_gettimeofday"),
                    #[cfg(unix)]
                    "clock_gettime" => Some("pdd_door_clock_gettime"),
                    _ => None,
                };
                if let Some(rep) = replacement {
                    edits.push((toks[i].start, toks[i].end, rep.to_owned()));
                }
            }
        }
        i += 1;
    }
    if edits.is_empty() {
        return (src.to_owned(), false);
    }
    let rewritten = apply_byte_edits(src, &edits);
    (rewritten, true)
}

fn apply_byte_edits(src: &str, edits: &[(usize, usize, String)]) -> String {
    let mut sorted = edits.to_vec();
    sorted.sort_by_key(|(s, e, _)| (*s, *e));
    let mut out = String::with_capacity(src.len() + 256);
    let mut cursor = 0usize;
    for (s, e, rep) in sorted {
        if s < cursor || e > src.len() || s > e {
            continue;
        }
        out.push_str(&src[cursor..s]);
        out.push_str(&rep);
        cursor = e;
    }
    out.push_str(&src[cursor..]);
    out
}

fn neutralize_staged_prompt_headers(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    for line in src.split_inclusive('\n') {
        let trimmed = line.trim_start();
        let is_comment =
            trimmed.starts_with("//") || trimmed.starts_with("/*") || trimmed.starts_with('*');
        if is_comment && (line.contains("Prompt:") || line.contains("Generated from ")) {
            let replaced = line
                .replace("Prompt:", "Staged-Prompt:")
                .replace("Generated from ", "Staged-From: ");
            out.push_str(&replaced);
        } else {
            out.push_str(line);
        }
    }
    out
}

fn inject_includes_safely(src: &str, includes: &[String]) -> String {
    if includes.is_empty() {
        return src.to_owned();
    }
    let mut block = String::new();
    for inc in includes {
        block.push_str(inc);
        block.push('\n');
    }
    // Insert right after any leading comments (including multi-line `/* ... */`),
    // `#define` feature-test macros, `#pragma`, `#ifndef`/`#define` include guards,
    // or `#include` directives so `_POSIX_C_SOURCE`/`_GNU_SOURCE` remain at the top.
    let mut insert_at = 0usize;
    let mut offset = 0usize;
    let mut in_block_comment = false;
    let mut in_macro_continuation = false;
    let mut cond_depth = 0usize;
    for line in src.split_inclusive('\n') {
        let trimmed = line.trim();
        let continues_next = line.trim_end_matches(['\r', '\n']).ends_with('\\');
        if in_macro_continuation {
            offset += line.len();
            in_macro_continuation = continues_next;
            if !in_macro_continuation && cond_depth == 0 {
                insert_at = offset;
            }
            continue;
        }
        if in_block_comment {
            offset += line.len();
            if cond_depth == 0 {
                insert_at = offset;
            }
            if trimmed.contains("*/") {
                in_block_comment = false;
            }
            continue;
        }
        if trimmed.starts_with("/*") {
            offset += line.len();
            if cond_depth == 0 {
                insert_at = offset;
            }
            if !trimmed.contains("*/") {
                in_block_comment = true;
            }
            continue;
        }
        if trimmed.starts_with("#if") {
            cond_depth += 1;
            offset += line.len();
            in_macro_continuation = continues_next;
            continue;
        }
        if trimmed.starts_with("#endif") && cond_depth > 0 {
            cond_depth -= 1;
            offset += line.len();
            in_macro_continuation = continues_next;
            if !in_macro_continuation && cond_depth == 0 {
                insert_at = offset;
            }
            continue;
        }
        if cond_depth > 0
            && (trimmed.is_empty()
                || trimmed.starts_with("//")
                || trimmed.starts_with("#define")
                || trimmed.starts_with("#undef")
                || trimmed.starts_with("#include")
                || trimmed.starts_with("#pragma")
                || trimmed.starts_with("#el"))
        {
            offset += line.len();
            if trimmed.starts_with('#') {
                in_macro_continuation = continues_next;
            }
            continue;
        }
        if cond_depth == 0
            && (trimmed.is_empty()
                || trimmed.starts_with("//")
                || trimmed.starts_with("#pragma")
                || trimmed.starts_with("#define")
                || trimmed.starts_with("#include"))
        {
            offset += line.len();
            if trimmed.starts_with('#') {
                in_macro_continuation = continues_next;
            }
            if !in_macro_continuation {
                insert_at = offset;
            }
            continue;
        }
        break;
    }
    let mut out = String::with_capacity(src.len() + block.len() + 2);
    out.push_str(&src[..insert_at]);
    out.push_str(&block);
    out.push_str(&src[insert_at..]);
    out
}

fn generate_swapped_cpp_body(
    f: &ParsedFn,
    op_name: &str,
    prompt_key: &str,
    module: &DoorModule,
    swap: &Substitution,
    err_bindings: &[ErrorBinding],
) -> io::Result<String> {
    let ret = f.return_type.trim();
    let is_void = is_c_void_type(ret);
    let mut body = String::new();
    body.push_str("{\n");

    if swap.kind == "database" {
        let resource = swap.resource.as_deref().unwrap_or("default");
        if f.params.is_empty() || f.params.len() > 2 {
            return Err(error("door-invalid-setup"));
        }
        let sql_param = &f.params[0].name;
        let params_expr = if f.params.len() == 2 {
            format!("::pdd::to_json({})", f.params[1].name)
        } else {
            "::pdd::Json::array()".to_owned()
        };
        let is_exec = op_name == "execute"
            || op_name.ends_with("_execute")
            || module
                .operations
                .get(op_name)
                .and_then(|v| v.first())
                .is_some_and(|p0| p0 == "statement");
        let call_expr = if is_exec {
            format!(
                "::pdd::sql_execute({}, ::pdd::to_json({}).as_string(), {})",
                c_escape(resource),
                sql_param,
                params_expr
            )
        } else {
            format!(
                "::pdd::sql_local_query({}, ::pdd::to_json({}).as_string(), {})",
                c_escape(resource),
                sql_param,
                params_expr
            )
        };
        body.push_str(&format!("    ::pdd::Json __pdd_res = {call_expr};\n"));
        if !is_void {
            let base_ret = strip_cpp_type_qualifiers(ret);
            body.push_str(&format!(
                "    return ::pdd::from_json<{base_ret}>(__pdd_res);\n"
            ));
        }
        body.push('}');
        return Ok(body);
    }

    if swap.kind == "prompt" {
        let target_prompt = swap.prompt.as_deref().unwrap_or(prompt_key);
        let declared_names = module.operations.get(op_name);
        if let Some(names) = declared_names {
            if !names.is_empty() && names.len() != f.params.len() {
                return Err(error("door-invalid-setup"));
            }
        }
        body.push_str("    ::pdd::Json __pdd_in = ::pdd::Json::object();\n");
        for (idx, param) in f.params.iter().enumerate() {
            let key = declared_names
                .and_then(|v| v.get(idx))
                .map(String::as_str)
                .unwrap_or(param.name.as_str());
            if is_cpp_optional_type(&param.raw_type).is_some() {
                body.push_str(&format!(
                    "    if ({}.has_value()) {{ __pdd_in.set({}, ::pdd::to_json(*{})); }}\n",
                    param.name,
                    c_escape(key),
                    param.name
                ));
            } else {
                body.push_str(&format!(
                    "    __pdd_in.set({}, ::pdd::to_json({}));\n",
                    c_escape(key),
                    param.name
                ));
            }
        }
        body.push_str("    try {\n");
        body.push_str(&format!(
            "        ::pdd::Json __pdd_res = ::pdd::invoke({}, {}, __pdd_in);\n",
            c_escape(target_prompt),
            c_escape(op_name)
        ));
        if !is_void {
            let base_ret = strip_cpp_type_qualifiers(ret);
            body.push_str(&format!(
                "        return ::pdd::from_json<{base_ret}>(__pdd_res);\n"
            ));
        }
        body.push_str("    } catch (const ::pdd::DoorError& __pdd_err) {\n");
        for eb in err_bindings {
            body.push_str(&format!(
                "        if (__pdd_err.declared && __pdd_err.code == {}) {{ ::pdd::detail::throw_typed_error<{}>(__pdd_err.message); }}\n",
                c_escape(&eb.code),
                eb.symbol
            ));
        }
        body.push_str("        throw;\n");
        body.push_str("    }\n");
        body.push('}');
        return Ok(body);
    }

    Err(error("door-invalid-setup"))
}

fn c_param_to_json_expr(param: &ParsedParam) -> String {
    let ty = param.raw_type.trim();
    if is_c_json_ptr_type(ty) {
        format!(
            "({} ? pdd_json_clone({}) : pdd_json_null())",
            param.name, param.name
        )
    } else if is_c_string_type(ty) {
        format!(
            "({} ? pdd_json_string({}) : pdd_json_null())",
            param.name, param.name
        )
    } else if is_c_bool_type(ty) {
        format!("pdd_json_bool((int)({}))", param.name)
    } else if is_c_float_type(ty) {
        format!("pdd_json_double((double)({}))", param.name)
    } else {
        format!("pdd_json_int((int64_t)({}))", param.name)
    }
}

fn generate_swapped_c_body(
    f: &ParsedFn,
    op_name: &str,
    prompt_key: &str,
    module: &DoorModule,
    swap: &Substitution,
    err_bindings: &[ErrorBinding],
) -> io::Result<String> {
    let ret = f.return_type.trim();
    let is_void = is_c_void_type(ret);
    let mut body = String::new();
    body.push_str("{\n");

    if swap.kind == "database" {
        let resource = swap.resource.as_deref().unwrap_or("default");
        if f.params.is_empty() || f.params.len() > 2 {
            return Err(error("door-invalid-setup"));
        }
        let sql_param = &f.params[0].name;
        if f.params.len() == 2 {
            let p_expr = c_param_to_json_expr(&f.params[1]);
            body.push_str(&format!("    pdd_json_t* __pdd_params = {p_expr};\n"));
        } else {
            body.push_str("    pdd_json_t* __pdd_params = pdd_json_array();\n");
        }
        let is_exec = op_name == "execute"
            || op_name.ends_with("_execute")
            || module
                .operations
                .get(op_name)
                .and_then(|v| v.first())
                .is_some_and(|p0| p0 == "statement");
        if is_exec {
            body.push_str(&format!(
                "    pdd_json_t* __pdd_res = pdd_door_sql_execute({}, {}, __pdd_params);\n",
                c_escape(resource),
                sql_param
            ));
        } else {
            body.push_str(&format!(
                "    pdd_json_t* __pdd_res = pdd_door_sql_local_query({}, {}, __pdd_params);\n",
                c_escape(resource),
                sql_param
            ));
        }
        body.push_str("    pdd_json_free(__pdd_params);\n");
        body.push_str(&c_return_from_json_snippet(ret, is_void, err_bindings));
        body.push('}');
        return Ok(body);
    }

    if swap.kind == "prompt" {
        let target_prompt = swap.prompt.as_deref().unwrap_or(prompt_key);
        let declared_names = module.operations.get(op_name);
        if let Some(names) = declared_names {
            if !names.is_empty() && names.len() != f.params.len() {
                return Err(error("door-invalid-setup"));
            }
        }
        body.push_str("    pdd_json_t* __pdd_in = pdd_json_object();\n");
        for (idx, param) in f.params.iter().enumerate() {
            let key = declared_names
                .and_then(|v| v.get(idx))
                .map(String::as_str)
                .unwrap_or(param.name.as_str());
            let expr = c_param_to_json_expr(param);
            body.push_str(&format!(
                "    pdd_json_object_set(__pdd_in, {}, {});\n",
                c_escape(key),
                expr
            ));
        }
        body.push_str(&format!(
            "    pdd_json_t* __pdd_res = pdd_door_invoke({}, {}, __pdd_in);\n",
            c_escape(target_prompt),
            c_escape(op_name)
        ));
        body.push_str("    pdd_json_free(__pdd_in);\n");
        body.push_str(&c_return_from_json_snippet(ret, is_void, err_bindings));
        body.push('}');
        return Ok(body);
    }

    Err(error("door-invalid-setup"))
}

fn c_type_is_const_ptr(raw: &str) -> bool {
    let compact: String = raw.chars().filter(|c| !c.is_ascii_whitespace()).collect();
    compact.contains("const")
}

fn c_return_from_json_snippet(ret: &str, is_void: bool, err_bindings: &[ErrorBinding]) -> String {
    let mut s = String::new();
    s.push_str("    if (pdd_door_has_error()) {\n");
    s.push_str("        if (__pdd_res) pdd_json_free(__pdd_res);\n");
    if !err_bindings.is_empty() {
        s.push_str("        const char* __pdd_ec = pdd_door_last_error_code();\n");
        for eb in err_bindings {
            s.push_str(&format!(
                "        if (pdd_door_last_error_declared() && __pdd_ec && strcmp(__pdd_ec, {}) == 0) {{ pdd_door_set_last_error_id((int)({}));",
                c_escape(&eb.code),
                eb.symbol
            ));
            if !is_void
                && !is_c_json_ptr_type(ret)
                && !is_c_string_type(ret)
                && !is_c_float_type(ret)
            {
                s.push_str(&format!(" return ({ret})({});", eb.symbol));
            }
            s.push_str(" }\n");
        }
    }
    if is_void {
        s.push_str("        return;\n");
    } else if is_c_json_ptr_type(ret) || is_c_string_type(ret) {
        s.push_str("        return NULL;\n");
    } else {
        s.push_str(&format!("        return ({ret})0;\n"));
    }
    s.push_str("    }\n");
    if is_void {
        s.push_str("    if (__pdd_res) pdd_json_free(__pdd_res);\n");
        s.push_str("    return;\n");
    } else if is_c_json_ptr_type(ret) {
        s.push_str("    return __pdd_res ? __pdd_res : pdd_json_null();\n");
    } else if is_c_string_type(ret) {
        s.push_str("    if (!__pdd_res || pdd_json_is_null(__pdd_res)) { if (__pdd_res) pdd_json_free(__pdd_res); return NULL; }\n");
        s.push_str("    const char* __pdd_s = pdd_json_as_string(__pdd_res);\n");
        s.push_str("    size_t __pdd_slen = pdd_json_as_string_len(__pdd_res);\n");
        if c_type_is_const_ptr(ret) {
            s.push_str("    const char* __pdd_out = __pdd_s ? pdd_door_arena_strdup(__pdd_s, __pdd_slen) : NULL;\n");
        } else {
            s.push_str("    char* __pdd_out = __pdd_s ? pdd_door_heap_strdup(__pdd_s, __pdd_slen) : NULL;\n");
        }
        s.push_str("    pdd_json_free(__pdd_res);\n");
        s.push_str("    return __pdd_out;\n");
    } else if is_c_bool_type(ret) {
        s.push_str("    int __pdd_b = pdd_json_as_bool(__pdd_res, 0);\n");
        s.push_str("    if (__pdd_res) pdd_json_free(__pdd_res);\n");
        s.push_str(&format!("    return ({ret})(__pdd_b != 0);\n"));
    } else if is_c_float_type(ret) {
        s.push_str("    double __pdd_d = pdd_json_as_double(__pdd_res, 0.0);\n");
        s.push_str("    if (__pdd_res) pdd_json_free(__pdd_res);\n");
        s.push_str(&format!("    return ({ret})__pdd_d;\n"));
    } else {
        s.push_str("    int64_t __pdd_i = pdd_json_as_int(__pdd_res, 0);\n");
        s.push_str("    if (__pdd_res) pdd_json_free(__pdd_res);\n");
        s.push_str(&format!("    return ({ret})__pdd_i;\n"));
    }
    s
}

#[derive(Debug, Clone)]
struct DispatchTarget {
    prompt: String,
    op: String,
    is_c_file: bool,
    func: ParsedFn,
    param_names: Vec<String>,
    errors: Vec<ErrorBinding>,
}

fn find_matching_fn<'a>(fns: &'a [ParsedFn], op_name: &str) -> Option<&'a ParsedFn> {
    if let Some(exact) = fns.iter().find(|f| f.qualified_name == op_name) {
        return Some(exact);
    }
    let matches: Vec<&ParsedFn> = fns
        .iter()
        .filter(|f| f.name == op_name && !f.is_static)
        .collect();
    if matches.len() == 1 {
        return Some(matches[0]);
    }
    matches.into_iter().next()
}

fn format_forward_decl(f: &ParsedFn, in_cpp_harness: bool) -> String {
    let param_str = if f.params.is_empty() {
        if in_cpp_harness {
            String::new()
        } else {
            "void".to_owned()
        }
    } else {
        f.params
            .iter()
            .map(|p| format!("{} {}", p.raw_type, p.name))
            .collect::<Vec<_>>()
            .join(", ")
    };
    if in_cpp_harness {
        if f.is_extern_c && f.namespaces.is_empty() {
            format!(
                "extern \"C\" {} {}({});\n",
                f.return_type, f.name, param_str
            )
        } else if f.namespaces.is_empty() {
            format!("{} {}({});\n", f.return_type, f.name, param_str)
        } else {
            let mut open = String::new();
            let mut close = String::new();
            for ns in &f.namespaces {
                open.push_str(&format!("namespace {ns} {{ "));
                close.push_str(" }");
            }
            format!(
                "{open}{} {}({});{close}\n",
                f.return_type, f.name, param_str
            )
        }
    } else {
        format!("extern {} {}({});\n", f.return_type, f.name, param_str)
    }
}

struct HarnessSpec<'a> {
    canon_project: &'a Path,
    setup_fingerprint: &'a str,
    pinned: bool,
    pinned_hashes: &'a BTreeMap<String, String>,
    targets: &'a [DispatchTarget],
    single_file_fallback: Option<&'a DispatchTarget>,
    all_error_headers: &'a BTreeSet<String>,
    all_c_error_bindings: &'a [(String, String, String)],
}

fn generate_cpp_main_harness(spec: &HarnessSpec<'_>) -> String {
    let mut s = String::new();
    s.push_str("#include \"pdd_door.hpp\"\n");
    s.push_str("#include <cstring>\n");
    s.push_str("#include <memory>\n");
    s.push_str("#include <stdexcept>\n");
    s.push_str("#include <string>\n");
    s.push_str("#include <vector>\n");
    for hdr in spec.all_error_headers {
        s.push_str(&format!("#include {}\n", c_escape(hdr)));
    }
    s.push('\n');

    // Emit forward declarations for all target functions (deduplicated by qualified name + linkage).
    let mut seen_decls = BTreeSet::new();
    for t in spec.targets.iter().chain(spec.single_file_fallback) {
        let key = format!("{}:{}", t.is_c_file, t.func.qualified_name);
        if seen_decls.insert(key) {
            s.push_str(&format_forward_decl(&t.func, true));
        }
    }
    s.push('\n');

    // Emit build metadata consumed by pdd_door_runtime.c
    s.push_str("extern \"C\" {\n");
    s.push_str(&format!(
        "const char* const pdd_build_project_root = {};\n",
        c_escape(&spec.canon_project.to_string_lossy())
    ));
    s.push_str(&format!(
        "const char* const pdd_build_setup_fingerprint = {};\n",
        c_escape(spec.setup_fingerprint)
    ));
    s.push_str(&format!(
        "const int pdd_build_pinned = {};\n",
        if spec.pinned { 1 } else { 0 }
    ));
    s.push_str("const pdd_pinned_file_t pdd_build_file_hashes[] = {\n");
    for (rel, hex_digest) in spec.pinned_hashes {
        s.push_str(&format!(
            "    {{ {}, {} }},\n",
            c_escape(rel),
            c_escape(hex_digest)
        ));
    }
    s.push_str("    { NULL, NULL }\n};\n");
    s.push_str(&format!(
        "const size_t pdd_build_file_hashes_count = {};\n",
        spec.pinned_hashes.len()
    ));

    // Register C-style integer error IDs for mixed C+C++ repos if any.
    s.push_str("const pdd_module_error_id_t pdd_build_module_error_ids[] = {\n");
    for (prompt, code, sym) in spec.all_c_error_bindings {
        s.push_str(&format!(
            "    {{ {}, {}, (int)({}) }},\n",
            c_escape(prompt),
            c_escape(code),
            sym
        ));
    }
    s.push_str("    { NULL, NULL, 0 }\n};\n");
    s.push_str(&format!(
        "const size_t pdd_build_module_error_ids_count = {};\n\n",
        spec.all_c_error_bindings.len()
    ));

    // Dispatch entrypoint called by C runtime inside signal guard.
    s.push_str(
        "pdd_json_t* pdd_door_dispatch(const char* prompt, const char* op, const pdd_json_t* input) {\n",
    );
    s.push_str("    std::string __pdd_prompt = prompt ? prompt : \"\";\n");
    s.push_str("    std::string __pdd_op = op ? op : \"\";\n");
    s.push_str("    ::pdd::Json __pdd_input = input ? ::pdd::Json::from_borrowed(input) : ::pdd::Json::null();\n");
    s.push_str("    try {\n");
    for t in spec.targets {
        s.push_str(&format!(
            "        if (__pdd_prompt == {} && __pdd_op == {}) {{\n",
            c_escape(&t.prompt),
            c_escape(&t.op)
        ));
        s.push_str(&emit_cpp_dispatch_invocation(t));
        s.push_str("        }\n");
    }
    if let Some(fb) = spec.single_file_fallback {
        s.push_str(&format!(
            "        if (__pdd_op == {}) {{\n",
            c_escape(&fb.op)
        ));
        s.push_str(&emit_cpp_dispatch_invocation(fb));
        s.push_str("        }\n");
    }
    s.push_str("        ::pdd_door_set_undeclared_error();\n");
    s.push_str("        return NULL;\n");
    s.push_str("    } catch (const ::pdd::DoorError& __pdd_e) {\n");
    s.push_str("        if (__pdd_e.declared) {\n");
    s.push_str("            ::pdd_door_set_error_details(__pdd_e.code.c_str(), __pdd_e.message.empty() ? NULL : __pdd_e.message.c_str(), __pdd_e.details.is_null() ? NULL : __pdd_e.details.raw());\n");
    s.push_str("        } else {\n");
    s.push_str("            ::pdd_door_set_undeclared_error();\n");
    s.push_str("        }\n");
    s.push_str("        return NULL;\n");
    s.push_str("    } catch (...) {\n");
    s.push_str("        ::pdd_door_set_undeclared_error();\n");
    s.push_str("        return NULL;\n");
    s.push_str("    }\n");
    s.push_str("}\n");
    s.push_str("} // extern \"C\"\n\n");
    s.push_str("int main(void) {\n");
    s.push_str("    pdd_door_isolate_stdio();\n");
    s.push_str("    return pdd_door_serve();\n");
    s.push_str("}\n");
    s
}

fn emit_cpp_dispatch_invocation(t: &DispatchTarget) -> String {
    let mut s = String::new();
    s.push_str("            try {\n");
    let mut arg_names = Vec::new();
    let mut owned_c_json_args = Vec::new();
    for (idx, param) in t.func.params.iter().enumerate() {
        let key = t
            .param_names
            .get(idx)
            .map(String::as_str)
            .unwrap_or(param.name.as_str());
        let arg_var = format!("__pdd_arg_{idx}");
        let raw_extract = if t.func.params.len() == 1 && t.param_names.is_empty() {
            format!(
                "(__pdd_input.is_object() && __pdd_input.contains({}) ? __pdd_input.at({}) : __pdd_input)",
                c_escape(key),
                c_escape(key)
            )
        } else {
            format!(
                "(__pdd_input.is_object() ? __pdd_input.get_or_null({}) : (__pdd_input.is_array() ? __pdd_input.at_index({}) : ::pdd::Json::null()))",
                c_escape(key),
                idx
            )
        };
        let has_key_expr = if t.func.params.len() == 1 && t.param_names.is_empty() {
            "true".to_owned()
        } else {
            format!(
                "(__pdd_input.is_object() ? __pdd_input.contains({}) : (__pdd_input.is_array() && __pdd_input.size() > {}))",
                c_escape(key),
                idx
            )
        };

        if t.is_c_file {
            if is_c_json_ptr_type(&param.raw_type) {
                s.push_str(&format!(
                    "                ::pdd::Json {arg_var}_val = {raw_extract};\n"
                ));
                if c_type_is_const_ptr(&param.raw_type) {
                    s.push_str(&format!(
                        "                const pdd_json_t* {arg_var} = ({has_key_expr}) ? {arg_var}_val.raw() : NULL;\n"
                    ));
                } else {
                    s.push_str(&format!(
                        "                std::unique_ptr<pdd_json_t, decltype(&pdd_json_free)> {arg_var}_own(({has_key_expr}) ? pdd_json_clone({arg_var}_val.raw()) : NULL, &pdd_json_free);\n"
                    ));
                    s.push_str(&format!(
                        "                pdd_json_t* {arg_var} = {arg_var}_own.get();\n"
                    ));
                    owned_c_json_args.push(format!("{arg_var}_own"));
                }
            } else if is_c_string_type(&param.raw_type) {
                s.push_str(&format!(
                    "                ::pdd::Json {arg_var}_val = {raw_extract};\n"
                ));
                s.push_str(&format!(
                    "                std::string {arg_var}_str = ({has_key_expr} && !{arg_var}_val.is_null()) ? {arg_var}_val.as_string_strict() : std::string();\n"
                ));
                if c_type_is_const_ptr(&param.raw_type) {
                    s.push_str(&format!(
                        "                const char* {arg_var} = ({has_key_expr} && !{arg_var}_val.is_null()) ? {arg_var}_str.c_str() : NULL;\n"
                    ));
                } else {
                    s.push_str(&format!(
                        "                std::vector<char> {arg_var}_buf({arg_var}_str.begin(), {arg_var}_str.end()); {arg_var}_buf.push_back('\\0');\n"
                    ));
                    s.push_str(&format!(
                        "                char* {arg_var} = ({has_key_expr} && !{arg_var}_val.is_null()) ? {arg_var}_buf.data() : NULL;\n"
                    ));
                }
            } else {
                let base_ty = strip_cpp_type_qualifiers(&param.raw_type);
                s.push_str(&format!(
                    "                if (!({has_key_expr})) {{ ::pdd_door_set_undeclared_error(); return NULL; }}\n"
                ));
                s.push_str(&format!(
                    "                {base_ty} {arg_var} = ::pdd::from_json<{base_ty}>({raw_extract});\n"
                ));
            }
        } else if let Some(inner_ty) = is_cpp_optional_type(&param.raw_type) {
            s.push_str(&format!(
                "                ::pdd::Json {arg_var}_val = {raw_extract};\n"
            ));
            s.push_str(&format!(
                "                std::optional<{inner_ty}> {arg_var} = ({has_key_expr} && !{arg_var}_val.is_null()) ? std::optional<{inner_ty}>(::pdd::from_json<{inner_ty}>({arg_var}_val)) : std::nullopt;\n"
            ));
        } else {
            let base_ty = strip_cpp_type_qualifiers(&param.raw_type);
            if let Some(def_expr) = &param.default_expr {
                s.push_str(&format!(
                    "                ::pdd::Json {arg_var}_val = {raw_extract};\n"
                ));
                if is_c_string_type(&base_ty) {
                    s.push_str(&format!(
                        "                std::string {arg_var}_str = ({has_key_expr} && !{arg_var}_val.is_null()) ? {arg_var}_val.as_string_strict() : std::string();\n"
                    ));
                    if c_type_is_const_ptr(&param.raw_type) {
                        s.push_str(&format!(
                            "                const char* {arg_var} = ({has_key_expr} && !{arg_var}_val.is_null()) ? {arg_var}_str.c_str() : ({def_expr});\n"
                        ));
                    } else {
                        s.push_str(&format!(
                            "                std::vector<char> {arg_var}_buf({arg_var}_str.begin(), {arg_var}_str.end()); {arg_var}_buf.push_back('\\0');\n"
                        ));
                        s.push_str(&format!(
                            "                char* {arg_var} = ({has_key_expr} && !{arg_var}_val.is_null()) ? {arg_var}_buf.data() : ({def_expr});\n"
                        ));
                    }
                } else {
                    s.push_str(&format!(
                        "                {base_ty} {arg_var} = ({has_key_expr} && !{arg_var}_val.is_null()) ? ::pdd::from_json<{base_ty}>({arg_var}_val) : ({base_ty})({def_expr});\n"
                    ));
                }
            } else if is_c_string_type(&base_ty) {
                s.push_str(&format!(
                    "                ::pdd::Json {arg_var}_val = {raw_extract};\n"
                ));
                s.push_str(&format!(
                    "                std::string {arg_var}_str = ({has_key_expr} && !{arg_var}_val.is_null()) ? {arg_var}_val.as_string_strict() : std::string();\n"
                ));
                if c_type_is_const_ptr(&param.raw_type) {
                    s.push_str(&format!(
                        "                const char* {arg_var} = ({has_key_expr} && !{arg_var}_val.is_null()) ? {arg_var}_str.c_str() : NULL;\n"
                    ));
                } else {
                    s.push_str(&format!(
                        "                std::vector<char> {arg_var}_buf({arg_var}_str.begin(), {arg_var}_str.end()); {arg_var}_buf.push_back('\\0');\n"
                    ));
                    s.push_str(&format!(
                        "                char* {arg_var} = ({has_key_expr} && !{arg_var}_val.is_null()) ? {arg_var}_buf.data() : NULL;\n"
                    ));
                }
            } else if is_cpp_json_type(&base_ty) {
                s.push_str(&format!(
                    "                ::pdd::Json {arg_var} = {raw_extract};\n"
                ));
            } else {
                s.push_str(&format!(
                    "                if (!({has_key_expr})) {{ ::pdd_door_set_undeclared_error(); return NULL; }}\n"
                ));
                s.push_str(&format!(
                    "                {base_ty} {arg_var} = ::pdd::from_json<{base_ty}>({raw_extract});\n"
                ));
            }
        }
        arg_names.push(arg_var);
    }

    let call_target = if t.func.namespaces.is_empty() {
        format!("::{}", t.func.name)
    } else {
        format!("::{}", t.func.qualified_name)
    };
    let ret = t.func.return_type.trim();
    if is_c_void_type(ret) {
        s.push_str(&format!(
            "                {call_target}({});\n",
            arg_names.join(", ")
        ));
        s.push_str("                if (pdd_door_has_error()) return NULL;\n");
        s.push_str("                return pdd_json_null();\n");
    } else if t.is_c_file && is_c_json_ptr_type(ret) {
        if c_type_is_const_ptr(ret) {
            s.push_str(&format!(
                "                const pdd_json_t* __pdd_ret = {call_target}({});\n",
                arg_names.join(", ")
            ));
            s.push_str("                if (pdd_door_has_error()) return NULL;\n");
            s.push_str(
                "                return __pdd_ret ? pdd_json_clone(__pdd_ret) : pdd_json_null();\n",
            );
        } else {
            s.push_str(&format!(
                "                pdd_json_t* __pdd_ret = {call_target}({});\n",
                arg_names.join(", ")
            ));
            for own in &owned_c_json_args {
                s.push_str(&format!(
                    "                if (__pdd_ret && __pdd_ret == {own}.get()) {{ {own}.release(); }}\n"
                ));
            }
            s.push_str("                if (pdd_door_has_error()) { if (__pdd_ret) pdd_json_free(__pdd_ret); return NULL; }\n");
            s.push_str("                return __pdd_ret ? __pdd_ret : pdd_json_null();\n");
        }
    } else {
        s.push_str(&format!(
            "                auto __pdd_ret = {call_target}({});\n",
            arg_names.join(", ")
        ));
        s.push_str("                if (pdd_door_has_error()) return NULL;\n");
        if t.is_c_file {
            for eb in &t.errors {
                if !is_c_string_type(ret) && !is_c_float_type(ret) && !is_c_bool_type(ret) {
                    s.push_str(&format!(
                        "                if ((int)__pdd_ret == (int)({})) {{ pdd_door_set_error_with_id({}, (int)({}), NULL); return NULL; }}\n",
                        eb.symbol,
                        c_escape(&eb.code),
                        eb.symbol
                    ));
                }
            }
        }
        s.push_str("                return ::pdd::to_json(__pdd_ret).into_raw();\n");
    }

    // Catch declared C++ exception classes for this module!
    if !t.is_c_file {
        for eb in &t.errors {
            s.push_str(&format!(
                "            }} catch (const {}& __pdd_ex) {{\n",
                eb.symbol
            ));
            s.push_str("                std::string __pdd_msg = ::pdd::detail::extract_error_message(__pdd_ex);\n");
            s.push_str(&format!(
                "                ::pdd_door_set_error({}, __pdd_msg.empty() ? NULL : __pdd_msg.c_str());\n",
                c_escape(&eb.code)
            ));
            s.push_str("                return NULL;\n");
        }
    }
    s.push_str("            } catch (const ::pdd::DoorError&) {\n");
    s.push_str("                throw;\n");
    s.push_str("            } catch (...) {\n");
    s.push_str("                ::pdd_door_set_undeclared_error();\n");
    s.push_str("                return NULL;\n");
    s.push_str("            }\n");
    s
}

fn generate_c_main_harness(spec: &HarnessSpec<'_>) -> String {
    let mut s = String::new();
    s.push_str("#include \"pdd_door.h\"\n");
    s.push_str("#include <stdbool.h>\n");
    s.push_str("#include <stddef.h>\n");
    s.push_str("#include <stdint.h>\n");
    s.push_str("#include <stdlib.h>\n");
    s.push_str("#include <string.h>\n");
    for hdr in spec.all_error_headers {
        s.push_str(&format!("#include {}\n", c_escape(hdr)));
    }
    s.push('\n');

    let mut seen_decls = BTreeSet::new();
    for t in spec.targets.iter().chain(spec.single_file_fallback) {
        if seen_decls.insert(t.func.name.clone()) {
            s.push_str(&format_forward_decl(&t.func, false));
        }
    }
    s.push('\n');

    s.push_str(&format!(
        "const char* const pdd_build_project_root = {};\n",
        c_escape(&spec.canon_project.to_string_lossy())
    ));
    s.push_str(&format!(
        "const char* const pdd_build_setup_fingerprint = {};\n",
        c_escape(spec.setup_fingerprint)
    ));
    s.push_str(&format!(
        "const int pdd_build_pinned = {};\n",
        if spec.pinned { 1 } else { 0 }
    ));
    s.push_str("const pdd_pinned_file_t pdd_build_file_hashes[] = {\n");
    for (rel, hex_digest) in spec.pinned_hashes {
        s.push_str(&format!(
            "    {{ {}, {} }},\n",
            c_escape(rel),
            c_escape(hex_digest)
        ));
    }
    s.push_str("    { NULL, NULL }\n};\n");
    s.push_str(&format!(
        "const size_t pdd_build_file_hashes_count = {};\n",
        spec.pinned_hashes.len()
    ));

    s.push_str("const pdd_module_error_id_t pdd_build_module_error_ids[] = {\n");
    for (prompt, code, sym) in spec.all_c_error_bindings {
        s.push_str(&format!(
            "    {{ {}, {}, (int)({}) }},\n",
            c_escape(prompt),
            c_escape(code),
            sym
        ));
    }
    s.push_str("    { NULL, NULL, 0 }\n};\n");
    s.push_str(&format!(
        "const size_t pdd_build_module_error_ids_count = {};\n\n",
        spec.all_c_error_bindings.len()
    ));

    s.push_str(
        "pdd_json_t* pdd_door_dispatch(const char* prompt, const char* op, const pdd_json_t* input) {\n",
    );
    s.push_str("    if (!prompt || !op) { pdd_door_set_undeclared_error(); return NULL; }\n");
    for t in spec.targets {
        s.push_str(&format!(
            "    if (strcmp(prompt, {}) == 0 && strcmp(op, {}) == 0) {{\n",
            c_escape(&t.prompt),
            c_escape(&t.op)
        ));
        s.push_str(&emit_c_dispatch_invocation(t));
        s.push_str("    }\n");
    }
    if let Some(fb) = spec.single_file_fallback {
        s.push_str(&format!(
            "    if (strcmp(op, {}) == 0) {{\n",
            c_escape(&fb.op)
        ));
        s.push_str(&emit_c_dispatch_invocation(fb));
        s.push_str("    }\n");
    }
    s.push_str("    pdd_door_set_undeclared_error();\n");
    s.push_str("    return NULL;\n");
    s.push_str("}\n\n");
    s.push_str("int main(void) {\n");
    s.push_str("    pdd_door_isolate_stdio();\n");
    s.push_str("    return pdd_door_serve();\n");
    s.push_str("}\n");
    s
}

fn emit_c_dispatch_invocation(t: &DispatchTarget) -> String {
    let mut s = String::new();
    let mut arg_names = Vec::new();
    let mut cleanup_json: Vec<String> = Vec::new();
    let mut cleanup_str: Vec<String> = Vec::new();
    let emit_cleanup = |s: &mut String, ret_var: Option<&str>, cj: &[String], cs: &[String]| {
        for v in cj {
            if let Some(rv) = ret_var {
                s.push_str(&format!(
                    "        if ({v} && {v} != {rv}) pdd_json_free({v});\n"
                ));
            } else {
                s.push_str(&format!("        if ({v}) pdd_json_free({v});\n"));
            }
        }
        for v in cs {
            s.push_str(&format!("        if ({v}) free({v});\n"));
        }
    };
    for (idx, param) in t.func.params.iter().enumerate() {
        let key = t
            .param_names
            .get(idx)
            .map(String::as_str)
            .unwrap_or(param.name.as_str());
        let v_var = format!("__pdd_v_{idx}");
        let arg_var = format!("__pdd_a_{idx}");
        if t.func.params.len() == 1 && t.param_names.is_empty() {
            s.push_str(&format!(
                "        const pdd_json_t* {v_var} = (pdd_json_type(input) == PDD_JSON_OBJECT && pdd_json_object_has(input, {})) ? pdd_json_object_get(input, {}) : input;\n",
                c_escape(key),
                c_escape(key)
            ));
        } else {
            s.push_str(&format!(
                "        const pdd_json_t* {v_var} = (pdd_json_type(input) == PDD_JSON_OBJECT) ? pdd_json_object_get(input, {}) : ((pdd_json_type(input) == PDD_JSON_ARRAY) ? pdd_json_array_get(input, {}) : NULL);\n",
                c_escape(key),
                idx
            ));
        }
        let ty = param.raw_type.trim();
        if is_c_json_ptr_type(ty) {
            if c_type_is_const_ptr(ty) {
                s.push_str(&format!("        const pdd_json_t* {arg_var} = {v_var};\n"));
            } else {
                s.push_str(&format!(
                    "        pdd_json_t* {arg_var} = {v_var} ? pdd_json_clone({v_var}) : NULL;\n"
                ));
                cleanup_json.push(arg_var.clone());
            }
        } else if is_c_string_type(ty) {
            s.push_str(&format!(
                "        if ({v_var} && pdd_json_type({v_var}) != PDD_JSON_NULL && pdd_json_type({v_var}) != PDD_JSON_STRING) {{\n"
            ));
            emit_cleanup(&mut s, None, &cleanup_json, &cleanup_str);
            s.push_str("            pdd_door_set_undeclared_error(); return NULL;\n        }\n");
            if c_type_is_const_ptr(ty) {
                s.push_str(&format!(
                    "        const char* {arg_var} = ({v_var} && pdd_json_type({v_var}) == PDD_JSON_STRING) ? pdd_json_as_string({v_var}) : NULL;\n"
                ));
            } else {
                s.push_str(&format!(
                    "        char* {arg_var} = ({v_var} && pdd_json_type({v_var}) == PDD_JSON_STRING) ? pdd_door_heap_strdup(pdd_json_as_string({v_var}), pdd_json_as_string_len({v_var})) : NULL;\n"
                ));
                cleanup_str.push(arg_var.clone());
            }
        } else if is_c_bool_type(ty) {
            s.push_str(&format!(
                "        if (!{v_var} || pdd_json_type({v_var}) != PDD_JSON_BOOL) {{\n"
            ));
            emit_cleanup(&mut s, None, &cleanup_json, &cleanup_str);
            s.push_str("            pdd_door_set_undeclared_error(); return NULL;\n        }\n");
            s.push_str(&format!(
                "        {ty} {arg_var} = ({ty})(pdd_json_as_bool({v_var}, 0) != 0);\n"
            ));
        } else if is_c_float_type(ty) {
            s.push_str(&format!(
                "        if (!{v_var} || (pdd_json_type({v_var}) != PDD_JSON_DOUBLE && pdd_json_type({v_var}) != PDD_JSON_INT)) {{\n"
            ));
            emit_cleanup(&mut s, None, &cleanup_json, &cleanup_str);
            s.push_str("            pdd_door_set_undeclared_error(); return NULL;\n        }\n");
            s.push_str(&format!(
                "        {ty} {arg_var} = ({ty})pdd_json_as_double({v_var}, 0.0);\n"
            ));
        } else {
            s.push_str(&format!(
                "        if (!{v_var} || pdd_json_type({v_var}) != PDD_JSON_INT) {{\n"
            ));
            emit_cleanup(&mut s, None, &cleanup_json, &cleanup_str);
            s.push_str("            pdd_door_set_undeclared_error(); return NULL;\n        }\n");
            s.push_str(&format!(
                "        {ty} {arg_var} = ({ty})pdd_json_as_int({v_var}, 0);\n"
            ));
        }
        arg_names.push(arg_var);
    }

    let ret = t.func.return_type.trim();
    if is_c_void_type(ret) {
        s.push_str(&format!(
            "        {}({});\n",
            t.func.name,
            arg_names.join(", ")
        ));
        emit_cleanup(&mut s, None, &cleanup_json, &cleanup_str);
        s.push_str("        if (pdd_door_has_error()) return NULL;\n");
        s.push_str("        return pdd_json_null();\n");
    } else if is_c_json_ptr_type(ret) {
        if c_type_is_const_ptr(ret) {
            s.push_str(&format!(
                "        const pdd_json_t* __pdd_ret = {}({});\n",
                t.func.name,
                arg_names.join(", ")
            ));
            s.push_str("        pdd_json_t* __pdd_out = (!pdd_door_has_error() && __pdd_ret) ? pdd_json_clone(__pdd_ret) : NULL;\n");
            emit_cleanup(&mut s, None, &cleanup_json, &cleanup_str);
            s.push_str("        if (pdd_door_has_error()) { if (__pdd_out) pdd_json_free(__pdd_out); return NULL; }\n");
            s.push_str("        return __pdd_out ? __pdd_out : pdd_json_null();\n");
        } else {
            s.push_str(&format!(
                "        pdd_json_t* __pdd_ret = {}({});\n",
                t.func.name,
                arg_names.join(", ")
            ));
            emit_cleanup(&mut s, Some("__pdd_ret"), &cleanup_json, &cleanup_str);
            s.push_str("        if (pdd_door_has_error()) { if (__pdd_ret) pdd_json_free(__pdd_ret); return NULL; }\n");
            s.push_str("        return __pdd_ret ? __pdd_ret : pdd_json_null();\n");
        }
    } else if is_c_string_type(ret) {
        s.push_str(&format!(
            "        const char* __pdd_ret = {}({});\n",
            t.func.name,
            arg_names.join(", ")
        ));
        s.push_str("        pdd_json_t* __pdd_out = (!pdd_door_has_error() && __pdd_ret) ? pdd_json_string(__pdd_ret) : pdd_json_null();\n");
        emit_cleanup(&mut s, None, &cleanup_json, &cleanup_str);
        s.push_str(
            "        if (pdd_door_has_error()) { pdd_json_free(__pdd_out); return NULL; }\n",
        );
        s.push_str("        return __pdd_out;\n");
    } else if is_c_bool_type(ret) {
        s.push_str(&format!(
            "        {ret} __pdd_ret = {}({});\n",
            t.func.name,
            arg_names.join(", ")
        ));
        emit_cleanup(&mut s, None, &cleanup_json, &cleanup_str);
        s.push_str("        if (pdd_door_has_error()) return NULL;\n");
        s.push_str("        return pdd_json_bool((int)__pdd_ret);\n");
    } else if is_c_float_type(ret) {
        s.push_str(&format!(
            "        {ret} __pdd_ret = {}({});\n",
            t.func.name,
            arg_names.join(", ")
        ));
        emit_cleanup(&mut s, None, &cleanup_json, &cleanup_str);
        s.push_str("        if (pdd_door_has_error()) return NULL;\n");
        s.push_str("        return pdd_json_double((double)__pdd_ret);\n");
    } else {
        s.push_str(&format!(
            "        {ret} __pdd_ret = {}({});\n",
            t.func.name,
            arg_names.join(", ")
        ));
        emit_cleanup(&mut s, None, &cleanup_json, &cleanup_str);
        s.push_str("        if (pdd_door_has_error()) return NULL;\n");
        for eb in &t.errors {
            s.push_str(&format!(
                "        if ((int)__pdd_ret == (int)({})) {{ pdd_door_set_error_with_id({}, (int)({}), NULL); return NULL; }}\n",
                eb.symbol,
                c_escape(&eb.code),
                eb.symbol
            ));
        }
        s.push_str("        return pdd_json_int((int64_t)__pdd_ret);\n");
    }
    s
}

// ============================================================================
// Prepare & Incremental Build Engine
// ============================================================================

#[derive(Debug, Default, Serialize, Deserialize)]
struct BuildCacheManifest {
    units: BTreeMap<String, String>,
    link_key: String,
}

fn sha256_hex_bytes(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

fn sanitize_obj_name(rel: &str) -> String {
    let mut slug = String::with_capacity(rel.len() + 16);
    for ch in rel.chars() {
        if ch.is_ascii_alphanumeric() {
            slug.push(ch);
        } else {
            slug.push('_');
        }
    }
    let h = &sha256_hex_bytes(rel.as_bytes())[..12];
    format!("{slug}_{h}")
}

/// Prepares the staged C/C++ project, shim headers, runtime, and dispatch harness in `out_dir`
/// without compiling. Rewrites only changed files so incremental builds stay fast.
pub fn prepare_cpp_door(
    project_dir: &Path,
    setup: &DoorSetup,
    out_dir: &Path,
) -> io::Result<CppDoorPrepared> {
    validate_setup(setup, None)?;
    let canon_project = strip_windows_verbatim(fs::canonicalize(project_dir)?);
    if !canon_project.is_dir() {
        return Err(error("door-invalid-setup"));
    }
    let (canon_out, _lock) = acquire_out_dir_lock(&canon_project, out_dir)?;
    prepare_cpp_door_locked(&canon_project, &canon_out, setup)
}

/// Prepares AND incrementally compiles/links the persistent `pdd_door` binary in `out_dir`.
/// Returns the canonical path to the built `pdd_door` executable.
pub fn build_cpp_door(
    project_dir: &Path,
    setup: &DoorSetup,
    out_dir: &Path,
) -> io::Result<PathBuf> {
    build_cpp_door_with_report(project_dir, setup, out_dir).map(|p| p.binary_path)
}

/// Same as `build_cpp_door`, returning full preparation + incremental build telemetry
/// (`recompiled_units`, detected compilers, include dirs, etc.).
pub fn build_cpp_door_with_report(
    project_dir: &Path,
    setup: &DoorSetup,
    out_dir: &Path,
) -> io::Result<CppDoorPrepared> {
    validate_setup(setup, None)?;
    let canon_project = strip_windows_verbatim(fs::canonicalize(project_dir)?);
    if !canon_project.is_dir() {
        return Err(error("door-invalid-setup"));
    }
    let (canon_out, _lock) = acquire_out_dir_lock(&canon_project, out_dir)?;
    let mut prepared = prepare_cpp_door_locked(&canon_project, &canon_out, setup)?;
    compile_and_link_cpp_door(&canon_project, &canon_out, &mut prepared)?;
    Ok(prepared)
}

fn is_reserved_shim_basename(rel: &str) -> bool {
    let base = Path::new(rel)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    matches!(
        base.to_ascii_lowercase().as_str(),
        "pdd_door.h"
            | "pdd_door.hpp"
            | "pdd_door_runtime.c"
            | "pdd_door_main.c"
            | "pdd_door_main.cpp"
    )
}

fn prepare_cpp_door_locked(
    canon_project: &Path,
    canon_out: &Path,
    setup: &DoorSetup,
) -> io::Result<CppDoorPrepared> {
    if !setup.imports.is_empty() {
        return Err(error("door-invalid-setup"));
    }
    let mut total_bytes = 0u64;
    let mut raw_files: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    let mut hints = ProjectBuildHints::default();

    // 1. Read optional build manifests (`CMakeLists.txt`, `Makefile`, `GNUmakefile`) statically.
    let mut used_manifests = BTreeSet::new();
    for manifest in ["CMakeLists.txt", "Makefile", "GNUmakefile"] {
        let p = canon_project.join(manifest);
        if let Ok(meta) = fs::symlink_metadata(&p) {
            if meta.file_type().is_symlink() {
                if setup.file_hashes.is_some() {
                    return Err(error("door-hash-mismatch"));
                }
                continue;
            }
            if meta.is_file() {
                let bytes =
                    read_contained_file(canon_project, manifest, &mut total_bytes, &mut raw_files)?;
                let text = String::from_utf8_lossy(&bytes);
                if manifest == "CMakeLists.txt" {
                    parse_cmake_hints(canon_project, &text, &mut hints);
                } else {
                    parse_makefile_hints(canon_project, &text, &mut hints);
                }
                used_manifests.insert(manifest.to_owned());
            }
        }
    }
    // Always include `.` and `include` (if present).
    hints.include_dirs.insert(".".to_owned());
    if let Ok(meta) = fs::symlink_metadata(canon_project.join("include")) {
        if !meta.file_type().is_symlink() && meta.is_dir() {
            hints.include_dirs.insert("include".to_owned());
        }
    }

    // 2. Collect seed files from `setup.modules`, `setup.file`, `setup.substitutions`, `errors`.
    let mut seed_sources: BTreeSet<String> = BTreeSet::new();
    let mut seed_headers: BTreeSet<String> = BTreeSet::new();
    let mut all_error_headers: BTreeSet<String> = BTreeSet::new();

    if let Some(sf) = setup.file.as_deref() {
        if !is_safe_rel_path(sf) {
            return Err(error("door-invalid-setup"));
        }
        let norm = normalize_rel(sf);
        if is_source_rel(&norm) {
            seed_sources.insert(norm);
        } else if is_header_rel(&norm) {
            seed_headers.insert(norm);
        } else {
            return Err(error("door-invalid-setup"));
        }
    }
    for m in setup.modules.values() {
        if !is_safe_rel_path(&m.file) {
            return Err(error("door-invalid-setup"));
        }
        let norm = normalize_rel(&m.file);
        if is_source_rel(&norm) {
            seed_sources.insert(norm);
        } else if is_header_rel(&norm) {
            seed_headers.insert(norm);
        } else {
            return Err(error("door-invalid-setup"));
        }
        for spec in m.errors.values() {
            let (err_file, _sym) = parse_error_spec(spec)?;
            all_error_headers.insert(err_file.clone());
            seed_headers.insert(err_file);
        }
    }
    for sub_key in setup.substitutions.keys() {
        if !is_safe_rel_path(sub_key) {
            return Err(error("door-invalid-setup"));
        }
        let norm = normalize_rel(sub_key);
        if is_source_rel(&norm) {
            seed_sources.insert(norm);
        } else {
            return Err(error("door-invalid-setup"));
        }
    }
    if seed_sources.is_empty() && seed_headers.is_empty() {
        return Err(error("door-invalid-setup"));
    }

    // Also include companion sources & headers when they exist in the project (excluding tests/build/target).
    // When `file_hashes` is pinned, include companion `.c`/`.cpp` files that are pinned OR referenced,
    // and verify every compiled source & transitively included header is pinned!
    let discovered = discover_companion_project_files(canon_project)?;
    let pinned_norm_keys: Option<BTreeSet<String>> = setup.file_hashes.as_ref().map(|h| {
        h.keys()
            .filter(|k| is_safe_rel_path(k))
            .map(|k| normalize_rel(k))
            .collect()
    });
    for rel in &discovered {
        if is_source_rel(rel) {
            if let Some(pins) = &pinned_norm_keys {
                if pins.contains(rel) {
                    seed_sources.insert(rel.clone());
                }
            } else {
                seed_sources.insert(rel.clone());
            }
        }
    }

    // Add parent dirs of seed sources/headers to include search dirs.
    for rel in seed_sources.iter().chain(seed_headers.iter()) {
        if let Some(parent) = Path::new(rel).parent() {
            let ps = normalize_rel(&parent.to_string_lossy());
            if !ps.is_empty() && ps != "." {
                hints.include_dirs.insert(ps);
            }
        }
    }

    // 3. Read all seed sources/headers and walk local `#include "..."` transitively (fail-closed!).
    let is_pinned_setup = setup.file_hashes.is_some();
    let mut queue: VecDeque<String> = VecDeque::new();
    let mut visited: BTreeSet<String> = BTreeSet::new();
    for rel in seed_sources.iter().chain(seed_headers.iter()) {
        if is_reserved_shim_basename(rel) {
            return Err(error("door-invalid-setup"));
        }
        if visited.insert(rel.clone()) {
            queue.push_back(rel.clone());
        }
    }
    let mut direct_includes: BTreeMap<String, Vec<String>> = BTreeMap::new();
    while let Some(rel) = queue.pop_front() {
        let bytes = read_contained_file(canon_project, &rel, &mut total_bytes, &mut raw_files)?;
        let text = String::from_utf8_lossy(&bytes);
        let mut resolved_incs = Vec::new();
        let scanned = scan_includes_fail_closed(&text, is_pinned_setup)?;
        for inc in scanned.quoted {
            let Some(target_rel) =
                resolve_local_include(canon_project, &rel, &inc, &hints.include_dirs)
            else {
                // Fail closed on any unresolved or workspace-escaping `"..."` include.
                return Err(error("door-hash-mismatch"));
            };
            if is_reserved_shim_basename(&target_rel) {
                return Err(error("door-invalid-setup"));
            }
            resolved_incs.push(target_rel.clone());
            if visited.insert(target_rel.clone()) {
                queue.push_back(target_rel);
            }
        }
        // Also track `<...>` includes that resolve to a project header under `-I` search dirs
        // ONLY (never `from_rel.parent()`), matching exact compiler `include_abs` order.
        for inc in scanned.angled {
            if let Some(target_rel) =
                resolve_angled_include(canon_project, &inc, &hints.include_dirs)
            {
                if is_reserved_shim_basename(&target_rel) {
                    return Err(error("door-invalid-setup"));
                }
                resolved_incs.push(target_rel.clone());
                if visited.insert(target_rel.clone()) {
                    queue.push_back(target_rel);
                }
            }
        }
        direct_includes.insert(rel, resolved_incs);
    }

    // 4. Fail-closed SHA-256 `file_hashes` verification!
    let mut verified_hashes: BTreeMap<String, String> = BTreeMap::new();
    if let Some(expected_hashes) = &setup.file_hashes {
        if expected_hashes.is_empty() || expected_hashes.len() > MAX_HASHED_FILES {
            return Err(error("door-hash-mismatch"));
        }
        let mut seen_norm: BTreeSet<String> = BTreeSet::new();
        for (raw_rel, expected_hex) in expected_hashes {
            if !is_safe_rel_path(raw_rel)
                || expected_hex.len() != 64
                || !expected_hex.bytes().all(|b| b.is_ascii_hexdigit())
            {
                return Err(error("door-hash-mismatch"));
            }
            let norm = normalize_rel(raw_rel);
            if !seen_norm.insert(norm.clone()) {
                return Err(error("door-hash-mismatch"));
            }
            let bytes =
                read_contained_file(canon_project, &norm, &mut total_bytes, &mut raw_files)?;
            let actual_hex = sha256_hex_bytes(&bytes);
            if !actual_hex.eq_ignore_ascii_case(expected_hex) {
                return Err(error("door-hash-mismatch"));
            }
            verified_hashes.insert(norm, actual_hex);
        }
        // Every compiled source, transitively included local header, error header, and parsed manifest
        // MUST be covered by `file_hashes` (fail-closed against unpinned includes/sources!).
        for required_rel in visited.iter().chain(used_manifests.iter()) {
            if !verified_hashes.contains_key(required_rel) {
                return Err(error("door-hash-mismatch"));
            }
        }
    }

    // 5. Determine whether this project requires C++ (any .cpp/.cc/.cxx/.hpp/.hh/.hxx) or is pure C.
    let is_cpp = seed_sources.iter().any(|r| is_cpp_source_rel(r))
        || visited.iter().any(|r| is_cpp_header_rel(r));

    // 6. Parse functions from all source files, collect effective substitutions, transform staged copies.
    let mut effective_swaps: BTreeMap<String, Vec<(String, DoorModule, Substitution)>> =
        BTreeMap::new();
    for (prompt_key, module) in &setup.modules {
        if let Some(swap) = &module.swap {
            let norm_file = normalize_rel(&module.file);
            effective_swaps.entry(norm_file).or_default().push((
                prompt_key.clone(),
                module.clone(),
                swap.clone(),
            ));
        }
    }
    for (sub_file, swap) in &setup.substitutions {
        if is_safe_rel_path(sub_file) {
            let norm_file = normalize_rel(sub_file);
            let synthetic_mod = DoorModule {
                file: norm_file.clone(),
                operations: BTreeMap::new(),
                swap: Some(swap.clone()),
                errors: BTreeMap::new(),
            };
            effective_swaps.entry(norm_file).or_default().push((
                swap.prompt.clone().unwrap_or_else(|| sub_file.clone()),
                synthetic_mod,
                swap.clone(),
            ));
        }
    }

    let mut parsed_by_file: BTreeMap<String, Vec<ParsedFn>> = BTreeMap::new();
    let mut staged_contents: BTreeMap<String, Vec<u8>> = BTreeMap::new();

    // Stage headers first (unaltered unless clock override needed in header inline funcs).
    for rel in &visited {
        let bytes = raw_files
            .get(rel)
            .ok_or_else(|| error("door-invalid-setup"))?;
        if is_header_rel(rel) {
            let text = neutralize_staged_prompt_headers(&String::from_utf8_lossy(bytes));
            let hdr_as_cpp = is_cpp || is_cpp_header_rel(rel);
            let (rewritten, used_clock) = rewrite_clock_calls(&text, hdr_as_cpp);
            if used_clock {
                let inc = if is_cpp_header_rel(rel) {
                    "#include \"pdd_door.hpp\"".to_owned()
                } else if is_cpp {
                    "#ifdef __cplusplus\n#include \"pdd_door.hpp\"\n#else\n#include \"pdd_door.h\"\n#endif"
                        .to_owned()
                } else {
                    "#include \"pdd_door.h\"".to_owned()
                };
                let final_src = inject_includes_safely(&rewritten, &[inc]);
                staged_contents.insert(rel.clone(), final_src.into_bytes());
            } else {
                staged_contents.insert(rel.clone(), text.into_bytes());
            }
            continue;
        }

        // Source file (.c / .cpp / .cc / .cxx)
        let is_c_file = is_c_source_rel(rel);
        let orig_text = neutralize_staged_prompt_headers(&String::from_utf8_lossy(bytes));
        let fns = parse_top_level_functions(&orig_text, is_c_file);
        parsed_by_file.insert(rel.clone(), fns.clone());

        let mut edits: Vec<(usize, usize, String)> = Vec::new();
        let mut extra_includes: Vec<String> = Vec::new();

        // Rename any top-level `main()` with a per-file unique suffix so legacy programs with
        // one or multiple `main` definitions link cleanly with `pdd_door`.
        let file_tag = &sha256_hex_bytes(rel.as_bytes())[..8];
        for f in &fns {
            if f.namespaces.is_empty() && f.name == "main" {
                edits.push((
                    f.name_start,
                    f.name_end,
                    format!("__pdd_user_orig_main_{file_tag}"),
                ));
            }
        }

        // Apply module swaps (preserving exact signatures, replacing ONLY function bodies!).
        if let Some(swaps_for_file) = effective_swaps.get(rel) {
            let mut swapped_fn_starts: BTreeSet<usize> = BTreeSet::new();
            for (prompt_key, module, swap) in swaps_for_file {
                let mut err_bindings = Vec::new();
                for (code, spec) in &module.errors {
                    let (hdr, sym) = parse_error_spec(spec)?;
                    let inc_line = format!("#include {}", c_escape(&hdr));
                    if !extra_includes.contains(&inc_line) {
                        extra_includes.push(inc_line);
                    }
                    let deps = direct_includes.entry(rel.clone()).or_default();
                    if !deps.contains(&hdr) {
                        deps.push(hdr);
                    }
                    err_bindings.push(ErrorBinding {
                        code: code.clone(),
                        symbol: sym,
                    });
                }

                let mut matched_ops: BTreeSet<String> = BTreeSet::new();
                let mut matched_any = false;
                for f in &fns {
                    if f.is_static || (f.namespaces.is_empty() && f.name == "main") {
                        continue;
                    }
                    let op_match = if !module.operations.is_empty() {
                        if module.operations.contains_key(&f.qualified_name) {
                            Some(f.qualified_name.as_str())
                        } else if module.operations.contains_key(&f.name) {
                            Some(f.name.as_str())
                        } else {
                            None
                        }
                    } else if swap.kind == "database" {
                        if matches!(
                            f.name.as_str(),
                            "query" | "execute" | "local_query" | "db_query" | "db_execute"
                        ) {
                            Some(f.name.as_str())
                        } else {
                            None
                        }
                    } else {
                        Some(f.name.as_str())
                    };
                    let Some(op_name) = op_match else {
                        continue;
                    };
                    if !swapped_fn_starts.insert(f.body_open) {
                        return Err(error("door-invalid-setup"));
                    }
                    let new_body = if is_c_file {
                        generate_swapped_c_body(
                            f,
                            op_name,
                            prompt_key,
                            module,
                            swap,
                            &err_bindings,
                        )?
                    } else {
                        generate_swapped_cpp_body(
                            f,
                            op_name,
                            prompt_key,
                            module,
                            swap,
                            &err_bindings,
                        )?
                    };
                    edits.push((f.body_open, f.body_close, new_body));
                    matched_ops.insert(op_name.to_owned());
                    matched_any = true;
                    let shim_inc = if is_c_file {
                        "#include \"pdd_door.h\"".to_owned()
                    } else {
                        "#include \"pdd_door.hpp\"".to_owned()
                    };
                    if !extra_includes.contains(&shim_inc) {
                        extra_includes.push(shim_inc);
                    }
                    if is_c_file {
                        let str_inc = "#include <string.h>".to_owned();
                        if !extra_includes.contains(&str_inc) {
                            extra_includes.push(str_inc);
                        }
                    }
                }
                // Fail closed if any declared swap operation did not match a parsed function
                // (never silently run unswapped original code).
                if !module.operations.is_empty() {
                    if module.operations.keys().any(|k| !matched_ops.contains(k)) {
                        return Err(error("door-invalid-setup"));
                    }
                } else if !matched_any {
                    return Err(error("door-invalid-setup"));
                }
            }
        }

        let after_swaps = if edits.is_empty() {
            orig_text
        } else {
            apply_byte_edits(&orig_text, &edits)
        };
        let (after_clock, used_clock) = rewrite_clock_calls(&after_swaps, !is_c_file);
        if used_clock {
            let shim_inc = if is_c_file {
                "#include \"pdd_door.h\"".to_owned()
            } else {
                "#include \"pdd_door.hpp\"".to_owned()
            };
            if !extra_includes.contains(&shim_inc) {
                extra_includes.push(shim_inc);
            }
        }
        let final_src = inject_includes_safely(&after_clock, &extra_includes);
        staged_contents.insert(rel.clone(), final_src.into_bytes());
    }

    // 7. Build dispatch targets for all non-swapped module operations (plus single-file mode).
    let mut dispatch_targets: Vec<DispatchTarget> = Vec::new();
    let mut all_c_error_bindings: Vec<(String, String, String)> = Vec::new();
    let mut seen_c_err_keys: BTreeSet<(String, String)> = BTreeSet::new();

    for (prompt_key, module) in &setup.modules {
        let rel = normalize_rel(&module.file);
        let is_c_file = is_c_source_rel(&rel);
        let mut mod_errors = Vec::new();
        for (code, spec) in &module.errors {
            let (_hdr, sym) = parse_error_spec(spec)?;
            if is_c_file && seen_c_err_keys.insert((prompt_key.clone(), code.clone())) {
                all_c_error_bindings.push((prompt_key.clone(), code.clone(), sym.clone()));
            }
            mod_errors.push(ErrorBinding {
                code: code.clone(),
                symbol: sym,
            });
        }
        if module.swap.is_some() {
            continue;
        }
        let fns = parsed_by_file
            .get(&rel)
            .ok_or_else(|| error("door-invalid-setup"))?;
        if module.operations.is_empty() {
            for f in fns {
                if f.is_static || (f.namespaces.is_empty() && f.name == "main") {
                    continue;
                }
                dispatch_targets.push(DispatchTarget {
                    prompt: prompt_key.clone(),
                    op: f.name.clone(),
                    is_c_file,
                    func: f.clone(),
                    param_names: f.params.iter().map(|p| p.name.clone()).collect(),
                    errors: mod_errors.clone(),
                });
            }
        } else {
            for (op_name, param_names) in &module.operations {
                let func =
                    find_matching_fn(fns, op_name).ok_or_else(|| error("door-invalid-setup"))?;
                if !param_names.is_empty() && param_names.len() != func.params.len() {
                    return Err(error("door-invalid-setup"));
                }
                dispatch_targets.push(DispatchTarget {
                    prompt: prompt_key.clone(),
                    op: op_name.clone(),
                    is_c_file,
                    func: func.clone(),
                    param_names: param_names.clone(),
                    errors: mod_errors.clone(),
                });
            }
        }
    }

    let single_file_fallback = if let Some(sf) = setup.file.as_deref() {
        let rel = normalize_rel(sf);
        let is_c_file = is_c_source_rel(&rel);
        let fns = parsed_by_file
            .get(&rel)
            .ok_or_else(|| error("door-invalid-setup"))?;
        let chosen = if let Some(exp) = setup.export.as_deref() {
            find_matching_fn(fns, exp).ok_or_else(|| error("door-invalid-setup"))?
        } else {
            fns.iter()
                .find(|f| !f.is_static && !(f.namespaces.is_empty() && f.name == "main"))
                .ok_or_else(|| error("door-invalid-setup"))?
        };
        if !setup.params.is_empty() && setup.params.len() != chosen.params.len() {
            return Err(error("door-invalid-setup"));
        }
        let op = setup.export.clone().unwrap_or_else(|| chosen.name.clone());
        Some(DispatchTarget {
            prompt: String::new(),
            op,
            is_c_file,
            func: chosen.clone(),
            param_names: setup.params.clone(),
            errors: Vec::new(),
        })
    } else {
        None
    };

    if dispatch_targets.is_empty() && single_file_fallback.is_none() {
        return Err(error("door-invalid-setup"));
    }

    // 8. Stage all project files, shim headers, runtime, and generated main harness.
    let project_stage_dir = canon_out.join("project");
    let shim_dir = canon_out.join("pdd_shim");
    fs::create_dir_all(&project_stage_dir)?;
    fs::create_dir_all(&shim_dir)?;

    let mut rewritten_files = Vec::new();
    let mut staged_file_hashes = BTreeMap::new();
    let mut expected_project_stage = BTreeSet::new();
    for (rel, content) in &staged_contents {
        expected_project_stage.insert(rel.clone());
        staged_file_hashes.insert(format!("project/{rel}"), sha256_hex_bytes(content));
        if write_safe_rel_if_changed(&project_stage_dir, rel, content)? {
            rewritten_files.push(format!("project/{rel}"));
        }
    }
    prune_stale_files(&project_stage_dir, &expected_project_stage)?;

    let setup_fingerprint = build_setup_fingerprint(setup);
    let pinned = setup.file_hashes.is_some();
    let main_rel = if is_cpp {
        "pdd_door_main.cpp"
    } else {
        "pdd_door_main.c"
    };
    let harness_spec = HarnessSpec {
        canon_project,
        setup_fingerprint: &setup_fingerprint,
        pinned,
        pinned_hashes: &verified_hashes,
        targets: &dispatch_targets,
        single_file_fallback: single_file_fallback.as_ref(),
        all_error_headers: &all_error_headers,
        all_c_error_bindings: &all_c_error_bindings,
    };
    let main_src = if is_cpp {
        generate_cpp_main_harness(&harness_spec)
    } else {
        generate_c_main_harness(&harness_spec)
    };

    let mut expected_shim = BTreeSet::new();
    let shim_files: Vec<(&str, &[u8])> = vec![
        ("pdd_door.h", PDD_DOOR_H.as_bytes()),
        ("pdd_door.hpp", PDD_DOOR_HPP.as_bytes()),
        ("pdd_door_runtime.c", PDD_DOOR_RUNTIME_C.as_bytes()),
        (main_rel, main_src.as_bytes()),
    ];
    for (name, content) in shim_files {
        expected_shim.insert(name.to_owned());
        staged_file_hashes.insert(format!("pdd_shim/{name}"), sha256_hex_bytes(content));
        if write_safe_rel_if_changed(&shim_dir, name, content)? {
            rewritten_files.push(format!("pdd_shim/{name}"));
        }
    }
    prune_stale_files(&shim_dir, &expected_shim)?;

    // Compute transitive local header closure for each source file (for incremental cache keys).
    let mut tu_header_deps: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for src_rel in &seed_sources {
        let mut closure = BTreeSet::new();
        let mut q = VecDeque::new();
        q.push_back(src_rel.clone());
        while let Some(cur) = q.pop_front() {
            if let Some(incs) = direct_includes.get(&cur) {
                for inc in incs {
                    if closure.insert(inc.clone()) {
                        q.push_back(inc.clone());
                    }
                }
            }
        }
        tu_header_deps.insert(src_rel.clone(), closure.into_iter().collect());
    }

    let binary_name = if cfg!(windows) {
        "pdd_door.exe"
    } else {
        "pdd_door"
    };
    let binary_path = canon_out.join(binary_name);
    let source_files: Vec<String> = seed_sources.into_iter().collect();

    Ok(CppDoorPrepared {
        out_dir: canon_out.to_path_buf(),
        binary_path,
        is_cpp,
        c_compiler: None,
        cpp_compiler: None,
        include_dirs: hints.include_dirs.into_iter().collect(),
        defines: hints.defines,
        c_std: hints.c_std,
        cpp_std: hints.cpp_std,
        source_files,
        rewritten_files,
        staged_file_hashes,
        tu_header_deps,
        recompiled_units: Vec::new(),
    })
}

/// Splits a GCC/Clang `.d` Makefile rule (`<target>: <dep1> <dep2> ...`) at the first unescaped
/// `:` followed by whitespace or end-of-line, skipping Windows drive letters like `C:\...`.
fn split_depfile_rule(unfolded: &str) -> Option<&str> {
    let bytes = unfolded.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'\\' && i + 1 < bytes.len() {
            i += 2;
            continue;
        }
        if bytes[i] == b':' {
            let is_rule_sep = i + 1 == bytes.len() || bytes[i + 1].is_ascii_whitespace();
            if is_rule_sep {
                return Some(&unfolded[i + 1..]);
            }
        }
        i += 1;
    }
    None
}

fn decode_depfile_bytes(raw: &[u8]) -> io::Result<String> {
    if let Ok(s) = std::str::from_utf8(raw) {
        return Ok(s.to_owned());
    }
    #[cfg(windows)]
    {
        extern "system" {
            fn MultiByteToWideChar(
                code_page: u32,
                flags: u32,
                multi_byte_str: *const u8,
                multi_byte_len: i32,
                wide_char_str: *mut u16,
                wide_char_len: i32,
            ) -> i32;
        }
        const CP_ACP: u32 = 0;
        let Ok(raw_len) = i32::try_from(raw.len()) else {
            return Err(error("door-hash-mismatch"));
        };
        if raw_len == 0 {
            return Ok(String::new());
        }
        // SAFETY: `raw` is valid for `raw_len` bytes; two-pass Win32 MultiByteToWideChar
        // converts MinGW CP_ACP depfile paths into UTF-16 without buffer overrun.
        unsafe {
            let needed =
                MultiByteToWideChar(CP_ACP, 0, raw.as_ptr(), raw_len, std::ptr::null_mut(), 0);
            if needed <= 0 {
                return Err(error("door-hash-mismatch"));
            }
            let mut wide = vec![0u16; needed as usize];
            let written =
                MultiByteToWideChar(CP_ACP, 0, raw.as_ptr(), raw_len, wide.as_mut_ptr(), needed);
            if written <= 0 {
                return Err(error("door-hash-mismatch"));
            }
            wide.truncate(written as usize);
            String::from_utf16(&wide).map_err(|_| error("door-hash-mismatch"))
        }
    }
    #[cfg(not(windows))]
    {
        Err(error("door-hash-mismatch"))
    }
}

fn verify_depfile_containment(depfile_path: &Path, canon_out: &Path) -> io::Result<()> {
    let raw_bytes = fs::read(depfile_path).map_err(|_| error("door-hash-mismatch"))?;
    let raw = decode_depfile_bytes(&raw_bytes)?;
    let unfolded = raw.replace("\\\r\n", " ").replace("\\\n", " ");
    let rhs = split_depfile_rule(&unfolded).ok_or_else(|| error("door-hash-mismatch"))?;
    let allowed_stage_proj = canon_out.join("project");
    let allowed_stage_shim = canon_out.join("pdd_shim");
    let mut i = 0usize;
    let bytes = rhs.as_bytes();
    let mut saw_any_dep = false;
    while i < bytes.len() {
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= bytes.len() {
            break;
        }
        let mut tok_bytes: Vec<u8> = Vec::new();
        while i < bytes.len() && !bytes[i].is_ascii_whitespace() {
            if bytes[i] == b'\\' && i + 1 < bytes.len() && bytes[i + 1] == b' ' {
                tok_bytes.push(b' ');
                i += 2;
            } else {
                tok_bytes.push(bytes[i]);
                i += 1;
            }
        }
        if tok_bytes.is_empty() {
            continue;
        }
        let tok = String::from_utf8(tok_bytes).map_err(|_| error("door-hash-mismatch"))?;
        saw_any_dep = true;
        let dep_path = PathBuf::from(&tok);
        let abs = if dep_path.is_absolute() {
            dep_path
        } else {
            canon_out.join(dep_path)
        };
        let Ok(canon_dep) = fs::canonicalize(&abs).map(strip_windows_verbatim) else {
            return Err(error("door-hash-mismatch"));
        };
        // With `-MMD`, system headers are already omitted; EVERY compiler-resolved user file MUST
        // reside inside staged `canon_out/project` or `canon_out/pdd_shim` (fail closed on any
        // external or unpinned repo file!).
        if !canon_dep.starts_with(&allowed_stage_proj)
            && !canon_dep.starts_with(&allowed_stage_shim)
        {
            return Err(error("door-hash-mismatch"));
        }
    }
    if !saw_any_dep {
        return Err(error("door-hash-mismatch"));
    }
    Ok(())
}

/// Fail-closed include containment for MSVC `/showIncludes` output: every included file MUST live
/// inside staged `canon_out/project`, `canon_out/pdd_shim`, or an external system `INCLUDE` root
/// (never an unpinned repo file or arbitrary host path).
fn verify_msvc_show_includes_with_sys_dirs(
    stdout_txt: &str,
    stderr_txt: &str,
    canon_project: &Path,
    canon_out: &Path,
    sys_include_dirs: &[PathBuf],
) -> io::Result<()> {
    let allowed_stage_proj = canon_out.join("project");
    let allowed_stage_shim = canon_out.join("pdd_shim");
    let prefix = "note: including file:";
    for line in stdout_txt.lines().chain(stderr_txt.lines()) {
        let trimmed = line.trim();
        let lower = trimmed.to_ascii_lowercase();
        if !lower.starts_with(prefix) {
            continue;
        }
        let raw_path = trimmed[prefix.len()..].trim();
        if raw_path.is_empty() {
            return Err(error("door-hash-mismatch"));
        }
        let p = PathBuf::from(raw_path);
        let abs = if p.is_absolute() {
            p
        } else {
            canon_out.join(p)
        };
        let Ok(canon_dep) = fs::canonicalize(&abs).map(strip_windows_verbatim) else {
            return Err(error("door-hash-mismatch"));
        };
        if canon_dep.starts_with(&allowed_stage_proj) || canon_dep.starts_with(&allowed_stage_shim)
        {
            continue;
        }
        let is_system = !canon_dep.starts_with(canon_project)
            && sys_include_dirs
                .iter()
                .any(|sys| canon_dep.starts_with(sys));
        if !is_system {
            return Err(error("door-hash-mismatch"));
        }
    }
    Ok(())
}

fn verify_msvc_show_includes(
    stdout_txt: &str,
    stderr_txt: &str,
    canon_project: &Path,
    canon_out: &Path,
) -> io::Result<()> {
    let mut sys_dirs = Vec::new();
    if let Some(inc_var) = env::var_os("INCLUDE") {
        for dir in env::split_paths(&inc_var) {
            if let Ok(canon) = fs::canonicalize(&dir).map(strip_windows_verbatim) {
                if !canon.starts_with(canon_project) {
                    sys_dirs.push(canon);
                }
            }
        }
    }
    verify_msvc_show_includes_with_sys_dirs(
        stdout_txt,
        stderr_txt,
        canon_project,
        canon_out,
        &sys_dirs,
    )
}

/// Sanitizes compiler diagnostics so source-code excerpts or external host file paths can never
/// leak through `build-failed` error messages.
fn sanitize_compiler_diagnostics(canon_out: &Path, stderr_txt: &str, stdout_txt: &str) -> String {
    let out_str = canon_out.to_string_lossy();
    let mut kept = Vec::new();
    for line in stderr_txt.lines().chain(stdout_txt.lines()) {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.contains('|') {
            continue;
        }
        let lower = trimmed.to_ascii_lowercase();
        if lower.starts_with("note: including file:") {
            continue;
        }
        let is_staged = trimmed.starts_with("project/")
            || trimmed.starts_with("project\\")
            || trimmed.starts_with("pdd_shim/")
            || trimmed.starts_with("pdd_shim\\")
            || (!out_str.is_empty() && trimmed.starts_with(out_str.as_ref()));
        let is_diag = lower.contains("error:")
            || lower.contains("fatal error:")
            || lower.contains("undefined reference")
            || lower.contains("unresolved external");
        if is_staged && is_diag {
            kept.push(trimmed.to_owned());
            if kept.len() >= 8 {
                break;
            }
        }
    }
    kept.join(" | ")
}

fn compile_and_link_cpp_door(
    canon_project: &Path,
    canon_out: &Path,
    prepared: &mut CppDoorPrepared,
) -> io::Result<()> {
    let (c_comp, cpp_comp) = if prepared.is_cpp {
        let cpp = detect_cpp_compiler()?;
        let c = detect_c_compiler_for_cpp(&cpp)?;
        prepared.cpp_compiler = Some(cpp.path.clone());
        prepared.c_compiler = Some(c.path.clone());
        (c, Some(cpp))
    } else {
        let c = detect_c_compiler()?;
        prepared.c_compiler = Some(c.path.clone());
        (c, None)
    };

    let obj_dir = canon_out.join("obj");
    fs::create_dir_all(&obj_dir)?;
    let cache_path = obj_dir.join("cache.json");
    let prev_cache: BuildCacheManifest = fs::read(&cache_path)
        .ok()
        .and_then(|b| serde_json::from_slice(&b).ok())
        .unwrap_or_default();

    let mut next_cache = BuildCacheManifest::default();
    let mut obj_paths: Vec<PathBuf> = Vec::new();
    let mut expected_obj_files: BTreeSet<String> = BTreeSet::new();
    expected_obj_files.insert("cache.json".to_owned());

    let project_stage = canon_out.join("project");
    let shim_dir = canon_out.join("pdd_shim");
    let mut include_abs: Vec<PathBuf> = vec![shim_dir.clone(), project_stage.clone()];
    for rel_dir in &prepared.include_dirs {
        let p = if rel_dir == "." {
            project_stage.clone()
        } else {
            project_stage.join(rel_dir)
        };
        if !include_abs.contains(&p) {
            include_abs.push(p);
        }
    }

    struct TuSpec {
        key: String,
        src_path: PathBuf,
        is_cpp_tu: bool,
        is_isolated_runtime: bool,
        dep_hashes: Vec<String>,
    }
    let shim_h_hash = prepared
        .staged_file_hashes
        .get("pdd_shim/pdd_door.h")
        .cloned()
        .unwrap_or_default();
    let shim_hpp_hash = prepared
        .staged_file_hashes
        .get("pdd_shim/pdd_door.hpp")
        .cloned()
        .unwrap_or_default();

    let mut tus: Vec<TuSpec> = Vec::new();
    for rel in &prepared.source_files {
        let mut deps = vec![
            prepared
                .staged_file_hashes
                .get(&format!("project/{rel}"))
                .cloned()
                .unwrap_or_default(),
            shim_h_hash.clone(),
            shim_hpp_hash.clone(),
        ];
        if let Some(hdrs) = prepared.tu_header_deps.get(rel) {
            for h in hdrs {
                if let Some(hh) = prepared.staged_file_hashes.get(&format!("project/{h}")) {
                    deps.push(hh.clone());
                }
            }
        }
        tus.push(TuSpec {
            key: format!("project/{rel}"),
            src_path: project_stage.join(rel),
            is_cpp_tu: is_cpp_source_rel(rel),
            is_isolated_runtime: false,
            dep_hashes: deps,
        });
    }
    // Trusted runtime TU: strictly isolated from project `-I` dirs, `-D` defines, and user `-std=`!
    tus.push(TuSpec {
        key: "pdd_shim/pdd_door_runtime.c".to_owned(),
        src_path: shim_dir.join("pdd_door_runtime.c"),
        is_cpp_tu: false,
        is_isolated_runtime: true,
        dep_hashes: vec![
            prepared
                .staged_file_hashes
                .get("pdd_shim/pdd_door_runtime.c")
                .cloned()
                .unwrap_or_default(),
            shim_h_hash.clone(),
        ],
    });
    let main_name = if prepared.is_cpp {
        "pdd_door_main.cpp"
    } else {
        "pdd_door_main.c"
    };
    let mut main_deps = vec![
        prepared
            .staged_file_hashes
            .get(&format!("pdd_shim/{main_name}"))
            .cloned()
            .unwrap_or_default(),
        shim_h_hash,
        shim_hpp_hash,
    ];
    for (k, h) in &prepared.staged_file_hashes {
        if k.starts_with("project/") && is_header_rel(k) {
            main_deps.push(h.clone());
        }
    }
    tus.push(TuSpec {
        key: format!("pdd_shim/{main_name}"),
        src_path: shim_dir.join(main_name),
        is_cpp_tu: prepared.is_cpp,
        is_isolated_runtime: false,
        dep_hashes: main_deps,
    });

    let mut any_recompiled = false;
    let mut link_hasher = Sha256::new();

    for tu in &tus {
        let comp = if tu.is_cpp_tu {
            cpp_comp
                .as_ref()
                .ok_or_else(|| error("cpp-door-compiler-not-found"))?
        } else {
            &c_comp
        };
        let obj_ext = if comp.flavor == CompilerFlavor::Msvc {
            "obj"
        } else {
            "o"
        };
        let slug = sanitize_obj_name(&tu.key);
        let obj_file_name = format!("{slug}.{obj_ext}");
        let dep_file_name = format!("{slug}.d");
        let obj_path = obj_dir.join(&obj_file_name);
        let dep_path = obj_dir.join(&dep_file_name);
        expected_obj_files.insert(obj_file_name.clone());

        let mut args: Vec<String> = Vec::new();
        let emit_depfile = !tu.is_isolated_runtime && comp.flavor == CompilerFlavor::GnuOrClang;
        let check_msvc_includes = !tu.is_isolated_runtime && comp.flavor == CompilerFlavor::Msvc;
        match comp.flavor {
            CompilerFlavor::GnuOrClang => {
                if tu.is_isolated_runtime {
                    args.push("-std=c11".to_owned());
                    args.push("-O0".to_owned());
                    args.push("-g".to_owned());
                    args.push("-I".to_owned());
                    args.push(shim_dir.to_string_lossy().into_owned());
                } else {
                    if tu.is_cpp_tu {
                        let std_flag = prepared.cpp_std.as_deref().unwrap_or("c++17");
                        args.push(format!("-std={std_flag}"));
                    } else {
                        let std_flag = prepared.c_std.as_deref().unwrap_or("c11");
                        args.push(format!("-std={std_flag}"));
                    }
                    args.push("-O0".to_owned());
                    args.push("-g".to_owned());
                    for inc in &include_abs {
                        args.push("-I".to_owned());
                        args.push(inc.to_string_lossy().into_owned());
                    }
                    for def in &prepared.defines {
                        args.push(format!("-D{def}"));
                    }
                    if emit_depfile {
                        args.push("-MMD".to_owned());
                        args.push("-MF".to_owned());
                        args.push(dep_path.to_string_lossy().into_owned());
                    }
                }
                args.push("-c".to_owned());
                args.push(tu.src_path.to_string_lossy().into_owned());
                args.push("-o".to_owned());
                args.push(obj_path.to_string_lossy().into_owned());
            }
            CompilerFlavor::Msvc => {
                args.push("/nologo".to_owned());
                if tu.is_isolated_runtime {
                    args.push("/std:c11".to_owned());
                    args.push("/D_CRT_SECURE_NO_WARNINGS".to_owned());
                    args.push(format!("/I{}", shim_dir.to_string_lossy()));
                } else {
                    if tu.is_cpp_tu {
                        let msvc_std = match prepared.cpp_std.as_deref() {
                            Some("c++20" | "gnu++20") => "/std:c++20",
                            _ => "/std:c++17",
                        };
                        args.push(msvc_std.to_owned());
                        args.push("/EHsc".to_owned());
                    } else {
                        let msvc_std = match prepared.c_std.as_deref() {
                            Some("c17" | "gnu17") => "/std:c17",
                            _ => "/std:c11",
                        };
                        args.push(msvc_std.to_owned());
                    }
                    args.push("/D_CRT_SECURE_NO_WARNINGS".to_owned());
                    if check_msvc_includes {
                        args.push("/showIncludes".to_owned());
                    }
                    for inc in &include_abs {
                        args.push(format!("/I{}", inc.to_string_lossy()));
                    }
                    for def in &prepared.defines {
                        args.push(format!("/D{def}"));
                    }
                }
                args.push("/c".to_owned());
                args.push(tu.src_path.to_string_lossy().into_owned());
                args.push(format!("/Fo:{}", obj_path.to_string_lossy()));
            }
        }

        let mut h = Sha256::new();
        h.update(comp.path.as_bytes());
        h.update(b"\0");
        for a in &args {
            h.update(a.as_bytes());
            h.update(b"\0");
        }
        for dh in &tu.dep_hashes {
            h.update(dh.as_bytes());
            h.update(b"\0");
        }
        let unit_hash = hex::encode(h.finalize());
        next_cache.units.insert(tu.key.clone(), unit_hash.clone());
        link_hasher.update(tu.key.as_bytes());
        link_hasher.update(b"=");
        link_hasher.update(unit_hash.as_bytes());
        link_hasher.update(b"\n");

        let is_cached = prev_cache.units.get(&tu.key) == Some(&unit_hash) && obj_path.is_file();
        if !is_cached {
            let output = Command::new(&comp.path)
                .args(&args)
                .current_dir(canon_out)
                .stdin(Stdio::null())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .output()
                .map_err(|_| error("build-failed"))?;
            let stderr_txt = String::from_utf8_lossy(&output.stderr);
            let stdout_txt = String::from_utf8_lossy(&output.stdout);
            if !output.status.success() {
                let _ = fs::remove_file(&dep_path);
                let safe_diag = sanitize_compiler_diagnostics(canon_out, &stderr_txt, &stdout_txt);
                if safe_diag.is_empty() {
                    return Err(io::Error::other(format!(
                        "build-failed: compiling {} failed",
                        tu.key
                    )));
                }
                return Err(io::Error::other(format!(
                    "build-failed: compiling {} failed: {}",
                    tu.key, safe_diag
                )));
            }
            if emit_depfile {
                let dep_res = verify_depfile_containment(&dep_path, canon_out);
                let _ = fs::remove_file(&dep_path);
                if let Err(err) = dep_res {
                    let _ = fs::remove_file(&obj_path);
                    return Err(err);
                }
            }
            if check_msvc_includes {
                if let Err(err) =
                    verify_msvc_show_includes(&stdout_txt, &stderr_txt, canon_project, canon_out)
                {
                    let _ = fs::remove_file(&obj_path);
                    return Err(err);
                }
            }
            any_recompiled = true;
            prepared.recompiled_units.push(tu.key.clone());
        }
        obj_paths.push(obj_path);
    }

    prune_stale_files(&obj_dir, &expected_obj_files)?;

    let linker = if prepared.is_cpp {
        cpp_comp
            .as_ref()
            .ok_or_else(|| error("cpp-door-compiler-not-found"))?
    } else {
        &c_comp
    };
    link_hasher.update(b"linker=");
    link_hasher.update(linker.path.as_bytes());
    let link_key = hex::encode(link_hasher.finalize());
    next_cache.link_key = link_key.clone();

    let need_link =
        any_recompiled || prev_cache.link_key != link_key || !prepared.binary_path.is_file();
    if need_link {
        let tmp_bin_name = if cfg!(windows) {
            format!("pdd_door.tmp.{}.exe", std::process::id())
        } else {
            format!("pdd_door.tmp.{}", std::process::id())
        };
        let tmp_bin = canon_out.join(&tmp_bin_name);
        let mut link_args: Vec<String> = Vec::new();
        match linker.flavor {
            CompilerFlavor::GnuOrClang => {
                for o in &obj_paths {
                    link_args.push(o.to_string_lossy().into_owned());
                }
                link_args.push("-o".to_owned());
                link_args.push(tmp_bin.to_string_lossy().into_owned());
                #[cfg(unix)]
                {
                    link_args.push("-lm".to_owned());
                    #[cfg(target_os = "linux")]
                    link_args.push("-pthread".to_owned());
                }
            }
            CompilerFlavor::Msvc => {
                link_args.push("/nologo".to_owned());
                for o in &obj_paths {
                    link_args.push(o.to_string_lossy().into_owned());
                }
                link_args.push(format!("/Fe:{}", tmp_bin.to_string_lossy()));
            }
        }
        let output = Command::new(&linker.path)
            .args(&link_args)
            .current_dir(canon_out)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .output()
            .map_err(|_| error("build-failed"))?;
        if !output.status.success() {
            let _ = fs::remove_file(&tmp_bin);
            let stderr_txt = String::from_utf8_lossy(&output.stderr);
            let stdout_txt = String::from_utf8_lossy(&output.stdout);
            return Err(io::Error::other(format!(
                "build-failed: linking pdd_door failed: {}{}",
                stderr_txt, stdout_txt
            )));
        }
        #[cfg(windows)]
        if prepared.binary_path.exists() {
            let _ = fs::remove_file(&prepared.binary_path);
        }
        fs::rename(&tmp_bin, &prepared.binary_path)?;
    }

    let bin_meta =
        fs::symlink_metadata(&prepared.binary_path).map_err(|_| error("build-failed"))?;
    if bin_meta.file_type().is_symlink() || !bin_meta.is_file() {
        return Err(error("permission"));
    }
    let canon_bin = strip_windows_verbatim(
        fs::canonicalize(&prepared.binary_path).map_err(|_| error("build-failed"))?,
    );
    if !canon_bin.starts_with(canon_out) {
        return Err(error("permission"));
    }

    let cache_bytes = serde_json::to_vec_pretty(&next_cache).unwrap_or_default();
    fs::write(&cache_path, cache_bytes)?;
    Ok(())
}

// ============================================================================
// Embedded Zero-Dependency C11 & C++17 Shims and Runtime
// ============================================================================

const PDD_DOOR_H: &str = r##"#ifndef PDD_DOOR_H
#define PDD_DOOR_H

#include <stddef.h>
#include <stdint.h>
#include <time.h>

#ifndef _WIN32
struct timeval;
#endif
struct timespec;

#ifdef __cplusplus
extern "C" {
#endif

typedef enum {
    PDD_JSON_NULL = 0,
    PDD_JSON_BOOL = 1,
    PDD_JSON_INT = 2,
    PDD_JSON_DOUBLE = 3,
    PDD_JSON_STRING = 4,
    PDD_JSON_ARRAY = 5,
    PDD_JSON_OBJECT = 6
} pdd_json_type_t;

typedef struct pdd_json pdd_json_t;

/* JSON DOM constructors & lifecycle */
pdd_json_t* pdd_json_null(void);
pdd_json_t* pdd_json_bool(int b);
pdd_json_t* pdd_json_int(int64_t v);
pdd_json_t* pdd_json_double(double v);
pdd_json_t* pdd_json_string(const char* s);
pdd_json_t* pdd_json_string_n(const char* s, size_t len);
pdd_json_t* pdd_json_array(void);
pdd_json_t* pdd_json_object(void);
pdd_json_t* pdd_json_clone(const pdd_json_t* v);
void pdd_json_free(pdd_json_t* v);

/* JSON DOM mutators (take ownership of item/val) */
int pdd_json_array_push(pdd_json_t* arr, pdd_json_t* item);
int pdd_json_object_set(pdd_json_t* obj, const char* key, pdd_json_t* val);

/* JSON DOM accessors (NULL-safe) */
pdd_json_type_t pdd_json_type(const pdd_json_t* v);
int pdd_json_is_null(const pdd_json_t* v);
int pdd_json_as_bool(const pdd_json_t* v, int fallback);
int64_t pdd_json_as_int(const pdd_json_t* v, int64_t fallback);
double pdd_json_as_double(const pdd_json_t* v, double fallback);
const char* pdd_json_as_string(const pdd_json_t* v);
size_t pdd_json_as_string_len(const pdd_json_t* v);
size_t pdd_json_array_len(const pdd_json_t* arr);
const pdd_json_t* pdd_json_array_get(const pdd_json_t* arr, size_t idx);
size_t pdd_json_object_len(const pdd_json_t* obj);
const pdd_json_t* pdd_json_object_get(const pdd_json_t* obj, const char* key);
int pdd_json_object_has(const pdd_json_t* obj, const char* key);
const char* pdd_json_object_key_at(const pdd_json_t* obj, size_t idx);
const pdd_json_t* pdd_json_object_val_at(const pdd_json_t* obj, size_t idx);

/* JSON parse / stringify (caller frees returned string with free()) */
pdd_json_t* pdd_json_parse(const char* text, size_t len);
char* pdd_json_stringify(const pdd_json_t* v);

/* pdd.door.v2 wire operations (caller owns returned pdd_json_t*) */
pdd_json_t* pdd_door_invoke(const char* prompt, const char* op, const pdd_json_t* input);
pdd_json_t* pdd_door_port(const char* op, const pdd_json_t* args);
pdd_json_t* pdd_door_sql_local_query(const char* resource, const char* sql, const pdd_json_t* params);
pdd_json_t* pdd_door_sql_execute(const char* resource, const char* statement, const pdd_json_t* params);
pdd_json_t* pdd_door_kv_get(const char* key);
pdd_json_t* pdd_door_kv_set(const char* key, const pdd_json_t* value);
pdd_json_t* pdd_door_kv_delete(const char* key);
pdd_json_t* pdd_door_collection_list(const char* collection);
pdd_json_t* pdd_door_collection_put(const char* collection, const char* key, const pdd_json_t* value);
pdd_json_t* pdd_door_collection_delete(const char* collection, const char* key);
pdd_json_t* pdd_door_collection_append(const char* collection, const pdd_json_t* value);
pdd_json_t* pdd_door_compute(const char* name, const pdd_json_t* input);
char* pdd_door_clock_now(void);
const char* pdd_door_fixed_time(void);

/* Fixed UTC clock overrides */
time_t pdd_door_time(time_t* tloc);
int pdd_door_timespec_get(struct timespec* ts, int base);
#ifndef _WIN32
int pdd_door_gettimeofday(struct timeval* tv, void* tz);
int pdd_door_clock_gettime(int clk_id, struct timespec* tp);
#endif
int64_t pdd_door_epoch_sec(void);
uint32_t pdd_door_epoch_nsec(void);

/* Declared & undeclared error state */
void pdd_door_set_error(const char* code, const char* message);
void pdd_door_set_error_with_id(const char* code, int error_id, const char* message);
void pdd_door_set_error_id(int error_id, const char* message);
void pdd_door_set_last_error_id(int error_id);
void pdd_door_set_error_details(const char* code, const char* message, const pdd_json_t* details);
void pdd_door_set_undeclared_error(void);
void pdd_door_clear_error(void);
int pdd_door_has_error(void);
int pdd_door_last_error_declared(void);
const char* pdd_door_last_error_code(void);
const char* pdd_door_last_error_message(void);
int pdd_door_last_error_id(void);
const pdd_json_t* pdd_door_last_error_details(void);
const char* pdd_door_arena_strdup(const char* s, size_t len);
char* pdd_door_heap_strdup(const char* s, size_t len);

/* Internal harness contracts */
typedef struct {
    const char* rel;
    const char* hex;
} pdd_pinned_file_t;

typedef struct {
    const char* prompt;
    const char* code;
    int error_id;
} pdd_module_error_id_t;

extern const char* const pdd_build_project_root;
extern const char* const pdd_build_setup_fingerprint;
extern const int pdd_build_pinned;
extern const pdd_pinned_file_t pdd_build_file_hashes[];
extern const size_t pdd_build_file_hashes_count;
extern const pdd_module_error_id_t pdd_build_module_error_ids[];
extern const size_t pdd_build_module_error_ids_count;

void pdd_door_isolate_stdio(void);
int pdd_door_serve(void);
pdd_json_t* pdd_door_dispatch(const char* prompt, const char* op, const pdd_json_t* input);

#ifdef __cplusplus
}
#endif

#endif /* PDD_DOOR_H */
"##;

const PDD_DOOR_HPP: &str = r##"#ifndef PDD_DOOR_HPP
#define PDD_DOOR_HPP

#include "pdd_door.h"

#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <initializer_list>
#include <map>
#include <optional>
#include <stdexcept>
#include <string>
#include <type_traits>
#include <unordered_map>
#include <utility>
#include <vector>

namespace pdd {

class Json {
    pdd_json_t* ptr_;

public:
    Json() : ptr_(pdd_json_null()) {}
    Json(std::nullptr_t) : ptr_(pdd_json_null()) {}
    Json(bool b) : ptr_(pdd_json_bool(b ? 1 : 0)) {}
    Json(int v) : ptr_(pdd_json_int(static_cast<int64_t>(v))) {}
    Json(long v) : ptr_(pdd_json_int(static_cast<int64_t>(v))) {}
    Json(long long v) : ptr_(pdd_json_int(static_cast<int64_t>(v))) {}
    Json(unsigned int v) : ptr_(pdd_json_int(static_cast<int64_t>(v))) {}
    Json(unsigned long v) : ptr_(pdd_json_int(static_cast<int64_t>(v))) {}
    Json(unsigned long long v) : ptr_(pdd_json_int(static_cast<int64_t>(v))) {}
    Json(double v) : ptr_(pdd_json_double(v)) {}
    Json(float v) : ptr_(pdd_json_double(static_cast<double>(v))) {}
    Json(const char* s) : ptr_(s ? pdd_json_string(s) : pdd_json_null()) {}
    Json(const std::string& s) : ptr_(pdd_json_string_n(s.data(), s.size())) {}

    Json(const Json& other) : ptr_(pdd_json_clone(other.ptr_)) {}
    Json(Json&& other) noexcept : ptr_(other.ptr_) { other.ptr_ = nullptr; }

    Json& operator=(const Json& other) {
        if (this != &other) {
            pdd_json_free(ptr_);
            ptr_ = pdd_json_clone(other.ptr_);
        }
        return *this;
    }
    Json& operator=(Json&& other) noexcept {
        if (this != &other) {
            pdd_json_free(ptr_);
            ptr_ = other.ptr_;
            other.ptr_ = nullptr;
        }
        return *this;
    }
    ~Json() { pdd_json_free(ptr_); }

    static Json from_owned(pdd_json_t* raw) {
        Json j;
        pdd_json_free(j.ptr_);
        j.ptr_ = raw ? raw : pdd_json_null();
        return j;
    }
    static Json from_borrowed(const pdd_json_t* raw) {
        return from_owned(raw ? pdd_json_clone(raw) : pdd_json_null());
    }
    static Json null() { return Json(); }
    static Json array() { return from_owned(pdd_json_array()); }
    static Json array(std::initializer_list<Json> items) {
        Json a = array();
        for (const auto& it : items) a.push_back(it);
        return a;
    }
    static Json object() { return from_owned(pdd_json_object()); }
    static Json object(std::initializer_list<std::pair<std::string, Json>> fields) {
        Json o = object();
        for (const auto& kv : fields) o.set(kv.first, kv.second);
        return o;
    }
    static Json parse(const std::string& text) {
        pdd_json_t* p = pdd_json_parse(text.data(), text.size());
        if (!p) throw std::runtime_error("invalid json");
        return from_owned(p);
    }

    const pdd_json_t* raw() const { return ptr_; }
    pdd_json_t* into_raw() {
        pdd_json_t* out = ptr_ ? ptr_ : pdd_json_null();
        ptr_ = nullptr;
        return out;
    }

    bool is_null() const { return pdd_json_is_null(ptr_) != 0; }
    bool is_bool() const { return pdd_json_type(ptr_) == PDD_JSON_BOOL; }
    bool is_int() const { return pdd_json_type(ptr_) == PDD_JSON_INT; }
    bool is_double() const { return pdd_json_type(ptr_) == PDD_JSON_DOUBLE; }
    bool is_number() const { return is_int() || is_double(); }
    bool is_string() const { return pdd_json_type(ptr_) == PDD_JSON_STRING; }
    bool is_array() const { return pdd_json_type(ptr_) == PDD_JSON_ARRAY; }
    bool is_object() const { return pdd_json_type(ptr_) == PDD_JSON_OBJECT; }

    bool as_bool() const {
        if (!is_bool()) throw std::runtime_error("expected bool");
        return pdd_json_as_bool(ptr_, 0) != 0;
    }
    int64_t as_int() const {
        if (!is_int()) throw std::runtime_error("expected int");
        return pdd_json_as_int(ptr_, 0);
    }
    double as_double() const {
        if (!is_number()) throw std::runtime_error("expected number");
        return pdd_json_as_double(ptr_, 0.0);
    }
    std::string as_string() const {
        const char* s = pdd_json_as_string(ptr_);
        if (!s) return std::string();
        return std::string(s, pdd_json_as_string_len(ptr_));
    }
    std::string as_string_strict() const {
        if (!is_string()) throw std::runtime_error("expected string");
        return as_string();
    }

    size_t size() const {
        if (is_array()) return pdd_json_array_len(ptr_);
        if (is_object()) return pdd_json_object_len(ptr_);
        return 0;
    }
    bool contains(const std::string& key) const {
        return pdd_json_object_has(ptr_, key.c_str()) != 0;
    }
    Json at(const std::string& key) const {
        const pdd_json_t* v = pdd_json_object_get(ptr_, key.c_str());
        if (!v) throw std::out_of_range("missing key: " + key);
        return from_borrowed(v);
    }
    Json get_or_null(const std::string& key) const {
        const pdd_json_t* v = pdd_json_object_get(ptr_, key.c_str());
        return v ? from_borrowed(v) : Json::null();
    }
    Json at_index(size_t idx) const {
        const pdd_json_t* v = pdd_json_array_get(ptr_, idx);
        return v ? from_borrowed(v) : Json::null();
    }
    Json operator[](const std::string& key) const { return get_or_null(key); }
    Json operator[](const char* key) const { return get_or_null(key ? key : ""); }
    Json operator[](int idx) const { return idx >= 0 ? at_index(static_cast<size_t>(idx)) : Json::null(); }
    Json operator[](size_t idx) const { return at_index(idx); }

    void push_back(const Json& item) {
        if (!is_array()) {
            pdd_json_free(ptr_);
            ptr_ = pdd_json_array();
        }
        pdd_json_array_push(ptr_, pdd_json_clone(item.ptr_));
    }
    void set(const std::string& key, const Json& val) {
        if (!is_object()) {
            pdd_json_free(ptr_);
            ptr_ = pdd_json_object();
        }
        pdd_json_object_set(ptr_, key.c_str(), pdd_json_clone(val.ptr_));
    }

    std::string dump() const {
        char* s = pdd_json_stringify(ptr_);
        if (!s) throw std::runtime_error("json stringify failed");
        std::string out(s);
        std::free(s);
        return out;
    }
};

struct DoorError : std::runtime_error {
    std::string code;
    bool declared;
    std::string message;
    Json details;

    DoorError(std::string code_in, bool declared_in, std::string msg_in = "", Json details_in = Json::null())
        : std::runtime_error(msg_in.empty() ? code_in : msg_in),
          code(std::move(code_in)),
          declared(declared_in),
          message(std::move(msg_in)),
          details(std::move(details_in)) {}
};

/* to_json / from_json templates (forward-declared for C++17 two-phase lookup on nested containers) */
inline Json to_json(const Json& v) { return v; }
inline Json to_json(bool v) { return Json(v); }
inline Json to_json(int v) { return Json(v); }
inline Json to_json(long v) { return Json(v); }
inline Json to_json(long long v) { return Json(v); }
inline Json to_json(unsigned int v) { return Json(v); }
inline Json to_json(unsigned long v) { return Json(v); }
inline Json to_json(unsigned long long v) { return Json(v); }
inline Json to_json(float v) { return Json(v); }
inline Json to_json(double v) { return Json(v); }
inline Json to_json(const char* v) { return Json(v); }
inline Json to_json(const std::string& v) { return Json(v); }

template <typename T>
inline Json to_json(const std::optional<T>& v);
template <typename T>
inline Json to_json(const std::vector<T>& vec);
template <typename T>
inline Json to_json(const std::map<std::string, T>& m);
template <typename T>
inline Json to_json(const std::unordered_map<std::string, T>& m);

template <typename T>
inline Json to_json(const std::optional<T>& v) {
    return v.has_value() ? to_json(*v) : Json::null();
}

template <typename T>
inline Json to_json(const std::vector<T>& vec) {
    Json arr = Json::array();
    for (const auto& it : vec) arr.push_back(to_json(it));
    return arr;
}

template <typename T>
inline Json to_json(const std::map<std::string, T>& m) {
    Json obj = Json::object();
    for (const auto& kv : m) obj.set(kv.first, to_json(kv.second));
    return obj;
}

template <typename T>
inline Json to_json(const std::unordered_map<std::string, T>& m) {
    Json obj = Json::object();
    for (const auto& kv : m) obj.set(kv.first, to_json(kv.second));
    return obj;
}

template <typename T, typename Enable = void>
struct JsonCodec;

template <>
struct JsonCodec<Json> {
    static Json decode(const Json& j) { return j; }
};

template <>
struct JsonCodec<bool> {
    static bool decode(const Json& j) { return j.as_bool(); }
};

template <typename T>
struct JsonCodec<T, std::enable_if_t<std::is_integral_v<T> && !std::is_same_v<T, bool>>> {
    static T decode(const Json& j) { return static_cast<T>(j.as_int()); }
};

template <typename T>
struct JsonCodec<T, std::enable_if_t<std::is_floating_point_v<T>>> {
    static T decode(const Json& j) { return static_cast<T>(j.as_double()); }
};

template <>
struct JsonCodec<std::string> {
    static std::string decode(const Json& j) { return j.as_string_strict(); }
};

template <typename T>
struct JsonCodec<std::optional<T>> {
    static std::optional<T> decode(const Json& j) {
        if (j.is_null()) return std::nullopt;
        return JsonCodec<T>::decode(j);
    }
};

template <typename T>
struct JsonCodec<std::vector<T>> {
    static std::vector<T> decode(const Json& j) {
        if (!j.is_array()) throw std::runtime_error("expected array");
        std::vector<T> out;
        size_t n = j.size();
        out.reserve(n);
        for (size_t i = 0; i < n; ++i) out.push_back(JsonCodec<T>::decode(j.at_index(i)));
        return out;
    }
};

template <typename T>
struct JsonCodec<std::map<std::string, T>> {
    static std::map<std::string, T> decode(const Json& j) {
        if (!j.is_object()) throw std::runtime_error("expected object");
        std::map<std::string, T> out;
        size_t n = pdd_json_object_len(j.raw());
        for (size_t i = 0; i < n; ++i) {
            const char* k = pdd_json_object_key_at(j.raw(), i);
            const pdd_json_t* v = pdd_json_object_val_at(j.raw(), i);
            out.emplace(k ? k : "", JsonCodec<T>::decode(Json::from_borrowed(v)));
        }
        return out;
    }
};

template <typename T>
struct JsonCodec<std::unordered_map<std::string, T>> {
    static std::unordered_map<std::string, T> decode(const Json& j) {
        if (!j.is_object()) throw std::runtime_error("expected object");
        std::unordered_map<std::string, T> out;
        size_t n = pdd_json_object_len(j.raw());
        for (size_t i = 0; i < n; ++i) {
            const char* k = pdd_json_object_key_at(j.raw(), i);
            const pdd_json_t* v = pdd_json_object_val_at(j.raw(), i);
            out.emplace(k ? k : "", JsonCodec<T>::decode(Json::from_borrowed(v)));
        }
        return out;
    }
};

template <typename T>
inline T from_json(const Json& j) {
    return JsonCodec<T>::decode(j);
}

namespace detail {
inline void throw_pending_door_error() {
    std::string code = pdd_door_last_error_code() ? pdd_door_last_error_code() : "door-application-error";
    bool declared = pdd_door_last_error_declared() != 0;
    std::string msg = pdd_door_last_error_message() ? pdd_door_last_error_message() : "";
    Json det = pdd_door_last_error_details() ? Json::from_borrowed(pdd_door_last_error_details()) : Json::null();
    pdd_door_clear_error();
    throw DoorError(std::move(code), declared, std::move(msg), std::move(det));
}

template <typename E>
[[noreturn]] inline void throw_typed_error(const std::string& msg) {
    if constexpr (std::is_constructible_v<E, std::string>) {
        throw E(msg);
    } else if constexpr (std::is_constructible_v<E, const char*>) {
        throw E(msg.c_str());
    } else if constexpr (std::is_default_constructible_v<E>) {
        throw E();
    } else {
        throw DoorError("door-application-error", false, msg);
    }
}

template <typename T, typename = void>
struct HasWhat : std::false_type {};

template <typename T>
struct HasWhat<T, std::void_t<decltype(std::declval<const T&>().what())>> : std::true_type {};

template <typename E>
inline std::string extract_error_message(const E& e) {
    if constexpr (std::is_base_of_v<std::exception, E> || HasWhat<E>::value) {
        const char* w = e.what();
        return w ? std::string(w) : std::string();
    } else {
        return std::string();
    }
}
} // namespace detail

inline Json invoke(const std::string& prompt, const std::string& op, const Json& input = Json::object()) {
    pdd_json_t* r = pdd_door_invoke(prompt.c_str(), op.c_str(), input.raw());
    if (pdd_door_has_error()) {
        if (r) pdd_json_free(r);
        detail::throw_pending_door_error();
    }
    return Json::from_owned(r);
}

inline Json port(const std::string& op, const Json& args = Json::object()) {
    pdd_json_t* r = pdd_door_port(op.c_str(), args.raw());
    if (pdd_door_has_error()) {
        if (r) pdd_json_free(r);
        detail::throw_pending_door_error();
    }
    return Json::from_owned(r);
}

inline Json sql_local_query(const std::string& resource, const std::string& sql, const Json& params = Json::array()) {
    pdd_json_t* r = pdd_door_sql_local_query(resource.c_str(), sql.c_str(), params.raw());
    if (pdd_door_has_error()) {
        if (r) pdd_json_free(r);
        detail::throw_pending_door_error();
    }
    return Json::from_owned(r);
}

inline Json sql_execute(const std::string& resource, const std::string& statement, const Json& params = Json::array()) {
    pdd_json_t* r = pdd_door_sql_execute(resource.c_str(), statement.c_str(), params.raw());
    if (pdd_door_has_error()) {
        if (r) pdd_json_free(r);
        detail::throw_pending_door_error();
    }
    return Json::from_owned(r);
}

inline Json kv_get(const std::string& key) {
    pdd_json_t* r = pdd_door_kv_get(key.c_str());
    if (pdd_door_has_error()) {
        if (r) pdd_json_free(r);
        detail::throw_pending_door_error();
    }
    return Json::from_owned(r);
}

inline Json kv_set(const std::string& key, const Json& value) {
    pdd_json_t* r = pdd_door_kv_set(key.c_str(), value.raw());
    if (pdd_door_has_error()) {
        if (r) pdd_json_free(r);
        detail::throw_pending_door_error();
    }
    return Json::from_owned(r);
}

inline Json kv_delete(const std::string& key) {
    pdd_json_t* r = pdd_door_kv_delete(key.c_str());
    if (pdd_door_has_error()) {
        if (r) pdd_json_free(r);
        detail::throw_pending_door_error();
    }
    return Json::from_owned(r);
}

inline Json collection_list(const std::string& collection) {
    pdd_json_t* r = pdd_door_collection_list(collection.c_str());
    if (pdd_door_has_error()) {
        if (r) pdd_json_free(r);
        detail::throw_pending_door_error();
    }
    return Json::from_owned(r);
}

inline Json collection_put(const std::string& collection, const std::string& key, const Json& value) {
    pdd_json_t* r = pdd_door_collection_put(collection.c_str(), key.c_str(), value.raw());
    if (pdd_door_has_error()) {
        if (r) pdd_json_free(r);
        detail::throw_pending_door_error();
    }
    return Json::from_owned(r);
}

inline Json collection_delete(const std::string& collection, const std::string& key) {
    pdd_json_t* r = pdd_door_collection_delete(collection.c_str(), key.c_str());
    if (pdd_door_has_error()) {
        if (r) pdd_json_free(r);
        detail::throw_pending_door_error();
    }
    return Json::from_owned(r);
}

inline Json collection_append(const std::string& collection, const Json& value) {
    pdd_json_t* r = pdd_door_collection_append(collection.c_str(), value.raw());
    if (pdd_door_has_error()) {
        if (r) pdd_json_free(r);
        detail::throw_pending_door_error();
    }
    return Json::from_owned(r);
}

inline Json compute(const std::string& name, const Json& input) {
    pdd_json_t* r = pdd_door_compute(name.c_str(), input.raw());
    if (pdd_door_has_error()) {
        if (r) pdd_json_free(r);
        detail::throw_pending_door_error();
    }
    return Json::from_owned(r);
}

inline std::string clock_now() {
    char* s = pdd_door_clock_now();
    if (pdd_door_has_error()) {
        if (s) std::free(s);
        detail::throw_pending_door_error();
    }
    if (!s) return std::string();
    std::string out(s);
    std::free(s);
    return out;
}

inline std::optional<std::string> fixed_time() {
    const char* s = pdd_door_fixed_time();
    if (!s) return std::nullopt;
    return std::string(s);
}

inline std::chrono::system_clock::time_point system_clock_now() {
    if (pdd_door_fixed_time() != nullptr) {
        auto dur = std::chrono::seconds(pdd_door_epoch_sec()) +
                   std::chrono::nanoseconds(pdd_door_epoch_nsec());
        return std::chrono::system_clock::time_point(
            std::chrono::duration_cast<std::chrono::system_clock::duration>(dur));
    }
    return std::chrono::system_clock::now();
}

} // namespace pdd

#endif /* PDD_DOOR_HPP */
"##;

const PDD_DOOR_RUNTIME_C: &str = r##"#ifndef _WIN32
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#ifndef _DEFAULT_SOURCE
#define _DEFAULT_SOURCE
#endif
#if defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)
#define _DARWIN_C_SOURCE
#endif
#endif

#include "pdd_door.h"

#include <ctype.h>
#include <errno.h>
#include <limits.h>
#include <math.h>
#include <setjmp.h>
#include <signal.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef _WIN32
#ifndef _WIN32_WINNT
#define _WIN32_WINNT 0x0600
#endif
#include <fcntl.h>
#include <io.h>
#include <sys/stat.h>
#include <wchar.h>
#include <windows.h>
#else
#include <fcntl.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <unistd.h>
#endif

#define PDD_VERSION "pdd.door.v2"
#define PDD_FRAME_LIMIT (1024 * 1024)
#define PDD_MAX_DEPTH 64
#define PDD_MAX_REENTRY 32
#define PDD_MAX_SAFE_INT ((int64_t)9007199254740991LL)
#define PDD_MAX_HASHED_FILES 256
#define PDD_MAX_HASHED_FILE_BYTES (16ULL * 1024ULL * 1024ULL)
#define PDD_MAX_TOTAL_HASHED_BYTES (32ULL * 1024ULL * 1024ULL)

/* ============================================================================
 * JSON DOM Implementation
 * ============================================================================ */

struct pdd_json {
    pdd_json_type_t type;
    int bool_val;
    int64_t int_val;
    double num_val;
    char* str_val;
    size_t str_len;
    struct pdd_json** items;
    char** keys;
    size_t len;
    size_t cap;
};

static char* pdd_strdup_n(const char* s, size_t n) {
    char* out = (char*)malloc(n + 1);
    if (!out) return NULL;
    if (n > 0 && s) memcpy(out, s, n);
    out[n] = '\0';
    return out;
}

static char* pdd_strdup(const char* s) {
    if (!s) return NULL;
    return pdd_strdup_n(s, strlen(s));
}

static pdd_json_t* pdd_json_alloc(pdd_json_type_t t) {
    pdd_json_t* v = (pdd_json_t*)calloc(1, sizeof(pdd_json_t));
    if (v) v->type = t;
    return v;
}

pdd_json_t* pdd_json_null(void) { return pdd_json_alloc(PDD_JSON_NULL); }

pdd_json_t* pdd_json_bool(int b) {
    pdd_json_t* v = pdd_json_alloc(PDD_JSON_BOOL);
    if (v) v->bool_val = b ? 1 : 0;
    return v;
}

pdd_json_t* pdd_json_int(int64_t n) {
    pdd_json_t* v = pdd_json_alloc(PDD_JSON_INT);
    if (v) {
        v->int_val = n;
        v->num_val = (double)n;
    }
    return v;
}

pdd_json_t* pdd_json_double(double d) {
    pdd_json_t* v = pdd_json_alloc(PDD_JSON_DOUBLE);
    if (v) v->num_val = d;
    return v;
}

pdd_json_t* pdd_json_string_n(const char* s, size_t len) {
    pdd_json_t* v = pdd_json_alloc(PDD_JSON_STRING);
    if (!v) return NULL;
    v->str_val = pdd_strdup_n(s ? s : "", len);
    if (!v->str_val) {
        free(v);
        return NULL;
    }
    v->str_len = len;
    return v;
}

pdd_json_t* pdd_json_string(const char* s) {
    if (!s) return pdd_json_null();
    return pdd_json_string_n(s, strlen(s));
}

pdd_json_t* pdd_json_array(void) { return pdd_json_alloc(PDD_JSON_ARRAY); }
pdd_json_t* pdd_json_object(void) { return pdd_json_alloc(PDD_JSON_OBJECT); }

void pdd_json_free(pdd_json_t* v) {
    if (!v) return;
    if (v->type == PDD_JSON_STRING) {
        free(v->str_val);
    } else if (v->type == PDD_JSON_ARRAY) {
        for (size_t i = 0; i < v->len; ++i) pdd_json_free(v->items[i]);
        free(v->items);
    } else if (v->type == PDD_JSON_OBJECT) {
        for (size_t i = 0; i < v->len; ++i) {
            free(v->keys[i]);
            pdd_json_free(v->items[i]);
        }
        free(v->keys);
        free(v->items);
    }
    free(v);
}

static pdd_json_t* pdd_json_clone_depth(const pdd_json_t* v, int depth) {
    if (!v || depth > PDD_MAX_DEPTH) return pdd_json_null();
    switch (v->type) {
        case PDD_JSON_NULL: return pdd_json_null();
        case PDD_JSON_BOOL: return pdd_json_bool(v->bool_val);
        case PDD_JSON_INT: return pdd_json_int(v->int_val);
        case PDD_JSON_DOUBLE: return pdd_json_double(v->num_val);
        case PDD_JSON_STRING: return pdd_json_string_n(v->str_val, v->str_len);
        case PDD_JSON_ARRAY: {
            pdd_json_t* arr = pdd_json_array();
            if (!arr) return NULL;
            for (size_t i = 0; i < v->len; ++i) {
                pdd_json_array_push(arr, pdd_json_clone_depth(v->items[i], depth + 1));
            }
            return arr;
        }
        case PDD_JSON_OBJECT: {
            pdd_json_t* obj = pdd_json_object();
            if (!obj) return NULL;
            for (size_t i = 0; i < v->len; ++i) {
                pdd_json_object_set(obj, v->keys[i], pdd_json_clone_depth(v->items[i], depth + 1));
            }
            return obj;
        }
    }
    return pdd_json_null();
}

pdd_json_t* pdd_json_clone(const pdd_json_t* v) {
    return pdd_json_clone_depth(v, 0);
}

int pdd_json_array_push(pdd_json_t* arr, pdd_json_t* item) {
    if (!arr || arr->type != PDD_JSON_ARRAY || !item) {
        pdd_json_free(item);
        return -1;
    }
    if (arr->len == arr->cap) {
        if (arr->cap > SIZE_MAX / (2 * sizeof(pdd_json_t*))) {
            pdd_json_free(item);
            return -1;
        }
        size_t next_cap = arr->cap ? arr->cap * 2 : 8;
        pdd_json_t** next_items = (pdd_json_t**)realloc(arr->items, next_cap * sizeof(pdd_json_t*));
        if (!next_items) {
            pdd_json_free(item);
            return -1;
        }
        arr->items = next_items;
        arr->cap = next_cap;
    }
    arr->items[arr->len++] = item;
    return 0;
}

int pdd_json_object_set(pdd_json_t* obj, const char* key, pdd_json_t* val) {
    if (!obj || obj->type != PDD_JSON_OBJECT || !key || !val) {
        pdd_json_free(val);
        return -1;
    }
    for (size_t i = 0; i < obj->len; ++i) {
        if (strcmp(obj->keys[i], key) == 0) {
            pdd_json_free(obj->items[i]);
            obj->items[i] = val;
            return 0;
        }
    }
    if (obj->len == obj->cap) {
        if (obj->cap > SIZE_MAX / (2 * sizeof(pdd_json_t*)) ||
            obj->cap > SIZE_MAX / (2 * sizeof(char*))) {
            pdd_json_free(val);
            return -1;
        }
        size_t next_cap = obj->cap ? obj->cap * 2 : 8;
        char** next_keys = (char**)realloc(obj->keys, next_cap * sizeof(char*));
        if (!next_keys) {
            pdd_json_free(val);
            return -1;
        }
        obj->keys = next_keys;
        pdd_json_t** next_items = (pdd_json_t**)realloc(obj->items, next_cap * sizeof(pdd_json_t*));
        if (!next_items) {
            pdd_json_free(val);
            return -1;
        }
        obj->items = next_items;
        obj->cap = next_cap;
    }
    char* kdup = pdd_strdup(key);
    if (!kdup) {
        pdd_json_free(val);
        return -1;
    }
    obj->keys[obj->len] = kdup;
    obj->items[obj->len] = val;
    obj->len++;
    return 0;
}

pdd_json_type_t pdd_json_type(const pdd_json_t* v) { return v ? v->type : PDD_JSON_NULL; }
int pdd_json_is_null(const pdd_json_t* v) { return !v || v->type == PDD_JSON_NULL; }

int pdd_json_as_bool(const pdd_json_t* v, int fallback) {
    if (!v || v->type != PDD_JSON_BOOL) return fallback;
    return v->bool_val;
}

int64_t pdd_json_as_int(const pdd_json_t* v, int64_t fallback) {
    if (!v) return fallback;
    if (v->type == PDD_JSON_INT) return v->int_val;
    if (v->type == PDD_JSON_DOUBLE) return (int64_t)v->num_val;
    return fallback;
}

double pdd_json_as_double(const pdd_json_t* v, double fallback) {
    if (!v) return fallback;
    if (v->type == PDD_JSON_DOUBLE) return v->num_val;
    if (v->type == PDD_JSON_INT) return (double)v->int_val;
    return fallback;
}

const char* pdd_json_as_string(const pdd_json_t* v) {
    if (!v || v->type != PDD_JSON_STRING) return NULL;
    return v->str_val;
}

size_t pdd_json_as_string_len(const pdd_json_t* v) {
    if (!v || v->type != PDD_JSON_STRING) return 0;
    return v->str_len;
}

size_t pdd_json_array_len(const pdd_json_t* arr) {
    return (arr && arr->type == PDD_JSON_ARRAY) ? arr->len : 0;
}

const pdd_json_t* pdd_json_array_get(const pdd_json_t* arr, size_t idx) {
    if (!arr || arr->type != PDD_JSON_ARRAY || idx >= arr->len) return NULL;
    return arr->items[idx];
}

size_t pdd_json_object_len(const pdd_json_t* obj) {
    return (obj && obj->type == PDD_JSON_OBJECT) ? obj->len : 0;
}

const pdd_json_t* pdd_json_object_get(const pdd_json_t* obj, const char* key) {
    if (!obj || obj->type != PDD_JSON_OBJECT || !key) return NULL;
    for (size_t i = 0; i < obj->len; ++i) {
        if (strcmp(obj->keys[i], key) == 0) return obj->items[i];
    }
    return NULL;
}

int pdd_json_object_has(const pdd_json_t* obj, const char* key) {
    return pdd_json_object_get(obj, key) != NULL;
}

const char* pdd_json_object_key_at(const pdd_json_t* obj, size_t idx) {
    if (!obj || obj->type != PDD_JSON_OBJECT || idx >= obj->len) return NULL;
    return obj->keys[idx];
}

const pdd_json_t* pdd_json_object_val_at(const pdd_json_t* obj, size_t idx) {
    if (!obj || obj->type != PDD_JSON_OBJECT || idx >= obj->len) return NULL;
    return obj->items[idx];
}

/* Dynamic byte buffer for JSON parsing/stringifying */
typedef struct {
    char* data;
    size_t len;
    size_t cap;
    size_t limit;
    int overflow;
} pdd_buf_t;

static void pdd_buf_init(pdd_buf_t* b, size_t limit) {
    b->data = NULL;
    b->len = 0;
    b->cap = 0;
    b->limit = limit;
    b->overflow = 0;
}

static void pdd_buf_free(pdd_buf_t* b) {
    free(b->data);
    b->data = NULL;
    b->len = 0;
    b->cap = 0;
}

static const char* pdd_json_as_cstr_exact(const pdd_json_t* v) {
    if (!v || v->type != PDD_JSON_STRING || !v->str_val) return NULL;
    if (strlen(v->str_val) != v->str_len) return NULL;
    return v->str_val;
}

static int pdd_buf_reserve(pdd_buf_t* b, size_t add) {
    if (b->overflow) return -1;
    if (add > SIZE_MAX - b->len - 1) {
        b->overflow = 1;
        return -1;
    }
    if (b->limit > 0 && add > b->limit - b->len) {
        b->overflow = 1;
        return -1;
    }
    if (b->len + add + 1 <= b->cap) return 0;
    size_t next = b->cap ? b->cap : 64;
    while (next < b->len + add + 1) {
        if (next > SIZE_MAX / 2) {
            next = b->len + add + 1;
            break;
        }
        next *= 2;
    }
    if (b->limit > 0 && next > b->limit + 1) next = b->limit + 1;
    char* p = (char*)realloc(b->data, next);
    if (!p) {
        b->overflow = 1;
        return -1;
    }
    b->data = p;
    b->cap = next;
    return 0;
}

static int pdd_buf_put(pdd_buf_t* b, char c) {
    if (pdd_buf_reserve(b, 1) != 0) return -1;
    b->data[b->len++] = c;
    b->data[b->len] = '\0';
    return 0;
}

static int pdd_buf_puts_n(pdd_buf_t* b, const char* s, size_t n) {
    if (pdd_buf_reserve(b, n) != 0) return -1;
    if (n > 0) memcpy(b->data + b->len, s, n);
    b->len += n;
    b->data[b->len] = '\0';
    return 0;
}

static int pdd_buf_puts(pdd_buf_t* b, const char* s) {
    return pdd_buf_puts_n(b, s, strlen(s));
}

/* Strict RFC 8259 JSON parser */
typedef struct {
    const char* s;
    size_t len;
    size_t pos;
    int depth;
} pdd_parser_t;

static void pdd_skip_ws(pdd_parser_t* p) {
    while (p->pos < p->len) {
        char c = p->s[p->pos];
        if (c == ' ' || c == '\t' || c == '\n' || c == '\r') p->pos++;
        else break;
    }
}

static int pdd_hex4(const char* s, uint32_t* out) {
    uint32_t v = 0;
    for (int i = 0; i < 4; ++i) {
        unsigned char c = (unsigned char)s[i];
        v <<= 4;
        if (c >= '0' && c <= '9') v |= (uint32_t)(c - '0');
        else if (c >= 'a' && c <= 'f') v |= (uint32_t)(c - 'a' + 10);
        else if (c >= 'A' && c <= 'F') v |= (uint32_t)(c - 'A' + 10);
        else return -1;
    }
    *out = v;
    return 0;
}

static int pdd_emit_utf8(pdd_buf_t* b, uint32_t cp) {
    if (cp <= 0x7F) {
        return pdd_buf_put(b, (char)cp);
    } else if (cp <= 0x7FF) {
        char tmp[2];
        tmp[0] = (char)(0xC0 | (cp >> 6));
        tmp[1] = (char)(0x80 | (cp & 0x3F));
        return pdd_buf_puts_n(b, tmp, 2);
    } else if (cp <= 0xFFFF) {
        char tmp[3];
        tmp[0] = (char)(0xE0 | (cp >> 12));
        tmp[1] = (char)(0x80 | ((cp >> 6) & 0x3F));
        tmp[2] = (char)(0x80 | (cp & 0x3F));
        return pdd_buf_puts_n(b, tmp, 3);
    } else if (cp <= 0x10FFFF) {
        char tmp[4];
        tmp[0] = (char)(0xF0 | (cp >> 18));
        tmp[1] = (char)(0x80 | ((cp >> 12) & 0x3F));
        tmp[2] = (char)(0x80 | ((cp >> 6) & 0x3F));
        tmp[3] = (char)(0x80 | (cp & 0x3F));
        return pdd_buf_puts_n(b, tmp, 4);
    }
    return -1;
}

static int pdd_parse_raw_string(pdd_parser_t* p, char** out_str, size_t* out_len) {
    if (p->pos >= p->len || p->s[p->pos] != '"') return -1;
    p->pos++;
    pdd_buf_t b;
    pdd_buf_init(&b, PDD_FRAME_LIMIT);
    while (p->pos < p->len) {
        unsigned char c = (unsigned char)p->s[p->pos++];
        if (c == '"') {
            if (!b.data) {
                *out_str = pdd_strdup_n("", 0);
                *out_len = 0;
            } else {
                *out_str = b.data;
                *out_len = b.len;
            }
            return *out_str ? 0 : -1;
        }
        if (c < 0x20) {
            pdd_buf_free(&b);
            return -1;
        }
        if (c == '\\') {
            if (p->pos >= p->len) {
                pdd_buf_free(&b);
                return -1;
            }
            char e = p->s[p->pos++];
            switch (e) {
                case '"': if (pdd_buf_put(&b, '"') != 0) goto fail; break;
                case '\\': if (pdd_buf_put(&b, '\\') != 0) goto fail; break;
                case '/': if (pdd_buf_put(&b, '/') != 0) goto fail; break;
                case 'b': if (pdd_buf_put(&b, '\b') != 0) goto fail; break;
                case 'f': if (pdd_buf_put(&b, '\f') != 0) goto fail; break;
                case 'n': if (pdd_buf_put(&b, '\n') != 0) goto fail; break;
                case 'r': if (pdd_buf_put(&b, '\r') != 0) goto fail; break;
                case 't': if (pdd_buf_put(&b, '\t') != 0) goto fail; break;
                case 'u': {
                    if (p->pos + 4 > p->len) goto fail;
                    uint32_t u1 = 0;
                    if (pdd_hex4(p->s + p->pos, &u1) != 0) goto fail;
                    p->pos += 4;
                    if (u1 >= 0xD800 && u1 <= 0xDBFF) {
                        if (p->pos + 6 > p->len || p->s[p->pos] != '\\' || p->s[p->pos + 1] != 'u') goto fail;
                        uint32_t u2 = 0;
                        if (pdd_hex4(p->s + p->pos + 2, &u2) != 0) goto fail;
                        if (u2 < 0xDC00 || u2 > 0xDFFF) goto fail;
                        p->pos += 6;
                        uint32_t cp = 0x10000 + (((u1 - 0xD800) << 10) | (u2 - 0xDC00));
                        if (pdd_emit_utf8(&b, cp) != 0) goto fail;
                    } else if (u1 >= 0xDC00 && u1 <= 0xDFFF) {
                        goto fail;
                    } else {
                        if (pdd_emit_utf8(&b, u1) != 0) goto fail;
                    }
                    break;
                }
                default: goto fail;
            }
        } else {
            if (pdd_buf_put(&b, (char)c) != 0) goto fail;
        }
    }
fail:
    pdd_buf_free(&b);
    return -1;
}

static pdd_json_t* pdd_parse_value(pdd_parser_t* p);

static pdd_json_t* pdd_parse_number(pdd_parser_t* p) {
    size_t start = p->pos;
    if (p->pos < p->len && p->s[p->pos] == '-') p->pos++;
    if (p->pos >= p->len) return NULL;
    if (p->s[p->pos] == '0') {
        p->pos++;
        if (p->pos < p->len && isdigit((unsigned char)p->s[p->pos])) return NULL;
    } else if (isdigit((unsigned char)p->s[p->pos])) {
        while (p->pos < p->len && isdigit((unsigned char)p->s[p->pos])) p->pos++;
    } else {
        return NULL;
    }
    int is_float = 0;
    if (p->pos < p->len && p->s[p->pos] == '.') {
        is_float = 1;
        p->pos++;
        if (p->pos >= p->len || !isdigit((unsigned char)p->s[p->pos])) return NULL;
        while (p->pos < p->len && isdigit((unsigned char)p->s[p->pos])) p->pos++;
    }
    if (p->pos < p->len && (p->s[p->pos] == 'e' || p->s[p->pos] == 'E')) {
        is_float = 1;
        p->pos++;
        if (p->pos < p->len && (p->s[p->pos] == '+' || p->s[p->pos] == '-')) p->pos++;
        if (p->pos >= p->len || !isdigit((unsigned char)p->s[p->pos])) return NULL;
        while (p->pos < p->len && isdigit((unsigned char)p->s[p->pos])) p->pos++;
    }
    size_t nlen = p->pos - start;
    if (nlen == 0 || nlen > 128) return NULL;
    char tmp[130];
    memcpy(tmp, p->s + start, nlen);
    tmp[nlen] = '\0';
    if (!is_float) {
        errno = 0;
        char* endp = NULL;
        long long v = strtoll(tmp, &endp, 10);
        if (errno == 0 && endp && *endp == '\0') {
            return pdd_json_int((int64_t)v);
        }
    }
    errno = 0;
    char* endp = NULL;
    double d = strtod(tmp, &endp);
    if (!endp || *endp != '\0' || !isfinite(d)) return NULL;
    if (errno == ERANGE && (d == HUGE_VAL || d == -HUGE_VAL)) return NULL;
    return pdd_json_double(d);
}

static pdd_json_t* pdd_parse_array(pdd_parser_t* p) {
    if (p->depth >= PDD_MAX_DEPTH) return NULL;
    p->depth++;
    p->pos++; /* '[' */
    pdd_json_t* arr = pdd_json_array();
    if (!arr) return NULL;
    pdd_skip_ws(p);
    if (p->pos < p->len && p->s[p->pos] == ']') {
        p->pos++;
        p->depth--;
        return arr;
    }
    while (p->pos < p->len) {
        pdd_skip_ws(p);
        pdd_json_t* item = pdd_parse_value(p);
        if (!item) {
            pdd_json_free(arr);
            return NULL;
        }
        if (pdd_json_array_push(arr, item) != 0) {
            pdd_json_free(arr);
            return NULL;
        }
        pdd_skip_ws(p);
        if (p->pos < p->len && p->s[p->pos] == ',') {
            p->pos++;
            continue;
        }
        if (p->pos < p->len && p->s[p->pos] == ']') {
            p->pos++;
            p->depth--;
            return arr;
        }
        break;
    }
    pdd_json_free(arr);
    return NULL;
}

static pdd_json_t* pdd_parse_object(pdd_parser_t* p) {
    if (p->depth >= PDD_MAX_DEPTH) return NULL;
    p->depth++;
    p->pos++; /* '{' */
    pdd_json_t* obj = pdd_json_object();
    if (!obj) return NULL;
    pdd_skip_ws(p);
    if (p->pos < p->len && p->s[p->pos] == '}') {
        p->pos++;
        p->depth--;
        return obj;
    }
    while (p->pos < p->len) {
        pdd_skip_ws(p);
        char* key = NULL;
        size_t klen = 0;
        if (pdd_parse_raw_string(p, &key, &klen) != 0) {
            pdd_json_free(obj);
            return NULL;
        }
        /* Reject embedded NUL bytes in object keys and reject duplicate object keys fail-closed. */
        if (strlen(key) != klen || pdd_json_object_has(obj, key)) {
            free(key);
            pdd_json_free(obj);
            return NULL;
        }
        pdd_skip_ws(p);
        if (p->pos >= p->len || p->s[p->pos] != ':') {
            free(key);
            pdd_json_free(obj);
            return NULL;
        }
        p->pos++;
        pdd_skip_ws(p);
        pdd_json_t* val = pdd_parse_value(p);
        if (!val) {
            free(key);
            pdd_json_free(obj);
            return NULL;
        }
        if (pdd_json_object_set(obj, key, val) != 0) {
            free(key);
            pdd_json_free(obj);
            return NULL;
        }
        free(key);
        pdd_skip_ws(p);
        if (p->pos < p->len && p->s[p->pos] == ',') {
            p->pos++;
            continue;
        }
        if (p->pos < p->len && p->s[p->pos] == '}') {
            p->pos++;
            p->depth--;
            return obj;
        }
        break;
    }
    pdd_json_free(obj);
    return NULL;
}

static pdd_json_t* pdd_parse_value(pdd_parser_t* p) {
    pdd_skip_ws(p);
    if (p->pos >= p->len) return NULL;
    char c = p->s[p->pos];
    if (c == 'n') {
        if (p->pos + 4 <= p->len && memcmp(p->s + p->pos, "null", 4) == 0) {
            p->pos += 4;
            return pdd_json_null();
        }
        return NULL;
    }
    if (c == 't') {
        if (p->pos + 4 <= p->len && memcmp(p->s + p->pos, "true", 4) == 0) {
            p->pos += 4;
            return pdd_json_bool(1);
        }
        return NULL;
    }
    if (c == 'f') {
        if (p->pos + 5 <= p->len && memcmp(p->s + p->pos, "false", 5) == 0) {
            p->pos += 5;
            return pdd_json_bool(0);
        }
        return NULL;
    }
    if (c == '"') {
        char* s = NULL;
        size_t slen = 0;
        if (pdd_parse_raw_string(p, &s, &slen) != 0) return NULL;
        pdd_json_t* v = pdd_json_alloc(PDD_JSON_STRING);
        if (!v) {
            free(s);
            return NULL;
        }
        v->str_val = s;
        v->str_len = slen;
        return v;
    }
    if (c == '[') return pdd_parse_array(p);
    if (c == '{') return pdd_parse_object(p);
    if (c == '-' || isdigit((unsigned char)c)) return pdd_parse_number(p);
    return NULL;
}

pdd_json_t* pdd_json_parse(const char* text, size_t len) {
    if (!text) return NULL;
    pdd_parser_t p;
    p.s = text;
    p.len = len;
    p.pos = 0;
    p.depth = 0;
    pdd_json_t* v = pdd_parse_value(&p);
    if (!v) return NULL;
    pdd_skip_ws(&p);
    if (p.pos != p.len) {
        pdd_json_free(v);
        return NULL;
    }
    return v;
}

/* JSON Serializer (matches serde_json escapes; optional canonical key sorting) */
static int pdd_emit_json_string(pdd_buf_t* b, const char* s, size_t len) {
    if (pdd_buf_put(b, '"') != 0) return -1;
    for (size_t i = 0; i < len; ++i) {
        unsigned char c = (unsigned char)s[i];
        switch (c) {
            case '"': if (pdd_buf_puts_n(b, "\\\"", 2) != 0) return -1; break;
            case '\\': if (pdd_buf_puts_n(b, "\\\\", 2) != 0) return -1; break;
            case '\b': if (pdd_buf_puts_n(b, "\\b", 2) != 0) return -1; break;
            case '\f': if (pdd_buf_puts_n(b, "\\f", 2) != 0) return -1; break;
            case '\n': if (pdd_buf_puts_n(b, "\\n", 2) != 0) return -1; break;
            case '\r': if (pdd_buf_puts_n(b, "\\r", 2) != 0) return -1; break;
            case '\t': if (pdd_buf_puts_n(b, "\\t", 2) != 0) return -1; break;
            default:
                if (c < 0x20) {
                    char esc[7];
                    snprintf(esc, sizeof(esc), "\\u%04x", (unsigned int)c);
                    if (pdd_buf_puts_n(b, esc, 6) != 0) return -1;
                } else {
                    if (pdd_buf_put(b, (char)c) != 0) return -1;
                }
                break;
        }
    }
    return pdd_buf_put(b, '"');
}

typedef struct {
    const char* key;
    const pdd_json_t* val;
} pdd_kv_ref_t;

static int pdd_cmp_kv_ref(const void* a, const void* b) {
    const pdd_kv_ref_t* ka = (const pdd_kv_ref_t*)a;
    const pdd_kv_ref_t* kb = (const pdd_kv_ref_t*)b;
    return strcmp(ka->key, kb->key);
}

static int pdd_emit_json_value(pdd_buf_t* b, const pdd_json_t* v, int canonical, int depth) {
    if (depth > PDD_MAX_DEPTH) return -1;
    if (!v || v->type == PDD_JSON_NULL) return pdd_buf_puts_n(b, "null", 4);
    switch (v->type) {
        case PDD_JSON_BOOL:
            return v->bool_val ? pdd_buf_puts_n(b, "true", 4) : pdd_buf_puts_n(b, "false", 5);
        case PDD_JSON_INT: {
            char tmp[32];
            int n = snprintf(tmp, sizeof(tmp), "%lld", (long long)v->int_val);
            return (n > 0 && (size_t)n < sizeof(tmp)) ? pdd_buf_puts_n(b, tmp, (size_t)n) : -1;
        }
        case PDD_JSON_DOUBLE: {
            if (!isfinite(v->num_val)) return -1;
            char tmp[64];
            int n = snprintf(tmp, sizeof(tmp), "%.17g", v->num_val);
            if (n <= 0 || (size_t)n >= sizeof(tmp)) return -1;
            /* Match JSON float form when round-tripping if needed */
            return pdd_buf_puts_n(b, tmp, (size_t)n);
        }
        case PDD_JSON_STRING:
            return pdd_emit_json_string(b, v->str_val ? v->str_val : "", v->str_len);
        case PDD_JSON_ARRAY:
            if (pdd_buf_put(b, '[') != 0) return -1;
            for (size_t i = 0; i < v->len; ++i) {
                if (i > 0 && pdd_buf_put(b, ',') != 0) return -1;
                if (pdd_emit_json_value(b, v->items[i], canonical, depth + 1) != 0) return -1;
            }
            return pdd_buf_put(b, ']');
        case PDD_JSON_OBJECT: {
            if (pdd_buf_put(b, '{') != 0) return -1;
            if (canonical && v->len > 1) {
                pdd_kv_ref_t* refs = (pdd_kv_ref_t*)malloc(v->len * sizeof(pdd_kv_ref_t));
                if (!refs) return -1;
                for (size_t i = 0; i < v->len; ++i) {
                    refs[i].key = v->keys[i];
                    refs[i].val = v->items[i];
                }
                qsort(refs, v->len, sizeof(pdd_kv_ref_t), pdd_cmp_kv_ref);
                for (size_t i = 0; i < v->len; ++i) {
                    if (i > 0 && pdd_buf_put(b, ',') != 0) { free(refs); return -1; }
                    if (pdd_emit_json_string(b, refs[i].key, strlen(refs[i].key)) != 0) { free(refs); return -1; }
                    if (pdd_buf_put(b, ':') != 0) { free(refs); return -1; }
                    if (pdd_emit_json_value(b, refs[i].val, canonical, depth + 1) != 0) { free(refs); return -1; }
                }
                free(refs);
            } else {
                for (size_t i = 0; i < v->len; ++i) {
                    if (i > 0 && pdd_buf_put(b, ',') != 0) return -1;
                    if (pdd_emit_json_string(b, v->keys[i], strlen(v->keys[i])) != 0) return -1;
                    if (pdd_buf_put(b, ':') != 0) return -1;
                    if (pdd_emit_json_value(b, v->items[i], canonical, depth + 1) != 0) return -1;
                }
            }
            return pdd_buf_put(b, '}');
        }
        default:
            return -1;
    }
}

static char* pdd_json_stringify_impl(const pdd_json_t* v, int canonical, size_t limit) {
    pdd_buf_t b;
    pdd_buf_init(&b, limit);
    if (pdd_emit_json_value(&b, v, canonical, 0) != 0) {
        pdd_buf_free(&b);
        return NULL;
    }
    if (!b.data) return pdd_strdup("null");
    return b.data;
}

char* pdd_json_stringify(const pdd_json_t* v) {
    return pdd_json_stringify_impl(v, 0, PDD_FRAME_LIMIT - 1);
}

/* ============================================================================
 * FIPS 180-4 SHA-256 (Zero External Dependencies)
 * ============================================================================ */

static const uint32_t PDD_SHA256_K[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u, 0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u, 0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu, 0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u, 0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u, 0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u, 0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u, 0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u, 0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

static uint32_t pdd_rotr32(uint32_t x, uint32_t n) { return (x >> n) | (x << (32 - n)); }

typedef struct {
    uint32_t h[8];
    uint64_t total_bytes;
    unsigned char buf[64];
    size_t buf_len;
} pdd_sha256_ctx_t;

static void pdd_sha256_transform(pdd_sha256_ctx_t* ctx, const unsigned char block[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; ++i) {
        size_t j = (size_t)i * 4;
        w[i] = ((uint32_t)block[j] << 24) | ((uint32_t)block[j + 1] << 16) |
               ((uint32_t)block[j + 2] << 8) | (uint32_t)block[j + 3];
    }
    for (int i = 16; i < 64; ++i) {
        uint32_t s0 = pdd_rotr32(w[i - 15], 7) ^ pdd_rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
        uint32_t s1 = pdd_rotr32(w[i - 2], 17) ^ pdd_rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = ctx->h[0], b = ctx->h[1], c = ctx->h[2], d = ctx->h[3];
    uint32_t e = ctx->h[4], f = ctx->h[5], g = ctx->h[6], hh = ctx->h[7];
    for (int i = 0; i < 64; ++i) {
        uint32_t s1 = pdd_rotr32(e, 6) ^ pdd_rotr32(e, 11) ^ pdd_rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = hh + s1 + ch + PDD_SHA256_K[i] + w[i];
        uint32_t s0 = pdd_rotr32(a, 2) ^ pdd_rotr32(a, 13) ^ pdd_rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = s0 + maj;
        hh = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    ctx->h[0] += a; ctx->h[1] += b; ctx->h[2] += c; ctx->h[3] += d;
    ctx->h[4] += e; ctx->h[5] += f; ctx->h[6] += g; ctx->h[7] += hh;
}

static void pdd_sha256_init(pdd_sha256_ctx_t* ctx) {
    ctx->h[0] = 0x6a09e667u; ctx->h[1] = 0xbb67ae85u;
    ctx->h[2] = 0x3c6ef372u; ctx->h[3] = 0xa54ff53au;
    ctx->h[4] = 0x510e527fu; ctx->h[5] = 0x9b05688cu;
    ctx->h[6] = 0x1f83d9abu; ctx->h[7] = 0x5be0cd19u;
    ctx->total_bytes = 0;
    ctx->buf_len = 0;
}

static void pdd_sha256_update(pdd_sha256_ctx_t* ctx, const unsigned char* data, size_t len) {
    ctx->total_bytes += (uint64_t)len;
    size_t off = 0;
    if (ctx->buf_len > 0) {
        size_t need = 64 - ctx->buf_len;
        if (len < need) {
            memcpy(ctx->buf + ctx->buf_len, data, len);
            ctx->buf_len += len;
            return;
        }
        memcpy(ctx->buf + ctx->buf_len, data, need);
        pdd_sha256_transform(ctx, ctx->buf);
        ctx->buf_len = 0;
        off += need;
    }
    while (off + 64 <= len) {
        pdd_sha256_transform(ctx, data + off);
        off += 64;
    }
    if (off < len) {
        ctx->buf_len = len - off;
        memcpy(ctx->buf, data + off, ctx->buf_len);
    }
}

static void pdd_sha256_final_hex(pdd_sha256_ctx_t* ctx, char out_hex[65]) {
    uint64_t bit_len = ctx->total_bytes * 8ULL;
    unsigned char pad = 0x80u;
    pdd_sha256_update(ctx, &pad, 1);
    unsigned char zero = 0;
    while (ctx->buf_len != 56) {
        pdd_sha256_update(ctx, &zero, 1);
    }
    unsigned char len_be[8];
    for (int i = 0; i < 8; ++i) {
        len_be[i] = (unsigned char)((bit_len >> (56 - i * 8)) & 0xFFu);
    }
    pdd_sha256_update(ctx, len_be, 8);
    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < 8; ++i) {
        for (int j = 0; j < 8; ++j) {
            out_hex[i * 8 + j] = HEX[(ctx->h[i] >> (28 - j * 4)) & 0xFu];
        }
    }
    out_hex[64] = '\0';
}

static void pdd_sha256_hex(const unsigned char* data, size_t len, char out_hex[65]) {
    pdd_sha256_ctx_t ctx;
    pdd_sha256_init(&ctx);
    if (len > 0 && data) pdd_sha256_update(&ctx, data, len);
    pdd_sha256_final_hex(&ctx, out_hex);
}

static int pdd_strcasecmp_ascii(const char* a, const char* b) {
    while (*a && *b) {
        int ca = tolower((unsigned char)*a++);
        int cb = tolower((unsigned char)*b++);
        if (ca != cb) return ca - cb;
    }
    return tolower((unsigned char)*a) - tolower((unsigned char)*b);
}

/* ============================================================================
 * Fixed UTC Clock & RFC 3339 Parser
 * ============================================================================ */

static int g_has_fixed_time = 0;
static int64_t g_fixed_epoch_sec = 0;
static uint32_t g_fixed_epoch_nsec = 0;
static char g_fixed_time_str[128] = {0};

static int pdd_parse_digits(const char* s, size_t len, int64_t* out) {
    int64_t v = 0;
    for (size_t i = 0; i < len; ++i) {
        if (s[i] < '0' || s[i] > '9') return -1;
        v = v * 10 + (s[i] - '0');
    }
    *out = v;
    return 0;
}

static int pdd_parse_utc_rfc3339(const char* ts, int64_t* out_sec, uint32_t* out_nsec) {
    if (!ts) return -1;
    size_t len = strlen(ts);
    if (len < 20 || len >= sizeof(g_fixed_time_str)) return -1;
    if (ts[4] != '-' || ts[7] != '-' || (ts[10] != 'T' && ts[10] != 't') || ts[13] != ':' || ts[16] != ':') {
        return -1;
    }
    int64_t year = 0, month = 0, day = 0, hour = 0, minute = 0, second = 0;
    if (pdd_parse_digits(ts + 0, 4, &year) != 0 ||
        pdd_parse_digits(ts + 5, 2, &month) != 0 ||
        pdd_parse_digits(ts + 8, 2, &day) != 0 ||
        pdd_parse_digits(ts + 11, 2, &hour) != 0 ||
        pdd_parse_digits(ts + 14, 2, &minute) != 0 ||
        pdd_parse_digits(ts + 17, 2, &second) != 0) {
        return -1;
    }
    if (month < 1 || month > 12 || hour < 0 || hour > 23 || minute < 0 || minute > 59 || second < 0 || second > 59) {
        return -1;
    }
    int max_day = 31;
    if (month == 4 || month == 6 || month == 9 || month == 11) max_day = 30;
    else if (month == 2) {
        int leap = ((year % 4 == 0 && year % 100 != 0) || (year % 400 == 0));
        max_day = leap ? 29 : 28;
    }
    if (day < 1 || day > max_day) return -1;

    size_t idx = 19;
    uint32_t nanos = 0;
    if (idx < len && ts[idx] == '.') {
        idx++;
        size_t fstart = idx;
        while (idx < len && ts[idx] >= '0' && ts[idx] <= '9') idx++;
        size_t flen = idx - fstart;
        if (flen == 0 || flen > 9) return -1;
        uint32_t mul = 100000000u;
        for (size_t i = fstart; i < idx; ++i) {
            nanos += (uint32_t)(ts[i] - '0') * mul;
            mul /= 10;
        }
    }
    const char* tz = ts + idx;
    if (!(strcmp(tz, "Z") == 0 || strcmp(tz, "z") == 0 ||
          strcmp(tz, "+00:00") == 0 || strcmp(tz, "-00:00") == 0)) {
        return -1;
    }
    int64_t y = year - (month <= 2 ? 1 : 0);
    int64_t era = (y >= 0 ? y : y - 399) / 400;
    int64_t yoe = y - era * 400;
    int64_t m_adj = (month > 2) ? (month - 3) : (month + 9);
    int64_t doy = (153 * m_adj + 2) / 5 + day - 1;
    int64_t doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    int64_t days = era * 146097 + doe - 719468;
    *out_sec = days * 86400 + hour * 3600 + minute * 60 + second;
    *out_nsec = nanos;
    return 0;
}

const char* pdd_door_fixed_time(void) {
    return g_has_fixed_time ? g_fixed_time_str : NULL;
}

int64_t pdd_door_epoch_sec(void) {
    if (g_has_fixed_time) return g_fixed_epoch_sec;
    return (int64_t)time(NULL);
}

uint32_t pdd_door_epoch_nsec(void) {
    return g_has_fixed_time ? g_fixed_epoch_nsec : 0u;
}

time_t pdd_door_time(time_t* tloc) {
    time_t now = g_has_fixed_time ? (time_t)g_fixed_epoch_sec : time(NULL);
    if (tloc) *tloc = now;
    return now;
}

int pdd_door_timespec_get(struct timespec* ts, int base) {
#if defined(TIME_UTC)
    if (g_has_fixed_time && base == TIME_UTC) {
        if (ts) {
            ts->tv_sec = (time_t)g_fixed_epoch_sec;
            ts->tv_nsec = (long)g_fixed_epoch_nsec;
        }
        return base;
    }
    return timespec_get(ts, base);
#else
    (void)ts;
    (void)base;
    return 0;
#endif
}

#ifndef _WIN32
int pdd_door_gettimeofday(struct timeval* tv, void* tz) {
    if (g_has_fixed_time) {
        if (tv) {
            tv->tv_sec = (time_t)g_fixed_epoch_sec;
            tv->tv_usec = (suseconds_t)(g_fixed_epoch_nsec / 1000u);
        }
        return 0;
    }
    return gettimeofday(tv, tz);
}

int pdd_door_clock_gettime(int clk_id, struct timespec* tp) {
    if (g_has_fixed_time && clk_id == (int)CLOCK_REALTIME) {
        if (tp) {
            tp->tv_sec = (time_t)g_fixed_epoch_sec;
            tp->tv_nsec = (long)g_fixed_epoch_nsec;
        }
        return 0;
    }
    return clock_gettime((clockid_t)clk_id, tp);
}
#endif

/* ============================================================================
 * Wire FD Isolation & NDJSON Transport
 * ============================================================================ */

static int g_wire_in_fd = 0;
static int g_wire_out_fd = 1;
static char g_in_buf[65536];
static size_t g_in_pos = 0;
static size_t g_in_len = 0;

static void pdd_protocol_fail(const char* code) {
    fprintf(stderr, "%s\n", code ? code : "door-invalid-frame");
    fflush(stderr);
    _exit(1);
}

void pdd_door_isolate_stdio(void) {
    fflush(stdout);
    fflush(stderr);
#ifdef _WIN32
#if defined(_MSC_VER)
    _set_abort_behavior(0, _WRITE_ABORT_MSG | _CALL_REPORTFAULT);
#endif
    int win_in = _dup(0);
    int win_out = _dup(1);
    if (win_in < 0 || win_out < 0) pdd_protocol_fail("door-invalid-frame");
    _setmode(win_in, _O_BINARY);
    _setmode(win_out, _O_BINARY);
    HANDLE h_in = (HANDLE)_get_osfhandle(win_in);
    HANDLE h_out = (HANDLE)_get_osfhandle(win_out);
    if (h_in != INVALID_HANDLE_VALUE) SetHandleInformation(h_in, HANDLE_FLAG_INHERIT, 0);
    if (h_out != INVALID_HANDLE_VALUE) SetHandleInformation(h_out, HANDLE_FLAG_INHERIT, 0);
    int nul_fd = _open("NUL", _O_RDONLY);
    if (nul_fd < 0) pdd_protocol_fail("door-invalid-frame");
    if (_dup2(nul_fd, 0) < 0 || _dup2(2, 1) < 0) pdd_protocol_fail("door-invalid-frame");
    _close(nul_fd);
    HANDLE err_h = GetStdHandle(STD_ERROR_HANDLE);
    HANDLE nul_h = CreateFileA("NUL", GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE, NULL, OPEN_EXISTING, 0, NULL);
    if (nul_h != INVALID_HANDLE_VALUE) SetStdHandle(STD_INPUT_HANDLE, nul_h);
    if (err_h != INVALID_HANDLE_VALUE) SetStdHandle(STD_OUTPUT_HANDLE, err_h);
    g_wire_in_fd = win_in;
    g_wire_out_fd = win_out;
#else
    signal(SIGPIPE, SIG_IGN);
    int in_fd = dup(STDIN_FILENO);
    int out_fd = dup(STDOUT_FILENO);
    if (in_fd < 0 || out_fd < 0) pdd_protocol_fail("door-invalid-frame");
    (void)fcntl(in_fd, F_SETFD, FD_CLOEXEC);
    (void)fcntl(out_fd, F_SETFD, FD_CLOEXEC);
    int devnull = open("/dev/null", O_RDONLY);
    if (devnull < 0) pdd_protocol_fail("door-invalid-frame");
    if (dup2(devnull, STDIN_FILENO) < 0 || dup2(STDERR_FILENO, STDOUT_FILENO) < 0) {
        pdd_protocol_fail("door-invalid-frame");
    }
    close(devnull);
    g_wire_in_fd = in_fd;
    g_wire_out_fd = out_fd;
#endif
}

static void pdd_wire_write_all(const char* data, size_t len) {
    size_t written = 0;
    while (written < len) {
#ifdef _WIN32
        int n = _write(g_wire_out_fd, data + written, (unsigned int)(len - written));
#else
        ssize_t n = write(g_wire_out_fd, data + written, len - written);
#endif
        if (n < 0) {
            if (errno == EINTR) continue;
            pdd_protocol_fail("door-invalid-frame");
        }
        if (n == 0) pdd_protocol_fail("door-invalid-frame");
        written += (size_t)n;
    }
}

static void pdd_wire_send(const pdd_json_t* frame) {
    char* text = pdd_json_stringify_impl(frame, 0, PDD_FRAME_LIMIT - 1);
    if (!text) pdd_protocol_fail("door-invalid-frame");
    size_t len = strlen(text);
    if (len + 1 > PDD_FRAME_LIMIT) {
        free(text);
        pdd_protocol_fail("door-invalid-frame");
    }
    pdd_wire_write_all(text, len);
    pdd_wire_write_all("\n", 1);
    free(text);
}

static pdd_json_t* pdd_wire_receive(void) {
    pdd_buf_t line;
    for (;;) {
        pdd_buf_init(&line, PDD_FRAME_LIMIT + 2);
        int got_any = 0;
        int got_nl = 0;
        for (;;) {
            if (g_in_pos == g_in_len) {
#ifdef _WIN32
                int r = _read(g_wire_in_fd, g_in_buf, (unsigned int)sizeof(g_in_buf));
#else
                ssize_t r = read(g_wire_in_fd, g_in_buf, sizeof(g_in_buf));
#endif
                if (r < 0) {
                    if (errno == EINTR) continue;
                    pdd_buf_free(&line);
                    return NULL;
                }
                if (r == 0) break;
                g_in_pos = 0;
                g_in_len = (size_t)r;
            }
            got_any = 1;
            char* nl = (char*)memchr(g_in_buf + g_in_pos, '\n', g_in_len - g_in_pos);
            if (nl) {
                size_t chunk = (size_t)(nl - (g_in_buf + g_in_pos));
                if (pdd_buf_puts_n(&line, g_in_buf + g_in_pos, chunk) != 0) {
                    pdd_buf_free(&line);
                    pdd_protocol_fail("door-invalid-frame");
                }
                g_in_pos += chunk + 1;
                got_nl = 1;
                break;
            } else {
                size_t chunk = g_in_len - g_in_pos;
                if (pdd_buf_puts_n(&line, g_in_buf + g_in_pos, chunk) != 0) {
                    pdd_buf_free(&line);
                    pdd_protocol_fail("door-invalid-frame");
                }
                g_in_pos = g_in_len;
            }
        }
        if (!got_any && !got_nl) {
            pdd_buf_free(&line);
            return NULL;
        }
        if (line.len > 0 && line.data[line.len - 1] == '\r') {
            line.data[--line.len] = '\0';
        }
        if (line.len > PDD_FRAME_LIMIT) {
            pdd_buf_free(&line);
            pdd_protocol_fail("door-invalid-frame");
        }
        if (line.len == 0) {
            pdd_buf_free(&line);
            continue;
        }
        pdd_json_t* val = pdd_json_parse(line.data, line.len);
        pdd_buf_free(&line);
        if (!val || pdd_json_type(val) != PDD_JSON_OBJECT) {
            pdd_json_free(val);
            pdd_protocol_fail("door-invalid-frame");
        }
        return val;
    }
}

/* ============================================================================
 * Error State & Declared Error Registry
 * ============================================================================ */

typedef struct {
    int has_error;
    int declared;
    int error_id;
    char code[160];
    char message[1025];
    pdd_json_t* details;
} pdd_err_state_t;

static pdd_err_state_t g_err = {0};
static char* g_global_declared[256];
static size_t g_global_declared_len = 0;

typedef struct {
    char* prompt;
    char* code;
} pdd_mod_decl_err_t;

static pdd_mod_decl_err_t g_mod_declared[512];
static size_t g_mod_declared_len = 0;

static char g_cur_prompt[512] = {0};

static int pdd_is_valid_error_code(const char* s) {
    if (!s || !s[0]) return 0;
    size_t n = strlen(s);
    if (n > 128) return 0;
    for (size_t i = 0; i < n; ++i) {
        unsigned char c = (unsigned char)s[i];
        if (!(isalnum(c) || c == '_' || c == '-' || c == '.')) return 0;
    }
    return 1;
}

static int pdd_is_code_declared_for(const char* prompt, const char* code) {
    if (!pdd_is_valid_error_code(code) || strncmp(code, "door-", 5) == 0) return 0;
    for (size_t i = 0; i < g_global_declared_len; ++i) {
        if (strcmp(g_global_declared[i], code) == 0) return 1;
    }
    if (prompt && prompt[0]) {
        for (size_t i = 0; i < g_mod_declared_len; ++i) {
            if (strcmp(g_mod_declared[i].prompt, prompt) == 0 &&
                strcmp(g_mod_declared[i].code, code) == 0) {
                return 1;
            }
        }
    }
    return 0;
}

void pdd_door_clear_error(void) {
    g_err.has_error = 0;
    g_err.declared = 0;
    g_err.error_id = 0;
    g_err.code[0] = '\0';
    g_err.message[0] = '\0';
    if (g_err.details) {
        pdd_json_free(g_err.details);
        g_err.details = NULL;
    }
}

/* Per-turn string arena for safe C swapped `const char*` returns across re-entrant calls */
static char** g_arena_ptrs = NULL;
static size_t g_arena_len = 0;
static size_t g_arena_cap = 0;

static void pdd_arena_reset(void) {
    for (size_t i = 0; i < g_arena_len; ++i) free(g_arena_ptrs[i]);
    free(g_arena_ptrs);
    g_arena_ptrs = NULL;
    g_arena_len = 0;
    g_arena_cap = 0;
}

const char* pdd_door_arena_strdup(const char* s, size_t len) {
    char* copy = pdd_strdup_n(s ? s : "", len);
    if (!copy) return NULL;
    if (g_arena_len == g_arena_cap) {
        size_t next = g_arena_cap ? g_arena_cap * 2 : 16;
        char** p = (char**)realloc(g_arena_ptrs, next * sizeof(char*));
        if (!p) {
            free(copy);
            return NULL;
        }
        g_arena_ptrs = p;
        g_arena_cap = next;
    }
    g_arena_ptrs[g_arena_len++] = copy;
    return copy;
}

char* pdd_door_heap_strdup(const char* s, size_t len) {
    return pdd_strdup_n(s ? s : "", len);
}

static void pdd_set_error_internal(const char* code, int declared, int err_id, const char* message, const pdd_json_t* details) {
    /* Copy inputs to local buffers before clearing g_err so callers passing
     * pdd_door_last_error_code()/message()/details() never trigger overlapping strncpy UB. */
    char tmp_code[160];
    char tmp_msg[1025];
    tmp_code[0] = '\0';
    tmp_msg[0] = '\0';
    if (code) {
        size_t n = strlen(code);
        if (n >= sizeof(tmp_code)) n = sizeof(tmp_code) - 1;
        memcpy(tmp_code, code, n);
        tmp_code[n] = '\0';
    }
    if (message) {
        size_t n = strlen(message);
        if (n >= sizeof(tmp_msg)) n = sizeof(tmp_msg) - 1;
        memcpy(tmp_msg, message, n);
        tmp_msg[n] = '\0';
    }
    pdd_json_t* tmp_details = details ? pdd_json_clone(details) : NULL;

    pdd_door_clear_error();
    g_err.has_error = 1;
    g_err.declared = declared ? 1 : 0;
    g_err.error_id = err_id;
    memcpy(g_err.code, tmp_code, sizeof(g_err.code));
    memcpy(g_err.message, tmp_msg, sizeof(g_err.message));
    g_err.details = tmp_details;
}

void pdd_door_set_error(const char* code, const char* message) {
    int decl = pdd_is_code_declared_for(g_cur_prompt, code);
    pdd_set_error_internal(code ? code : "door-application-error", decl, 0, message, NULL);
}

void pdd_door_set_error_with_id(const char* code, int error_id, const char* message) {
    int decl = pdd_is_code_declared_for(g_cur_prompt, code);
    pdd_set_error_internal(code ? code : "door-application-error", decl, error_id, message, NULL);
}

void pdd_door_set_last_error_id(int error_id) {
    if (g_err.has_error) {
        g_err.error_id = error_id;
    }
}

void pdd_door_set_error_id(int error_id, const char* message) {
    for (size_t i = 0; i < pdd_build_module_error_ids_count; ++i) {
        if (strcmp(pdd_build_module_error_ids[i].prompt, g_cur_prompt) == 0 &&
            pdd_build_module_error_ids[i].error_id == error_id) {
            pdd_set_error_internal(pdd_build_module_error_ids[i].code, 1, error_id, message, NULL);
            return;
        }
    }
    for (size_t i = 0; i < pdd_build_module_error_ids_count; ++i) {
        if (pdd_build_module_error_ids[i].error_id == error_id) {
            int decl = pdd_is_code_declared_for(g_cur_prompt, pdd_build_module_error_ids[i].code);
            pdd_set_error_internal(pdd_build_module_error_ids[i].code, decl, error_id, message, NULL);
            return;
        }
    }
    pdd_set_error_internal("door-application-error", 0, error_id, NULL, NULL);
}

void pdd_door_set_error_details(const char* code, const char* message, const pdd_json_t* details) {
    int decl = pdd_is_code_declared_for(g_cur_prompt, code);
    pdd_set_error_internal(code ? code : "door-application-error", decl, 0, message, details);
}

void pdd_door_set_undeclared_error(void) {
    pdd_set_error_internal("door-application-error", 0, 0, NULL, NULL);
}

int pdd_door_has_error(void) { return g_err.has_error; }
int pdd_door_last_error_declared(void) { return g_err.has_error ? g_err.declared : 0; }
const char* pdd_door_last_error_code(void) { return g_err.has_error ? g_err.code : NULL; }
const char* pdd_door_last_error_message(void) { return (g_err.has_error && g_err.message[0]) ? g_err.message : NULL; }
int pdd_door_last_error_id(void) { return g_err.has_error ? g_err.error_id : 0; }
const pdd_json_t* pdd_door_last_error_details(void) { return g_err.has_error ? g_err.details : NULL; }

/* ============================================================================
 * Crash / Signal Isolation
 * ============================================================================ */

static volatile sig_atomic_t g_in_user_call = 0;
static volatile int64_t g_crash_call_id = 0;
static volatile sig_atomic_t g_crash_slot = -1;
#ifndef _WIN32
static sigjmp_buf g_crash_jmp_stack[PDD_MAX_REENTRY + 2];
static uint64_t g_altstack_buf[8192];

static void pdd_crash_signal_handler(int sig) {
    int slot = (int)g_crash_slot;
    if (!g_in_user_call || slot < 0 || slot >= PDD_MAX_REENTRY + 2) {
        signal(sig, SIG_DFL);
        raise(sig);
        return;
    }
    g_in_user_call = 0;
    siglongjmp(g_crash_jmp_stack[slot], sig ? sig : 1);
}

static void pdd_install_crash_handlers(void) {
    stack_t ss;
    ss.ss_sp = g_altstack_buf;
    ss.ss_size = sizeof(g_altstack_buf);
    ss.ss_flags = 0;
    (void)sigaltstack(&ss, NULL);
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = pdd_crash_signal_handler;
    sa.sa_flags = SA_ONSTACK | SA_NODEFER;
    sigemptyset(&sa.sa_mask);
    (void)sigaction(SIGSEGV, &sa, NULL);
    (void)sigaction(SIGFPE, &sa, NULL);
    (void)sigaction(SIGBUS, &sa, NULL);
    (void)sigaction(SIGILL, &sa, NULL);
    (void)sigaction(SIGABRT, &sa, NULL);
}
#else
static jmp_buf g_crash_jmp_stack[PDD_MAX_REENTRY + 2];
static void pdd_crash_signal_handler(int sig) {
    int slot = (int)g_crash_slot;
    if (!g_in_user_call || slot < 0 || slot >= PDD_MAX_REENTRY + 2) {
        signal(sig, SIG_DFL);
        raise(sig);
        return;
    }
    g_in_user_call = 0;
    longjmp(g_crash_jmp_stack[slot], sig ? sig : 1);
}

static void pdd_install_crash_handlers(void) {
    signal(SIGSEGV, pdd_crash_signal_handler);
    signal(SIGFPE, pdd_crash_signal_handler);
    signal(SIGILL, pdd_crash_signal_handler);
    signal(SIGABRT, pdd_crash_signal_handler);
}
#endif

/* 100% async-signal-safe crash frame emitter (zero heap / zero stdio / zero locks). */
static void pdd_emit_crash_error_and_exit(int64_t id) {
    char buf[160];
    size_t pos = 0;
    const char* prefix = "{\"id\":";
    while (*prefix) buf[pos++] = *prefix++;
    char digits[32];
    size_t dlen = 0;
    uint64_t u = (id > 0) ? (uint64_t)id : 0ULL;
    if (u == 0) {
        digits[dlen++] = '0';
    } else {
        while (u > 0 && dlen < sizeof(digits)) {
            digits[dlen++] = (char)('0' + (u % 10ULL));
            u /= 10ULL;
        }
    }
    while (dlen > 0) buf[pos++] = digits[--dlen];
    const char* suffix = ",\"error\":{\"code\":\"door-application-error\",\"declared\":false}}\n";
    while (*suffix && pos < sizeof(buf)) buf[pos++] = *suffix++;
    size_t written = 0;
    while (written < pos) {
#ifdef _WIN32
        int n = _write(g_wire_out_fd, buf + written, (unsigned int)(pos - written));
#else
        ssize_t n = write(g_wire_out_fd, buf + written, pos - written);
#endif
        if (n < 0) {
            if (errno == EINTR) continue;
            break;
        }
        if (n == 0) break;
        written += (size_t)n;
    }
    _exit(1);
}

/* ============================================================================
 * Runtime Setup Fingerprint & SHA-256 File-Hash Verification
 * ============================================================================ */

static int pdd_is_safe_runtime_rel(const char* rel) {
    if (!rel || !rel[0]) return 0;
    size_t len = strlen(rel);
    if (len > 1024) return 0;
    if (rel[0] == '/' || rel[0] == '\\' || rel[len - 1] == '/' || rel[len - 1] == '\\') return 0;
    if (len >= 2 && isalpha((unsigned char)rel[0]) && rel[1] == ':') return 0;
    size_t seg_start = 0;
    for (size_t i = 0; i <= len; ++i) {
        if (i == len || rel[i] == '/' || rel[i] == '\\') {
            size_t slen = i - seg_start;
            if (slen == 0) return 0;
            if (slen == 1 && rel[seg_start] == '.') return 0;
            if (slen == 2 && rel[seg_start] == '.' && rel[seg_start + 1] == '.') return 0;
            seg_start = i + 1;
        }
    }
    return 1;
}

static pdd_json_t* pdd_canonicalize_setup_for_fingerprint(const pdd_json_t* setup, int pinned) {
    pdd_json_t* norm = pdd_json_object();
    pdd_json_object_set(norm, "pinned", pdd_json_bool(pinned));
    const pdd_json_t* mods = pdd_json_object_get(setup, "modules");
    if (mods && pdd_json_type(mods) == PDD_JSON_OBJECT && pdd_json_object_len(mods) > 0) {
        pdd_json_t* norm_mods = pdd_json_object();
        for (size_t i = 0; i < pdd_json_object_len(mods); ++i) {
            const char* k = pdd_json_object_key_at(mods, i);
            const pdd_json_t* mo = pdd_json_object_val_at(mods, i);
            if (!mo || pdd_json_type(mo) != PDD_JSON_OBJECT) continue;
            pdd_json_t* nm = pdd_json_object();
            const pdd_json_t* f = pdd_json_object_get(mo, "file");
            if (f && pdd_json_type(f) == PDD_JSON_STRING) pdd_json_object_set(nm, "file", pdd_json_clone(f));
            const pdd_json_t* ops = pdd_json_object_get(mo, "operations");
            if (ops && pdd_json_type(ops) == PDD_JSON_OBJECT && pdd_json_object_len(ops) > 0) {
                pdd_json_object_set(nm, "operations", pdd_json_clone(ops));
            }
            const pdd_json_t* sw = pdd_json_object_get(mo, "swap");
            if (sw && pdd_json_type(sw) == PDD_JSON_OBJECT) {
                pdd_json_t* nsw = pdd_json_object();
                const pdd_json_t* kind = pdd_json_object_get(sw, "kind");
                const pdd_json_t* pr = pdd_json_object_get(sw, "prompt");
                const pdd_json_t* res = pdd_json_object_get(sw, "resource");
                if (kind && pdd_json_type(kind) == PDD_JSON_STRING) pdd_json_object_set(nsw, "kind", pdd_json_clone(kind));
                if (pr && pdd_json_type(pr) == PDD_JSON_STRING) pdd_json_object_set(nsw, "prompt", pdd_json_clone(pr));
                if (res && pdd_json_type(res) == PDD_JSON_STRING) pdd_json_object_set(nsw, "resource", pdd_json_clone(res));
                pdd_json_object_set(nm, "swap", nsw);
            }
            const pdd_json_t* errs = pdd_json_object_get(mo, "errors");
            if (errs && pdd_json_type(errs) == PDD_JSON_OBJECT && pdd_json_object_len(errs) > 0) {
                pdd_json_object_set(nm, "errors", pdd_json_clone(errs));
            }
            pdd_json_object_set(norm_mods, k, nm);
        }
        pdd_json_object_set(norm, "modules", norm_mods);
    }
    const pdd_json_t* f = pdd_json_object_get(setup, "file");
    if (f && pdd_json_type(f) == PDD_JSON_STRING) pdd_json_object_set(norm, "file", pdd_json_clone(f));
    const pdd_json_t* e = pdd_json_object_get(setup, "export");
    if (e && pdd_json_type(e) == PDD_JSON_STRING) pdd_json_object_set(norm, "export", pdd_json_clone(e));
    const pdd_json_t* ps = pdd_json_object_get(setup, "params");
    if (ps && pdd_json_type(ps) == PDD_JSON_ARRAY && pdd_json_array_len(ps) > 0) {
        pdd_json_object_set(norm, "params", pdd_json_clone(ps));
    }
    const pdd_json_t* imps = pdd_json_object_get(setup, "imports");
    if (imps && pdd_json_type(imps) == PDD_JSON_OBJECT && pdd_json_object_len(imps) > 0) {
        pdd_json_object_set(norm, "imports", pdd_json_clone(imps));
    }
    const pdd_json_t* subs = pdd_json_object_get(setup, "substitutions");
    if (subs && pdd_json_type(subs) == PDD_JSON_OBJECT && pdd_json_object_len(subs) > 0) {
        pdd_json_t* nsubs = pdd_json_object();
        for (size_t i = 0; i < pdd_json_object_len(subs); ++i) {
            const char* k = pdd_json_object_key_at(subs, i);
            const pdd_json_t* sw = pdd_json_object_val_at(subs, i);
            if (!sw || pdd_json_type(sw) != PDD_JSON_OBJECT) continue;
            pdd_json_t* nsw = pdd_json_object();
            const pdd_json_t* kind = pdd_json_object_get(sw, "kind");
            const pdd_json_t* pr = pdd_json_object_get(sw, "prompt");
            const pdd_json_t* res = pdd_json_object_get(sw, "resource");
            if (kind && pdd_json_type(kind) == PDD_JSON_STRING) pdd_json_object_set(nsw, "kind", pdd_json_clone(kind));
            if (pr && pdd_json_type(pr) == PDD_JSON_STRING) pdd_json_object_set(nsw, "prompt", pdd_json_clone(pr));
            if (res && pdd_json_type(res) == PDD_JSON_STRING) pdd_json_object_set(nsw, "resource", pdd_json_clone(res));
            pdd_json_object_set(nsubs, k, nsw);
        }
        pdd_json_object_set(norm, "substitutions", nsubs);
    }
    return norm;
}

#ifdef _WIN32
static int pdd_utf8_to_wide(const char* src, wchar_t* dst, int dst_cap) {
    if (!src || !dst || dst_cap <= 0) return 0;
    int n = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, src, -1, dst, dst_cap);
    return n > 0;
}
#endif

static int pdd_verify_runtime_file_hashes(const pdd_json_t* hashes) {
    if (!hashes || pdd_json_type(hashes) != PDD_JSON_OBJECT) return 0;
    size_t count = pdd_json_object_len(hashes);
    if (count == 0 || count > PDD_MAX_HASHED_FILES || count != pdd_build_file_hashes_count) return 0;

    unsigned char matched[PDD_MAX_HASHED_FILES];
    memset(matched, 0, sizeof(matched));

#ifndef _WIN32
    char canon_root[PATH_MAX];
    if (!realpath(pdd_build_project_root, canon_root)) return 0;
    int root_fd = open(canon_root, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    if (root_fd < 0) return 0;
#else
    wchar_t root_w[4096];
    if (!pdd_utf8_to_wide(pdd_build_project_root, root_w, 4096)) return 0;
    wchar_t canon_root[4096];
    HANDLE root_h = CreateFileW(
        root_w,
        0,
        FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
        NULL,
        OPEN_EXISTING,
        FILE_FLAG_BACKUP_SEMANTICS,
        NULL
    );
    if (root_h == INVALID_HANDLE_VALUE) return 0;
    DWORD rplen = GetFinalPathNameByHandleW(root_h, canon_root, 4096, FILE_NAME_NORMALIZED);
    CloseHandle(root_h);
    if (rplen == 0 || rplen >= 4096) return 0;
    size_t root_len = wcslen(canon_root);
    while (root_len > 1 && canon_root[root_len - 1] == L'\\') {
        canon_root[--root_len] = L'\0';
    }
#endif
    uint64_t total_bytes = 0;
    int all_ok = 1;

    for (size_t i = 0; i < count; ++i) {
        const char* rel = pdd_json_object_key_at(hashes, i);
        const pdd_json_t* val = pdd_json_object_val_at(hashes, i);
        const char* expected = pdd_json_as_cstr_exact(val);
        if (!rel || !expected || !pdd_is_safe_runtime_rel(rel)) { all_ok = 0; break; }
        if (strlen(expected) != 64) { all_ok = 0; break; }
        int hex_ok = 1;
        for (int j = 0; j < 64; ++j) {
            if (!isxdigit((unsigned char)expected[j])) { hex_ok = 0; break; }
        }
        if (!hex_ok) { all_ok = 0; break; }

        char norm[1028];
        size_t rlen = strlen(rel);
        for (size_t j = 0; j < rlen; ++j) norm[j] = (rel[j] == '\\') ? '/' : rel[j];
        norm[rlen] = '\0';

        int found_idx = -1;
        for (size_t k = 0; k < pdd_build_file_hashes_count; ++k) {
            if (strcmp(pdd_build_file_hashes[k].rel, norm) == 0) {
                found_idx = (int)k;
                break;
            }
        }
        if (found_idx < 0 || matched[found_idx]) { all_ok = 0; break; }
        if (pdd_strcasecmp_ascii(pdd_build_file_hashes[found_idx].hex, expected) != 0) { all_ok = 0; break; }
        matched[found_idx] = 1;

        pdd_sha256_ctx_t sha_ctx;
        pdd_sha256_init(&sha_ctx);
        unsigned char chunk[16384];

#ifndef _WIN32
        /* Zero-TOCTOU segment-by-segment openat(..., O_NOFOLLOW) walk from pinned root_fd */
        int cur_dir_fd = dup(root_fd);
        if (cur_dir_fd < 0) { all_ok = 0; break; }
        int leaf_fd = -1;
        const char* seg = norm;
        while (*seg) {
            const char* slash = strchr(seg, '/');
            size_t slen = slash ? (size_t)(slash - seg) : strlen(seg);
            if (slen == 0 || slen >= 256) {
                close(cur_dir_fd);
                cur_dir_fd = -1;
                break;
            }
            char seg_buf[256];
            memcpy(seg_buf, seg, slen);
            seg_buf[slen] = '\0';
            if (slash) {
                int next_fd = openat(cur_dir_fd, seg_buf, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
                close(cur_dir_fd);
                cur_dir_fd = next_fd;
                if (cur_dir_fd < 0) break;
                seg = slash + 1;
            } else {
                leaf_fd = openat(cur_dir_fd, seg_buf, O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK);
                close(cur_dir_fd);
                cur_dir_fd = -1;
                break;
            }
        }
        if (leaf_fd < 0) { all_ok = 0; break; }
        struct stat st;
        if (fstat(leaf_fd, &st) != 0 || !S_ISREG(st.st_mode)) {
            close(leaf_fd);
            all_ok = 0;
            break;
        }
        uint64_t read_for_file = 0;
        for (;;) {
            ssize_t nr = read(leaf_fd, chunk, sizeof(chunk));
            if (nr < 0) {
                if (errno == EINTR) continue;
                all_ok = 0;
                break;
            }
            if (nr == 0) break;
            read_for_file += (uint64_t)nr;
            total_bytes += (uint64_t)nr;
            if (read_for_file > PDD_MAX_HASHED_FILE_BYTES || total_bytes > PDD_MAX_TOTAL_HASHED_BYTES) {
                all_ok = 0;
                break;
            }
            pdd_sha256_update(&sha_ctx, chunk, (size_t)nr);
        }
        close(leaf_fd);
        if (!all_ok) break;
#else
        char norm_bs[1028];
        for (size_t j = 0; j <= rlen; ++j) norm_bs[j] = (norm[j] == '/') ? '\\' : norm[j];
        wchar_t norm_w[1028];
        if (!pdd_utf8_to_wide(norm_bs, norm_w, 1028)) { all_ok = 0; break; }
        wchar_t expected_full[4096];
        int efn = swprintf(expected_full, 4096, L"%ls\\%ls", canon_root, norm_w);
        if (efn <= 0 || efn >= 4096) { all_ok = 0; break; }
        wchar_t full_w[4096];
        int fn = swprintf(full_w, 4096, L"%ls\\%ls", root_w, norm_w);
        if (fn <= 0 || fn >= 4096) { all_ok = 0; break; }
        HANDLE fh = CreateFileW(
            full_w,
            GENERIC_READ,
            FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
            NULL,
            OPEN_EXISTING,
            FILE_FLAG_OPEN_REPARSE_POINT,
            NULL
        );
        if (fh == INVALID_HANDLE_VALUE) { all_ok = 0; break; }
        if (GetFileType(fh) != FILE_TYPE_DISK) {
            CloseHandle(fh);
            all_ok = 0;
            break;
        }
        BY_HANDLE_FILE_INFORMATION info;
        if (!GetFileInformationByHandle(fh, &info) ||
            (info.dwFileAttributes & FILE_ATTRIBUTE_REPARSE_POINT) ||
            (info.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY)) {
            CloseHandle(fh);
            all_ok = 0;
            break;
        }
        wchar_t final_path[4096];
        DWORD fplen = GetFinalPathNameByHandleW(fh, final_path, 4096, FILE_NAME_NORMALIZED);
        if (fplen == 0 || fplen >= 4096 || _wcsicmp(final_path, expected_full) != 0) {
            CloseHandle(fh);
            all_ok = 0;
            break;
        }
        uint64_t read_for_file = 0;
        for (;;) {
            DWORD nr = 0;
            if (!ReadFile(fh, chunk, (DWORD)sizeof(chunk), &nr, NULL)) {
                all_ok = 0;
                break;
            }
            if (nr == 0) break;
            read_for_file += (uint64_t)nr;
            total_bytes += (uint64_t)nr;
            if (read_for_file > PDD_MAX_HASHED_FILE_BYTES || total_bytes > PDD_MAX_TOTAL_HASHED_BYTES) {
                all_ok = 0;
                break;
            }
            pdd_sha256_update(&sha_ctx, chunk, (size_t)nr);
        }
        CloseHandle(fh);
        if (!all_ok) break;
#endif
        char actual_hex[65];
        pdd_sha256_final_hex(&sha_ctx, actual_hex);
        if (pdd_strcasecmp_ascii(actual_hex, expected) != 0) { all_ok = 0; break; }
    }
#ifndef _WIN32
    close(root_fd);
#endif
    if (!all_ok) return 0;
    for (size_t k = 0; k < pdd_build_file_hashes_count; ++k) {
        if (!matched[k]) return 0;
    }
    return 1;
}

/* ============================================================================
 * Call Stack, Re-Entrant Wire Ask Client, and Main NDJSON Serve Loop
 * ============================================================================ */

static int64_t g_call_stack[PDD_MAX_REENTRY + 2];
static int g_call_depth = 0;
static int64_t g_prev_call_id = 0;

static void pdd_serve_call_frame(const pdd_json_t* frame);

static pdd_json_t* pdd_door_ask(const char* kind, const pdd_json_t* payload) {
    /* Leave user-code crash guard while performing runtime wire I/O */
    sig_atomic_t prev_in_user = g_in_user_call;
    g_in_user_call = 0;

    pdd_door_clear_error();
    if (g_call_depth <= 0) {
        pdd_door_set_undeclared_error();
        g_in_user_call = prev_in_user;
        return NULL;
    }
    int64_t my_id = g_call_stack[g_call_depth - 1];
    pdd_json_t* req = pdd_json_object();
    pdd_json_object_set(req, "id", pdd_json_int(my_id));
    pdd_json_object_set(req, kind, pdd_json_clone(payload));
    pdd_wire_send(req);
    pdd_json_free(req);

    pdd_json_t* answer = NULL;
    for (;;) {
        pdd_json_t* frame = pdd_wire_receive();
        if (!frame) pdd_protocol_fail("door-invalid-frame");
        if (strcmp(kind, "invoke") == 0 && pdd_json_object_has(frame, "call")) {
            if (g_call_depth >= PDD_MAX_REENTRY) {
                pdd_json_free(frame);
                pdd_protocol_fail("door-invalid-frame");
            }
            /* Save outer prompt & error state across re-entrant call */
            char saved_prompt[512];
            memcpy(saved_prompt, g_cur_prompt, sizeof(saved_prompt));
            pdd_err_state_t saved_err = g_err;
            g_err.details = NULL;
            pdd_door_clear_error();

            pdd_serve_call_frame(frame);
            pdd_json_free(frame);

            pdd_door_clear_error();
            g_err = saved_err;
            memcpy(g_cur_prompt, saved_prompt, sizeof(g_cur_prompt));
            continue;
        }
        answer = frame;
        break;
    }

    if (pdd_json_object_len(answer) != 2) {
        pdd_json_free(answer);
        pdd_protocol_fail("door-invalid-frame");
    }
    const pdd_json_t* id_val = pdd_json_object_get(answer, "id");
    if (!id_val || pdd_json_type(id_val) != PDD_JSON_INT || pdd_json_as_int(id_val, -1) != my_id) {
        pdd_json_free(answer);
        pdd_protocol_fail("door-invalid-frame");
    }
    const pdd_json_t* err_obj = pdd_json_object_get(answer, "error");
    if (err_obj) {
        if (pdd_json_type(err_obj) != PDD_JSON_OBJECT) {
            pdd_json_free(answer);
            pdd_protocol_fail("door-invalid-frame");
        }
        const char* code = pdd_json_as_cstr_exact(pdd_json_object_get(err_obj, "code"));
        if (!pdd_is_valid_error_code(code)) {
            pdd_json_free(answer);
            pdd_protocol_fail("door-invalid-frame");
        }
        const pdd_json_t* decl_v = pdd_json_object_get(err_obj, "declared");
        int declared = 0;
        if (decl_v) {
            if (pdd_json_type(decl_v) != PDD_JSON_BOOL) {
                pdd_json_free(answer);
                pdd_protocol_fail("door-invalid-frame");
            }
            declared = pdd_json_as_bool(decl_v, 0);
        }
        const pdd_json_t* msg_v = pdd_json_object_get(err_obj, "message");
        const char* msg = NULL;
        if (msg_v && pdd_json_type(msg_v) != PDD_JSON_NULL) {
            msg = pdd_json_as_cstr_exact(msg_v);
            if (!msg || pdd_json_as_string_len(msg_v) > 1024) {
                pdd_json_free(answer);
                pdd_protocol_fail("door-invalid-frame");
            }
        }
        const pdd_json_t* det_v = pdd_json_object_get(err_obj, "details");
        pdd_set_error_internal(code, declared, 0, msg, det_v);
        pdd_json_free(answer);
        g_in_user_call = prev_in_user;
        return NULL;
    }
    const char* expected_key = (strcmp(kind, "invoke") == 0) ? "invoke_result" : "reply";
    const pdd_json_t* res = pdd_json_object_get(answer, expected_key);
    if (!res) {
        pdd_json_free(answer);
        pdd_protocol_fail("door-invalid-frame");
    }
    pdd_json_t* out = pdd_json_clone(res);
    pdd_json_free(answer);
    g_in_user_call = prev_in_user;
    return out;
}

pdd_json_t* pdd_door_invoke(const char* prompt, const char* op, const pdd_json_t* input) {
    pdd_json_t* payload = pdd_json_object();
    pdd_json_object_set(payload, "prompt", pdd_json_string(prompt ? prompt : ""));
    pdd_json_object_set(payload, "op", pdd_json_string(op ? op : ""));
    pdd_json_object_set(payload, "input", input ? pdd_json_clone(input) : pdd_json_object());
    pdd_json_t* res = pdd_door_ask("invoke", payload);
    pdd_json_free(payload);
    return res;
}

pdd_json_t* pdd_door_port(const char* op, const pdd_json_t* args) {
    pdd_json_t* payload = pdd_json_object();
    pdd_json_object_set(payload, "op", pdd_json_string(op ? op : ""));
    pdd_json_object_set(payload, "args", args ? pdd_json_clone(args) : pdd_json_object());
    pdd_json_t* res = pdd_door_ask("port", payload);
    pdd_json_free(payload);
    return res;
}

pdd_json_t* pdd_door_sql_local_query(const char* resource, const char* sql, const pdd_json_t* params) {
    pdd_json_t* args = pdd_json_object();
    pdd_json_object_set(args, "resource", pdd_json_string(resource ? resource : "default"));
    pdd_json_object_set(args, "sql", pdd_json_string(sql ? sql : ""));
    pdd_json_object_set(args, "params", params ? pdd_json_clone(params) : pdd_json_array());
    pdd_json_t* res = pdd_door_port("sql.local_query", args);
    pdd_json_free(args);
    return res;
}

pdd_json_t* pdd_door_sql_execute(const char* resource, const char* statement, const pdd_json_t* params) {
    pdd_json_t* args = pdd_json_object();
    if (resource && resource[0]) {
        pdd_json_object_set(args, "resource", pdd_json_string(resource));
    }
    pdd_json_object_set(args, "statement", pdd_json_string(statement ? statement : ""));
    pdd_json_object_set(args, "params", params ? pdd_json_clone(params) : pdd_json_array());
    pdd_json_t* res = pdd_door_port("sql.execute", args);
    pdd_json_free(args);
    return res;
}

pdd_json_t* pdd_door_kv_get(const char* key) {
    pdd_json_t* args = pdd_json_object();
    pdd_json_object_set(args, "key", pdd_json_string(key ? key : ""));
    pdd_json_t* res = pdd_door_port("key-value.get", args);
    pdd_json_free(args);
    return res;
}

pdd_json_t* pdd_door_kv_set(const char* key, const pdd_json_t* value) {
    pdd_json_t* args = pdd_json_object();
    pdd_json_object_set(args, "key", pdd_json_string(key ? key : ""));
    pdd_json_object_set(args, "value", value ? pdd_json_clone(value) : pdd_json_null());
    pdd_json_t* res = pdd_door_port("key-value.set", args);
    pdd_json_free(args);
    return res;
}

pdd_json_t* pdd_door_kv_delete(const char* key) {
    pdd_json_t* args = pdd_json_object();
    pdd_json_object_set(args, "key", pdd_json_string(key ? key : ""));
    pdd_json_t* res = pdd_door_port("key-value.delete", args);
    pdd_json_free(args);
    return res;
}

pdd_json_t* pdd_door_collection_list(const char* collection) {
    pdd_json_t* args = pdd_json_object();
    pdd_json_object_set(args, "collection", pdd_json_string(collection ? collection : ""));
    pdd_json_t* res = pdd_door_port("collection.list", args);
    pdd_json_free(args);
    return res;
}

pdd_json_t* pdd_door_collection_put(const char* collection, const char* key, const pdd_json_t* value) {
    pdd_json_t* args = pdd_json_object();
    pdd_json_object_set(args, "collection", pdd_json_string(collection ? collection : ""));
    pdd_json_object_set(args, "key", pdd_json_string(key ? key : ""));
    pdd_json_object_set(args, "value", value ? pdd_json_clone(value) : pdd_json_null());
    pdd_json_t* res = pdd_door_port("collection.put", args);
    pdd_json_free(args);
    return res;
}

pdd_json_t* pdd_door_collection_delete(const char* collection, const char* key) {
    pdd_json_t* args = pdd_json_object();
    pdd_json_object_set(args, "collection", pdd_json_string(collection ? collection : ""));
    pdd_json_object_set(args, "key", pdd_json_string(key ? key : ""));
    pdd_json_t* res = pdd_door_port("collection.delete", args);
    pdd_json_free(args);
    return res;
}

pdd_json_t* pdd_door_collection_append(const char* collection, const pdd_json_t* value) {
    pdd_json_t* args = pdd_json_object();
    pdd_json_object_set(args, "collection", pdd_json_string(collection ? collection : ""));
    pdd_json_object_set(args, "value", value ? pdd_json_clone(value) : pdd_json_null());
    pdd_json_t* res = pdd_door_port("collection.append", args);
    pdd_json_free(args);
    return res;
}

pdd_json_t* pdd_door_compute(const char* name, const pdd_json_t* input) {
    pdd_json_t* args = pdd_json_object();
    pdd_json_object_set(args, "name", pdd_json_string(name ? name : ""));
    pdd_json_object_set(args, "input", input ? pdd_json_clone(input) : pdd_json_null());
    pdd_json_t* res = pdd_door_port("compute", args);
    pdd_json_free(args);
    return res;
}

char* pdd_door_clock_now(void) {
    pdd_json_t* args = pdd_json_object();
    pdd_json_t* res = pdd_door_port("clock.now", args);
    pdd_json_free(args);
    if (!res) return NULL;
    const char* s = pdd_json_as_cstr_exact(res);
    if (!s) {
        pdd_json_free(res);
        pdd_protocol_fail("door-invalid-frame");
    }
    char* out = pdd_strdup(s);
    pdd_json_free(res);
    return out;
}

static void pdd_send_call_error(int64_t id, const char* prompt) {
    pdd_json_t* reply = pdd_json_object();
    pdd_json_object_set(reply, "id", pdd_json_int(id));
    pdd_json_t* err = pdd_json_object();
    if (g_err.has_error && g_err.declared && pdd_is_code_declared_for(prompt, g_err.code)) {
        pdd_json_object_set(err, "code", pdd_json_string(g_err.code));
        pdd_json_object_set(err, "declared", pdd_json_bool(1));
        if (g_err.message[0]) {
            pdd_json_object_set(err, "message", pdd_json_string(g_err.message));
        }
        if (g_err.details) {
            pdd_json_object_set(err, "details", pdd_json_clone(g_err.details));
        }
    } else {
        pdd_json_object_set(err, "code", pdd_json_string("door-application-error"));
        pdd_json_object_set(err, "declared", pdd_json_bool(0));
    }
    pdd_json_object_set(reply, "error", err);
    pdd_wire_send(reply);
    pdd_json_free(reply);
}

static void pdd_serve_call_frame(const pdd_json_t* frame) {
    if (pdd_json_object_len(frame) != 3) pdd_protocol_fail("door-invalid-frame");
    const char* ver = pdd_json_as_cstr_exact(pdd_json_object_get(frame, "v"));
    if (!ver || strcmp(ver, PDD_VERSION) != 0) pdd_protocol_fail("door-invalid-frame");
    const pdd_json_t* id_v = pdd_json_object_get(frame, "id");
    if (!id_v || pdd_json_type(id_v) != PDD_JSON_INT) pdd_protocol_fail("door-invalid-frame");
    int64_t id = pdd_json_as_int(id_v, 0);
    if (id <= 0 || id > PDD_MAX_SAFE_INT || id <= g_prev_call_id) {
        pdd_protocol_fail("door-invalid-frame");
    }
    const pdd_json_t* call = pdd_json_object_get(frame, "call");
    if (!call || pdd_json_type(call) != PDD_JSON_OBJECT || pdd_json_object_len(call) != 3) {
        pdd_protocol_fail("door-invalid-frame");
    }
    const char* prompt = pdd_json_as_cstr_exact(pdd_json_object_get(call, "prompt"));
    const char* op = pdd_json_as_cstr_exact(pdd_json_object_get(call, "op"));
    const pdd_json_t* input = pdd_json_object_get(call, "input");
    if (!prompt || !op || !input || strlen(prompt) >= sizeof(g_cur_prompt)) {
        pdd_protocol_fail("door-invalid-frame");
    }

    g_prev_call_id = id;
    g_call_stack[g_call_depth++] = id;
    strncpy(g_cur_prompt, prompt, sizeof(g_cur_prompt) - 1);
    g_cur_prompt[sizeof(g_cur_prompt) - 1] = '\0';
    pdd_door_clear_error();

    /* Use a dedicated slot in g_crash_jmp_stack[] per re-entry depth (ISO C11 §7.13: never memcpy jmp_buf) */
    int my_slot = g_call_depth - 1;
    sig_atomic_t prev_slot = g_crash_slot;
    int64_t prev_crash_id = g_crash_call_id;
    sig_atomic_t prev_in_call = g_in_user_call;
    g_crash_slot = my_slot;
    g_crash_call_id = id;
#ifndef _WIN32
    int crashed = sigsetjmp(g_crash_jmp_stack[my_slot], 1);
#else
    int crashed = setjmp(g_crash_jmp_stack[my_slot]);
#endif
    if (crashed != 0) {
        /* 100% async-signal-safe emission + immediate _exit(1) so corrupted state is never reused */
        pdd_emit_crash_error_and_exit(g_crash_call_id);
    }

    g_in_user_call = 1;
    pdd_json_t* result = pdd_door_dispatch(prompt, op, input);
    g_in_user_call = prev_in_call;
    g_crash_call_id = prev_crash_id;
    g_crash_slot = prev_slot;

    if (pdd_door_has_error()) {
        if (result) pdd_json_free(result);
        pdd_send_call_error(id, prompt);
    } else {
        pdd_json_t* reply = pdd_json_object();
        pdd_json_object_set(reply, "id", pdd_json_int(id));
        pdd_json_object_set(reply, "result", result ? result : pdd_json_null());
        char* test_ser = pdd_json_stringify_impl(reply, 0, PDD_FRAME_LIMIT - 1);
        if (!test_ser) {
            pdd_json_free(reply);
            pdd_door_set_undeclared_error();
            pdd_send_call_error(id, prompt);
        } else {
            size_t len = strlen(test_ser);
            pdd_wire_write_all(test_ser, len);
            pdd_wire_write_all("\n", 1);
            free(test_ser);
            pdd_json_free(reply);
        }
    }
    pdd_door_clear_error();
    g_call_depth--;
    if (g_call_depth == 0) {
        pdd_arena_reset();
    }
}

int pdd_door_serve(void) {
    pdd_install_crash_handlers();

    pdd_json_t* first = pdd_wire_receive();
    if (!first) return 0;
    if (pdd_json_object_len(first) != 2) pdd_protocol_fail("door-invalid-frame");
    const char* ver = pdd_json_as_cstr_exact(pdd_json_object_get(first, "v"));
    const pdd_json_t* setup = pdd_json_object_get(first, "setup");
    if (!ver || strcmp(ver, PDD_VERSION) != 0 || !setup || pdd_json_type(setup) != PDD_JSON_OBJECT) {
        pdd_protocol_fail("door-invalid-frame");
    }
    for (size_t i = 0; i < pdd_json_object_len(setup); ++i) {
        const char* k = pdd_json_object_key_at(setup, i);
        if (!(strcmp(k, "modules") == 0 || strcmp(k, "file") == 0 || strcmp(k, "export") == 0 ||
              strcmp(k, "params") == 0 || strcmp(k, "imports") == 0 ||
              strcmp(k, "substitutions") == 0 || strcmp(k, "file_hashes") == 0 ||
              strcmp(k, "fixed_time") == 0 || strcmp(k, "record") == 0 ||
              strcmp(k, "declared_errors") == 0)) {
            pdd_protocol_fail("door-invalid-frame");
        }
    }
    const pdd_json_t* rec_v = pdd_json_object_get(setup, "record");
    if (rec_v && pdd_json_type(rec_v) != PDD_JSON_BOOL) {
        pdd_protocol_fail("door-invalid-frame");
    }
    const pdd_json_t* ft_v = pdd_json_object_get(setup, "fixed_time");
    if (ft_v && pdd_json_type(ft_v) != PDD_JSON_NULL) {
        const char* ft = pdd_json_as_cstr_exact(ft_v);
        int64_t sec = 0;
        uint32_t nsec = 0;
        if (!ft || pdd_parse_utc_rfc3339(ft, &sec, &nsec) != 0) {
            pdd_protocol_fail("door-invalid-frame");
        }
        g_has_fixed_time = 1;
        g_fixed_epoch_sec = sec;
        g_fixed_epoch_nsec = nsec;
        strncpy(g_fixed_time_str, ft, sizeof(g_fixed_time_str) - 1);
        g_fixed_time_str[sizeof(g_fixed_time_str) - 1] = '\0';
    }
    const pdd_json_t* de_v = pdd_json_object_get(setup, "declared_errors");
    if (de_v) {
        if (pdd_json_type(de_v) != PDD_JSON_ARRAY || pdd_json_array_len(de_v) > 256) {
            pdd_protocol_fail("door-invalid-frame");
        }
        for (size_t i = 0; i < pdd_json_array_len(de_v); ++i) {
            const char* code = pdd_json_as_cstr_exact(pdd_json_array_get(de_v, i));
            if (!pdd_is_valid_error_code(code) || strncmp(code, "door-", 5) == 0) {
                pdd_protocol_fail("door-invalid-frame");
            }
            if (g_global_declared_len >= 256) pdd_protocol_fail("door-invalid-frame");
            g_global_declared[g_global_declared_len++] = pdd_strdup(code);
        }
    }

    const pdd_json_t* hashes_v = pdd_json_object_get(setup, "file_hashes");
    int runtime_pinned = (hashes_v != NULL && pdd_json_type(hashes_v) != PDD_JSON_NULL);
    pdd_json_t* canon_setup = pdd_canonicalize_setup_for_fingerprint(setup, runtime_pinned);
    char* canon_str = pdd_json_stringify_impl(canon_setup, 1, PDD_FRAME_LIMIT);
    pdd_json_free(canon_setup);
    if (!canon_str) pdd_protocol_fail("door-invalid-frame");
    char actual_fp[65];
    pdd_sha256_hex((const unsigned char*)canon_str, strlen(canon_str), actual_fp);
    free(canon_str);
    if (pdd_strcasecmp_ascii(actual_fp, pdd_build_setup_fingerprint) != 0) {
        pdd_json_t* err_frame = pdd_json_object();
        pdd_json_object_set(err_frame, "v", pdd_json_string(PDD_VERSION));
        pdd_json_t* eo = pdd_json_object();
        pdd_json_object_set(eo, "code", pdd_json_string("door-hash-mismatch"));
        pdd_json_object_set(err_frame, "error", eo);
        pdd_wire_send(err_frame);
        pdd_json_free(err_frame);
        pdd_json_free(first);
        return 0;
    }

    if (runtime_pinned) {
        if (!pdd_verify_runtime_file_hashes(hashes_v)) {
            pdd_json_t* err_frame = pdd_json_object();
            pdd_json_object_set(err_frame, "v", pdd_json_string(PDD_VERSION));
            pdd_json_t* eo = pdd_json_object();
            pdd_json_object_set(eo, "code", pdd_json_string("door-hash-mismatch"));
            pdd_json_object_set(err_frame, "error", eo);
            pdd_wire_send(err_frame);
            pdd_json_free(err_frame);
            pdd_json_free(first);
            return 0;
        }
    } else if (pdd_build_pinned) {
        pdd_json_t* err_frame = pdd_json_object();
        pdd_json_object_set(err_frame, "v", pdd_json_string(PDD_VERSION));
        pdd_json_t* eo = pdd_json_object();
        pdd_json_object_set(eo, "code", pdd_json_string("door-hash-mismatch"));
        pdd_json_object_set(err_frame, "error", eo);
        pdd_wire_send(err_frame);
        pdd_json_free(err_frame);
        pdd_json_free(first);
        return 0;
    }

    const pdd_json_t* mods = pdd_json_object_get(setup, "modules");
    if (mods && pdd_json_type(mods) == PDD_JSON_OBJECT) {
        for (size_t i = 0; i < pdd_json_object_len(mods); ++i) {
            const char* pk = pdd_json_object_key_at(mods, i);
            const pdd_json_t* mv = pdd_json_object_val_at(mods, i);
            const pdd_json_t* errs = pdd_json_object_get(mv, "errors");
            if (errs && pdd_json_type(errs) == PDD_JSON_OBJECT) {
                for (size_t j = 0; j < pdd_json_object_len(errs); ++j) {
                    const char* ec = pdd_json_object_key_at(errs, j);
                    if (pdd_is_valid_error_code(ec) && strncmp(ec, "door-", 5) != 0) {
                        if (g_mod_declared_len >= 512) pdd_protocol_fail("door-invalid-frame");
                        g_mod_declared[g_mod_declared_len].prompt = pdd_strdup(pk);
                        g_mod_declared[g_mod_declared_len].code = pdd_strdup(ec);
                        g_mod_declared_len++;
                    }
                }
            }
        }
    }
    pdd_json_free(first);

    pdd_json_t* ack = pdd_json_object();
    pdd_json_object_set(ack, "v", pdd_json_string(PDD_VERSION));
    pdd_json_object_set(ack, "setup_ok", pdd_json_bool(1));
    pdd_wire_send(ack);
    pdd_json_free(ack);

    for (;;) {
        pdd_json_t* frame = pdd_wire_receive();
        if (!frame) break;
        if (pdd_json_object_has(frame, "setup")) {
            pdd_json_free(frame);
            pdd_protocol_fail("door-invalid-frame");
        }
        pdd_serve_call_frame(frame);
        pdd_json_free(frame);
    }
    return 0;
}
"##;

#[cfg(test)]
mod unit_tests {
    use super::*;

    #[test]
    fn parses_cmake_and_makefile_include_hints_safely() {
        let tmp = tempfile::tempdir().unwrap();
        fs::create_dir_all(tmp.path().join("include")).unwrap();
        fs::create_dir_all(tmp.path().join("vendor/headers")).unwrap();
        let canon = strip_windows_verbatim(fs::canonicalize(tmp.path()).unwrap());

        let mut hints = ProjectBuildHints::default();
        parse_cmake_hints(
            &canon,
            r#"
            set(CMAKE_CXX_STANDARD 20)
            include_directories(${CMAKE_SOURCE_DIR}/include "../escape" /etc)
            target_include_directories(app PRIVATE vendor/headers)
            add_compile_definitions(APP_VERSION=2 "BAD;CMD" -DENABLE_FAST)
            "#,
            &mut hints,
        );
        assert!(hints.include_dirs.contains("include"));
        assert!(hints.include_dirs.contains("vendor/headers"));
        assert!(!hints
            .include_dirs
            .iter()
            .any(|d| d.contains("..") || d.contains("etc")));
        assert_eq!(hints.cpp_std.as_deref(), Some("c++20"));
        assert!(hints.defines.contains(&"APP_VERSION=2".to_owned()));
        assert!(hints.defines.contains(&"ENABLE_FAST".to_owned()));
        assert!(!hints.defines.iter().any(|d| d.contains(';')));

        let mut mk_hints = ProjectBuildHints::default();
        parse_makefile_hints(
            &canon,
            "CFLAGS := -std=c11 -Iinclude -I vendor/headers -I../bad -DFOO=1 -D$(SHELL)\n",
            &mut mk_hints,
        );
        assert!(mk_hints.include_dirs.contains("include"));
        assert!(mk_hints.include_dirs.contains("vendor/headers"));
        assert_eq!(mk_hints.c_std.as_deref(), Some("c11"));
        assert_eq!(mk_hints.defines, vec!["FOO=1".to_owned()]);
    }

    #[test]
    fn parses_cpp_namespaced_functions_and_rewrites_clock_safely() {
        let src = r#"
#include <chrono>
#include <string>

namespace shop {
struct OutOfStock {};

std::string greet(const std::string& name, std::string greeting = "Hello") {
    auto now = std::chrono::system_clock::now();
    const char* s = "std::chrono::system_clock::now()";
    (void)now;
    (void)s;
    return greeting + ", " + name;
}
}
"#;
        let fns = parse_top_level_functions(src, false);
        assert_eq!(fns.len(), 1);
        assert_eq!(fns[0].qualified_name, "shop::greet");
        assert_eq!(fns[0].params.len(), 2);
        assert_eq!(fns[0].params[1].default_expr.as_deref(), Some("\"Hello\""));

        let (rewritten, changed) = rewrite_clock_calls(src, true);
        assert!(changed);
        assert!(rewritten.contains("::pdd::system_clock_now()"));
        assert!(rewritten.contains("\"std::chrono::system_clock::now()\""));

        // Windows drive-letter depfile splitting (P1-1)
        let win_dep = r"C:\Users\dev\obj\foo.o: C:\Users\dev\project\src\a.c C:\Users\dev\pdd_shim\pdd_door.h";
        let rhs = split_depfile_rule(win_dep).unwrap();
        assert!(rhs
            .trim_start()
            .starts_with(r"C:\Users\dev\project\src\a.c"));

        // Functions with `enum`/`struct` parameter types must NOT be dropped as aggregate defs!
        let c_enum_src = r#"
typedef enum { E_OK = 0, E_BAD = 1 } ErrCode;
struct Pair { int a; int b; };
int handle_err(enum ErrKind k, const struct Pair* p) { (void)k; (void)p; return 1; }
"#;
        let c_fns = parse_top_level_functions(c_enum_src, true);
        assert_eq!(c_fns.len(), 1);
        assert_eq!(c_fns[0].name, "handle_err");
        assert_eq!(c_fns[0].params.len(), 2);

        // Multi-line `#define` continuation must not be split by `inject_includes_safely`!
        let macro_src =
            "#define ADD(a, b) \\\n    ((a) + (b))\nint f(int x) { return ADD(x, 1); }\n";
        let injected = inject_includes_safely(macro_src, &["#include \"pdd_door.h\"".into()]);
        assert!(injected
            .starts_with("#define ADD(a, b) \\\n    ((a) + (b))\n#include \"pdd_door.h\"\n"));

        // MSVC `/showIncludes` containment checks
        let tmp = tempfile::tempdir().unwrap();
        let proj = strip_windows_verbatim(fs::canonicalize(tmp.path()).unwrap());
        let out = proj.join("target/pdd-door-cpp");
        let staged_hdr = out.join("project/include/ok.h");
        let unpinned_hdr = proj.join("secret.h");
        let sys_dir = tempfile::tempdir().unwrap();
        let sys_canon = strip_windows_verbatim(fs::canonicalize(sys_dir.path()).unwrap());
        let sys_hdr = sys_canon.join("stdio.h");
        fs::create_dir_all(staged_hdr.parent().unwrap()).unwrap();
        fs::write(&staged_hdr, "").unwrap();
        fs::write(&unpinned_hdr, "").unwrap();
        fs::write(&sys_hdr, "").unwrap();

        let ok_out = format!(
            "Note: including file: {}\nNote: including file: {}\n",
            staged_hdr.display(),
            sys_hdr.display()
        );
        verify_msvc_show_includes_with_sys_dirs(
            &ok_out,
            "",
            &proj,
            &out,
            std::slice::from_ref(&sys_canon),
        )
        .unwrap();

        let bad_out = format!("Note: including file: {}\n", unpinned_hdr.display());
        assert_eq!(
            verify_msvc_show_includes_with_sys_dirs(
                &bad_out,
                "",
                &proj,
                &out,
                std::slice::from_ref(&sys_canon),
            )
            .unwrap_err()
            .to_string(),
            "door-hash-mismatch"
        );
    }
}

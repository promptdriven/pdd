// Prompt: prompts/cli/code-space-jit.prompt.md

//! Temporary-copy Rust adapter builder for the shared `pdd.door.v2` Host protocol.
//!
//! Copies only crate build inputs into an owned temporary directory (default `target/pdd-door`),
//! prefers `--offline` (and `--locked` when no dependencies are injected and `Cargo.lock` exists)
//! so builds avoid live registry network traffic whenever dependencies are cached locally
//! (note: `file_hashes` pins workspace manifests, lockfiles, and sources, while external registry
//! crate tarballs remain outside the workspace file pin),
//! establishes ownership via `.pdd-door-managed` before pruning or writing, rejects any symlink
//! inside the output tree, verifies pinned `file_hashes` fail-closed across every compiled crate
//! file (including `Cargo.toml`, `Cargo.lock`, `build.rs`, `.cargo/config*`, library sources, and
//! intra-project path dependencies) from a single in-memory read, supports multiple prompts
//! sharing a `.rs` file and declared parameter names, injects `serde` derives only on reachable
//! boundary types, rewrites lexically scoped `std::time::SystemTime::now` (including inside
//! macros and fn pointers) to honor runtime `fixed_time` without rebuilding when only
//! `fixed_time` or `record` changes, supports Rust 2021 and 2024 editions, redirects stdout to
//! stderr on both Unix and Windows, and compiles the persistent `pdd_door` NDJSON binary.

use super::door::{validate_setup, DoorModule, DoorSetup, Substitution};
use super::executor::error;
use proc_macro2::{Group, Spacing, TokenStream, TokenTree};
use quote::{format_ident, quote, ToTokens};
use serde_json::{json, Map, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    env, fs, io,
    path::{Component, Path, PathBuf},
    process::{Command, Stdio},
    sync::{Condvar, Mutex, OnceLock},
};
use syn::{
    parse_quote,
    visit_mut::{self, VisitMut},
    Attribute, Block, Expr, Fields, FnArg, GenericArgument, Item, ItemFn, Macro, Pat,
    PathArguments, ReturnType, Stmt, Type, UseTree,
};

pub const DOOR_BUILD_RUST_ARG: &str = "__pdd-door-build-rust";
pub const RUST_DOOR_REL_DIR: &str = "target/pdd-door";
const MANAGED_MARKER_FILE: &str = ".pdd-door-managed";
const MANAGED_MARKER_CONTENT: &[u8] = b"pdd.door.v2.rust\n";

const MAX_HASHED_FILE_BYTES: u64 = 16 * 1024 * 1024;
const MAX_TOTAL_HASHED_BYTES: u64 = 32 * 1024 * 1024;
const MAX_HASHED_FILES: usize = 256;

type VerifiedCrateInputs = (
    BTreeMap<String, Vec<u8>>,
    BTreeMap<String, String>,
    BTreeSet<String>,
    String,
);

pub fn rust_door_binary_rel_path() -> &'static str {
    if cfg!(windows) {
        "target/pdd-door/target/debug/pdd_door.exe"
    } else {
        "target/pdd-door/target/debug/pdd_door"
    }
}

#[derive(Debug, Clone)]
pub struct RustDoorPrepared {
    pub out_dir: PathBuf,
    pub binary_path: PathBuf,
    pub crate_ident: String,
    pub rewritten_files: Vec<String>,
    pub injected_deps: bool,
    pub stripped_workspace_members: bool,
    project_cargo_config_hashes: [Option<[u8; 32]>; 2],
}

static ACTIVE_OUT_DIRS: OnceLock<(Mutex<BTreeSet<PathBuf>>, Condvar)> = OnceLock::new();

struct InProcessOutDirLock {
    key: PathBuf,
}

impl InProcessOutDirLock {
    fn acquire(key: PathBuf) -> Self {
        let (mtx, cv) =
            ACTIVE_OUT_DIRS.get_or_init(|| (Mutex::new(BTreeSet::new()), Condvar::new()));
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
        if let Some((mtx, cv)) = ACTIVE_OUT_DIRS.get() {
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
        let lock_root = base.join(format!("pdd-door-locks-uid-{uid}"));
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
        let lock_root = base.join("pdd-door-locks");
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
        if entry.file_name() == "target" {
            continue;
        }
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

    // Acquire a stable, environment-independent cross-process lock OUTSIDE `out_dir` BEFORE
    // checking or claiming `out_dir` so two cold builder processes (even with different TMPDIR
    // or USER values) racing on a fresh `out_dir` never collide and unmanaged directories are
    // never touched.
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

    // Serialize parent/child overlap validation + `.pdd-door-managed` claim across threads and
    // processes under a shared hierarchy lock acquired strictly AFTER the per-out_dir lock and
    // released immediately once ownership is claimed.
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
    // Level-2 inode lock on the owned `.pdd-door-managed` marker file itself so even builders
    // running under completely isolated temp namespaces still serialize on the exact `out_dir`.
    // Re-verify on Unix that the locked FD still matches the path's `(dev, ino)` to eliminate
    // any cold-start rename/replace race across isolated temp namespaces.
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

fn reject_escaping_symlinks_under(dir: &Path, canon_root: &Path, depth: usize) -> io::Result<()> {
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
            // Allow Cargo/build-script/macOS `.dSYM` symlinks that stay contained inside
            // `canon_root`, while failing closed on any dangling or escaping symlink.
            let target = fs::canonicalize(&path).map_err(|_| error("permission"))?;
            if !target.starts_with(canon_root) {
                return Err(error("permission"));
            }
            continue;
        }
        if meta.is_dir() {
            reject_escaping_symlinks_under(&path, canon_root, depth + 1)?;
        }
    }
    Ok(())
}

/// Entrypoint for `pdd __pdd-door-build-rust [--out target/pdd-door[/<subdir>]]`.
/// Reads `DoorSetup` JSON from the path in `PDD_DOOR_SETUP` and builds `pdd_door` in `cwd`.
pub fn run_rust_door_build_cli(cwd: &Path, args: &[String]) -> io::Result<()> {
    let mut out_rel = RUST_DOOR_REL_DIR.to_owned();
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
    build_rust_door(&canon_cwd, &setup, &out_dir)?;
    Ok(())
}

/// Validates that a CLI `--out` path is under `target/pdd-door` (or `target/pdd-door-*`),
/// never `target/debug`, `target/release`, or any unrelated directory.
fn is_safe_cli_out_rel(raw: &str) -> bool {
    if !is_safe_rel_path(raw) {
        return false;
    }
    let norm = normalize_rel(raw);
    let parts: Vec<&str> = norm.split('/').collect();
    parts.len() >= 2
        && parts[0] == "target"
        && (parts[1] == "pdd-door" || parts[1].starts_with("pdd-door-"))
        && parts
            .iter()
            .all(|p| !p.is_empty() && *p != "." && *p != "..")
}

/// Resolves `out_rel` under `canon_project/target/` while rejecting any symlink component along
/// existing prefixes so `--out` can never write or prune outside `canon_project/target/`.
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

/// Validates that `out_dir` cannot overwrite or prune the project root, `src/`, `.git/`,
/// standard Cargo build output dirs (`target/debug`, `target/release`, etc.), or any existing
/// non-empty directory that lacks our `.pdd-door-managed` ownership marker.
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
    if abs_out == canon_project || canon_project.starts_with(&abs_out) {
        return Err(error("permission"));
    }
    for protected in [
        canon_project.join("src"),
        canon_project.join(".git"),
        canon_project.join("target/debug"),
        canon_project.join("target/release"),
        canon_project.join("target/doc"),
    ] {
        if abs_out == protected
            || abs_out.starts_with(&protected)
            || protected.starts_with(&abs_out)
        {
            return Err(error("permission"));
        }
    }
    // Reject any symlink along existing prefix components (both inside and outside canon_project).
    let mut walk = PathBuf::new();
    for comp in abs_out.components() {
        walk.push(comp);
        if let Ok(meta) = fs::symlink_metadata(&walk) {
            if meta.file_type().is_symlink() {
                // Allow OS-standard root temp-dir symlinks (e.g. macOS `/var -> /private/var`)
                // only strictly above canon_project and outside canon_project itself.
                let inside_project = walk.starts_with(canon_project);
                let is_target_or_child = walk == abs_out;
                if inside_project || is_target_or_child {
                    return Err(error("permission"));
                }
            }
        }
    }

    // Reject overlapping nested managed output roots: refuse creating a child managed root
    // inside any existing managed ancestor, or claiming a parent over any managed descendant.
    {
        let mut anc = abs_out.parent();
        while let Some(parent_dir) = anc {
            if dir_contains_managed_marker(parent_dir) {
                return Err(error("permission"));
            }
            anc = parent_dir.parent();
        }
    }

    // Establish ownership before touching/pruning any existing non-empty directory.
    if let Ok(meta) = fs::symlink_metadata(&abs_out) {
        if !meta.is_dir() {
            return Err(error("permission"));
        }
        if has_nested_managed_descendant(&abs_out, 0)? {
            return Err(error("permission"));
        }
        let has_valid_marker = dir_contains_managed_marker(&abs_out);
        if !has_valid_marker {
            let is_empty = fs::read_dir(&abs_out)?.next().is_none();
            if !is_empty {
                return Err(error("permission"));
            }
        }
    } else {
        fs::create_dir_all(&abs_out)?;
    }
    let canon_out = strip_windows_verbatim(fs::canonicalize(&abs_out)?);
    if canon_out == canon_project || canon_project.starts_with(&canon_out) {
        return Err(error("permission"));
    }
    for protected in [
        canon_project.join("src"),
        canon_project.join(".git"),
        canon_project.join("target/debug"),
        canon_project.join("target/release"),
        canon_project.join("target/doc"),
    ] {
        if canon_out == protected
            || canon_out.starts_with(&protected)
            || protected.starts_with(&canon_out)
        {
            return Err(error("permission"));
        }
    }
    // Create `.pdd-door-managed` atomically with `create_new` (O_EXCL) so concurrent cold-start
    // builders under isolated temp namespaces never replace the marker inode out from under a peer.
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
    Ok(canon_out)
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

fn parse_cargo_built_executable(stdout: &[u8]) -> Option<PathBuf> {
    let text = std::str::from_utf8(stdout).ok()?;
    let mut found = None;
    for line in text.lines() {
        let Ok(msg) = serde_json::from_str::<Value>(line) else {
            continue;
        };
        if msg.get("reason").and_then(Value::as_str) != Some("compiler-artifact") {
            continue;
        }
        let Some(target) = msg.get("target") else {
            continue;
        };
        if target.get("name").and_then(Value::as_str) != Some("pdd_door") {
            continue;
        }
        let is_bin = target
            .get("kind")
            .and_then(Value::as_array)
            .is_some_and(|kinds| kinds.iter().any(|k| k.as_str() == Some("bin")));
        if !is_bin {
            continue;
        }
        if let Some(exec_str) = msg.get("executable").and_then(Value::as_str) {
            if !exec_str.is_empty() {
                found = Some(PathBuf::from(exec_str));
            }
        }
    }
    found
}

fn run_cargo_door_build(
    out_dir: &Path,
    target_dir: &Path,
    offline: bool,
    locked: bool,
) -> io::Result<Option<PathBuf>> {
    let mut cmd = Command::new("cargo");
    cmd.args([
        "build",
        "--bin",
        "pdd_door",
        "--message-format=json-render-diagnostics",
        "--config",
        r#"profile.dev.panic="unwind""#,
        "--config",
        r#"profile.release.panic="unwind""#,
        "--target-dir",
    ])
    .arg(target_dir);
    if offline {
        cmd.arg("--offline").env("RUSTUP_AUTO_INSTALL", "0");
    }
    if locked {
        cmd.arg("--locked");
    }
    cmd.current_dir(out_dir)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .env_remove("CARGO_TARGET_DIR")
        .env_remove("RUSTFLAGS")
        .env_remove("CARGO_ENCODED_RUSTFLAGS")
        .env_remove("CARGO_PROFILE_DEV_PANIC")
        .env_remove("CARGO_PROFILE_RELEASE_PANIC");
    let output = cmd.output()?;
    if !output.status.success() {
        return Ok(None);
    }
    Ok(parse_cargo_built_executable(&output.stdout))
}

fn stage_built_binary(src_exec: &Path, dst_binary: &Path) -> io::Result<()> {
    if let Some(parent) = dst_binary.parent() {
        fs::create_dir_all(parent)?;
    }
    let tmp_name = format!(
        ".{}.tmp.{}",
        dst_binary
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("pdd_door"),
        std::process::id()
    );
    let tmp_path = dst_binary.with_file_name(tmp_name);
    fs::copy(src_exec, &tmp_path)?;
    if let Err(err) = fs::rename(&tmp_path, dst_binary) {
        let _ = fs::remove_file(&tmp_path);
        return Err(err);
    }
    Ok(())
}

/// Verifies pinned `file_hashes`, prepares the transformed temporary copy, and compiles
/// the `pdd_door` binary inside `out_dir/target/debug/pdd_door`.
/// Holds an exclusive per-`out_dir` lock across preparation and compilation so concurrent
/// builds never clobber generated sources, tries `--offline` first so local/CI runs require
/// zero live registry access when dependencies are cached, and discovers the compiled binary
/// via Cargo's `compiler-artifact` JSON messages (including custom `[build] target` layouts).
pub fn build_rust_door(
    project_dir: &Path,
    setup: &DoorSetup,
    out_dir: &Path,
) -> io::Result<PathBuf> {
    validate_setup(setup, None)?;
    if !setup.imports.is_empty() {
        return Err(error("door-invalid-setup"));
    }
    let canon_project = strip_windows_verbatim(fs::canonicalize(project_dir)?);
    if !canon_project.is_dir() || !canon_project.join("Cargo.toml").is_file() {
        return Err(error("door-invalid-setup"));
    }
    let root_lib_rel = resolve_root_lib_rel(&canon_project)?;
    if !canon_project.join(&root_lib_rel).is_file() {
        return Err(error("rust-door-missing-lib"));
    }

    let (canon_out, _lock) = acquire_out_dir_lock(&canon_project, out_dir)?;
    let prepared = prepare_rust_door_locked(&canon_project, &canon_out, setup)?;
    let target_dir = prepared.out_dir.join("target");
    if let Ok(meta) = fs::symlink_metadata(&target_dir) {
        if meta.file_type().is_symlink() || !meta.is_dir() {
            return Err(error("permission"));
        }
        let canon_target = fs::canonicalize(&target_dir).map_err(|_| error("permission"))?;
        reject_escaping_symlinks_under(&target_dir, &canon_target, 0)?;
    }
    let lock_path = prepared.out_dir.join("Cargo.lock");
    let has_lockfile = lock_path.is_file();
    let lockfile_may_change = prepared.injected_deps || prepared.stripped_workspace_members;
    let is_pinned = setup.file_hashes.is_some();
    let can_lock = is_pinned && !lockfile_may_change && has_lockfile;
    let pre_build_lock_pkgs = if is_pinned && lockfile_may_change && has_lockfile {
        let bytes = fs::read(&lock_path).map_err(|_| error("door-hash-mismatch"))?;
        Some(parse_cargo_lock_packages(&bytes)?)
    } else {
        None
    };
    let env_is_truthy = |key: &str| {
        env::var(key).ok().is_some_and(|v| {
            matches!(
                v.trim().to_ascii_lowercase().as_str(),
                "1" | "true" | "yes" | "on"
            )
        })
    };
    let explicit_offline = env_is_truthy("CARGO_NET_OFFLINE") || env_is_truthy("PDD_DOOR_OFFLINE");
    let allow_pinned_network = env_is_truthy("PDD_DOOR_ALLOW_NETWORK");
    let force_offline = explicit_offline || (is_pinned && !allow_pinned_network);
    let built_exec = match run_cargo_door_build(&prepared.out_dir, &target_dir, true, can_lock)? {
        Some(exec) => exec,
        None if !force_offline => {
            run_cargo_door_build(&prepared.out_dir, &target_dir, false, can_lock)?
                .ok_or_else(|| error("build-failed"))?
        }
        None => return Err(error("build-failed")),
    };
    // Verify `<project>/.cargo/config.toml` and `<project>/.cargo/config` did not change or
    // appear during `cargo build` (eliminates TOCTOU when Cargo walks up from `out_dir`).
    if is_pinned {
        let post_cfg_hashes = snapshot_project_cargo_config_hashes(&canon_project)?;
        if post_cfg_hashes != prepared.project_cargo_config_hashes {
            return Err(error("door-hash-mismatch"));
        }
    }
    if let Some(orig_pkgs) = pre_build_lock_pkgs {
        let post_bytes = fs::read(&lock_path).map_err(|_| error("door-hash-mismatch"))?;
        let post_pkgs = parse_cargo_lock_packages(&post_bytes)?;
        // Every locked package retained in the built crate must keep its exact original
        // `(version, source, checksum)` entries; unrelated workspace members stripped from the
        // temporary copy may drop out cleanly without triggering a false mismatch.
        for (name, post_versions) in &post_pkgs {
            if let Some(orig_versions) = orig_pkgs.get(name) {
                if !post_versions.is_subset(orig_versions) {
                    return Err(error("door-hash-mismatch"));
                }
            } else if !prepared.injected_deps {
                // When only unrelated workspace members were stripped (no injected deps),
                // no brand-new packages may appear in the updated lockfile.
                return Err(error("door-hash-mismatch"));
            }
        }
    }

    let built_meta = fs::symlink_metadata(&built_exec).map_err(|_| error("build-failed"))?;
    if built_meta.file_type().is_symlink() || !built_meta.is_file() {
        return Err(error("permission"));
    }
    let canon_built =
        strip_windows_verbatim(fs::canonicalize(&built_exec).map_err(|_| error("build-failed"))?);
    let canon_target_dir =
        strip_windows_verbatim(fs::canonicalize(&target_dir).map_err(|_| error("build-failed"))?);
    if !canon_built.starts_with(&canon_target_dir) {
        return Err(error("permission"));
    }
    // If Cargo wrote the artifact under `target/<triple>/debug/` (e.g. project `.cargo/config.toml`
    // sets `[build] target = "..."`), stage it atomically at `prepared.binary_path`.
    let promised_canon = fs::canonicalize(&prepared.binary_path)
        .map(strip_windows_verbatim)
        .ok();
    if promised_canon.as_ref() != Some(&canon_built) {
        stage_built_binary(&canon_built, &prepared.binary_path)?;
    }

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

/// Prepares the transformed Rust crate in `out_dir` without invoking `cargo build`.
/// Only writes files whose bytes actually changed so Cargo preserves incremental compilation
/// of unchanged modules and dependencies.
pub fn prepare_rust_door(
    project_dir: &Path,
    setup: &DoorSetup,
    out_dir: &Path,
) -> io::Result<RustDoorPrepared> {
    validate_setup(setup, None)?;
    if !setup.imports.is_empty() {
        return Err(error("door-invalid-setup"));
    }
    let canon_project = strip_windows_verbatim(fs::canonicalize(project_dir)?);
    if !canon_project.is_dir() || !canon_project.join("Cargo.toml").is_file() {
        return Err(error("door-invalid-setup"));
    }
    let root_lib_rel = resolve_root_lib_rel(&canon_project)?;
    if !canon_project.join(&root_lib_rel).is_file() {
        return Err(error("rust-door-missing-lib"));
    }

    let (canon_out, _lock) = acquire_out_dir_lock(&canon_project, out_dir)?;
    prepare_rust_door_locked(&canon_project, &canon_out, setup)
}

fn resolve_root_lib_rel_from_bytes(manifest_bytes: &[u8]) -> io::Result<String> {
    let raw = std::str::from_utf8(manifest_bytes).map_err(|_| error("door-invalid-setup"))?;
    let doc: toml::Value = toml::from_str(raw).map_err(|_| error("door-invalid-setup"))?;
    if let Some(lib_path) = doc
        .get("lib")
        .and_then(|l| l.get("path"))
        .and_then(toml::Value::as_str)
    {
        let trimmed = lib_path.trim();
        let cleaned = trimmed
            .replace('\\', "/")
            .trim_start_matches("./")
            .to_owned();
        if trimmed.is_empty()
            || trimmed.contains('\0')
            || Path::new(trimmed).is_absolute()
            || !is_safe_rel_path(&cleaned)
            || !cleaned.ends_with(".rs")
        {
            return Err(error("door-invalid-setup"));
        }
        return Ok(normalize_rel(&cleaned));
    }
    Ok("src/lib.rs".to_owned())
}

fn resolve_root_lib_rel(canon_project: &Path) -> io::Result<String> {
    let bytes =
        fs::read(canon_project.join("Cargo.toml")).map_err(|_| error("door-invalid-setup"))?;
    resolve_root_lib_rel_from_bytes(&bytes)
}

type LockPackageMap = BTreeMap<String, BTreeSet<(String, Option<String>, Option<String>)>>;

fn parse_cargo_lock_packages(bytes: &[u8]) -> io::Result<LockPackageMap> {
    let text = std::str::from_utf8(bytes).map_err(|_| error("door-hash-mismatch"))?;
    let doc: toml::Value = toml::from_str(text).map_err(|_| error("door-hash-mismatch"))?;
    let mut out: LockPackageMap = BTreeMap::new();
    if let Some(pkgs) = doc.get("package").and_then(toml::Value::as_array) {
        for pkg in pkgs {
            let Some(tbl) = pkg.as_table() else {
                continue;
            };
            let Some(name) = tbl.get("name").and_then(toml::Value::as_str) else {
                continue;
            };
            let Some(version) = tbl.get("version").and_then(toml::Value::as_str) else {
                continue;
            };
            let source = tbl
                .get("source")
                .and_then(toml::Value::as_str)
                .map(str::to_owned);
            let checksum = tbl
                .get("checksum")
                .and_then(toml::Value::as_str)
                .map(str::to_owned);
            out.entry(name.to_owned())
                .or_default()
                .insert((version.to_owned(), source, checksum));
        }
    }
    Ok(out)
}

fn prepare_rust_door_locked(
    canon_project: &Path,
    canon_out: &Path,
    setup: &DoorSetup,
) -> io::Result<RustDoorPrepared> {
    // 2. Read every compiled crate input ONCE into memory (zero TOCTOU) and verify hashes fail-closed.
    let (mut source_bytes, compiled_hashes, mut extra_mirrored_files, root_lib_rel) =
        load_and_verify_crate_inputs(canon_project, canon_out, setup)?;
    let build_setup_fp = build_setup_fingerprint(setup);
    let mut mirrored_dep_dirs: BTreeSet<String> = BTreeSet::new();
    for rel in source_bytes.keys() {
        if rel != "Cargo.toml" && rel.ends_with("/Cargo.toml") {
            if let Some(dir_rel) = rel.strip_suffix("/Cargo.toml") {
                mirrored_dep_dirs.insert(dir_rel.to_owned());
            }
        }
    }

    // 3. Parse all root library .rs files from verified in-memory bytes (supporting custom
    //    `[lib] path`, `include!()` expression fragments, and excluding binary entry points
    //    and mirrored path-dependency crates).
    let mut rs_files: Vec<String> = source_bytes
        .keys()
        .filter(|rel| {
            is_library_rs_file_with_root(rel, &root_lib_rel)
                && !mirrored_dep_dirs
                    .iter()
                    .any(|d| rel.starts_with(&format!("{d}/")))
        })
        .cloned()
        .collect();
    rs_files.sort();

    let mut parsed_files: BTreeMap<String, syn::File> = BTreeMap::new();
    let mut root_expr_fragments: BTreeMap<String, syn::Expr> = BTreeMap::new();
    let mut root_included_files: BTreeMap<String, syn::File> = BTreeMap::new();
    for rel in &rs_files {
        let bytes = &source_bytes[rel];
        let text = std::str::from_utf8(bytes).map_err(|_| error("build-failed"))?;
        if let Ok(parsed) = syn::parse_file(text) {
            parsed_files.insert(rel.clone(), parsed);
        } else if let Ok(expr) = syn::parse_str::<syn::Expr>(text) {
            root_expr_fragments.insert(rel.clone(), expr);
        } else {
            return Err(error("build-failed"));
        }
    }

    // Scan `include_str!`/`include_bytes!`/`include!` references across root crate sources in
    // BOTH pinned and unpinned modes:
    // - Pinned mode fails closed on absolute/escaping/non-literal (non-OUT_DIR) includes or any
    //   referenced file missing from `file_hashes`, and mirrors verified files into `out_dir`.
    // - Unpinned mode mirrors referenced in-project files (e.g. `../README.md`) into `out_dir`.
    {
        let mut include_total = 0u64;
        let mut pending_includes: Vec<String> = Vec::new();
        let mut queued_includes: BTreeSet<String> = BTreeSet::new();
        let mut unverifiable = false;
        let is_pinned = setup.file_hashes.is_some();
        for (rel, file) in &parsed_files {
            if is_pinned {
                verify_pinned_mod_path_attrs_in_file(
                    rel,
                    &root_lib_rel,
                    "",
                    file,
                    &compiled_hashes,
                    &mut unverifiable,
                );
                if file_imports_include_macro(file) {
                    unverifiable = true;
                }
            }
            let mut found = Vec::new();
            collect_included_rel_paths_in_file(rel, file, &mut found, &mut unverifiable);
            for p in found {
                if queued_includes.insert(p.clone()) {
                    pending_includes.push(p);
                }
            }
        }
        for (rel, expr) in &root_expr_fragments {
            if is_pinned && expr_imports_include_macro(expr) {
                unverifiable = true;
            }
            let mut found = Vec::new();
            collect_included_rel_paths_in_expr(rel, expr, &mut found, &mut unverifiable);
            for p in found {
                if queued_includes.insert(p.clone()) {
                    pending_includes.push(p);
                }
            }
        }
        let mut scanned_extra: BTreeSet<String> = BTreeSet::new();
        let mut idx = 0usize;
        while idx < pending_includes.len() {
            if idx >= MAX_HASHED_FILES {
                if is_pinned {
                    return Err(error("door-hash-mismatch"));
                }
                break;
            }
            let inc_rel = pending_includes[idx].clone();
            idx += 1;
            if is_pinned {
                if !compiled_hashes.contains_key(&inc_rel) {
                    return Err(error("door-hash-mismatch"));
                }
                if !inc_rel.starts_with("target/")
                    && !inc_rel.starts_with(".git/")
                    && !inc_rel.starts_with(".cargo/")
                    && inc_rel != MANAGED_MARKER_FILE
                {
                    extra_mirrored_files.insert(inc_rel.clone());
                }
            } else if !source_bytes.contains_key(&inc_rel)
                && !inc_rel.starts_with("target/")
                && !inc_rel.starts_with(".git/")
                && !inc_rel.starts_with(".cargo/")
                && inc_rel != MANAGED_MARKER_FILE
            {
                if let Ok(bytes) = read_contained_file(canon_project, &inc_rel, &mut include_total)
                {
                    extra_mirrored_files.insert(inc_rel.clone());
                    source_bytes.insert(inc_rel.clone(), bytes);
                }
            }
            if inc_rel.ends_with(".rs") && scanned_extra.insert(inc_rel.clone()) {
                if let Some(bytes) = source_bytes.get(&inc_rel) {
                    if let Ok(text) = std::str::from_utf8(bytes) {
                        let mut found = Vec::new();
                        let in_dep_dir = mirrored_dep_dirs
                            .iter()
                            .any(|d| inc_rel.starts_with(&format!("{d}/")));
                        if let Ok(sub_file) = syn::parse_file(text) {
                            if is_pinned {
                                verify_pinned_mod_path_attrs_in_file(
                                    &inc_rel,
                                    &root_lib_rel,
                                    "",
                                    &sub_file,
                                    &compiled_hashes,
                                    &mut unverifiable,
                                );
                                if file_imports_include_macro(&sub_file) {
                                    unverifiable = true;
                                }
                            }
                            collect_included_rel_paths_in_file(
                                &inc_rel,
                                &sub_file,
                                &mut found,
                                &mut unverifiable,
                            );
                            if !in_dep_dir
                                && !parsed_files.contains_key(&inc_rel)
                                && !root_expr_fragments.contains_key(&inc_rel)
                            {
                                root_included_files.insert(inc_rel.clone(), sub_file);
                            }
                        } else if let Ok(sub_expr) = syn::parse_str::<syn::Expr>(text) {
                            if is_pinned && expr_imports_include_macro(&sub_expr) {
                                unverifiable = true;
                            }
                            collect_included_rel_paths_in_expr(
                                &inc_rel,
                                &sub_expr,
                                &mut found,
                                &mut unverifiable,
                            );
                            if !in_dep_dir
                                && !parsed_files.contains_key(&inc_rel)
                                && !root_included_files.contains_key(&inc_rel)
                            {
                                root_expr_fragments.insert(inc_rel.clone(), sub_expr);
                            }
                        }
                        for p in found {
                            if queued_includes.insert(p.clone()) {
                                pending_includes.push(p);
                            }
                        }
                    }
                }
            }
        }
        if is_pinned && unverifiable {
            return Err(error("door-hash-mismatch"));
        }
    }

    let pre_ws_doc = source_bytes
        .get("Cargo.toml")
        .and_then(|b| std::str::from_utf8(b).ok())
        .and_then(|s| toml::from_str::<toml::Value>(s).ok())
        .filter(|v| v.get("workspace").and_then(toml::Value::as_table).is_some());
    let pre_enclosing = if let Some(doc) = pre_ws_doc {
        Some((canon_project.to_path_buf(), doc))
    } else {
        find_enclosing_workspace(canon_project)
    };
    let pre_ws_deps = pre_enclosing
        .as_ref()
        .and_then(|(_, v)| v.get("workspace"))
        .and_then(|w| w.get("dependencies"))
        .and_then(toml::Value::as_table);
    let (serde_dep_key, serde_json_dep_key) =
        detect_serde_dep_names(source_bytes.get("Cargo.toml"), pre_ws_deps);
    let serde_crate_ident = serde_dep_key.replace('-', "_");
    let serde_json_crate_ident = serde_json_dep_key.replace('-', "_");
    let (mut enabled_root_features, root_serde_opt_features, root_feats_map) =
        inspect_manifest_features(
            source_bytes.get("Cargo.toml"),
            &serde_dep_key,
            &serde_json_dep_key,
        );
    let mut file_mod_overrides: BTreeMap<String, Vec<String>>;

    let single_file_mode = setup.modules.is_empty() && setup.file.is_some();
    let single_file_export = if single_file_mode {
        setup.export.as_deref()
    } else {
        None
    };
    let mut omitted_ops_prompts: BTreeSet<String> = setup
        .modules
        .iter()
        .filter(|(_, m)| m.swap.is_none() && m.operations.is_empty())
        .map(|(p, _)| p.clone())
        .collect();
    if single_file_mode && setup.export.is_none() {
        if let Some(file) = setup.file.as_deref() {
            omitted_ops_prompts.insert(normalize_rel(file));
        }
    }

    // 4. Fixed-point analysis: compute effective modules, crate index, manual serde impls,
    //    and boundary reqs under `enabled_root_features`; if discovering optional serde features
    //    activates additional Cargo features, re-run so all passes observe the final feature set.
    let mut extra_serde_features: BTreeSet<String> = BTreeSet::new();
    let (effective_modules, exposed_mod_paths, crate_index, manual_ser, manual_de, boundary_reqs) = {
        let mut iter = 0usize;
        loop {
            file_mod_overrides =
                collect_file_mod_overrides(&parsed_files, &root_lib_rel, &enabled_root_features);
            let eff_mods = build_effective_modules(
                &parsed_files,
                setup,
                &root_lib_rel,
                &enabled_root_features,
            )?;
            let mut exp_paths: BTreeSet<Vec<String>> = BTreeSet::new();
            let mut register_exposed_rel = |rel: &str| {
                let segs =
                    mod_segments_for_rel_with_overrides(rel, &root_lib_rel, &file_mod_overrides);
                for depth in 1..=segs.len() {
                    exp_paths.insert(segs[..depth].to_vec());
                }
            };
            for module in eff_mods.values() {
                register_exposed_rel(&normalize_rel(&module.file));
                for spec in module.errors.values() {
                    if let Some((err_file, _)) = spec.split_once('#') {
                        register_exposed_rel(&normalize_rel(err_file));
                    }
                }
            }
            let (raw_manual_impls, type_field_refs) =
                scan_crate_types(&parsed_files, &root_lib_rel, &enabled_root_features);
            let c_index = build_crate_index(
                &parsed_files,
                &type_field_refs,
                &root_lib_rel,
                &file_mod_overrides,
                &enabled_root_features,
            );
            for module in eff_mods.values() {
                for spec in module.errors.values() {
                    if let Some((canon_mod_key, _)) = error_spec_type_key(spec, &c_index) {
                        let def_segs = mod_key_segments(&canon_mod_key, &c_index);
                        for depth in 1..=def_segs.len() {
                            exp_paths.insert(def_segs[..depth].to_vec());
                        }
                    }
                }
            }
            let (m_ser, m_de) = resolve_manual_serde_impls(&raw_manual_impls, &c_index);
            let b_reqs = collect_boundary_types(
                &parsed_files,
                &eff_mods,
                &c_index,
                &m_ser,
                &m_de,
                single_file_export,
                &enabled_root_features,
            );
            let newly_needed = collect_needed_boundary_serde_features(
                &parsed_files,
                &b_reqs,
                &m_ser,
                &m_de,
                &c_index,
                &enabled_root_features,
                &root_serde_opt_features,
            );
            let prev_len = enabled_root_features.len();
            for feat in newly_needed {
                expand_feature_into(&root_feats_map, &feat, &mut enabled_root_features);
                extra_serde_features.insert(feat);
            }
            iter += 1;
            if enabled_root_features.len() == prev_len || iter >= 4 {
                break (eff_mods, exp_paths, c_index, m_ser, m_de, b_reqs);
            }
        }
    };

    // 5. Write non-transformed verified crate files AND intra-project path-dep snapshots from
    //    the already-verified in-memory bytes so Cargo never rereads live unverified files.
    let mut synced_files = BTreeSet::new();
    synced_files.insert(MANAGED_MARKER_FILE.to_owned());
    let mut rewritten_files = Vec::new();
    let pinned_rel_set: BTreeSet<String> = setup
        .file_hashes
        .as_ref()
        .map(|hashes| hashes.keys().map(|k| normalize_rel(k)).collect())
        .unwrap_or_default();
    let has_mirrored_deps = !mirrored_dep_dirs.is_empty();
    let clock_crate_dir = canon_out.join(".pdd_door_clock");
    if has_mirrored_deps {
        const CLOCK_CARGO_TOML: &str = r#"[package]
name = "pdd_door_clock"
version = "0.1.0"
edition = "2021"
"#;
        const CLOCK_LIB_RS: &str = r#"use std::sync::OnceLock;
use std::time::SystemTime;

static FIXED_TIME: OnceLock<SystemTime> = OnceLock::new();

pub fn init(fixed: Option<SystemTime>) {
    if let Some(t) = fixed {
        let _ = FIXED_TIME.set(t);
    }
}

pub fn system_time_now() -> SystemTime {
    FIXED_TIME.get().copied().unwrap_or_else(SystemTime::now)
}
"#;
        if write_safe_rel_if_changed(
            canon_out,
            ".pdd_door_clock/Cargo.toml",
            CLOCK_CARGO_TOML.as_bytes(),
        )? {
            rewritten_files.push(".pdd_door_clock/Cargo.toml".into());
        }
        synced_files.insert(".pdd_door_clock/Cargo.toml".into());
        if write_safe_rel_if_changed(
            canon_out,
            ".pdd_door_clock/src/lib.rs",
            CLOCK_LIB_RS.as_bytes(),
        )? {
            rewritten_files.push(".pdd_door_clock/src/lib.rs".into());
        }
        synced_files.insert(".pdd_door_clock/src/lib.rs".into());
    }

    // Transform mirrored intra-project path dependencies so their transitive path dependencies
    // resolve into `canon_out` snapshots and their `SystemTime::now()` calls observe the same
    // fixed clock as the main crate inside the Door process.
    let root_ws_doc = source_bytes
        .get("Cargo.toml")
        .and_then(|b| std::str::from_utf8(b).ok())
        .and_then(|s| toml::from_str::<toml::Value>(s).ok())
        .filter(|v| v.get("workspace").and_then(toml::Value::as_table).is_some());
    let root_enclosing = if let Some(doc) = root_ws_doc {
        Some((canon_project.to_path_buf(), doc))
    } else {
        find_enclosing_workspace(canon_project)
    };
    let mut handled_dep_files: BTreeSet<String> = BTreeSet::new();
    let dep_parent_features = collect_parent_enabled_dep_features(
        &source_bytes,
        canon_project,
        &mirrored_dep_dirs,
        &enabled_root_features,
    );
    let mut dep_unpinned_includes: Vec<(String, Vec<u8>)> = Vec::new();
    let mut dep_include_total = 0u64;
    for dep_dir in &mirrored_dep_dirs {
        let dep_manifest_rel = format!("{dep_dir}/Cargo.toml");
        let Some(dep_manifest_bytes) = source_bytes.get(&dep_manifest_rel) else {
            continue;
        };
        let Ok(dep_manifest_raw) = std::str::from_utf8(dep_manifest_bytes) else {
            continue;
        };
        let Ok(mut dep_doc) = toml::from_str::<toml::Value>(dep_manifest_raw) else {
            continue;
        };
        let dep_manifest_dir = canon_project.join(dep_dir);
        let dep_enclosing = if dep_doc
            .get("workspace")
            .and_then(toml::Value::as_table)
            .is_some()
        {
            Some((dep_manifest_dir.clone(), dep_doc.clone()))
        } else {
            let mut found = None;
            let mut cur_rel = Path::new(dep_dir).parent();
            while let Some(parent_rel) = cur_rel {
                let candidate_rel = if parent_rel.as_os_str().is_empty() {
                    "Cargo.toml".to_owned()
                } else {
                    format!(
                        "{}/Cargo.toml",
                        normalize_rel(&parent_rel.to_string_lossy())
                    )
                };
                if let Some(doc) = source_bytes
                    .get(&candidate_rel)
                    .and_then(|b| std::str::from_utf8(b).ok())
                    .and_then(|s| toml::from_str::<toml::Value>(s).ok())
                    .filter(|v| v.get("workspace").and_then(toml::Value::as_table).is_some())
                {
                    let dir = if parent_rel.as_os_str().is_empty() {
                        canon_project.to_path_buf()
                    } else {
                        canon_project.join(parent_rel)
                    };
                    found = Some((dir, doc));
                    break;
                }
                cur_rel = parent_rel.parent();
            }
            found.or_else(|| root_enclosing.clone())
        };
        let dep_ws_dir = dep_enclosing.as_ref().map(|(d, _)| d.as_path());
        let dep_ws_pkg = dep_enclosing
            .as_ref()
            .and_then(|(_, v)| v.get("workspace"))
            .and_then(|w| w.get("package"))
            .and_then(toml::Value::as_table);
        let dep_ws_deps = dep_enclosing
            .as_ref()
            .and_then(|(_, v)| v.get("workspace"))
            .and_then(|w| w.get("dependencies"))
            .and_then(toml::Value::as_table);
        let dep_ws_lints = dep_enclosing
            .as_ref()
            .and_then(|(_, v)| v.get("workspace"))
            .and_then(|w| w.get("lints"))
            .cloned();

        let is_proc_macro = dep_doc
            .get("lib")
            .and_then(|l| l.get("proc-macro"))
            .and_then(toml::Value::as_bool)
            == Some(true);
        let custom_lib_rel = dep_doc
            .get("lib")
            .and_then(|l| l.get("path"))
            .and_then(toml::Value::as_str)
            .map(normalize_rel);
        let dep_lib_root = custom_lib_rel
            .clone()
            .unwrap_or_else(|| "src/lib.rs".to_owned());
        let dep_lib_dir_prefix = Path::new(&dep_lib_root)
            .parent()
            .map(|p| normalize_rel(&p.to_string_lossy()))
            .filter(|s| !s.is_empty())
            .map(|s| format!("{s}/"))
            .unwrap_or_default();
        let dep_prefix = format!("{dep_dir}/");
        let mut dep_parsed: BTreeMap<String, syn::File> = BTreeMap::new();
        let mut dep_expr_fragments: BTreeMap<String, syn::Expr> = BTreeMap::new();
        if !is_proc_macro {
            for (rel, bytes) in &source_bytes {
                if let Some(sub_rel) = rel.strip_prefix(&dep_prefix) {
                    let is_dep_lib_rs = if custom_lib_rel.is_some() {
                        sub_rel == dep_lib_root
                            || (sub_rel.ends_with(".rs")
                                && sub_rel.starts_with(&dep_lib_dir_prefix)
                                && sub_rel != "build.rs"
                                && sub_rel != "src/main.rs"
                                && !sub_rel.starts_with("src/bin/")
                                && !sub_rel.starts_with("tests/")
                                && !sub_rel.starts_with("benches/")
                                && !sub_rel.starts_with("examples/"))
                    } else {
                        is_library_rs_file(sub_rel)
                    };
                    if is_dep_lib_rs {
                        if let Ok(text) = std::str::from_utf8(bytes) {
                            if let Ok(parsed) = syn::parse_file(text) {
                                dep_parsed.insert(sub_rel.to_owned(), parsed);
                            } else if let Ok(expr) = syn::parse_str::<syn::Expr>(text) {
                                dep_expr_fragments.insert(sub_rel.to_owned(), expr);
                            }
                        }
                    }
                }
            }
        }
        // Scan `#[path]`, aliased `use ...::include*`, and `include_str!`/`include_bytes!`/`include!`
        // inside path-dependency sources too!
        {
            let is_pinned = setup.file_hashes.is_some();
            let mut pending_dep_inc = Vec::new();
            let mut queued_dep_inc = BTreeSet::new();
            let mut dep_unverifiable = false;
            for (sub_rel, dep_file) in &dep_parsed {
                let full_rel = format!("{dep_dir}/{sub_rel}");
                if is_pinned {
                    verify_pinned_mod_path_attrs_in_file(
                        sub_rel,
                        &dep_lib_root,
                        dep_dir,
                        dep_file,
                        &compiled_hashes,
                        &mut dep_unverifiable,
                    );
                    if file_imports_include_macro(dep_file) {
                        dep_unverifiable = true;
                    }
                }
                let mut found = Vec::new();
                collect_included_rel_paths_in_file(
                    &full_rel,
                    dep_file,
                    &mut found,
                    &mut dep_unverifiable,
                );
                for p in found {
                    if queued_dep_inc.insert(p.clone()) {
                        pending_dep_inc.push(p);
                    }
                }
            }
            for (sub_rel, dep_expr) in &dep_expr_fragments {
                let full_rel = format!("{dep_dir}/{sub_rel}");
                if is_pinned && expr_imports_include_macro(dep_expr) {
                    dep_unverifiable = true;
                }
                let mut found = Vec::new();
                collect_included_rel_paths_in_expr(
                    &full_rel,
                    dep_expr,
                    &mut found,
                    &mut dep_unverifiable,
                );
                for p in found {
                    if queued_dep_inc.insert(p.clone()) {
                        pending_dep_inc.push(p);
                    }
                }
            }
            if is_pinned && (dep_unverifiable || pending_dep_inc.len() > MAX_HASHED_FILES) {
                return Err(error("door-hash-mismatch"));
            }
            for inc_rel in pending_dep_inc {
                let mut inc_bytes_opt: Option<Vec<u8>> = None;
                if is_pinned {
                    if !compiled_hashes.contains_key(&inc_rel) {
                        return Err(error("door-hash-mismatch"));
                    }
                    inc_bytes_opt = source_bytes.get(&inc_rel).cloned();
                    if !inc_rel.starts_with("target/")
                        && !inc_rel.starts_with(".git/")
                        && !inc_rel.starts_with(".cargo/")
                        && inc_rel != MANAGED_MARKER_FILE
                    {
                        extra_mirrored_files.insert(inc_rel.clone());
                    }
                } else if let Some(b) = source_bytes.get(&inc_rel) {
                    inc_bytes_opt = Some(b.clone());
                } else if !inc_rel.starts_with("target/")
                    && !inc_rel.starts_with(".git/")
                    && !inc_rel.starts_with(".cargo/")
                    && inc_rel != MANAGED_MARKER_FILE
                {
                    if let Ok(bytes) =
                        read_contained_file(canon_project, &inc_rel, &mut dep_include_total)
                    {
                        inc_bytes_opt = Some(bytes.clone());
                        dep_unpinned_includes.push((inc_rel.clone(), bytes));
                    }
                }
                if inc_rel.ends_with(".rs") {
                    if let Some(sub_rel) = inc_rel.strip_prefix(&dep_prefix) {
                        if !dep_parsed.contains_key(sub_rel)
                            && !dep_expr_fragments.contains_key(sub_rel)
                        {
                            if let Some(bytes) = inc_bytes_opt {
                                if let Ok(text) = std::str::from_utf8(&bytes) {
                                    if let Ok(parsed) = syn::parse_file(text) {
                                        dep_parsed.insert(sub_rel.to_owned(), parsed);
                                    } else if let Ok(expr) = syn::parse_str::<syn::Expr>(text) {
                                        dep_expr_fragments.insert(sub_rel.to_owned(), expr);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        let rewrite_clock =
            !is_proc_macro && (!dep_parsed.is_empty() || !dep_expr_fragments.is_empty());
        if let Some(table) = dep_doc.as_table_mut() {
            if let Some(pkg_tbl) = table.get_mut("package").and_then(toml::Value::as_table_mut) {
                if let Some(wpkg) = dep_ws_pkg {
                    let pkg_keys: Vec<String> = pkg_tbl.keys().cloned().collect();
                    for k in pkg_keys {
                        let is_ws_inherited = pkg_tbl
                            .get(&k)
                            .and_then(toml::Value::as_table)
                            .and_then(|t| t.get("workspace"))
                            .and_then(toml::Value::as_bool)
                            == Some(true);
                        if is_ws_inherited {
                            if let Some(val) = wpkg.get(&k) {
                                pkg_tbl.insert(k, val.clone());
                            }
                        }
                    }
                }
                pkg_tbl.remove("workspace");
            }
            let _ = dep_ws_lints;
            table.remove("lints");
            validate_manifest_source_paths(
                table,
                dep_dir,
                &pinned_rel_set,
                setup.file_hashes.is_some(),
                true,
            )?;
            rewrite_manifest_dep_tables(
                &DepRewriteCtx {
                    canon_project,
                    canon_out,
                    mirrored_dep_dirs: &mirrored_dep_dirs,
                    manifest_dir: &dep_manifest_dir,
                    ws_dir: dep_ws_dir,
                    ws_deps: dep_ws_deps,
                    is_pinned: setup.file_hashes.is_some(),
                },
                table,
            )?;
            if rewrite_clock {
                let deps = table
                    .entry("dependencies")
                    .or_insert_with(|| toml::Value::Table(toml::map::Map::new()))
                    .as_table_mut();
                if let Some(deps) = deps {
                    if !deps.contains_key("pdd_door_clock") {
                        let mut clock_dep = toml::map::Map::new();
                        clock_dep.insert(
                            "path".into(),
                            toml::Value::String(clock_crate_dir.display().to_string()),
                        );
                        deps.insert("pdd_door_clock".into(), toml::Value::Table(clock_dep));
                    }
                }
            }
        }
        if let Ok(patched_dep_manifest) = toml::to_string(&dep_doc) {
            if write_safe_rel_if_changed(
                canon_out,
                &dep_manifest_rel,
                patched_dep_manifest.as_bytes(),
            )? {
                rewritten_files.push(dep_manifest_rel.clone());
            }
            synced_files.insert(dep_manifest_rel.clone());
            handled_dep_files.insert(dep_manifest_rel);
        }
        if !rewrite_clock {
            continue;
        }
        let is_edition_2015 = dep_doc
            .get("package")
            .and_then(|p| p.get("edition"))
            .map(|ed| ed.as_str() == Some("2015"))
            .unwrap_or(true);
        let dep_enabled_feats =
            resolve_dep_enabled_features(dep_manifest_bytes, dep_parent_features.get(dep_dir));
        let dep_overrides =
            collect_file_mod_overrides(&dep_parsed, &dep_lib_root, &dep_enabled_feats);
        let dep_time_scopes = build_crate_time_scopes_with_root(
            &dep_parsed,
            &dep_lib_root,
            &dep_overrides,
            &dep_enabled_feats,
        );
        let mut dep_include_scopes: BTreeMap<String, IncludeSiteScope> = BTreeMap::new();
        for (sub_rel, mut dep_file) in dep_parsed {
            let full_rel = format!("{dep_dir}/{sub_rel}");
            let mod_segs =
                mod_segments_for_rel_with_overrides(&sub_rel, &dep_lib_root, &dep_overrides);
            let mut rewriter =
                ClockRewriter::for_module_external(&mod_segs, &dep_time_scopes, &dep_enabled_feats);
            rewriter.set_file_rel(&sub_rel);
            rewriter.visit_file_mut(&mut dep_file);
            dep_include_scopes.extend(rewriter.take_include_site_scopes());
            if sub_rel == dep_lib_root || dep_file.attrs.iter().any(|a| a.path().is_ident("deny")) {
                if !attrs_forbid_lint(&dep_file.attrs, "warnings") {
                    dep_file.attrs.push(parse_quote!(#![allow(warnings)]));
                }
                if !attrs_forbid_lint(&dep_file.attrs, "missing_docs") {
                    dep_file.attrs.push(parse_quote!(#![allow(missing_docs)]));
                }
            }
            if sub_rel == dep_lib_root && is_edition_2015 {
                let has_extern = dep_file.items.iter().any(
                    |item| matches!(item, Item::ExternCrate(ec) if ec.ident == "pdd_door_clock"),
                );
                if !has_extern {
                    dep_file.items.insert(
                        0,
                        parse_quote!(
                            extern crate pdd_door_clock;
                        ),
                    );
                }
            }
            let rendered = dep_file.to_token_stream().to_string();
            if write_safe_rel_if_changed(canon_out, &full_rel, rendered.as_bytes())? {
                rewritten_files.push(full_rel.clone());
            }
            synced_files.insert(full_rel.clone());
            handled_dep_files.insert(full_rel);
        }
        for (sub_rel, mut dep_expr) in dep_expr_fragments {
            let full_rel = format!("{dep_dir}/{sub_rel}");
            let mod_segs =
                mod_segments_for_rel_with_overrides(&sub_rel, &dep_lib_root, &dep_overrides);
            let mut rewriter =
                ClockRewriter::for_module_external(&mod_segs, &dep_time_scopes, &dep_enabled_feats);
            if let Some(site) = dep_include_scopes.get(&sub_rel) {
                rewriter.apply_include_site_scope(site);
            }
            rewriter.visit_expr_mut(&mut dep_expr);
            let rendered = dep_expr.to_token_stream().to_string();
            if write_safe_rel_if_changed(canon_out, &full_rel, rendered.as_bytes())? {
                rewritten_files.push(full_rel.clone());
            }
            synced_files.insert(full_rel.clone());
            handled_dep_files.insert(full_rel);
        }
    }
    for (inc_rel, bytes) in dep_unpinned_includes {
        if let std::collections::btree_map::Entry::Vacant(e) = source_bytes.entry(inc_rel.clone()) {
            extra_mirrored_files.insert(inc_rel);
            e.insert(bytes);
        }
    }

    for (rel, bytes) in &source_bytes {
        if rel == "Cargo.toml"
            || parsed_files.contains_key(rel)
            || root_expr_fragments.contains_key(rel)
            || root_included_files.contains_key(rel)
            || rel == "src/main.rs"
            || rel.starts_with("src/bin/")
            || handled_dep_files.contains(rel)
        {
            continue;
        }
        let in_dep_dir = mirrored_dep_dirs
            .iter()
            .any(|d| rel.starts_with(&format!("{d}/")));
        let is_pinned_asset = pinned_rel_set.contains(rel)
            && !rel.starts_with("target/")
            && !rel.starts_with(".git/")
            && !rel.starts_with(".cargo/")
            && rel != MANAGED_MARKER_FILE;
        let is_root_cargo_cfg = rel == ".cargo/config.toml" || rel == ".cargo/config";
        let skip_dup_cargo_cfg = is_root_cargo_cfg && canon_out.starts_with(canon_project);
        if !skip_dup_cargo_cfg
            && (is_mirrored_crate_file(rel)
                || in_dep_dir
                || extra_mirrored_files.contains(rel)
                || is_pinned_asset)
        {
            if write_safe_rel_if_changed(canon_out, rel, bytes)? {
                rewritten_files.push(rel.clone());
            }
            synced_files.insert(rel.clone());
        }
    }

    // 6. Transform each parsed library .rs file (supporting multiple prompts per file) and write only if changed.
    let crate_time_scopes = build_crate_time_scopes_with_root(
        &parsed_files,
        &root_lib_rel,
        &file_mod_overrides,
        &enabled_root_features,
    );
    let mut dispatch_arms = Vec::new();
    let mut callable_prompts: Vec<String> = Vec::new();
    let mut matched_callable_ops: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut matched_swapped_ops: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut single_module_dispatch: Option<(syn::Path, syn::Ident)> = None;

    let mut root_include_scopes: BTreeMap<String, IncludeSiteScope> = BTreeMap::new();

    for rel_file in &rs_files {
        let Some(mut source) = parsed_files.get(rel_file).cloned() else {
            continue;
        };

        let file_modules: Vec<(&String, &DoorModule)> = effective_modules
            .iter()
            .filter(|(_, m)| normalize_rel(&m.file) == rel_file.as_str())
            .collect();

        let cur_mod_segs =
            mod_segments_for_rel_with_overrides(rel_file, &root_lib_rel, &file_mod_overrides);
        let mut clock_rewriter =
            ClockRewriter::for_module(&cur_mod_segs, &crate_time_scopes, &enabled_root_features);
        clock_rewriter.set_file_rel(rel_file);
        clock_rewriter.visit_file_mut(&mut source);
        root_include_scopes.extend(clock_rewriter.take_include_site_scopes());

        // Reject unrewritten public re-exports (e.g., `pub use inner::quote;` or `#[cfg(not(test))] pub use ...`)
        // in any swapped module (both omitted-operations and explicit-operations configurations).
        let has_omitted_swap = file_modules
            .iter()
            .any(|(_, m)| m.swap.is_some() && m.operations.is_empty());
        let explicit_swapped_ops: BTreeSet<&str> = file_modules
            .iter()
            .filter(|(_, m)| m.swap.is_some() && !m.operations.is_empty())
            .flat_map(|(_, m)| m.operations.keys().map(String::as_str))
            .collect();
        if has_omitted_swap || !explicit_swapped_ops.is_empty() {
            for item in &source.items {
                match item {
                    Item::Use(u)
                        if !matches!(u.vis, syn::Visibility::Inherited)
                            && !is_cfg_test_attrs(&u.attrs) =>
                    {
                        let mut prefix = Vec::new();
                        if has_omitted_swap
                            && use_tree_has_unrewritten_reexport(
                                &u.tree,
                                &mut prefix,
                                rel_file,
                                &crate_index,
                            )
                        {
                            return Err(error("door-invalid-setup"));
                        }
                        if !explicit_swapped_ops.is_empty()
                            && use_tree_reexports_any_op(&u.tree, &explicit_swapped_ops)
                        {
                            return Err(error("door-invalid-setup"));
                        }
                    }
                    Item::Macro(m) if !is_cfg_test_attrs(&m.attrs) => {
                        return Err(error("door-invalid-setup"));
                    }
                    _ => {}
                }
            }
        }

        // Per-prompt dispatch arms for every non-swapped prompt targeting this file.
        let mut calls_by_prompt: BTreeMap<&str, Vec<TokenStream>> = BTreeMap::new();
        let mut unswapped_fns: BTreeMap<String, Vec<ItemFn>> = BTreeMap::new();
        let mut file_dispatch_fns: Vec<ItemFn> = Vec::new();
        let mut file_execute_fns: Vec<ItemFn> = Vec::new();

        promote_exposed_mod_visibility(&mut source.items, &cur_mod_segs, &exposed_mod_paths);
        apply_boundary_serde_derives(
            &mut source.items,
            rel_file,
            &boundary_reqs,
            &manual_ser,
            &manual_de,
            &crate_index,
            &enabled_root_features,
            &serde_crate_ident,
        );

        for item in &mut source.items {
            match item {
                Item::Fn(f)
                    if !is_cfg_test_attrs(&f.attrs)
                        && eval_cfg_attrs_for_host(&f.attrs, &enabled_root_features) =>
                {
                    let op = ident_json_key(&f.sig.ident);
                    let matching_swaps: Vec<(&String, &DoorModule)> = file_modules
                        .iter()
                        .copied()
                        .filter(|(_, m)| {
                            let Some(swap) = &m.swap else {
                                return false;
                            };
                            if !m.operations.is_empty() {
                                return m.operations.contains_key(&op);
                            }
                            if swap.kind == "database" {
                                // Leave non-DB helper functions untouched when rewriting a
                                // database module without an explicit operations map.
                                matches!(op.as_str(), "query" | "execute" | "local_query")
                            } else {
                                !matches!(f.vis, syn::Visibility::Inherited)
                                    && is_auto_callable_sig(&f.sig)
                            }
                        })
                        .collect();
                    if matching_swaps.len() > 1 {
                        return Err(error("door-invalid-setup"));
                    }
                    if let Some((prompt, module)) = matching_swaps.first().copied() {
                        // Reject conflicting callable + swap on the same (file, op).
                        if file_modules
                            .iter()
                            .any(|(_, m)| m.swap.is_none() && m.operations.contains_key(&op))
                        {
                            return Err(error("door-invalid-setup"));
                        }
                        if let Some(swap) = &module.swap {
                            let mut rewrote = false;
                            if swap.kind == "database" {
                                if let Some(resource) = swap.resource.as_deref() {
                                    rewrite_database_fn(
                                        f,
                                        rel_file,
                                        &op,
                                        resource,
                                        module,
                                        &crate_index,
                                        &parsed_files,
                                    )?;
                                    rewrote = true;
                                }
                            } else if swap.kind == "prompt" {
                                let swap_prompt = swap.prompt.as_deref().unwrap_or(prompt.as_str());
                                rewrite_prompt_fn(
                                    f,
                                    rel_file,
                                    swap_prompt,
                                    &op,
                                    module,
                                    &crate_index,
                                    &parsed_files,
                                )?;
                                rewrote = true;
                            }
                            if rewrote {
                                matched_swapped_ops
                                    .entry(prompt.clone())
                                    .or_default()
                                    .insert(op.clone());
                            }
                        }
                    } else {
                        if matches!(f.vis, syn::Visibility::Public(_)) {
                            if op == "dispatch" {
                                file_dispatch_fns.push(f.clone());
                            } else if op == "execute" {
                                file_execute_fns.push(f.clone());
                            }
                        }
                        unswapped_fns.entry(op).or_default().push(f.clone());
                    }
                }
                _ => {}
            }
        }

        // Route callable operations with JS & Python precedence:
        //   1. Exported `pub fn dispatch(...)` handles all configured ops (or wildcard `_ =>` when
        //      `operations` was omitted), taking precedence over exact-name functions and `execute`.
        //   2. Exact-name function(s) for each configured op (emitting one `#[cfg(...)]`-guarded arm
        //      per conditional definition, and wildcard `_ =>` for single-file `setup.export`).
        //   3. Exported `pub fn execute(...)` fallback for any configured op without an exact-name fn.
        for &(prompt, module) in &file_modules {
            if module.swap.is_some() {
                continue;
            }
            let has_unconditional_dispatch = file_dispatch_fns
                .iter()
                .any(|f| is_unconditional_active_cfg(&f.attrs, &enabled_root_features));
            if !file_dispatch_fns.is_empty() && single_file_export.is_none() {
                if module.operations.is_empty() || omitted_ops_prompts.contains(prompt) {
                    // Wildcard arm preserves `dispatch` precedence for both discovered AND
                    // unenumerated ops whenever `operations` was omitted (including conditional
                    // `#[cfg(...)] pub fn dispatch`).
                    for disp_fn in &file_dispatch_fns {
                        let arm = build_dispatch_fallback_arm(
                            disp_fn,
                            rel_file,
                            None,
                            module,
                            &crate_index,
                            &parsed_files,
                        )?;
                        calls_by_prompt
                            .entry(prompt.as_str())
                            .or_default()
                            .push(arm);
                    }
                    if has_unconditional_dispatch {
                        for expected_op in module.operations.keys() {
                            matched_callable_ops
                                .entry(prompt.clone())
                                .or_default()
                                .insert(expected_op.clone());
                        }
                    }
                } else {
                    for expected_op in module.operations.keys() {
                        for disp_fn in &file_dispatch_fns {
                            let arm = build_dispatch_fallback_arm(
                                disp_fn,
                                rel_file,
                                Some(expected_op.as_str()),
                                module,
                                &crate_index,
                                &parsed_files,
                            )?;
                            calls_by_prompt
                                .entry(prompt.as_str())
                                .or_default()
                                .push(arm);
                        }
                        if has_unconditional_dispatch {
                            matched_callable_ops
                                .entry(prompt.clone())
                                .or_default()
                                .insert(expected_op.clone());
                        }
                    }
                }
                if has_unconditional_dispatch {
                    continue;
                }
            }
            let use_fn_param_names = omitted_ops_prompts.contains(prompt);
            let mut unconditionally_matched_exact: BTreeSet<String> = BTreeSet::new();
            for expected_op in module.operations.keys() {
                if let Some(fns) = unswapped_fns.get(expected_op) {
                    let is_single_export =
                        single_file_export.is_some_and(|exp| exp == expected_op.as_str());
                    let match_pat = if is_single_export {
                        None
                    } else {
                        Some(expected_op.as_str())
                    };
                    for f in fns {
                        let structured_override = omitted_ops_prompts.contains(prompt)
                            && expected_op == "execute"
                            && fn_params(f)?.len() == 1;
                        let arm = build_callable_arm(
                            f,
                            rel_file,
                            match_pat,
                            Some(expected_op.as_str()),
                            module,
                            &crate_index,
                            &parsed_files,
                            structured_override,
                            use_fn_param_names,
                        )?;
                        calls_by_prompt
                            .entry(prompt.as_str())
                            .or_default()
                            .push(arm);
                    }
                    if fns
                        .iter()
                        .any(|f| is_unconditional_active_cfg(&f.attrs, &enabled_root_features))
                    {
                        unconditionally_matched_exact.insert(expected_op.clone());
                    }
                    matched_callable_ops
                        .entry(prompt.clone())
                        .or_default()
                        .insert(expected_op.clone());
                }
            }
            let execute_fallback_ops: Vec<String> = module
                .operations
                .keys()
                .filter(|expected_op| !unconditionally_matched_exact.contains(expected_op.as_str()))
                .cloned()
                .collect();
            if !file_execute_fns.is_empty() && single_file_export.is_none() {
                for expected_op in execute_fallback_ops {
                    let declared = module.operations.get(&expected_op);
                    for exec_fn in &file_execute_fns {
                        let exec_params = fn_params(exec_fn)?;
                        let use_structured = exec_params.len() == 1
                            && declared.is_none_or(|d| {
                                d.len() != 1
                                    || (exec_params[0].0 != d[0]
                                        && is_structured_payload_type(
                                            &exec_params[0].1,
                                            rel_file,
                                            &crate_index,
                                        ))
                            });
                        let arm = build_callable_arm(
                            exec_fn,
                            rel_file,
                            Some(expected_op.as_str()),
                            Some(expected_op.as_str()),
                            module,
                            &crate_index,
                            &parsed_files,
                            use_structured,
                            false,
                        )?;
                        calls_by_prompt
                            .entry(prompt.as_str())
                            .or_default()
                            .push(arm);
                    }
                    matched_callable_ops
                        .entry(prompt.clone())
                        .or_default()
                        .insert(expected_op);
                }
                // When `operations` was omitted on a callable module exporting `pub fn execute`,
                // also route arbitrary unenumerated op names through `execute(...)` (JS & Python parity).
                if omitted_ops_prompts.contains(prompt) {
                    for exec_fn in &file_execute_fns {
                        let exec_params = fn_params(exec_fn)?;
                        let use_structured = exec_params.len() == 1;
                        let arm = build_callable_arm(
                            exec_fn,
                            rel_file,
                            None,
                            None,
                            module,
                            &crate_index,
                            &parsed_files,
                            use_structured,
                            true,
                        )?;
                        calls_by_prompt
                            .entry(prompt.as_str())
                            .or_default()
                            .push(arm);
                    }
                }
            }
            if !file_dispatch_fns.is_empty() && single_file_export.is_none() {
                for expected_op in module.operations.keys() {
                    matched_callable_ops
                        .entry(prompt.clone())
                        .or_default()
                        .insert(expected_op.clone());
                }
            }
        }

        if !calls_by_prompt.is_empty() {
            let mod_path = rust_module_path_from_rel_with_overrides(
                rel_file,
                &root_lib_rel,
                &file_mod_overrides,
            )?;
            let mut used_item_idents: BTreeSet<String> = source
                .items
                .iter()
                .filter_map(|it| match it {
                    Item::Fn(f) => Some(ident_json_key(&f.sig.ident)),
                    Item::Const(c) => Some(ident_json_key(&c.ident)),
                    Item::Static(s) => Some(ident_json_key(&s.ident)),
                    Item::Struct(s) => Some(ident_json_key(&s.ident)),
                    Item::Enum(e) => Some(ident_json_key(&e.ident)),
                    Item::Mod(m) => Some(ident_json_key(&m.ident)),
                    Item::Type(t) => Some(ident_json_key(&t.ident)),
                    Item::Trait(t) => Some(ident_json_key(&t.ident)),
                    _ => None,
                })
                .collect();
            for (idx, (prompt, calls)) in calls_by_prompt.into_iter().enumerate() {
                let mut candidate = if idx == 0 {
                    "pdd_call".to_owned()
                } else {
                    format!("pdd_call_{idx}")
                };
                if used_item_idents.contains(&candidate) {
                    let mut suffix = idx;
                    loop {
                        let alt = format!("__pdd_door_call_{suffix}");
                        if !used_item_idents.contains(&alt) {
                            candidate = alt;
                            break;
                        }
                        suffix += 1;
                    }
                }
                used_item_idents.insert(candidate.clone());
                let fn_ident = format_ident!("{}", candidate);
                source.items.push(parse_quote!(
                    #[doc = "Generated PDD door operation dispatcher."]
                    #[allow(missing_docs, warnings, dead_code, unused_variables, unreachable_patterns)]
                    pub fn #fn_ident(
                        __pdd_prompt: &str,
                        __pdd_op: &str,
                        __pdd_input: &crate::pdd_door::serde_json::Value,
                    ) -> ::std::result::Result<crate::pdd_door::serde_json::Value, crate::pdd_door::DoorReplyError> {
                        let _ = (__pdd_prompt, __pdd_input);
                        match __pdd_op {
                            #(#calls)*
                            _ => ::std::result::Result::Err(crate::pdd_door::DoorReplyError::undeclared()),
                        }
                    }
                ));
                if single_file_mode && single_module_dispatch.is_none() {
                    single_module_dispatch = Some((mod_path.clone(), fn_ident.clone()));
                }
                callable_prompts.push(prompt.to_owned());
                dispatch_arms.push(quote!(#prompt => #mod_path::#fn_ident(prompt, op, input)));
            }
        }

        if rel_file == &root_lib_rel || source.attrs.iter().any(|a| a.path().is_ident("deny")) {
            // Append allow attributes AFTER user inner attributes so `#![deny(warnings)]` or
            // `#![deny(missing_docs)]` in the crate root or submodules does not reject generated
            // door code (skip if the user wrote `#![forbid(...)]` for that lint to avoid E0453).
            if !attrs_forbid_lint(&source.attrs, "warnings") {
                source.attrs.push(parse_quote!(#![allow(warnings)]));
            }
            if !attrs_forbid_lint(&source.attrs, "missing_docs") {
                source.attrs.push(parse_quote!(#![allow(missing_docs)]));
            }
        }
        if rel_file == &root_lib_rel {
            let has_existing_pdd_door = source
                .items
                .iter()
                .any(|item| matches!(item, Item::Mod(m) if m.ident == "pdd_door"));
            if has_existing_pdd_door {
                return Err(error("door-invalid-setup"));
            }
            source.items.push(parse_quote!(
                #[doc = "Generated PDD door runtime module."]
                #[allow(missing_docs, warnings)]
                pub mod pdd_door;
            ));
        }

        let rendered = source.to_token_stream().to_string();
        if write_safe_rel_if_changed(canon_out, rel_file, rendered.as_bytes())? {
            rewritten_files.push(rel_file.clone());
        }
        synced_files.insert(rel_file.clone());
    }

    for (rel_file, mut inc_file) in root_included_files {
        let cur_mod_segs =
            mod_segments_for_rel_with_overrides(&rel_file, &root_lib_rel, &file_mod_overrides);
        let mut rewriter =
            ClockRewriter::for_module(&cur_mod_segs, &crate_time_scopes, &enabled_root_features);
        rewriter.set_file_rel(&rel_file);
        if let Some(site) = root_include_scopes.get(&rel_file) {
            rewriter.apply_include_site_scope(site);
        }
        rewriter.visit_file_mut(&mut inc_file);
        let rendered = inc_file.to_token_stream().to_string();
        if write_safe_rel_if_changed(canon_out, &rel_file, rendered.as_bytes())? {
            rewritten_files.push(rel_file.clone());
        }
        synced_files.insert(rel_file);
    }

    for (rel_file, mut expr_frag) in root_expr_fragments {
        let cur_mod_segs =
            mod_segments_for_rel_with_overrides(&rel_file, &root_lib_rel, &file_mod_overrides);
        let mut rewriter =
            ClockRewriter::for_module(&cur_mod_segs, &crate_time_scopes, &enabled_root_features);
        if let Some(site) = root_include_scopes.get(&rel_file) {
            rewriter.apply_include_site_scope(site);
        }
        rewriter.visit_expr_mut(&mut expr_frag);
        let rendered = expr_frag.to_token_stream().to_string();
        if write_safe_rel_if_changed(canon_out, &rel_file, rendered.as_bytes())? {
            rewritten_files.push(rel_file.clone());
        }
        synced_files.insert(rel_file);
    }

    // Fail closed if any configured module (callable or swapped) target file or operation was missing.
    for (prompt, module) in &effective_modules {
        let rel = normalize_rel(&module.file);
        if !parsed_files.contains_key(&rel) {
            return Err(error("door-invalid-setup"));
        }
        if module.swap.is_some() {
            let matched = matched_swapped_ops.get(prompt);
            if !module.operations.is_empty() {
                for expected_op in module.operations.keys() {
                    if !matched.is_some_and(|s| s.contains(expected_op)) {
                        return Err(error("door-invalid-setup"));
                    }
                }
            } else if matched.is_none_or(BTreeSet::is_empty) {
                return Err(error("door-invalid-setup"));
            }
            continue;
        }
        if !module.operations.is_empty() {
            let matched = matched_callable_ops.get(prompt);
            for expected_op in module.operations.keys() {
                if !matched.is_some_and(|s| s.contains(expected_op)) {
                    return Err(error("door-invalid-setup"));
                }
            }
        } else if !callable_prompts.contains(prompt) {
            return Err(error("door-invalid-setup"));
        }
    }

    // 7. Generate src/pdd_door.rs with embedded verified hashes & build-setup fingerprint.
    let root_lit = canon_project
        .to_str()
        .ok_or_else(|| error("door-invalid-setup"))?;
    let hash_entries: Vec<TokenStream> = compiled_hashes
        .iter()
        .map(|(k, v)| quote!((#k, #v)))
        .collect();
    let _ = &callable_prompts;
    let single_fallback = if let Some((mod_path, fn_ident)) = single_module_dispatch {
        quote!(return #mod_path::#fn_ident(prompt, op, input);)
    } else {
        quote!()
    };
    let sync_ext_clock_fn = if has_mirrored_deps {
        quote! {
            fn sync_external_clock(fixed: Option<std::time::SystemTime>) {
                ::pdd_door_clock::init(fixed);
            }
        }
    } else {
        quote! {
            fn sync_external_clock(_fixed: Option<std::time::SystemTime>) {}
        }
    };
    let dispatch_tokens = quote! {
        const PDD_PROJECT_ROOT: &str = #root_lit;
        const PDD_BUILD_SETUP_FINGERPRINT: &str = #build_setup_fp;
        const PDD_BUILD_FILE_HASHES: &[(&str, &str)] = &[#(#hash_entries),*];

        #sync_ext_clock_fn

        fn dispatch(
            prompt: &str,
            op: &str,
            input: &serde_json::Value,
        ) -> Result<serde_json::Value, DoorReplyError> {
            #single_fallback
            match prompt {
                #(#dispatch_arms,)*
                _ => Err(DoorReplyError::undeclared()),
            }
        }
    };
    let door_mod_rel = door_mod_rel_for_lib(&root_lib_rel);
    let mut runtime_src = DOOR_RUST_RUNTIME.to_owned();
    let mut alias_header = String::new();
    if serde_crate_ident != "serde" {
        alias_header.push_str(&format!("use ::{serde_crate_ident} as serde;\n"));
    }
    if serde_json_crate_ident != "serde_json" {
        alias_header.push_str(&format!(
            "pub use ::{serde_json_crate_ident} as serde_json;\n"
        ));
    } else {
        alias_header.push_str("pub use ::serde_json as serde_json;\n");
    }
    if let Some(pos) = runtime_src.find("use serde_json::{json, Map, Value};") {
        runtime_src.insert_str(pos, &alias_header);
    }
    let door_rs_content = format!("{runtime_src}\n{dispatch_tokens}\n");
    if write_safe_rel_if_changed(canon_out, &door_mod_rel, door_rs_content.as_bytes())? {
        rewritten_files.push(door_mod_rel.clone());
    }
    synced_files.insert(door_mod_rel);

    // 8. Patch Cargo.toml (workspace inheritance, relative path deps, clean sole [[bin]] pdd_door).
    let manifest_bytes = source_bytes
        .get("Cargo.toml")
        .ok_or_else(|| error("door-invalid-setup"))?;
    let manifest_raw = std::str::from_utf8(manifest_bytes).map_err(|_| error("build-failed"))?;
    let (crate_ident, patched_manifest, injected_deps, stripped_workspace_members) =
        patch_cargo_manifest(
            canon_project,
            canon_out,
            &mirrored_dep_dirs,
            &pinned_rel_set,
            setup.file_hashes.is_some(),
            manifest_raw,
            &source_bytes,
            &extra_serde_features,
        )?;
    if write_safe_rel_if_changed(canon_out, "Cargo.toml", patched_manifest.as_bytes())? {
        rewritten_files.push("Cargo.toml".into());
    }
    synced_files.insert("Cargo.toml".into());

    let bin_src = format!(
        r#"#![allow(warnings, missing_docs)]
use std::io::Write as _;

#[cfg(unix)]
fn isolate_wire_stdio() -> (std::fs::File, std::fs::File) {{
    use std::os::unix::io::{{FromRawFd, IntoRawFd}};
    const F_SETFD: i32 = 2;
    const FD_CLOEXEC: i32 = 1;
    unsafe extern "C" {{
        fn dup(oldfd: i32) -> i32;
        fn dup2(oldfd: i32, newfd: i32) -> i32;
        fn close(fd: i32) -> i32;
        fn fcntl(fd: i32, cmd: i32, ...) -> i32;
    }}
    let _ = std::io::stdout().flush();
    let devnull = std::fs::File::open("/dev/null").unwrap_or_else(|_| {{
        eprintln!("door-invalid-frame");
        std::process::exit(1);
    }});
    let devnull_fd = devnull.into_raw_fd();
    unsafe {{
        let wire_in_fd = dup(0);
        let wire_out_fd = dup(1);
        if wire_in_fd < 0
            || wire_out_fd < 0
            || fcntl(wire_in_fd, F_SETFD, FD_CLOEXEC) < 0
            || fcntl(wire_out_fd, F_SETFD, FD_CLOEXEC) < 0
            || dup2(devnull_fd, 0) < 0
            || dup2(2, 1) < 0
        {{
            let _ = close(devnull_fd);
            eprintln!("door-invalid-frame");
            std::process::exit(1);
        }}
        let _ = close(devnull_fd);
        (
            std::fs::File::from_raw_fd(wire_in_fd),
            std::fs::File::from_raw_fd(wire_out_fd),
        )
    }}
}}

#[cfg(windows)]
fn isolate_wire_stdio() -> (std::fs::File, std::fs::File) {{
    use std::os::windows::io::{{FromRawHandle, IntoRawHandle, RawHandle}};
    const STD_INPUT_HANDLE: u32 = (-10i32) as u32;
    const STD_OUTPUT_HANDLE: u32 = (-11i32) as u32;
    const STD_ERROR_HANDLE: u32 = (-12i32) as u32;
    const DUPLICATE_SAME_ACCESS: u32 = 2;
    unsafe extern "C" {{
        fn _dup2(fd1: i32, fd2: i32) -> i32;
        fn _open_osfhandle(osfhandle: isize, flags: i32) -> i32;
        fn _close(fd: i32) -> i32;
    }}
    #[link(name = "kernel32")]
    unsafe extern "system" {{
        fn GetCurrentProcess() -> isize;
        fn GetStdHandle(n_std_handle: u32) -> isize;
        fn SetStdHandle(n_std_handle: u32, h_handle: isize) -> i32;
        fn DuplicateHandle(
            h_source_process: isize,
            h_source_handle: isize,
            h_target_process: isize,
            lp_target_handle: *mut isize,
            dw_desired_access: u32,
            b_inherit_handle: i32,
            dw_options: u32,
        ) -> i32;
    }}
    let _ = std::io::stdout().flush();
    let nul_file = std::fs::File::open("NUL").unwrap_or_else(|_| {{
        eprintln!("door-invalid-frame");
        std::process::exit(1);
    }});
    let nul_raw = nul_file.into_raw_handle() as isize;
    unsafe {{
        let orig_in = GetStdHandle(STD_INPUT_HANDLE);
        let orig_out = GetStdHandle(STD_OUTPUT_HANDLE);
        let err_handle = GetStdHandle(STD_ERROR_HANDLE);
        if orig_in == 0
            || orig_in == -1
            || orig_out == 0
            || orig_out == -1
            || err_handle == 0
            || err_handle == -1
        {{
            eprintln!("door-invalid-frame");
            std::process::exit(1);
        }}
        let proc_handle = GetCurrentProcess();
        let mut wire_in_handle: isize = 0;
        let mut wire_out_handle: isize = 0;
        if DuplicateHandle(
            proc_handle,
            orig_in,
            proc_handle,
            &mut wire_in_handle as *mut isize,
            0,
            0,
            DUPLICATE_SAME_ACCESS,
        ) == 0
            || wire_in_handle == 0
            || wire_in_handle == -1
            || DuplicateHandle(
                proc_handle,
                orig_out,
                proc_handle,
                &mut wire_out_handle as *mut isize,
                0,
                0,
                DUPLICATE_SAME_ACCESS,
            ) == 0
            || wire_out_handle == 0
            || wire_out_handle == -1
        {{
            eprintln!("door-invalid-frame");
            std::process::exit(1);
        }}
        let mut nul_dup_for_crt: isize = 0;
        let dup_ok = DuplicateHandle(
            proc_handle,
            nul_raw,
            proc_handle,
            &mut nul_dup_for_crt as *mut isize,
            0,
            0,
            DUPLICATE_SAME_ACCESS,
        );
        if SetStdHandle(STD_INPUT_HANDLE, nul_raw) == 0
            || SetStdHandle(STD_OUTPUT_HANDLE, err_handle) == 0
            || _dup2(2, 1) < 0
        {{
            eprintln!("door-invalid-frame");
            std::process::exit(1);
        }}
        if dup_ok != 0 && nul_dup_for_crt != 0 && nul_dup_for_crt != -1 {{
            let nul_fd = _open_osfhandle(nul_dup_for_crt, 0);
            if nul_fd >= 0 {{
                let _ = _dup2(nul_fd, 0);
                let _ = _close(nul_fd);
            }}
        }}
        (
            std::fs::File::from_raw_handle(wire_in_handle as RawHandle),
            std::fs::File::from_raw_handle(wire_out_handle as RawHandle),
        )
    }}
}}

#[cfg(not(any(unix, windows)))]
fn isolate_wire_stdio() -> (std::fs::File, std::fs::File) {{
    eprintln!("door-invalid-frame");
    std::process::exit(1);
}}

fn main() {{
    let (wire_in, wire_out) = isolate_wire_stdio();
    {crate_ident}::pdd_door::serve(wire_in, wire_out);
}}
"#
    );
    if write_safe_rel_if_changed(canon_out, "src/bin/pdd_door.rs", bin_src.as_bytes())? {
        rewritten_files.push("src/bin/pdd_door.rs".into());
    }
    synced_files.insert("src/bin/pdd_door.rs".into());

    prune_stale_files(
        canon_out,
        Path::new(""),
        &synced_files,
        setup.file_hashes.is_some(),
    )?;

    let bin_name = if cfg!(windows) {
        "pdd_door.exe"
    } else {
        "pdd_door"
    };
    let binary_path = canon_out.join("target").join("debug").join(bin_name);
    let project_cargo_config_hashes = [
        source_bytes
            .get(".cargo/config.toml")
            .map(|b| -> [u8; 32] { Sha256::digest(b).into() }),
        source_bytes
            .get(".cargo/config")
            .map(|b| -> [u8; 32] { Sha256::digest(b).into() }),
    ];
    Ok(RustDoorPrepared {
        out_dir: canon_out.to_path_buf(),
        binary_path,
        crate_ident,
        rewritten_files,
        injected_deps,
        stripped_workspace_members,
        project_cargo_config_hashes,
    })
}

fn snapshot_project_cargo_config_hashes(canon_project: &Path) -> io::Result<[Option<[u8; 32]>; 2]> {
    let mut out = [None, None];
    let dot_cargo = canon_project.join(".cargo");
    if let Ok(meta) = fs::symlink_metadata(&dot_cargo) {
        if meta.file_type().is_symlink() {
            return Err(error("door-hash-mismatch"));
        }
    }
    for (idx, rel) in [".cargo/config.toml", ".cargo/config"].iter().enumerate() {
        let path = canon_project.join(rel);
        match fs::symlink_metadata(&path) {
            Ok(meta) => {
                if meta.file_type().is_symlink()
                    || !meta.is_file()
                    || meta.len() > MAX_HASHED_FILE_BYTES
                {
                    return Err(error("door-hash-mismatch"));
                }
                let bytes = fs::read(&path).map_err(|_| error("door-hash-mismatch"))?;
                let digest: [u8; 32] = Sha256::digest(&bytes).into();
                out[idx] = Some(digest);
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                out[idx] = None;
            }
            Err(_) => return Err(error("door-hash-mismatch")),
        }
    }
    Ok(out)
}

fn is_mirrored_crate_file(rel: &str) -> bool {
    rel == "Cargo.toml"
        || rel == "Cargo.lock"
        || rel == "build.rs"
        || rel == "rust-toolchain"
        || rel == "rust-toolchain.toml"
        || rel.starts_with("src/")
        || rel == ".cargo/config.toml"
        || rel == ".cargo/config"
}

fn door_mod_rel_for_lib(lib_root: &str) -> String {
    let norm = normalize_rel(lib_root);
    match Path::new(&norm).parent() {
        Some(p) if !p.as_os_str().is_empty() => {
            format!("{}/pdd_door.rs", normalize_rel(&p.to_string_lossy()))
        }
        _ => "pdd_door.rs".to_owned(),
    }
}

fn dir_matches_any_cargo_home(dot_cargo: &Path, allowed: &[PathBuf]) -> bool {
    let lex = normalize_lexical_path(dot_cargo);
    if allowed.contains(&lex) {
        return true;
    }
    if let Ok(canon) = fs::canonicalize(dot_cargo).map(strip_windows_verbatim) {
        if allowed.contains(&canon) {
            return true;
        }
    }
    false
}

fn allowed_global_cargo_homes() -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut push_path = |p: PathBuf| {
        out.push(normalize_lexical_path(&p));
        if let Ok(canon) = fs::canonicalize(&p).map(strip_windows_verbatim) {
            out.push(canon);
        }
    };
    if let Some(ch) = env::var_os("CARGO_HOME").filter(|s| !s.is_empty()) {
        push_path(PathBuf::from(ch));
    }
    if let Some(home) = env::var_os("HOME")
        .or_else(|| env::var_os("USERPROFILE"))
        .filter(|s| !s.is_empty())
    {
        push_path(PathBuf::from(home).join(".cargo"));
    }
    out
}

fn dir_has_unpinned_cargo_config(dir: &Path, allowed_homes: &[PathBuf]) -> bool {
    let dot_cargo = dir.join(".cargo");
    let Ok(meta) = fs::symlink_metadata(&dot_cargo) else {
        return false;
    };
    if dir_matches_any_cargo_home(&dot_cargo, allowed_homes) {
        return false;
    }
    if meta.file_type().is_symlink() {
        return true;
    }
    fs::symlink_metadata(dot_cargo.join("config.toml")).is_ok()
        || fs::symlink_metadata(dot_cargo.join("config")).is_ok()
}

fn validate_pinned_cargo_config(bytes: &[u8]) -> io::Result<()> {
    let text = std::str::from_utf8(bytes).map_err(|_| error("door-hash-mismatch"))?;
    let doc: toml::Value = toml::from_str(text).map_err(|_| error("door-hash-mismatch"))?;
    let Some(tbl) = doc.as_table() else {
        return Err(error("door-hash-mismatch"));
    };
    for forbidden in ["paths", "patch", "source", "include"] {
        if tbl.contains_key(forbidden) {
            return Err(error("door-hash-mismatch"));
        }
    }
    Ok(())
}

/// Reads every compiled crate input ONCE into memory and verifies `setup.file_hashes` fail-closed.
/// Covers `Cargo.toml`, `Cargo.lock` (if present), `build.rs` (if present), `.cargo/config*`
/// (never credentials/caches), ALL library source files (including custom `[lib].path`), and ALL
/// compiled files of any intra-project path dependencies declared in `Cargo.toml`.
fn load_and_verify_crate_inputs(
    canon_project: &Path,
    canon_out: &Path,
    setup: &DoorSetup,
) -> io::Result<VerifiedCrateInputs> {
    let mut source_bytes = BTreeMap::new();
    let mut compiled_hashes = BTreeMap::new();
    let mut total_bytes = 0u64;

    // Read root Cargo.toml ONCE (zero TOCTOU) and transitively discover every path dependency
    // across [dependencies], [dev-dependencies], [build-dependencies], [target.*.dependencies],
    // [patch.*], [replace], and workspace-inherited dependencies.
    let root_manifest_bytes = read_contained_file(canon_project, "Cargo.toml", &mut total_bytes)?;
    compiled_hashes.insert(
        "Cargo.toml".to_owned(),
        hex::encode(Sha256::digest(&root_manifest_bytes)),
    );
    source_bytes.insert("Cargo.toml".to_owned(), root_manifest_bytes.clone());
    let root_lib_rel = resolve_root_lib_rel_from_bytes(&root_manifest_bytes)?;
    let root_door_mod_rel = door_mod_rel_for_lib(&root_lib_rel);

    let mut required_inputs = BTreeSet::new();
    required_inputs.insert("Cargo.toml".to_owned());
    for optional in [
        "Cargo.lock",
        "build.rs",
        "rust-toolchain",
        "rust-toolchain.toml",
    ] {
        if canon_project.join(optional).exists() {
            required_inputs.insert(optional.to_owned());
        }
    }
    let pinned_mode = setup.file_hashes.is_some();
    // Pin & mirror ONLY Cargo config files (`.cargo/config.toml` and `.cargo/config`), never
    // `.cargo/credentials*` or caches.
    let project_dot_cargo = canon_project.join(".cargo");
    if let Ok(dc_meta) = fs::symlink_metadata(&project_dot_cargo) {
        if dc_meta.file_type().is_symlink() {
            if pinned_mode {
                return Err(error("door-hash-mismatch"));
            }
        } else if dc_meta.is_dir() {
            for cfg_rel in [".cargo/config.toml", ".cargo/config"] {
                if fs::symlink_metadata(canon_project.join(cfg_rel)).is_ok() {
                    required_inputs.insert(cfg_rel.to_owned());
                }
            }
        }
    }
    if canon_project.join("src").is_dir() {
        collect_all_files_under(
            &canon_project.join("src"),
            canon_project,
            canon_out,
            true,
            &root_door_mod_rel,
            &mut required_inputs,
        )?;
    }

    if pinned_mode {
        // Cargo checks `.cargo/config*` in ancestor directories of `canon_out` all the way up
        // to the filesystem root (alongside `$CARGO_HOME` / `$HOME/.cargo`). Reject any unpinned
        // ancestor `.cargo/config*` outside `canon_project` and the global Cargo home.
        let allowed_homes = allowed_global_cargo_homes();
        for start in [canon_out.parent(), canon_project.parent()]
            .into_iter()
            .flatten()
        {
            let mut anc = Some(start);
            while let Some(dir) = anc {
                if dir != canon_project && dir_has_unpinned_cargo_config(dir, &allowed_homes) {
                    return Err(error("door-hash-mismatch"));
                }
                anc = dir.parent();
            }
        }
        if dir_has_unpinned_cargo_config(&canon_project.join("target"), &allowed_homes) {
            return Err(error("door-hash-mismatch"));
        }
        // An enclosing parent workspace manifest outside `canon_project` affects dependency
        // resolution and cannot be pinned via project-relative `file_hashes`.
        if find_enclosing_workspace_checked(canon_project, true)?.is_some() {
            return Err(error("rust-door-unsupported-workspace"));
        }
    }

    // Use the root crate's own `[workspace]` table first when the package is also the workspace
    // root, matching `patch_cargo_manifest` so workspace-inherited path deps are discovered too.
    let self_ws_doc = std::str::from_utf8(&root_manifest_bytes)
        .ok()
        .and_then(|s| toml::from_str::<toml::Value>(s).ok())
        .filter(|v| v.get("workspace").and_then(toml::Value::as_table).is_some());
    let enclosing = if let Some(doc) = self_ws_doc {
        Some((canon_project.to_path_buf(), doc))
    } else {
        find_enclosing_workspace(canon_project)
    };
    let ws_dir = enclosing.as_ref().map(|(d, _)| d.as_path());
    if !pinned_mode && !required_inputs.contains("Cargo.lock") {
        if let Some(wd) = ws_dir {
            let ws_lock = wd.join("Cargo.lock");
            if let Ok(meta) = fs::symlink_metadata(&ws_lock) {
                if !meta.file_type().is_symlink()
                    && meta.is_file()
                    && meta.len() <= MAX_HASHED_FILE_BYTES
                {
                    if let Ok(bytes) = fs::read(&ws_lock) {
                        source_bytes.insert("Cargo.lock".to_owned(), bytes);
                    }
                }
            }
        }
    }
    let ws_deps = enclosing
        .as_ref()
        .and_then(|(_, v)| v.get("workspace"))
        .and_then(|w| w.get("dependencies"))
        .and_then(toml::Value::as_table);

    let mut extra_mirrored_files: BTreeSet<String> = BTreeSet::new();
    let mut visited_dep_dirs: BTreeSet<PathBuf> = BTreeSet::new();
    let mut pending_manifests: Vec<(PathBuf, Vec<u8>)> =
        vec![(canon_project.to_path_buf(), root_manifest_bytes)];

    while let Some((manifest_dir, manifest_bytes)) = pending_manifests.pop() {
        let Ok(manifest_text) = std::str::from_utf8(&manifest_bytes) else {
            continue;
        };
        let Ok(doc) = toml::from_str::<toml::Value>(manifest_text) else {
            if pinned_mode {
                return Err(error("door-hash-mismatch"));
            }
            continue;
        };
        if pinned_mode && doc.get("replace").is_some() {
            return Err(error("door-hash-mismatch"));
        }
        // Discover & mirror custom `[lib] path` and `package.build` files (verified in pinned mode).
        if let Some(lib_path) = doc
            .get("lib")
            .and_then(|l| l.get("path"))
            .and_then(toml::Value::as_str)
        {
            let full_lib = manifest_dir.join(lib_path);
            match fs::canonicalize(&full_lib).map(strip_windows_verbatim) {
                Ok(canon_lib) if canon_lib.starts_with(canon_project) => {
                    if let Ok(rel) = canon_lib.strip_prefix(canon_project) {
                        let rel_lib = normalize_rel(&rel.to_string_lossy());
                        required_inputs.insert(rel_lib.clone());
                        extra_mirrored_files.insert(rel_lib);
                    }
                    if let Some(lib_parent) = canon_lib.parent() {
                        if lib_parent == manifest_dir && lib_parent.is_dir() {
                            let mut root_rs_files = BTreeSet::new();
                            collect_root_lib_rs_files(
                                lib_parent,
                                lib_parent,
                                canon_project,
                                canon_out,
                                &root_door_mod_rel,
                                &mut root_rs_files,
                            )?;
                            for rn in root_rs_files {
                                required_inputs.insert(rn.clone());
                                extra_mirrored_files.insert(rn);
                            }
                        } else if lib_parent.starts_with(&manifest_dir)
                            && lib_parent != manifest_dir.join("src")
                            && lib_parent.is_dir()
                        {
                            let mut lib_dir_files = BTreeSet::new();
                            collect_all_files_under(
                                lib_parent,
                                canon_project,
                                canon_out,
                                false,
                                &root_door_mod_rel,
                                &mut lib_dir_files,
                            )?;
                            for rn in lib_dir_files {
                                required_inputs.insert(rn.clone());
                                extra_mirrored_files.insert(rn);
                            }
                        }
                    }
                }
                _ if pinned_mode => return Err(error("door-hash-mismatch")),
                _ => {}
            }
        }
        if let Some(build_path) = doc
            .get("package")
            .and_then(|p| p.get("build"))
            .and_then(toml::Value::as_str)
        {
            let full_build = manifest_dir.join(build_path);
            match fs::canonicalize(&full_build).map(strip_windows_verbatim) {
                Ok(canon_build) if canon_build.starts_with(canon_project) => {
                    if let Ok(rel) = canon_build.strip_prefix(canon_project) {
                        let rel_build = normalize_rel(&rel.to_string_lossy());
                        required_inputs.insert(rel_build.clone());
                        extra_mirrored_files.insert(rel_build);
                    }
                }
                _ if pinned_mode => return Err(error("door-hash-mismatch")),
                _ => {}
            }
        }
        let dep_paths = collect_manifest_path_deps(&manifest_dir, &doc, ws_dir, ws_deps);
        for dep_path in dep_paths {
            let canon_dep = match fs::canonicalize(&dep_path).map(strip_windows_verbatim) {
                Ok(p) => p,
                Err(_) if pinned_mode => return Err(error("door-hash-mismatch")),
                Err(_) => continue,
            };
            if !canon_dep.starts_with(canon_project) {
                if pinned_mode {
                    return Err(error("door-hash-mismatch"));
                }
                continue;
            }
            if canon_dep == canon_project || canon_dep == canon_out || !canon_dep.is_dir() {
                continue;
            }
            if !visited_dep_dirs.insert(canon_dep.clone()) {
                continue;
            }
            for fname in ["Cargo.toml", "build.rs"] {
                let fp = canon_dep.join(fname);
                if fp.is_file() {
                    if let Ok(rel) = fp.strip_prefix(canon_project) {
                        let rel_str = normalize_rel(&rel.to_string_lossy());
                        required_inputs.insert(rel_str.clone());
                        if fname == "Cargo.toml" && !source_bytes.contains_key(&rel_str) {
                            let b = read_contained_file(canon_project, &rel_str, &mut total_bytes)?;
                            compiled_hashes
                                .insert(rel_str.clone(), hex::encode(Sha256::digest(&b)));
                            source_bytes.insert(rel_str, b.clone());
                            pending_manifests.push((canon_dep.clone(), b));
                        }
                    }
                }
            }
            let dep_src = canon_dep.join("src");
            if dep_src.is_dir() {
                collect_all_files_under(
                    &dep_src,
                    canon_project,
                    canon_out,
                    false,
                    &root_door_mod_rel,
                    &mut required_inputs,
                )?;
            }
        }
    }

    for rel in &required_inputs {
        if source_bytes.contains_key(rel) {
            continue;
        }
        let bytes = read_contained_file(canon_project, rel, &mut total_bytes)?;
        if pinned_mode && (rel == ".cargo/config.toml" || rel == ".cargo/config") {
            validate_pinned_cargo_config(&bytes)?;
        }
        let digest = hex::encode(Sha256::digest(&bytes));
        compiled_hashes.insert(rel.clone(), digest);
        source_bytes.insert(rel.clone(), bytes);
    }

    if let Some(hashes) = &setup.file_hashes {
        if hashes.is_empty() || hashes.len() > MAX_HASHED_FILES {
            return Err(error("door-hash-mismatch"));
        }
        // Fail closed: every compiled crate source/asset/build/path-dep file must be pinned.
        for req in &required_inputs {
            if !hashes.contains_key(req) {
                return Err(error("door-hash-mismatch"));
            }
        }
        let mut extra_total = total_bytes;
        for (rel, expected) in hashes {
            if !is_safe_rel_path(rel) {
                return Err(error("door-hash-mismatch"));
            }
            let norm = normalize_rel(rel);
            let digest = if let Some(existing) = compiled_hashes.get(&norm) {
                existing.clone()
            } else {
                let bytes = read_contained_file(canon_project, &norm, &mut extra_total)?;
                let d = hex::encode(Sha256::digest(&bytes));
                compiled_hashes.insert(norm.clone(), d.clone());
                source_bytes.insert(norm, bytes);
                d
            };
            if !digest.eq_ignore_ascii_case(expected) {
                return Err(error("door-hash-mismatch"));
            }
        }
    }

    Ok((
        source_bytes,
        compiled_hashes,
        extra_mirrored_files,
        root_lib_rel,
    ))
}

fn collect_root_lib_rs_files(
    dir: &Path,
    manifest_dir: &Path,
    canon_project: &Path,
    canon_out: &Path,
    skip_door_rel: &str,
    out: &mut BTreeSet<String>,
) -> io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        if path == canon_out {
            continue;
        }
        let meta = fs::symlink_metadata(&path)?;
        let fname = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
        if meta.file_type().is_symlink() {
            let canon = strip_windows_verbatim(
                fs::canonicalize(&path).map_err(|_| error("door-hash-mismatch"))?,
            );
            if !canon.starts_with(canon_project) || canon == canon_project || canon == canon_out {
                return Err(error("door-hash-mismatch"));
            }
            if canon.is_dir() {
                return Err(error("door-hash-mismatch"));
            }
            if canon.is_file() && path.extension().and_then(|s| s.to_str()) == Some("rs") {
                if dir == manifest_dir && matches!(fname, "build.rs" | "main.rs") {
                    continue;
                }
                let rel = normalize_rel(
                    &path
                        .strip_prefix(canon_project)
                        .map_err(|_| error("build-failed"))?
                        .to_string_lossy(),
                );
                if rel != "src/pdd_door.rs" && rel != skip_door_rel {
                    out.insert(rel);
                }
            }
            continue;
        }
        if meta.is_dir() {
            if dir == manifest_dir
                && matches!(
                    fname,
                    "target" | "tests" | "benches" | "examples" | ".git" | ".cargo"
                )
            {
                continue;
            }
            if path.join("Cargo.toml").is_file() {
                // Separate sub-crate directory; discovered via path-dep traversal if used.
                continue;
            }
            if fname == "bin" && dir == manifest_dir.join("src") {
                continue;
            }
            collect_root_lib_rs_files(
                &path,
                manifest_dir,
                canon_project,
                canon_out,
                skip_door_rel,
                out,
            )?;
        } else if meta.is_file() && path.extension().and_then(|s| s.to_str()) == Some("rs") {
            if dir == manifest_dir && matches!(fname, "build.rs" | "main.rs") {
                continue;
            }
            let rel = normalize_rel(
                &path
                    .strip_prefix(canon_project)
                    .map_err(|_| error("build-failed"))?
                    .to_string_lossy(),
            );
            if rel != "src/pdd_door.rs" && rel != skip_door_rel {
                out.insert(rel);
            }
        }
    }
    Ok(())
}

fn collect_all_files_under(
    dir: &Path,
    canon_project: &Path,
    canon_out: &Path,
    skip_src_bin: bool,
    skip_door_rel: &str,
    out: &mut BTreeSet<String>,
) -> io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        if path == canon_out {
            continue;
        }
        let meta = fs::symlink_metadata(&path)?;
        if meta.file_type().is_symlink() {
            let canon = strip_windows_verbatim(
                fs::canonicalize(&path).map_err(|_| error("door-hash-mismatch"))?,
            );
            if !canon.starts_with(canon_project) || canon == canon_project || canon == canon_out {
                return Err(error("door-hash-mismatch"));
            }
            if canon.is_dir() {
                return Err(error("door-hash-mismatch"));
            }
            if canon.is_file() {
                let rel = normalize_rel(
                    &path
                        .strip_prefix(canon_project)
                        .map_err(|_| error("build-failed"))?
                        .to_string_lossy(),
                );
                if rel != "src/pdd_door.rs" && rel != skip_door_rel {
                    out.insert(rel);
                }
            }
            continue;
        }
        if meta.is_dir() {
            if skip_src_bin
                && path.file_name().and_then(|s| s.to_str()) == Some("bin")
                && path.parent() == Some(&canon_project.join("src"))
            {
                continue;
            }
            collect_all_files_under(&path, canon_project, canon_out, false, skip_door_rel, out)?;
        } else if meta.is_file() {
            let rel = normalize_rel(
                &path
                    .strip_prefix(canon_project)
                    .map_err(|_| error("build-failed"))?
                    .to_string_lossy(),
            );
            if rel != "src/pdd_door.rs" && rel != skip_door_rel {
                out.insert(rel);
            }
        }
    }
    Ok(())
}

fn read_contained_file(
    canon_project: &Path,
    rel: &str,
    total_bytes: &mut u64,
) -> io::Result<Vec<u8>> {
    if !is_safe_rel_path(rel) {
        return Err(error("door-hash-mismatch"));
    }
    let lexical = canon_project.join(rel);
    let canon = strip_windows_verbatim(
        fs::canonicalize(&lexical).map_err(|_| error("door-hash-mismatch"))?,
    );
    if !canon.starts_with(canon_project) || canon == canon_project {
        return Err(error("door-hash-mismatch"));
    }
    let meta = fs::metadata(&canon).map_err(|_| error("door-hash-mismatch"))?;
    if !meta.is_file() || meta.len() > MAX_HASHED_FILE_BYTES {
        return Err(error("door-hash-mismatch"));
    }
    *total_bytes = total_bytes
        .checked_add(meta.len())
        .filter(|t| *t <= MAX_TOTAL_HASHED_BYTES)
        .ok_or_else(|| error("door-hash-mismatch"))?;
    fs::read(&canon).map_err(|_| error("door-hash-mismatch"))
}

/// Computes the deterministic SHA-256 fingerprint of the build-baked setup fields
/// (`modules`, `file`, `export`, `params`, `imports`, `substitutions`), intentionally
/// excluding runtime-only `fixed_time`, `record`, `declared_errors`, and `file_hashes`.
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
                        if let Some(ret) = sw.get("returns").and_then(Value::as_object) {
                            if !ret.is_empty() {
                                nsw.insert("returns".into(), Value::Object(ret.clone()));
                            }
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
                    if let Some(ret) = sw.get("returns").and_then(Value::as_object) {
                        if !ret.is_empty() {
                            nsw.insert("returns".into(), Value::Object(ret.clone()));
                        }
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

fn is_cfg_test_attrs(attrs: &[Attribute]) -> bool {
    for attr in attrs {
        if attr.path().is_ident("cfg") {
            let mut hit = false;
            let _ = attr.parse_nested_meta(|nested| {
                if nested.path.is_ident("test") {
                    hit = true;
                } else if nested.path.is_ident("all") {
                    let _ = nested.parse_nested_meta(|inner| {
                        if inner.path.is_ident("test") {
                            hit = true;
                        }
                        Ok(())
                    });
                }
                Ok(())
            });
            if hit {
                return true;
            }
        }
    }
    false
}

fn use_tree_reexports_any_op(tree: &UseTree, ops: &BTreeSet<&str>) -> bool {
    match tree {
        UseTree::Path(p) => use_tree_reexports_any_op(&p.tree, ops),
        UseTree::Group(g) => g.items.iter().any(|i| use_tree_reexports_any_op(i, ops)),
        UseTree::Glob(_) => true,
        UseTree::Name(n) => ops.contains(n.ident.to_string().as_str()),
        UseTree::Rename(r) => ops.contains(r.rename.to_string().as_str()),
    }
}

fn ident_json_key(ident: &syn::Ident) -> String {
    let s = ident.to_string();
    s.strip_prefix("r#").unwrap_or(&s).to_owned()
}

fn is_known_non_json_type_ident(ident: &str) -> bool {
    matches!(
        ident,
        "Path"
            | "OsStr"
            | "CStr"
            | "File"
            | "Mutex"
            | "RwLock"
            | "Condvar"
            | "Barrier"
            | "OnceLock"
            | "TcpStream"
            | "TcpListener"
            | "UdpSocket"
            | "Stdin"
            | "Stdout"
            | "Stderr"
            | "Child"
            | "Command"
            | "JoinHandle"
            | "Sender"
            | "SyncSender"
            | "Receiver"
            | "Connection"
            | "Instant"
            | "Thread"
    )
}

fn type_has_impl_trait_or_named_lifetime(ty: &Type) -> bool {
    match ty {
        Type::ImplTrait(_)
        | Type::TraitObject(_)
        | Type::BareFn(_)
        | Type::Ptr(_)
        | Type::Never(_) => true,
        Type::Reference(r) => {
            if r.mutability.is_some() || r.lifetime.as_ref().is_some_and(|lt| lt.ident != "static")
            {
                return true;
            }
            match r.elem.as_ref() {
                Type::Path(tp) if tp.path.is_ident("str") => false,
                Type::Slice(sl) => type_has_impl_trait_or_named_lifetime(&sl.elem),
                other => type_has_impl_trait_or_named_lifetime(other),
            }
        }
        Type::Path(tp) => {
            if let Some(qself) = &tp.qself {
                if type_has_impl_trait_or_named_lifetime(&qself.ty) {
                    return true;
                }
            }
            if let Some(last) = tp.path.segments.last() {
                if is_known_non_json_type_ident(&last.ident.to_string()) {
                    return true;
                }
            }
            for seg in &tp.path.segments {
                match &seg.arguments {
                    syn::PathArguments::AngleBracketed(ab) => {
                        for arg in &ab.args {
                            match arg {
                                syn::GenericArgument::Lifetime(lt) if lt.ident != "static" => {
                                    return true;
                                }
                                syn::GenericArgument::Type(t)
                                    if type_has_impl_trait_or_named_lifetime(t) =>
                                {
                                    return true;
                                }
                                syn::GenericArgument::AssocType(at)
                                    if type_has_impl_trait_or_named_lifetime(&at.ty) =>
                                {
                                    return true;
                                }
                                _ => {}
                            }
                        }
                    }
                    syn::PathArguments::Parenthesized(_) => return true,
                    syn::PathArguments::None => {}
                }
            }
            false
        }
        Type::Tuple(t) => t.elems.iter().any(type_has_impl_trait_or_named_lifetime),
        Type::Slice(s) => type_has_impl_trait_or_named_lifetime(&s.elem),
        Type::Array(a) => type_has_impl_trait_or_named_lifetime(&a.elem),
        Type::Paren(p) => type_has_impl_trait_or_named_lifetime(&p.elem),
        Type::Group(g) => type_has_impl_trait_or_named_lifetime(&g.elem),
        _ => false,
    }
}

fn is_auto_callable_sig(sig: &syn::Signature) -> bool {
    if sig.asyncness.is_some()
        || sig.unsafety.is_some()
        || !sig.generics.params.is_empty()
        || sig.generics.where_clause.is_some()
    {
        return false;
    }
    for input in &sig.inputs {
        match input {
            syn::FnArg::Receiver(_) => return false,
            syn::FnArg::Typed(pt) => {
                if type_has_impl_trait_or_named_lifetime(&pt.ty) {
                    return false;
                }
            }
        }
    }
    if let syn::ReturnType::Type(_, ret_ty) = &sig.output {
        if type_has_impl_trait_or_named_lifetime(ret_ty) {
            return false;
        }
    }
    true
}

fn discover_pub_ops(
    parsed: &syn::File,
    enabled_features: &BTreeSet<String>,
) -> io::Result<BTreeMap<String, Vec<String>>> {
    let mut operations = BTreeMap::new();
    for item in &parsed.items {
        if let Item::Fn(f) = item {
            if matches!(f.vis, syn::Visibility::Public(_))
                && !is_cfg_test_attrs(&f.attrs)
                && eval_cfg_attrs_for_host(&f.attrs, enabled_features)
                && is_auto_callable_sig(&f.sig)
            {
                if let Ok(ps) = fn_params(f) {
                    let names = ps
                        .into_iter()
                        .map(|(ident, _)| ident_json_key(&ident))
                        .collect();
                    operations.insert(ident_json_key(&f.sig.ident), names);
                }
            }
        }
    }
    Ok(operations)
}

fn is_unconditional_active_cfg(attrs: &[Attribute], enabled_features: &BTreeSet<String>) -> bool {
    if !eval_cfg_attrs_for_host(attrs, enabled_features) {
        return false;
    }
    let cfgs = extract_cfg_attrs(attrs);
    if cfgs.is_empty() {
        return true;
    }
    cfgs.iter().all(|a| match a.parse_args::<syn::Meta>() {
        Ok(meta) => eval_cfg_meta_for_host(&meta, enabled_features) == Some(true),
        Err(_) => false,
    })
}

fn file_has_unconditional_pub_fn(
    parsed: &syn::File,
    name: &str,
    enabled_features: &BTreeSet<String>,
) -> bool {
    parsed.items.iter().any(|item| match item {
        Item::Fn(f) => {
            matches!(f.vis, syn::Visibility::Public(_))
                && !is_cfg_test_attrs(&f.attrs)
                && is_unconditional_active_cfg(&f.attrs, enabled_features)
                && f.sig.ident == name
        }
        _ => false,
    })
}

fn build_effective_modules(
    parsed_files: &BTreeMap<String, syn::File>,
    setup: &DoorSetup,
    lib_root: &str,
    enabled_features: &BTreeSet<String>,
) -> io::Result<BTreeMap<String, DoorModule>> {
    let mut out = setup.modules.clone();

    // Populate public operations for configured unswapped modules that omitted `operations`,
    // unless the module exports an unconditional active `pub fn dispatch(...)`.
    for module in out.values_mut() {
        if module.swap.is_none() && module.operations.is_empty() {
            let rel = normalize_rel(&module.file);
            if let Some(parsed) = parsed_files.get(&rel) {
                if !file_has_unconditional_pub_fn(parsed, "dispatch", enabled_features) {
                    module.operations = discover_pub_ops(parsed, enabled_features)?;
                }
            }
        }
    }

    if out.is_empty() {
        if let Some(file) = setup.file.as_deref() {
            let rel = normalize_rel(file);
            let mut operations = BTreeMap::new();
            if let Some(export) = setup.export.as_deref() {
                operations.insert(export.to_owned(), setup.params.clone());
            } else {
                let parsed = parsed_files
                    .get(&rel)
                    .ok_or_else(|| error("door-invalid-setup"))?;
                if !file_has_unconditional_pub_fn(parsed, "dispatch", enabled_features) {
                    operations = discover_pub_ops(parsed, enabled_features)?;
                }
            }
            out.insert(
                rel.clone(),
                DoorModule {
                    file: rel,
                    operations,
                    swap: None,
                    errors: BTreeMap::new(),
                },
            );
        }
    }

    // Fail closed if any configured module or declared error source targets a binary entry point
    // (`src/main.rs` or `src/bin/*`) or a non-library Rust path.
    for module in out.values() {
        let rel = normalize_rel(&module.file);
        if !is_library_rs_file_with_root(&rel, lib_root) {
            return Err(error("door-invalid-setup"));
        }
        for spec in module.errors.values() {
            if let Some((err_file, _)) = spec.split_once('#') {
                let err_rel = normalize_rel(err_file);
                if !is_library_rs_file_with_root(&err_rel, lib_root) {
                    return Err(error("door-invalid-setup"));
                }
            }
        }
    }

    // Always merge legacy `setup.substitutions` under unique keys so they never overwrite callable modules.
    for (idx, (spec, sub)) in setup.substitutions.iter().enumerate() {
        let rel = normalize_rel(spec.trim_start_matches("./"));
        if !is_safe_rel_path(&rel) || !is_library_rs_file_with_root(&rel, lib_root) {
            return Err(error("door-invalid-setup"));
        }
        let already_swapped = out
            .values()
            .any(|m| normalize_rel(&m.file) == rel && m.swap.is_some());
        if already_swapped {
            continue;
        }
        let key = format!("__pdd_sub_{idx}:{rel}");
        out.insert(
            key,
            DoorModule {
                file: rel,
                operations: BTreeMap::new(),
                swap: Some(Substitution {
                    kind: sub.kind.clone(),
                    prompt: sub.prompt.clone(),
                    resource: sub.resource.clone(),
                    returns: sub.returns.clone(),
                }),
                errors: BTreeMap::new(),
            },
        );
    }

    Ok(out)
}

type TypeKey = (String, String);
type RawManualSerdeImpl = (String, String, Vec<String>);
#[derive(Clone, Default)]
struct TypeFieldRefs {
    ser: Vec<Vec<String>>,
    de: Vec<Vec<String>>,
}

type CrateTypeScan = (Vec<RawManualSerdeImpl>, BTreeMap<TypeKey, TypeFieldRefs>);

fn is_library_rs_file(rel: &str) -> bool {
    is_library_rs_file_with_root(rel, "src/lib.rs")
}

fn is_library_rs_file_with_root(rel: &str, lib_root: &str) -> bool {
    let norm = normalize_rel(rel);
    let root_norm = normalize_rel(lib_root);
    if norm == root_norm {
        return norm.ends_with(".rs");
    }
    if !norm.ends_with(".rs")
        || norm == "src/main.rs"
        || norm.starts_with("src/bin/")
        || norm == "build.rs"
        || norm == "main.rs"
    {
        return false;
    }
    let dir_prefix = Path::new(&root_norm)
        .parent()
        .map(|p| normalize_rel(&p.to_string_lossy()))
        .filter(|s| !s.is_empty())
        .map(|s| format!("{s}/"))
        .unwrap_or_default();
    if !dir_prefix.is_empty() {
        norm.starts_with(&dir_prefix)
    } else {
        !norm.starts_with("target/")
            && !norm.starts_with("tests/")
            && !norm.starts_with("benches/")
            && !norm.starts_with("examples/")
            && !norm.starts_with(".cargo/")
    }
}

fn is_derivable_generics(generics: &syn::Generics) -> bool {
    generics
        .params
        .iter()
        .all(|p| matches!(p, syn::GenericParam::Type(_)))
}

fn scan_serde_skip_in_meta(
    meta: &syn::Meta,
    enabled_features: &BTreeSet<String>,
    skip_ser: &mut bool,
    skip_de: &mut bool,
) {
    match meta {
        syn::Meta::List(list) if list.path.is_ident("serde") => {
            if let Ok(nested) = list.parse_args_with(
                syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
            ) {
                for m in nested {
                    match m {
                        syn::Meta::Path(p) if p.is_ident("skip") => {
                            *skip_ser = true;
                            *skip_de = true;
                        }
                        syn::Meta::Path(p) if p.is_ident("skip_serializing") => {
                            *skip_ser = true;
                        }
                        syn::Meta::Path(p) if p.is_ident("skip_deserializing") => {
                            *skip_de = true;
                        }
                        _ => {}
                    }
                }
            }
        }
        syn::Meta::List(list) if list.path.is_ident("cfg_attr") => {
            if let Ok(nested) = list.parse_args_with(
                syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
            ) {
                let mut iter = nested.iter();
                if let Some(cond) = iter.next() {
                    if eval_cfg_meta_for_host(cond, enabled_features) == Some(true) {
                        for m in iter {
                            scan_serde_skip_in_meta(m, enabled_features, skip_ser, skip_de);
                        }
                    }
                }
            }
        }
        _ => {}
    }
}

fn field_serde_skip_flags(
    attrs: &[Attribute],
    enabled_features: &BTreeSet<String>,
) -> (bool, bool) {
    let mut skip_ser = false;
    let mut skip_de = false;
    for attr in attrs {
        scan_serde_skip_in_meta(&attr.meta, enabled_features, &mut skip_ser, &mut skip_de);
    }
    (skip_ser, skip_de)
}

fn scan_items_for_types(
    mod_key: &str,
    items: &[Item],
    enabled_features: &BTreeSet<String>,
    raw_manual_impls: &mut Vec<RawManualSerdeImpl>,
    type_field_refs: &mut BTreeMap<TypeKey, TypeFieldRefs>,
) {
    for item in items {
        match item {
            Item::Struct(s)
                if !is_cfg_test_attrs(&s.attrs)
                    && eval_cfg_attrs_for_host(&s.attrs, enabled_features)
                    && is_derivable_generics(&s.generics) =>
            {
                let entry = type_field_refs
                    .entry((mod_key.to_owned(), s.ident.to_string()))
                    .or_default();
                for field in &s.fields {
                    if !eval_cfg_attrs_for_host(&field.attrs, enabled_features) {
                        continue;
                    }
                    let (skip_ser, skip_de) =
                        field_serde_skip_flags(&field.attrs, enabled_features);
                    if !skip_ser {
                        collect_type_paths(&field.ty, &mut entry.ser);
                    }
                    if !skip_de {
                        collect_type_paths(&field.ty, &mut entry.de);
                    }
                }
            }
            Item::Enum(e)
                if !is_cfg_test_attrs(&e.attrs)
                    && eval_cfg_attrs_for_host(&e.attrs, enabled_features)
                    && is_derivable_generics(&e.generics) =>
            {
                let entry = type_field_refs
                    .entry((mod_key.to_owned(), e.ident.to_string()))
                    .or_default();
                for var in &e.variants {
                    if !eval_cfg_attrs_for_host(&var.attrs, enabled_features) {
                        continue;
                    }
                    let (v_skip_ser, v_skip_de) =
                        field_serde_skip_flags(&var.attrs, enabled_features);
                    for field in &var.fields {
                        if !eval_cfg_attrs_for_host(&field.attrs, enabled_features) {
                            continue;
                        }
                        let (f_skip_ser, f_skip_de) =
                            field_serde_skip_flags(&field.attrs, enabled_features);
                        if !v_skip_ser && !f_skip_ser {
                            collect_type_paths(&field.ty, &mut entry.ser);
                        }
                        if !v_skip_de && !f_skip_de {
                            collect_type_paths(&field.ty, &mut entry.de);
                        }
                    }
                }
            }
            Item::Impl(imp)
                if !is_cfg_test_attrs(&imp.attrs)
                    && eval_cfg_attrs_for_host(&imp.attrs, enabled_features) =>
            {
                if let Some((_, trait_path, _)) = &imp.trait_ {
                    let trait_name = trait_path
                        .segments
                        .last()
                        .map(|s| s.ident.to_string())
                        .unwrap_or_default();
                    if !trait_name.is_empty() {
                        if let Type::Path(tp) = imp.self_ty.as_ref() {
                            let segs: Vec<String> = tp
                                .path
                                .segments
                                .iter()
                                .map(|s| s.ident.to_string())
                                .collect();
                            if !segs.is_empty() {
                                raw_manual_impls.push((mod_key.to_owned(), trait_name, segs));
                            }
                        }
                    }
                }
            }
            Item::Mod(m)
                if !is_cfg_test_attrs(&m.attrs)
                    && eval_cfg_attrs_for_host(&m.attrs, enabled_features) =>
            {
                if let Some((_, sub_items)) = &m.content {
                    let child_key = format!("{mod_key}::{}", m.ident);
                    scan_items_for_types(
                        &child_key,
                        sub_items,
                        enabled_features,
                        raw_manual_impls,
                        type_field_refs,
                    );
                }
            }
            _ => {}
        }
    }
}

fn scan_crate_types(
    parsed_files: &BTreeMap<String, syn::File>,
    lib_root: &str,
    enabled_features: &BTreeSet<String>,
) -> CrateTypeScan {
    let mut raw_manual_impls = Vec::new();
    let mut type_field_refs: BTreeMap<TypeKey, TypeFieldRefs> = BTreeMap::new();

    for (rel_file, file) in parsed_files {
        if !is_library_rs_file_with_root(rel_file, lib_root) {
            continue;
        }
        scan_items_for_types(
            rel_file,
            &file.items,
            enabled_features,
            &mut raw_manual_impls,
            &mut type_field_refs,
        );
    }

    (raw_manual_impls, type_field_refs)
}

fn resolve_manual_serde_impls(
    raw_manual_impls: &[RawManualSerdeImpl],
    crate_index: &CrateIndex,
) -> (BTreeSet<TypeKey>, BTreeSet<TypeKey>) {
    let mut manual_ser = BTreeSet::new();
    let mut manual_de = BTreeSet::new();
    for (mod_key, trait_name, segs) in raw_manual_impls {
        let (ser_aliases, de_aliases) = serde_derive_aliases_in_mod(mod_key, crate_index);
        let is_ser = trait_name == "Serialize" || ser_aliases.contains(trait_name);
        let is_de = trait_name == "Deserialize" || de_aliases.contains(trait_name);
        if !is_ser && !is_de {
            continue;
        }
        let resolved = crate_index
            .resolve_non_fn_key(mod_key, segs)
            .or_else(|| segs.last().map(|ident| (mod_key.clone(), ident.clone())));
        if let Some(key) = resolved {
            if is_ser {
                manual_ser.insert(key.clone());
            }
            if is_de {
                manual_de.insert(key);
            }
        }
    }
    (manual_ser, manual_de)
}

struct BoundarySerdeReqs {
    need_ser: BTreeSet<TypeKey>,
    need_de: BTreeSet<TypeKey>,
}

fn meta_contains_nested_cfg(meta: &syn::Meta) -> bool {
    match meta {
        syn::Meta::List(list) if list.path.is_ident("cfg") => true,
        syn::Meta::List(list) if list.path.is_ident("cfg_attr") => list
            .parse_args_with(
                syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
            )
            .is_ok_and(|args| args.iter().skip(1).any(meta_contains_nested_cfg)),
        _ => false,
    }
}

fn extract_cfg_attrs(attrs: &[Attribute]) -> Vec<Attribute> {
    attrs
        .iter()
        .filter(|a| {
            a.path().is_ident("cfg")
                || (a.path().is_ident("cfg_attr") && meta_contains_nested_cfg(&a.meta))
        })
        .cloned()
        .collect()
}

fn promote_exposed_mod_visibility(
    items: &mut [Item],
    cur_mod_segs: &[String],
    exposed_mod_paths: &BTreeSet<Vec<String>>,
) {
    for item in items {
        if let Item::Mod(m) = item {
            if is_cfg_test_attrs(&m.attrs) {
                continue;
            }
            let mut child_segs = cur_mod_segs.to_vec();
            child_segs.push(m.ident.to_string());
            if exposed_mod_paths.contains(&child_segs) {
                if !matches!(m.vis, syn::Visibility::Public(_)) {
                    m.vis = parse_quote!(pub(crate));
                }
                if let Some((_, ref mut sub_items)) = m.content {
                    promote_exposed_mod_visibility(sub_items, &child_segs, exposed_mod_paths);
                }
            }
        }
    }
}

fn serde_derive_aliases_in_mod(
    mod_key: &str,
    crate_index: &CrateIndex,
) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut ser_aliases = BTreeSet::new();
    let mut de_aliases = BTreeSet::new();
    if let Some(uses) = crate_index.exact_uses.get(mod_key) {
        for (local_name, target_segs) in uses {
            match target_segs.last().map(String::as_str) {
                Some("Serialize") => {
                    ser_aliases.insert(local_name.clone());
                }
                Some("Deserialize") => {
                    de_aliases.insert(local_name.clone());
                }
                _ => {}
            }
        }
    }
    (ser_aliases, de_aliases)
}

#[allow(clippy::too_many_arguments)]
fn apply_boundary_serde_derives(
    items: &mut [Item],
    mod_key: &str,
    boundary_reqs: &BoundarySerdeReqs,
    manual_ser: &BTreeSet<TypeKey>,
    manual_de: &BTreeSet<TypeKey>,
    crate_index: &CrateIndex,
    enabled_features: &BTreeSet<String>,
    serde_crate: &str,
) {
    let (ser_aliases, de_aliases) = serde_derive_aliases_in_mod(mod_key, crate_index);
    for item in items {
        match item {
            Item::Struct(s)
                if !is_cfg_test_attrs(&s.attrs)
                    && eval_cfg_attrs_for_host(&s.attrs, enabled_features)
                    && is_derivable_generics(&s.generics) =>
            {
                let key = (mod_key.to_owned(), s.ident.to_string());
                let want_ser = boundary_reqs.need_ser.contains(&key) && !manual_ser.contains(&key);
                let want_de = boundary_reqs.need_de.contains(&key) && !manual_de.contains(&key);
                if want_ser || want_de {
                    ensure_serde_derives(
                        &mut s.attrs,
                        want_ser,
                        want_de,
                        &ser_aliases,
                        &de_aliases,
                        enabled_features,
                        serde_crate,
                    );
                }
            }
            Item::Enum(e)
                if !is_cfg_test_attrs(&e.attrs)
                    && eval_cfg_attrs_for_host(&e.attrs, enabled_features)
                    && is_derivable_generics(&e.generics) =>
            {
                let key = (mod_key.to_owned(), e.ident.to_string());
                let want_ser = boundary_reqs.need_ser.contains(&key) && !manual_ser.contains(&key);
                let want_de = boundary_reqs.need_de.contains(&key) && !manual_de.contains(&key);
                if want_ser || want_de {
                    ensure_serde_derives(
                        &mut e.attrs,
                        want_ser,
                        want_de,
                        &ser_aliases,
                        &de_aliases,
                        enabled_features,
                        serde_crate,
                    );
                }
            }
            Item::Mod(m) if !is_cfg_test_attrs(&m.attrs) => {
                if let Some((_, sub_items)) = &mut m.content {
                    let child_key = format!("{mod_key}::{}", m.ident);
                    apply_boundary_serde_derives(
                        sub_items,
                        &child_key,
                        boundary_reqs,
                        manual_ser,
                        manual_de,
                        crate_index,
                        enabled_features,
                        serde_crate,
                    );
                }
            }
            _ => {}
        }
    }
}

fn extract_path_from_meta(meta: &syn::Meta, enabled_features: &BTreeSet<String>) -> Option<String> {
    match meta {
        syn::Meta::NameValue(nv) if nv.path.is_ident("path") => {
            if let syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Str(s),
                ..
            }) = &nv.value
            {
                return Some(s.value());
            }
            None
        }
        syn::Meta::List(ml) if ml.path.is_ident("cfg_attr") => {
            let args = ml
                .parse_args_with(
                    syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
                )
                .ok()?;
            let mut iter = args.iter();
            let cond = iter.next()?;
            if eval_cfg_meta_for_host(cond, enabled_features) != Some(false) {
                for inner in iter {
                    if let Some(p) = extract_path_from_meta(inner, enabled_features) {
                        return Some(p);
                    }
                }
            }
            None
        }
        _ => None,
    }
}

fn extract_path_attr_value(
    attrs: &[Attribute],
    enabled_features: &BTreeSet<String>,
) -> Option<String> {
    for attr in attrs {
        if let Some(p) = extract_path_from_meta(&attr.meta, enabled_features) {
            return Some(p);
        }
    }
    None
}

fn join_rel_path(base_dir: &str, rel_part: &str) -> Option<String> {
    let combined = if base_dir.is_empty() {
        PathBuf::from(rel_part)
    } else {
        Path::new(base_dir).join(rel_part)
    };
    let mut parts: Vec<String> = Vec::new();
    for comp in combined.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                parts.pop()?;
            }
            Component::Normal(s) => parts.push(s.to_string_lossy().into_owned()),
            Component::RootDir | Component::Prefix(_) => return None,
        }
    }
    if parts.is_empty() {
        None
    } else {
        Some(parts.join("/"))
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_file_mod_overrides_walk(
    items: &[Item],
    cur_file: &str,
    cur_mod_segs: &[String],
    search_dir: &str,
    inside_inline_mod: bool,
    parsed_files: &BTreeMap<String, syn::File>,
    enabled_features: &BTreeSet<String>,
    visited_files: &mut BTreeSet<String>,
    overrides: &mut BTreeMap<String, Vec<String>>,
) {
    let cur_file_dir = Path::new(cur_file)
        .parent()
        .map(|p| normalize_rel(&p.to_string_lossy()))
        .unwrap_or_default();
    for item in items {
        let Item::Mod(m) = item else {
            continue;
        };
        if is_cfg_test_attrs(&m.attrs) || !eval_cfg_attrs_for_host(&m.attrs, enabled_features) {
            continue;
        }
        let mod_name = m.ident.to_string();
        let mut child_segs = cur_mod_segs.to_vec();
        child_segs.push(mod_name.clone());
        let explicit_path = extract_path_attr_value(&m.attrs, enabled_features);
        if let Some((_, sub_items)) = &m.content {
            let next_dir = if let Some(p) = explicit_path {
                let base = if inside_inline_mod {
                    search_dir
                } else {
                    cur_file_dir.as_str()
                };
                join_rel_path(base, &p).unwrap_or_else(|| search_dir.to_owned())
            } else if search_dir.is_empty() {
                mod_name
            } else {
                format!("{search_dir}/{mod_name}")
            };
            collect_file_mod_overrides_walk(
                sub_items,
                cur_file,
                &child_segs,
                &next_dir,
                true,
                parsed_files,
                enabled_features,
                visited_files,
                overrides,
            );
            continue;
        }

        let loaded_via_path = explicit_path.is_some();
        let target_rel = if let Some(p) = explicit_path {
            // Exact rustc `mod_file_path_from_attr` rule:
            // - Top-level in a file (whether `lib.rs`, `mod.rs`, or `src/a.rs`): relative to the
            //   enclosing file's directory (`cur_file_dir`), NOT `src/a/`.
            // - Inside an inline `mod foo { ... }`: relative to `search_dir` (which includes `foo`).
            let base = if inside_inline_mod {
                search_dir
            } else {
                cur_file_dir.as_str()
            };
            join_rel_path(base, &p)
        } else {
            let cand1 = join_rel_path(search_dir, &format!("{mod_name}.rs"));
            let cand2 = join_rel_path(search_dir, &format!("{mod_name}/mod.rs"));
            if cand1.as_ref().is_some_and(|c| parsed_files.contains_key(c)) {
                cand1
            } else if cand2.as_ref().is_some_and(|c| parsed_files.contains_key(c)) {
                cand2
            } else {
                None
            }
        };

        if let Some(target) = target_rel {
            let norm = normalize_rel(&target);
            if let Some(sub_file) = parsed_files.get(&norm) {
                overrides.insert(norm.clone(), child_segs.clone());
                if visited_files.insert(norm.clone()) {
                    // rustc treats every file loaded via `#[path = "..."]` like a `mod.rs` file
                    // so its child `mod x;` declarations resolve as siblings in its own directory.
                    let treat_as_mod_rs =
                        loaded_via_path || norm.ends_with("/mod.rs") || norm == "mod.rs";
                    let target_parent = Path::new(&norm)
                        .parent()
                        .map(|p| normalize_rel(&p.to_string_lossy()))
                        .unwrap_or_default();
                    let next_dir = if treat_as_mod_rs {
                        target_parent
                    } else {
                        let stem = Path::new(&norm)
                            .file_stem()
                            .and_then(|s| s.to_str())
                            .unwrap_or("");
                        if target_parent.is_empty() {
                            stem.to_owned()
                        } else {
                            format!("{target_parent}/{stem}")
                        }
                    };
                    collect_file_mod_overrides_walk(
                        &sub_file.items,
                        &norm,
                        &child_segs,
                        &next_dir,
                        false,
                        parsed_files,
                        enabled_features,
                        visited_files,
                        overrides,
                    );
                }
            }
        }
    }
}

fn collect_file_mod_overrides(
    parsed_files: &BTreeMap<String, syn::File>,
    lib_root: &str,
    enabled_features: &BTreeSet<String>,
) -> BTreeMap<String, Vec<String>> {
    let mut overrides = BTreeMap::new();
    let root_norm = normalize_rel(lib_root);
    let Some(root_file) = parsed_files.get(&root_norm) else {
        return overrides;
    };
    let root_dir = Path::new(&root_norm)
        .parent()
        .map(|p| normalize_rel(&p.to_string_lossy()))
        .unwrap_or_default();
    let mut visited = BTreeSet::new();
    visited.insert(root_norm.clone());
    overrides.insert(root_norm.clone(), Vec::new());
    collect_file_mod_overrides_walk(
        &root_file.items,
        &root_norm,
        &[],
        &root_dir,
        false,
        parsed_files,
        enabled_features,
        &mut visited,
        &mut overrides,
    );
    overrides
}

fn extract_all_path_attr_values_from_meta(meta: &syn::Meta, out: &mut Vec<Option<String>>) {
    match meta {
        syn::Meta::NameValue(nv) if nv.path.is_ident("path") => {
            if let syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Str(s),
                ..
            }) = &nv.value
            {
                out.push(Some(s.value()));
            } else {
                out.push(None);
            }
        }
        syn::Meta::List(list) if list.path.is_ident("path") => {
            out.push(None);
        }
        syn::Meta::List(list) if list.path.is_ident("cfg_attr") => {
            if let Ok(nested) = list.parse_args_with(
                syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
            ) {
                for item in nested.iter().skip(1) {
                    extract_all_path_attr_values_from_meta(item, out);
                }
            } else if list.tokens.to_string().contains("path") {
                out.push(None);
            }
        }
        _ => {}
    }
}

fn verify_pinned_mod_path_attrs_walk(
    items: &[Item],
    cur_file_rel: &str,
    search_dir: &str,
    in_inline_mod: bool,
    crate_prefix: &str,
    compiled_hashes: &BTreeMap<String, String>,
    unverifiable: &mut bool,
) {
    let cur_file_dir = Path::new(cur_file_rel)
        .parent()
        .map(|p| normalize_rel(&p.to_string_lossy()))
        .unwrap_or_default();
    let is_mod_rs = cur_file_rel.ends_with("/mod.rs") || cur_file_rel == "mod.rs";
    let stem = Path::new(cur_file_rel)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    for item in items {
        match item {
            Item::Mod(m) => {
                let mut path_vals = Vec::new();
                for attr in &m.attrs {
                    extract_all_path_attr_values_from_meta(&attr.meta, &mut path_vals);
                }
                let base_dir = if in_inline_mod {
                    search_dir
                } else {
                    cur_file_dir.as_str()
                };
                if let Some((_, sub_items)) = &m.content {
                    let mut child_search_dir = if search_dir.is_empty() {
                        m.ident.to_string()
                    } else {
                        format!("{search_dir}/{}", m.ident)
                    };
                    for val_opt in &path_vals {
                        let Some(raw) = val_opt else {
                            *unverifiable = true;
                            continue;
                        };
                        let bytes = raw.as_bytes();
                        let is_abs = raw.starts_with('/')
                            || raw.starts_with('\\')
                            || (bytes.len() >= 2
                                && bytes[0].is_ascii_alphabetic()
                                && bytes[1] == b':')
                            || Path::new(raw).is_absolute();
                        if is_abs {
                            *unverifiable = true;
                        } else if let Some(joined) = join_rel_path(base_dir, raw) {
                            child_search_dir = joined;
                        } else {
                            *unverifiable = true;
                        }
                    }
                    verify_pinned_mod_path_attrs_walk(
                        sub_items,
                        cur_file_rel,
                        &child_search_dir,
                        true,
                        crate_prefix,
                        compiled_hashes,
                        unverifiable,
                    );
                } else if !path_vals.is_empty() {
                    for val_opt in &path_vals {
                        let Some(raw) = val_opt else {
                            *unverifiable = true;
                            continue;
                        };
                        let bytes = raw.as_bytes();
                        let is_abs = raw.starts_with('/')
                            || raw.starts_with('\\')
                            || (bytes.len() >= 2
                                && bytes[0].is_ascii_alphabetic()
                                && bytes[1] == b':')
                            || Path::new(raw).is_absolute();
                        if is_abs {
                            *unverifiable = true;
                            continue;
                        }
                        let Some(joined) = join_rel_path(base_dir, raw) else {
                            *unverifiable = true;
                            continue;
                        };
                        let full_key = if crate_prefix.is_empty() {
                            joined
                        } else {
                            format!("{crate_prefix}/{joined}")
                        };
                        if !compiled_hashes.contains_key(&full_key) {
                            let alt_ok = !in_inline_mod
                                && !is_mod_rs
                                && !stem.is_empty()
                                && join_rel_path(
                                    &if cur_file_dir.is_empty() {
                                        stem.to_owned()
                                    } else {
                                        format!("{cur_file_dir}/{stem}")
                                    },
                                    raw,
                                )
                                .is_some_and(|alt| {
                                    let ak = if crate_prefix.is_empty() {
                                        alt
                                    } else {
                                        format!("{crate_prefix}/{alt}")
                                    };
                                    compiled_hashes.contains_key(&ak)
                                });
                            if !alt_ok {
                                *unverifiable = true;
                            }
                        }
                    }
                }
            }
            Item::Fn(f) => {
                let block_items: Vec<Item> = f
                    .block
                    .stmts
                    .iter()
                    .filter_map(|st| match st {
                        Stmt::Item(it) => Some(it.clone()),
                        _ => None,
                    })
                    .collect();
                if !block_items.is_empty() {
                    verify_pinned_mod_path_attrs_walk(
                        &block_items,
                        cur_file_rel,
                        search_dir,
                        in_inline_mod,
                        crate_prefix,
                        compiled_hashes,
                        unverifiable,
                    );
                }
            }
            _ => {}
        }
    }
}

fn verify_pinned_mod_path_attrs_in_file(
    cur_file_rel: &str,
    lib_root: &str,
    crate_prefix: &str,
    file: &syn::File,
    compiled_hashes: &BTreeMap<String, String>,
    unverifiable: &mut bool,
) {
    let norm = normalize_rel(cur_file_rel);
    let lib_norm = normalize_rel(lib_root);
    let cur_dir = Path::new(&norm)
        .parent()
        .map(|p| normalize_rel(&p.to_string_lossy()))
        .unwrap_or_default();
    let is_root_or_mod = norm == lib_norm || norm.ends_with("/mod.rs") || norm == "mod.rs";
    let search_dir = if is_root_or_mod {
        cur_dir
    } else {
        let stem = Path::new(&norm)
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("");
        if cur_dir.is_empty() {
            stem.to_owned()
        } else {
            format!("{cur_dir}/{stem}")
        }
    };
    verify_pinned_mod_path_attrs_walk(
        &file.items,
        &norm,
        &search_dir,
        false,
        crate_prefix,
        compiled_hashes,
        unverifiable,
    );
}

struct IncludeUseChecker {
    found: bool,
}

impl IncludeUseChecker {
    fn check_tree(&mut self, tree: &UseTree) {
        match tree {
            UseTree::Path(p) => self.check_tree(&p.tree),
            UseTree::Name(n) => {
                if matches!(
                    n.ident.to_string().as_str(),
                    "include" | "include_str" | "include_bytes"
                ) {
                    self.found = true;
                }
            }
            UseTree::Rename(r) => {
                if matches!(
                    r.ident.to_string().as_str(),
                    "include" | "include_str" | "include_bytes"
                ) {
                    self.found = true;
                }
            }
            UseTree::Group(g) => {
                for sub in &g.items {
                    self.check_tree(sub);
                }
            }
            UseTree::Glob(_) => {}
        }
    }
}

impl VisitMut for IncludeUseChecker {
    fn visit_item_use_mut(&mut self, u: &mut syn::ItemUse) {
        self.check_tree(&u.tree);
        visit_mut::visit_item_use_mut(self, u);
    }

    fn visit_macro_mut(&mut self, mac: &mut Macro) {
        let text = mac.tokens.to_string();
        if text.contains("use ")
            && (text.contains("include_str")
                || text.contains("include_bytes")
                || text.contains(":: include"))
        {
            self.found = true;
        }
        visit_mut::visit_macro_mut(self, mac);
    }
}

fn file_imports_include_macro(file: &syn::File) -> bool {
    let mut cloned = file.clone();
    let mut checker = IncludeUseChecker { found: false };
    checker.visit_file_mut(&mut cloned);
    checker.found
}

fn expr_imports_include_macro(expr: &syn::Expr) -> bool {
    let mut cloned = expr.clone();
    let mut checker = IncludeUseChecker { found: false };
    checker.visit_expr_mut(&mut cloned);
    checker.found
}

fn is_env_out_dir_expr(expr: &Expr) -> bool {
    let Expr::Macro(em) = expr else {
        return false;
    };
    let is_env_path = em.mac.path.is_ident("env")
        || matches!(
            em.mac
                .path
                .segments
                .iter()
                .map(|seg| seg.ident.to_string())
                .collect::<Vec<_>>()
                .as_slice(),
            [a, b] if (a == "std" || a == "core") && b == "env"
        );
    if !is_env_path {
        return false;
    }
    syn::parse2::<syn::LitStr>(em.mac.tokens.clone()).is_ok_and(|lit| lit.value() == "OUT_DIR")
}

fn is_out_dir_include_expr(tokens: &TokenStream) -> bool {
    let Ok(expr) = syn::parse2::<Expr>(tokens.clone()) else {
        return false;
    };
    if is_env_out_dir_expr(&expr) {
        return true;
    }
    let Expr::Macro(em) = expr else {
        return false;
    };
    let is_concat_path = em.mac.path.is_ident("concat")
        || matches!(
            em.mac
                .path
                .segments
                .iter()
                .map(|seg| seg.ident.to_string())
                .collect::<Vec<_>>()
                .as_slice(),
            [a, b] if (a == "std" || a == "core") && b == "concat"
        );
    if !is_concat_path {
        return false;
    }
    let Ok(args) = syn::parse::Parser::parse2(
        syn::punctuated::Punctuated::<Expr, syn::Token![,]>::parse_terminated,
        em.mac.tokens.clone(),
    ) else {
        return false;
    };
    let mut iter = args.iter();
    let Some(first) = iter.next() else {
        return false;
    };
    if !is_env_out_dir_expr(first) {
        return false;
    }
    let mut combined = String::new();
    let mut any_lit = false;
    for arg in iter {
        let Expr::Lit(syn::ExprLit {
            lit: syn::Lit::Str(lit),
            ..
        }) = arg
        else {
            return false;
        };
        combined.push_str(&lit.value());
        any_lit = true;
    }
    if !any_lit {
        return true;
    }
    if !(combined.starts_with('/') || combined.starts_with('\\')) || combined.contains('\0') {
        return false;
    }
    !combined.split(['/', '\\']).any(|seg| seg == "..")
}

fn scan_tokens_for_include_macros(
    rel_dir: &str,
    tokens: TokenStream,
    out: &mut Vec<String>,
    unverifiable: &mut bool,
) {
    let trees: Vec<TokenTree> = tokens.into_iter().collect();
    let mut i = 0usize;
    while i < trees.len() {
        if let TokenTree::Ident(id) = &trees[i] {
            if matches!(
                id.to_string().as_str(),
                "include_str" | "include_bytes" | "include"
            ) && matches!(trees.get(i + 1), Some(TokenTree::Punct(p)) if p.as_char() == '!')
            {
                if let Some(TokenTree::Group(g)) = trees.get(i + 2) {
                    let inner = g.stream();
                    if let Ok(lit) = syn::parse2::<syn::LitStr>(inner.clone()) {
                        let raw = lit.value();
                        let bytes = raw.as_bytes();
                        let is_abs = raw.starts_with('/')
                            || raw.starts_with('\\')
                            || (bytes.len() >= 2
                                && bytes[0].is_ascii_alphabetic()
                                && bytes[1] == b':')
                            || Path::new(&raw).is_absolute();
                        if is_abs {
                            *unverifiable = true;
                        } else if let Some(joined) = join_rel_path(rel_dir, &raw) {
                            out.push(joined);
                        } else {
                            *unverifiable = true;
                        }
                    } else if !is_out_dir_include_expr(&inner) {
                        *unverifiable = true;
                    }
                    i += 3;
                    continue;
                }
            }
        }
        if let TokenTree::Group(g) = &trees[i] {
            scan_tokens_for_include_macros(rel_dir, g.stream(), out, unverifiable);
        }
        i += 1;
    }
}

fn collect_included_rel_paths_in_file(
    rel_file: &str,
    file: &syn::File,
    out: &mut Vec<String>,
    unverifiable: &mut bool,
) {
    let rel_dir = Path::new(rel_file)
        .parent()
        .map(|p| normalize_rel(&p.to_string_lossy()))
        .unwrap_or_default();
    scan_tokens_for_include_macros(&rel_dir, file.to_token_stream(), out, unverifiable);
}

fn collect_included_rel_paths_in_expr(
    rel_file: &str,
    expr: &syn::Expr,
    out: &mut Vec<String>,
    unverifiable: &mut bool,
) {
    let rel_dir = Path::new(rel_file)
        .parent()
        .map(|p| normalize_rel(&p.to_string_lossy()))
        .unwrap_or_default();
    scan_tokens_for_include_macros(&rel_dir, expr.to_token_stream(), out, unverifiable);
}

fn mod_segments_for_rel_with_overrides(
    rel_key: &str,
    lib_root: &str,
    overrides: &BTreeMap<String, Vec<String>>,
) -> Vec<String> {
    let (file_part, inline_part) = match rel_key.split_once("::") {
        Some((f, rest)) => (f, Some(rest)),
        None => (rel_key, None),
    };
    let norm = normalize_rel(file_part);
    let root_norm = normalize_rel(lib_root);
    let mut segs: Vec<String> = if let Some(mapped) = overrides.get(&norm) {
        mapped.clone()
    } else if norm == root_norm {
        Vec::new()
    } else {
        let dir_prefix = Path::new(&root_norm)
            .parent()
            .map(|p| normalize_rel(&p.to_string_lossy()))
            .filter(|s| !s.is_empty())
            .map(|s| format!("{s}/"))
            .unwrap_or_default();
        let stripped = norm
            .strip_prefix(&dir_prefix)
            .unwrap_or(&norm)
            .strip_suffix(".rs")
            .unwrap_or(&norm);
        let trimmed = stripped.strip_suffix("/mod").unwrap_or(stripped);
        trimmed
            .split('/')
            .filter(|s| !s.is_empty())
            .map(str::to_owned)
            .collect()
    };
    if let Some(rest) = inline_part {
        for seg in rest.split("::").filter(|s| !s.is_empty()) {
            segs.push(seg.to_owned());
        }
    }
    segs
}

struct TypeAliasDef {
    params: Vec<(String, Option<Type>)>,
    ty: Type,
}

struct ExpandedResult {
    ok_parts: Vec<(String, Type)>,
    err_part: Option<(String, Type)>,
}

struct CrateIndex {
    lib_root: String,
    file_mod_overrides: BTreeMap<String, Vec<String>>,
    mod_keys: BTreeMap<Vec<String>, String>,
    exact_uses: BTreeMap<String, BTreeMap<String, Vec<String>>>,
    glob_uses: BTreeMap<String, Vec<Vec<String>>>,
    type_field_refs: BTreeMap<TypeKey, TypeFieldRefs>,
    non_fn_items: BTreeSet<TypeKey>,
    type_aliases: BTreeMap<TypeKey, TypeAliasDef>,
    enum_variants: BTreeMap<TypeKey, BTreeSet<String>>,
    enabled_features: BTreeSet<String>,
}

fn rel_for_mod_segments(
    mod_segs: &[String],
    mod_keys: &BTreeMap<Vec<String>, String>,
) -> Option<String> {
    mod_keys.get(mod_segs).cloned()
}

fn collect_file_use_map(
    tree: &UseTree,
    prefix: &mut Vec<String>,
    out_exact: &mut BTreeMap<String, Vec<String>>,
    out_globs: &mut Vec<Vec<String>>,
) {
    match tree {
        UseTree::Path(p) => {
            prefix.push(p.ident.to_string());
            collect_file_use_map(&p.tree, prefix, out_exact, out_globs);
            prefix.pop();
        }
        UseTree::Group(g) => {
            for item in &g.items {
                collect_file_use_map(item, prefix, out_exact, out_globs);
            }
        }
        UseTree::Name(n) => {
            let name = n.ident.to_string();
            let mut full = prefix.clone();
            if name != "self" {
                full.push(name.clone());
                out_exact.insert(name, full);
            } else if let Some(last) = prefix.last() {
                out_exact.insert(last.clone(), full);
            }
        }
        UseTree::Rename(r) => {
            let orig = r.ident.to_string();
            let alias = r.rename.to_string();
            let mut full = prefix.clone();
            if orig != "self" {
                full.push(orig);
            }
            out_exact.insert(alias, full);
        }
        UseTree::Glob(_) => {
            out_globs.push(prefix.clone());
        }
    }
}

fn resolve_module_prefix(cur_mod: &[String], path_segs: &[String]) -> Option<Vec<String>> {
    if path_segs.is_empty() {
        return Some(cur_mod.to_vec());
    }
    match path_segs[0].as_str() {
        "crate" => Some(path_segs[1..].to_vec()),
        "self" => {
            let mut out = cur_mod.to_vec();
            out.extend_from_slice(&path_segs[1..]);
            Some(out)
        }
        "super" => {
            let mut out = cur_mod.to_vec();
            let mut idx = 0usize;
            while idx < path_segs.len() && path_segs[idx] == "super" {
                out.pop()?;
                idx += 1;
            }
            out.extend_from_slice(&path_segs[idx..]);
            Some(out)
        }
        _ => None,
    }
}

fn resolve_rel_for_mod_path(
    cur_mod: &[String],
    path_segs: &[String],
    mod_keys: &BTreeMap<Vec<String>, String>,
) -> Option<String> {
    if let Some(mod_segs) = resolve_module_prefix(cur_mod, path_segs) {
        return rel_for_mod_segments(&mod_segs, mod_keys);
    }
    if !path_segs.is_empty() && !matches!(path_segs[0].as_str(), "crate" | "self" | "super") {
        let mut child_mod = cur_mod.to_vec();
        child_mod.extend_from_slice(path_segs);
        return rel_for_mod_segments(&child_mod, mod_keys);
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn index_module_items(
    mod_key: &str,
    mod_segs: &[String],
    items: &[Item],
    enabled_features: &BTreeSet<String>,
    mod_keys: &mut BTreeMap<Vec<String>, String>,
    exact_uses: &mut BTreeMap<String, BTreeMap<String, Vec<String>>>,
    glob_uses: &mut BTreeMap<String, Vec<Vec<String>>>,
    non_fn_items: &mut BTreeSet<TypeKey>,
    type_aliases: &mut BTreeMap<TypeKey, TypeAliasDef>,
    enum_variants: &mut BTreeMap<TypeKey, BTreeSet<String>>,
) {
    mod_keys.insert(mod_segs.to_vec(), mod_key.to_owned());
    let mut ex = BTreeMap::new();
    let mut gl = Vec::new();
    for item in items {
        match item {
            Item::Use(u)
                if !is_cfg_test_attrs(&u.attrs)
                    && eval_cfg_attrs_for_host(&u.attrs, enabled_features) =>
            {
                let mut prefix = Vec::new();
                collect_file_use_map(&u.tree, &mut prefix, &mut ex, &mut gl);
            }
            Item::Struct(s)
                if !is_cfg_test_attrs(&s.attrs)
                    && eval_cfg_attrs_for_host(&s.attrs, enabled_features) =>
            {
                non_fn_items.insert((mod_key.to_owned(), s.ident.to_string()));
            }
            Item::Enum(e)
                if !is_cfg_test_attrs(&e.attrs)
                    && eval_cfg_attrs_for_host(&e.attrs, enabled_features) =>
            {
                let key = (mod_key.to_owned(), e.ident.to_string());
                non_fn_items.insert(key.clone());
                let vars = enum_variants.entry(key).or_default();
                for v in &e.variants {
                    if eval_cfg_attrs_for_host(&v.attrs, enabled_features) {
                        vars.insert(v.ident.to_string());
                    }
                }
            }
            Item::Trait(tr)
                if !is_cfg_test_attrs(&tr.attrs)
                    && eval_cfg_attrs_for_host(&tr.attrs, enabled_features) =>
            {
                non_fn_items.insert((mod_key.to_owned(), tr.ident.to_string()));
            }
            Item::Type(t)
                if !is_cfg_test_attrs(&t.attrs)
                    && eval_cfg_attrs_for_host(&t.attrs, enabled_features) =>
            {
                let key = (mod_key.to_owned(), t.ident.to_string());
                let params: Vec<(String, Option<Type>)> = t
                    .generics
                    .params
                    .iter()
                    .filter_map(|gp| match gp {
                        syn::GenericParam::Type(tp) => {
                            Some((tp.ident.to_string(), tp.default.clone()))
                        }
                        _ => None,
                    })
                    .collect();
                non_fn_items.insert(key.clone());
                type_aliases.insert(
                    key,
                    TypeAliasDef {
                        params,
                        ty: (*t.ty).clone(),
                    },
                );
            }
            Item::Mod(m)
                if !is_cfg_test_attrs(&m.attrs)
                    && eval_cfg_attrs_for_host(&m.attrs, enabled_features) =>
            {
                if let Some((_, sub_items)) = &m.content {
                    let child_key = format!("{mod_key}::{}", m.ident);
                    let mut child_segs = mod_segs.to_vec();
                    child_segs.push(m.ident.to_string());
                    index_module_items(
                        &child_key,
                        &child_segs,
                        sub_items,
                        enabled_features,
                        mod_keys,
                        exact_uses,
                        glob_uses,
                        non_fn_items,
                        type_aliases,
                        enum_variants,
                    );
                }
            }
            _ => {}
        }
    }
    exact_uses.insert(mod_key.to_owned(), ex);
    glob_uses.insert(mod_key.to_owned(), gl);
}

fn build_crate_index(
    parsed_files: &BTreeMap<String, syn::File>,
    type_field_refs: &BTreeMap<TypeKey, TypeFieldRefs>,
    lib_root: &str,
    file_mod_overrides: &BTreeMap<String, Vec<String>>,
    enabled_features: &BTreeSet<String>,
) -> CrateIndex {
    let mut mod_keys: BTreeMap<Vec<String>, String> = BTreeMap::new();
    let mut exact_uses: BTreeMap<String, BTreeMap<String, Vec<String>>> = BTreeMap::new();
    let mut glob_uses: BTreeMap<String, Vec<Vec<String>>> = BTreeMap::new();
    let mut non_fn_items: BTreeSet<TypeKey> = BTreeSet::new();
    let mut type_aliases: BTreeMap<TypeKey, TypeAliasDef> = BTreeMap::new();
    let mut enum_variants: BTreeMap<TypeKey, BTreeSet<String>> = BTreeMap::new();

    for (rel, file) in parsed_files {
        if !is_library_rs_file_with_root(rel, lib_root) {
            continue;
        }
        let segs = mod_segments_for_rel_with_overrides(rel, lib_root, file_mod_overrides);
        index_module_items(
            rel,
            &segs,
            &file.items,
            enabled_features,
            &mut mod_keys,
            &mut exact_uses,
            &mut glob_uses,
            &mut non_fn_items,
            &mut type_aliases,
            &mut enum_variants,
        );
    }

    CrateIndex {
        lib_root: lib_root.to_owned(),
        file_mod_overrides: file_mod_overrides.clone(),
        mod_keys,
        exact_uses,
        glob_uses,
        type_field_refs: type_field_refs.clone(),
        non_fn_items,
        type_aliases,
        enum_variants,
        enabled_features: enabled_features.clone(),
    }
}

impl CrateIndex {
    fn resolve_item_key_depth(
        &self,
        cur_rel: &str,
        raw_segs: &[String],
        allowed: &BTreeSet<TypeKey>,
        depth: usize,
    ) -> Option<TypeKey> {
        if depth > 4 || raw_segs.is_empty() {
            return None;
        }
        let item_ident = raw_segs.last()?;
        let cur_mod =
            mod_segments_for_rel_with_overrides(cur_rel, &self.lib_root, &self.file_mod_overrides);

        let check_in_file = |target_rel: String, ident: &str| -> Option<TypeKey> {
            let key = (target_rel.clone(), ident.to_owned());
            if allowed.contains(&key) {
                return Some(key);
            }
            if let Some(reexport) = self.exact_uses.get(&target_rel).and_then(|m| m.get(ident)) {
                return self.resolve_item_key_depth(&target_rel, reexport, allowed, depth + 1);
            }
            None
        };

        if raw_segs.len() >= 2 {
            let prefix = &raw_segs[..raw_segs.len() - 1];
            if let Some(mod_segs) = resolve_module_prefix(&cur_mod, prefix) {
                if let Some(target_rel) = rel_for_mod_segments(&mod_segs, &self.mod_keys) {
                    return check_in_file(target_rel, item_ident);
                }
            }
            if let Some(first_import) = self.exact_uses.get(cur_rel).and_then(|m| m.get(&prefix[0]))
            {
                let mut expanded = first_import.clone();
                expanded.extend_from_slice(&prefix[1..]);
                if let Some(target_rel) =
                    resolve_rel_for_mod_path(&cur_mod, &expanded, &self.mod_keys)
                {
                    return check_in_file(target_rel, item_ident);
                }
                return None;
            }
            if let Some(target_rel) = resolve_rel_for_mod_path(&cur_mod, prefix, &self.mod_keys) {
                return check_in_file(target_rel, item_ident);
            }
            return None;
        }

        let local_key = (cur_rel.to_owned(), item_ident.clone());
        if allowed.contains(&local_key) {
            return Some(local_key);
        }

        // If the identifier is explicitly imported in this file, resolve ONLY that import
        // (never fall through to glob uses or unrelated modules for external types like serde_json::Value).
        if let Some(import_path) = self.exact_uses.get(cur_rel).and_then(|m| m.get(item_ident)) {
            if import_path.len() >= 2 {
                let target_ident = import_path.last().unwrap();
                if let Some(target_rel) = resolve_rel_for_mod_path(
                    &cur_mod,
                    &import_path[..import_path.len() - 1],
                    &self.mod_keys,
                ) {
                    return check_in_file(target_rel, target_ident);
                }
            }
            return None;
        }

        if let Some(globs) = self.glob_uses.get(cur_rel) {
            for g_prefix in globs {
                if let Some(target_rel) =
                    resolve_rel_for_mod_path(&cur_mod, g_prefix, &self.mod_keys)
                {
                    if let Some(found) = check_in_file(target_rel, item_ident) {
                        return Some(found);
                    }
                }
            }
        }

        None
    }

    fn resolve_non_fn_key(&self, cur_rel: &str, raw_segs: &[String]) -> Option<TypeKey> {
        self.resolve_item_key_depth(cur_rel, raw_segs, &self.non_fn_items, 0)
    }

    fn resolve_boundary_types(
        &self,
        cur_rel: &str,
        raw_segs: &[String],
        out: &mut Vec<TypeKey>,
        depth: usize,
    ) {
        if depth > 4 {
            return;
        }
        let Some(key) = self.resolve_non_fn_key(cur_rel, raw_segs) else {
            return;
        };
        if self.type_field_refs.contains_key(&key) {
            out.push(key);
            return;
        }
        if let Some(alias_def) = self.type_aliases.get(&key) {
            let mut inner_paths = Vec::new();
            collect_type_paths(&alias_def.ty, &mut inner_paths);
            for inner in inner_paths {
                self.resolve_boundary_types(&key.0, &inner, out, depth + 1);
            }
        }
    }

    fn resolve_canonical_error_type(
        &self,
        cur_rel: &str,
        ty: &Type,
        depth: usize,
    ) -> Option<TypeKey> {
        if depth > 4 {
            return None;
        }
        let Type::Path(tp) = ty else {
            return None;
        };
        if tp.qself.is_some() {
            return None;
        }
        let segs: Vec<String> = tp
            .path
            .segments
            .iter()
            .map(|s| s.ident.to_string())
            .collect();
        let key = self.resolve_non_fn_key(cur_rel, &segs)?;
        if let Some(alias_def) = self.type_aliases.get(&key) {
            return self.resolve_canonical_error_type(&key.0, &alias_def.ty, depth + 1);
        }
        Some(key)
    }

    fn expand_result_type_with_bindings(
        &self,
        cur_rel: &str,
        ty: &Type,
        param_bindings: &BTreeMap<String, (String, Type)>,
        depth: usize,
    ) -> Option<ExpandedResult> {
        if depth > 6 {
            return None;
        }
        let Type::Path(tp) = ty else {
            return None;
        };
        if tp.qself.is_some() {
            return None;
        }
        let segs: Vec<String> = tp
            .path
            .segments
            .iter()
            .map(|s| s.ident.to_string())
            .collect();
        let last = tp.path.segments.last()?;
        let type_args: Vec<&Type> = match &last.arguments {
            PathArguments::AngleBracketed(args) => args
                .args
                .iter()
                .filter_map(|arg| match arg {
                    GenericArgument::Type(t) => Some(t),
                    _ => None,
                })
                .collect(),
            _ => Vec::new(),
        };

        // Resolve a bare generic type parameter in `param_bindings` if present.
        if segs.len() == 1 && type_args.is_empty() {
            if let Some((bound_rel, bound_ty)) = param_bindings.get(&segs[0]) {
                return self.expand_result_type_with_bindings(
                    bound_rel,
                    bound_ty,
                    &BTreeMap::new(),
                    depth + 1,
                );
            }
        }

        let resolve_arg_with_origin = |arg: &Type| -> (String, Type) {
            if let Type::Path(atp) = arg {
                if atp.qself.is_none() && atp.path.segments.len() == 1 {
                    let s = &atp.path.segments[0];
                    if matches!(s.arguments, PathArguments::None) {
                        if let Some(bound) = param_bindings.get(&s.ident.to_string()) {
                            return bound.clone();
                        }
                    }
                }
            }
            (cur_rel.to_owned(), arg.clone())
        };

        let collect_ok_parts = |ok_ty: &Type| -> Vec<(String, Type)> {
            let mut parts = Vec::new();
            let mut raw = Vec::new();
            collect_type_paths(ok_ty, &mut raw);
            let mut referenced_params = BTreeSet::new();
            for p in &raw {
                if p.len() == 1 && param_bindings.contains_key(&p[0]) {
                    referenced_params.insert(p[0].clone());
                }
            }
            for pname in referenced_params {
                if let Some(bound) = param_bindings.get(&pname) {
                    parts.push(bound.clone());
                }
            }
            // Only keep `ok_ty` under `cur_rel` if it is not itself just a single bound param.
            let is_bare_param = matches!(ok_ty, Type::Path(otp) if otp.qself.is_none()
                && otp.path.segments.len() == 1
                && matches!(otp.path.segments[0].arguments, PathArguments::None)
                && param_bindings.contains_key(&otp.path.segments[0].ident.to_string()));
            if !is_bare_param {
                parts.push((cur_rel.to_owned(), ok_ty.clone()));
            }
            parts
        };

        // First check if this path refers to a local type alias (handles 0-arg, 1-arg, 2-arg,
        // and chained Result aliases before checking std::result::Result).
        if let Some(alias_key) = self.resolve_non_fn_key(cur_rel, &segs) {
            if let Some(alias_def) = self.type_aliases.get(&alias_key) {
                let mut next_bindings = BTreeMap::new();
                for (idx, (pname, default_ty)) in alias_def.params.iter().enumerate() {
                    if let Some(arg_ty) = type_args.get(idx) {
                        next_bindings.insert(pname.clone(), resolve_arg_with_origin(arg_ty));
                    } else if let Some(def_ty) = default_ty {
                        next_bindings.insert(pname.clone(), (alias_key.0.clone(), def_ty.clone()));
                    }
                }
                return self.expand_result_type_with_bindings(
                    &alias_key.0,
                    &alias_def.ty,
                    &next_bindings,
                    depth + 1,
                );
            }
        }

        if self.resolves_to_external_result(cur_rel, &segs, 0) {
            if type_args.len() == 2 {
                let ok_parts = collect_ok_parts(type_args[0]);
                let err_part = Some(resolve_arg_with_origin(type_args[1]));
                return Some(ExpandedResult { ok_parts, err_part });
            }
            if type_args.len() == 1 {
                let ok_parts = collect_ok_parts(type_args[0]);
                return Some(ExpandedResult {
                    ok_parts,
                    err_part: None,
                });
            }
        }
        None
    }

    fn resolves_to_external_result(
        &self,
        cur_rel: &str,
        raw_segs: &[String],
        depth: usize,
    ) -> bool {
        if depth > 4 || raw_segs.is_empty() {
            return false;
        }
        let item_ident = &raw_segs[raw_segs.len() - 1];
        let cur_mod =
            mod_segments_for_rel_with_overrides(cur_rel, &self.lib_root, &self.file_mod_overrides);

        let check_local_file = |target_rel: String, ident: &str| -> bool {
            let key = (target_rel.clone(), ident.to_owned());
            if self.non_fn_items.contains(&key) {
                return false;
            }
            if let Some(reexport) = self.exact_uses.get(&target_rel).and_then(|m| m.get(ident)) {
                return self.resolves_to_external_result(&target_rel, reexport, depth + 1);
            }
            false
        };

        if raw_segs.len() >= 2 {
            let prefix = &raw_segs[..raw_segs.len() - 1];
            if let Some(mod_segs) = resolve_module_prefix(&cur_mod, prefix) {
                if let Some(target_rel) = rel_for_mod_segments(&mod_segs, &self.mod_keys) {
                    return check_local_file(target_rel, item_ident);
                }
            }
            if let Some(first_import) = self.exact_uses.get(cur_rel).and_then(|m| m.get(&prefix[0]))
            {
                let mut expanded = first_import.clone();
                expanded.extend_from_slice(&prefix[1..]);
                if let Some(target_rel) =
                    resolve_rel_for_mod_path(&cur_mod, &expanded, &self.mod_keys)
                {
                    return check_local_file(target_rel, item_ident);
                }
            }
            if let Some(target_rel) = resolve_rel_for_mod_path(&cur_mod, prefix, &self.mod_keys) {
                return check_local_file(target_rel, item_ident);
            }
            return item_ident == "Result";
        }

        if self
            .non_fn_items
            .contains(&(cur_rel.to_owned(), item_ident.clone()))
        {
            return false;
        }
        if let Some(import_path) = self.exact_uses.get(cur_rel).and_then(|m| m.get(item_ident)) {
            if import_path == raw_segs {
                return false;
            }
            return self.resolves_to_external_result(cur_rel, import_path, depth + 1);
        }
        if item_ident == "Result" {
            return true;
        }
        if let Some(globs) = self.glob_uses.get(cur_rel) {
            for g_prefix in globs {
                if let Some(target_rel) =
                    resolve_rel_for_mod_path(&cur_mod, g_prefix, &self.mod_keys)
                {
                    if check_local_file(target_rel, item_ident) {
                        return true;
                    }
                }
            }
        }
        false
    }

    fn expand_result_type(&self, cur_rel: &str, ty: &Type) -> Option<ExpandedResult> {
        self.expand_result_type_with_bindings(cur_rel, ty, &BTreeMap::new(), 0)
    }

    fn resolve_result_return_err(&self, cur_rel: &str, ty: &Type) -> Option<Option<TypeKey>> {
        let expanded = self.expand_result_type(cur_rel, ty)?;
        let err_key = expanded
            .err_part
            .and_then(|(err_rel, err_ty)| self.resolve_canonical_error_type(&err_rel, &err_ty, 0));
        Some(err_key)
    }
}

fn use_tree_has_unrewritten_reexport(
    tree: &UseTree,
    prefix: &mut Vec<String>,
    cur_rel: &str,
    crate_index: &CrateIndex,
) -> bool {
    match tree {
        UseTree::Path(p) => {
            prefix.push(p.ident.to_string());
            let bad = use_tree_has_unrewritten_reexport(&p.tree, prefix, cur_rel, crate_index);
            prefix.pop();
            bad
        }
        UseTree::Group(g) => g
            .items
            .iter()
            .any(|item| use_tree_has_unrewritten_reexport(item, prefix, cur_rel, crate_index)),
        UseTree::Glob(_) => true,
        UseTree::Name(n) => {
            let name = n.ident.to_string();
            let mut full = prefix.clone();
            if name != "self" {
                full.push(name);
            }
            crate_index.resolve_non_fn_key(cur_rel, &full).is_none()
        }
        UseTree::Rename(r) => {
            let orig = r.ident.to_string();
            let mut full = prefix.clone();
            if orig != "self" {
                full.push(orig);
            }
            crate_index.resolve_non_fn_key(cur_rel, &full).is_none()
        }
    }
}

fn expand_reachable_boundary_types(
    seeds: Vec<TypeKey>,
    crate_index: &CrateIndex,
    manual_impls: &BTreeSet<TypeKey>,
    for_ser: bool,
) -> BTreeSet<TypeKey> {
    let mut reachable = BTreeSet::new();
    let mut queue: VecDeque<TypeKey> = VecDeque::new();
    for s in seeds {
        if reachable.insert(s.clone()) {
            queue.push_back(s);
        }
    }
    while let Some(key) = queue.pop_front() {
        // A type with a manual Serialize/Deserialize impl controls its own field handling;
        // do not traverse into its fields (which may hold non-serializable private handles).
        if manual_impls.contains(&key) {
            continue;
        }
        if let Some(field_refs) = crate_index.type_field_refs.get(&key) {
            let refs = if for_ser {
                &field_refs.ser
            } else {
                &field_refs.de
            };
            let mut targets = Vec::new();
            for p in refs {
                crate_index.resolve_boundary_types(&key.0, p, &mut targets, 0);
            }
            for target in targets {
                if reachable.insert(target.clone()) {
                    queue.push_back(target);
                }
            }
        }
    }
    reachable
}

fn collect_boundary_types(
    parsed_files: &BTreeMap<String, syn::File>,
    effective_modules: &BTreeMap<String, DoorModule>,
    crate_index: &CrateIndex,
    manual_ser: &BTreeSet<TypeKey>,
    manual_de: &BTreeSet<TypeKey>,
    single_file_export: Option<&str>,
    enabled_features: &BTreeSet<String>,
) -> BoundarySerdeReqs {
    let mut ser_seeds: Vec<TypeKey> = Vec::new();
    let mut de_seeds: Vec<TypeKey> = Vec::new();
    for (rel, file) in parsed_files {
        let file_mods: Vec<&DoorModule> = effective_modules
            .values()
            .filter(|m| normalize_rel(&m.file) == rel.as_str())
            .collect();
        if file_mods.is_empty() {
            continue;
        }
        let mut ser_raw_paths = Vec::new();
        let mut de_raw_paths = Vec::new();
        let is_swapped_fn = |f: &ItemFn, op: &str| -> bool {
            file_mods.iter().any(|m| {
                let Some(swap) = &m.swap else {
                    return false;
                };
                if !m.operations.is_empty() {
                    m.operations.contains_key(op)
                } else if swap.kind == "database" {
                    matches!(op, "query" | "execute" | "local_query")
                } else {
                    !matches!(f.vis, syn::Visibility::Inherited) && is_auto_callable_sig(&f.sig)
                }
            })
        };
        let has_unconditional_pub_dispatch = single_file_export.is_none()
            && file.items.iter().any(|item| match item {
                Item::Fn(f) => {
                    !is_cfg_test_attrs(&f.attrs)
                        && is_unconditional_active_cfg(&f.attrs, enabled_features)
                        && matches!(f.vis, syn::Visibility::Public(_))
                        && f.sig.ident == "dispatch"
                        && !is_swapped_fn(f, "dispatch")
                }
                _ => false,
            });
        let has_any_pub_dispatch = single_file_export.is_none()
            && file.items.iter().any(|item| match item {
                Item::Fn(f) => {
                    !is_cfg_test_attrs(&f.attrs)
                        && eval_cfg_attrs_for_host(&f.attrs, enabled_features)
                        && matches!(f.vis, syn::Visibility::Public(_))
                        && f.sig.ident == "dispatch"
                        && !is_swapped_fn(f, "dispatch")
                }
                _ => false,
            });
        let defined_ops: BTreeSet<String> = file
            .items
            .iter()
            .filter_map(|item| match item {
                Item::Fn(f)
                    if !is_cfg_test_attrs(&f.attrs)
                        && is_unconditional_active_cfg(&f.attrs, enabled_features)
                        && !is_swapped_fn(f, &ident_json_key(&f.sig.ident)) =>
                {
                    Some(ident_json_key(&f.sig.ident))
                }
                _ => None,
            })
            .collect();
        for item in &file.items {
            if let Item::Fn(f) = item {
                if is_cfg_test_attrs(&f.attrs)
                    || !eval_cfg_attrs_for_host(&f.attrs, enabled_features)
                {
                    continue;
                }
                let op = ident_json_key(&f.sig.ident);
                let is_pub = matches!(f.vis, syn::Visibility::Public(_));
                let swapped = is_swapped_fn(f, &op);
                let active = if swapped {
                    true
                } else {
                    file_mods.iter().any(|m| {
                        if m.swap.is_some() {
                            return false;
                        }
                        if has_unconditional_pub_dispatch {
                            return op == "dispatch" && is_pub;
                        }
                        if has_any_pub_dispatch && op == "dispatch" && is_pub {
                            return true;
                        }
                        if m.operations.contains_key(&op) {
                            return true;
                        }
                        op == "execute"
                            && is_pub
                            && m.operations.keys().any(|k| !defined_ops.contains(k))
                    })
                };
                if !active {
                    continue;
                }
                for arg in &f.sig.inputs {
                    if let FnArg::Typed(pt) = arg {
                        if swapped {
                            collect_type_paths(&pt.ty, &mut ser_raw_paths);
                        } else {
                            collect_type_paths(&pt.ty, &mut de_raw_paths);
                        }
                    }
                }
                if let ReturnType::Type(_, ret_ty) = &f.sig.output {
                    if let Some(expanded) = crate_index.expand_result_type(rel, ret_ty) {
                        for (ok_rel, ok_ty) in expanded.ok_parts {
                            let mut ok_paths = Vec::new();
                            collect_type_paths(&ok_ty, &mut ok_paths);
                            for p in ok_paths {
                                if swapped {
                                    crate_index.resolve_boundary_types(
                                        &ok_rel,
                                        &p,
                                        &mut de_seeds,
                                        0,
                                    );
                                } else {
                                    crate_index.resolve_boundary_types(
                                        &ok_rel,
                                        &p,
                                        &mut ser_seeds,
                                        0,
                                    );
                                }
                            }
                        }
                    } else if swapped {
                        collect_type_paths(ret_ty, &mut de_raw_paths);
                    } else {
                        collect_type_paths(ret_ty, &mut ser_raw_paths);
                    }
                }
            }
        }
        for p in ser_raw_paths {
            crate_index.resolve_boundary_types(rel, &p, &mut ser_seeds, 0);
        }
        for p in de_raw_paths {
            crate_index.resolve_boundary_types(rel, &p, &mut de_seeds, 0);
        }
    }

    BoundarySerdeReqs {
        need_ser: expand_reachable_boundary_types(ser_seeds, crate_index, manual_ser, true),
        need_de: expand_reachable_boundary_types(de_seeds, crate_index, manual_de, false),
    }
}

fn collect_type_paths(ty: &Type, out: &mut Vec<Vec<String>>) {
    match ty {
        Type::Path(tp) => {
            let segs: Vec<String> = tp
                .path
                .segments
                .iter()
                .map(|s| s.ident.to_string())
                .collect();
            if !segs.is_empty() {
                out.push(segs);
            }
            for seg in &tp.path.segments {
                if let PathArguments::AngleBracketed(args) = &seg.arguments {
                    for arg in &args.args {
                        if let GenericArgument::Type(inner) = arg {
                            collect_type_paths(inner, out);
                        }
                    }
                }
            }
        }
        Type::Reference(r) => collect_type_paths(&r.elem, out),
        Type::Slice(s) => collect_type_paths(&s.elem, out),
        Type::Array(a) => collect_type_paths(&a.elem, out),
        Type::Tuple(t) => {
            for elem in &t.elems {
                collect_type_paths(elem, out);
            }
        }
        Type::Paren(p) => collect_type_paths(&p.elem, out),
        Type::Group(g) => collect_type_paths(&g.elem, out),
        _ => {}
    }
}

/// Safely writes `bytes` to `canon_out/rel` without EVER following a symlink along any
/// intermediate directory or at the leaf file itself.
fn write_safe_rel_if_changed(canon_out: &Path, rel: &str, bytes: &[u8]) -> io::Result<bool> {
    if !is_safe_rel_path(rel) {
        return Err(error("permission"));
    }
    let comps: Vec<&str> = rel.split('/').filter(|s| !s.is_empty()).collect();
    if comps.is_empty() {
        return Err(error("permission"));
    }
    let mut cur = canon_out.to_path_buf();
    for parent in &comps[..comps.len() - 1] {
        cur.push(parent);
        match fs::symlink_metadata(&cur) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    return Err(error("permission"));
                }
                if !meta.is_dir() {
                    return Err(error("permission"));
                }
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                fs::create_dir(&cur)?;
            }
            Err(e) => return Err(e),
        }
    }
    cur.push(comps[comps.len() - 1]);
    if let Ok(meta) = fs::symlink_metadata(&cur) {
        if meta.file_type().is_symlink() || !meta.is_file() {
            return Err(error("permission"));
        }
        if let Ok(existing) = fs::read(&cur) {
            if existing == bytes {
                return Ok(false);
            }
        }
    }
    // Write to a fresh temp file in the validated parent directory and rename atomically
    // so an existing hard-linked file identity outside `out_root` can never be modified.
    static TMP_SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let parent_dir = cur.parent().ok_or_else(|| error("permission"))?;
    let seq = TMP_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let tmp_path = parent_dir.join(format!(".pdd-tmp-{}-{seq}", std::process::id()));
    let mut tmp_file = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&tmp_path)?;
    {
        use std::io::Write as _;
        if let Err(err) = tmp_file.write_all(bytes) {
            drop(tmp_file);
            let _ = fs::remove_file(&tmp_path);
            return Err(err);
        }
    }
    drop(tmp_file);
    if let Err(err) = fs::rename(&tmp_path, &cur) {
        let _ = fs::remove_file(&tmp_path);
        return Err(err);
    }
    Ok(true)
}

/// Removes stale files from `out_root` without ever following symlinks, rejecting symlinked
/// Cargo-managed entries (`target`, `Cargo.lock`, marker) and propagating cleanup failures.
fn prune_stale_files(
    out_root: &Path,
    rel_dir: &Path,
    keep: &BTreeSet<String>,
    pinned_mode: bool,
) -> io::Result<()> {
    let dir = out_root.join(rel_dir);
    let entries = match fs::read_dir(&dir) {
        Ok(e) => e,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(e),
    };
    for entry in entries {
        let entry = entry?;
        let name = entry.file_name();
        let name_str = name.to_string_lossy();
        let path = entry.path();
        let meta = fs::symlink_metadata(&path)?;
        if rel_dir.as_os_str().is_empty() {
            if name_str.as_ref() == "target" {
                if meta.file_type().is_symlink() || !meta.is_dir() {
                    return Err(error("permission"));
                }
                let canon_target = fs::canonicalize(&path).map_err(|_| error("permission"))?;
                reject_escaping_symlinks_under(&path, &canon_target, 0)?;
                continue;
            }
            if name_str.as_ref() == MANAGED_MARKER_FILE {
                if meta.file_type().is_symlink() || !meta.is_file() {
                    return Err(error("permission"));
                }
                continue;
            }
            if name_str.as_ref() == "Cargo.lock" {
                if meta.file_type().is_symlink() || !meta.is_file() {
                    return Err(error("permission"));
                }
                // Remove any stale output Cargo.lock when the source crate has none.
                let _ = pinned_mode;
                if !keep.contains("Cargo.lock") {
                    fs::remove_file(&path)?;
                }
                continue;
            }
        }
        let rel_path = rel_dir.join(&name);
        if meta.file_type().is_symlink() {
            fs::remove_file(&path)?;
        } else if meta.is_dir() {
            if dir_contains_managed_marker(&path) {
                return Err(error("permission"));
            }
            prune_stale_files(out_root, &rel_path, keep, pinned_mode)?;
            if fs::read_dir(&path)?.next().is_none() {
                fs::remove_dir(&path)?;
            }
        } else {
            let rel_str = normalize_rel(&rel_path.to_string_lossy());
            if !keep.contains(&rel_str) {
                fs::remove_file(&path)?;
            }
        }
    }
    Ok(())
}

fn find_enclosing_workspace_checked(
    canon_project: &Path,
    fail_closed: bool,
) -> io::Result<Option<(PathBuf, toml::Value)>> {
    let mut cur = canon_project.parent();
    while let Some(dir) = cur {
        let candidate = dir.join("Cargo.toml");
        match fs::symlink_metadata(&candidate) {
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(_) => {
                if fail_closed {
                    return Err(error("rust-door-unsupported-workspace"));
                }
            }
            Ok(_) => {
                let text = match fs::read_to_string(&candidate) {
                    Ok(t) => t,
                    Err(_) if fail_closed => {
                        return Err(error("rust-door-unsupported-workspace"));
                    }
                    Err(_) => {
                        cur = dir.parent();
                        continue;
                    }
                };
                let val = match toml::from_str::<toml::Value>(&text) {
                    Ok(v) => v,
                    Err(_) if fail_closed => {
                        return Err(error("rust-door-unsupported-workspace"));
                    }
                    Err(_) => {
                        cur = dir.parent();
                        continue;
                    }
                };
                if val
                    .get("workspace")
                    .and_then(toml::Value::as_table)
                    .is_some()
                {
                    return Ok(Some((dir.to_path_buf(), val)));
                }
            }
        }
        cur = dir.parent();
    }
    Ok(None)
}

fn find_enclosing_workspace(canon_project: &Path) -> Option<(PathBuf, toml::Value)> {
    find_enclosing_workspace_checked(canon_project, false)
        .ok()
        .flatten()
}

fn validate_manifest_source_paths(
    table: &mut toml::map::Map<String, toml::Value>,
    crate_rel_prefix: &str,
    pinned_rel_set: &BTreeSet<String>,
    is_pinned: bool,
    strip_non_lib_targets: bool,
) -> io::Result<()> {
    let check_rel_path = |raw: &str| -> io::Result<String> {
        let trimmed = raw.trim();
        let cleaned = trimmed
            .replace('\\', "/")
            .trim_start_matches("./")
            .to_owned();
        let p = Path::new(trimmed);
        if trimmed.is_empty()
            || trimmed.contains('\0')
            || p.is_absolute()
            || !is_safe_rel_path(&cleaned)
        {
            return Err(error(if is_pinned {
                "door-hash-mismatch"
            } else {
                "build-failed"
            }));
        }
        let norm = normalize_rel(&cleaned);
        let full_rel = if crate_rel_prefix.is_empty() {
            norm.clone()
        } else {
            format!("{crate_rel_prefix}/{norm}")
        };
        if is_pinned && !pinned_rel_set.contains(&full_rel) {
            return Err(error("door-hash-mismatch"));
        }
        Ok(norm)
    };

    if let Some(pkg_tbl) = table.get_mut("package").and_then(toml::Value::as_table_mut) {
        if let Some(build_val) = pkg_tbl.get("build").and_then(toml::Value::as_str) {
            let norm = check_rel_path(build_val)?;
            pkg_tbl.insert("build".into(), toml::Value::String(norm));
        }
        if strip_non_lib_targets {
            pkg_tbl.remove("default-run");
            pkg_tbl.insert("autobins".into(), toml::Value::Boolean(false));
            pkg_tbl.insert("autotests".into(), toml::Value::Boolean(false));
            pkg_tbl.insert("autobenches".into(), toml::Value::Boolean(false));
            pkg_tbl.insert("autoexamples".into(), toml::Value::Boolean(false));
        }
    }
    if let Some(lib_tbl) = table.get_mut("lib").and_then(toml::Value::as_table_mut) {
        if let Some(lib_path) = lib_tbl.get("path").and_then(toml::Value::as_str) {
            let norm = check_rel_path(lib_path)?;
            lib_tbl.insert("path".into(), toml::Value::String(norm));
        }
    }
    if strip_non_lib_targets {
        for target_kind in ["bin", "test", "bench", "example"] {
            table.remove(target_kind);
        }
    }
    Ok(())
}

fn absolutize_dep_path(
    canon_project: &Path,
    canon_out: &Path,
    mirrored_dep_dirs: &BTreeSet<String>,
    base_dir: &Path,
    dep_tbl: &mut toml::map::Map<String, toml::Value>,
    is_pinned: bool,
) -> io::Result<()> {
    let Some(rel_str) = dep_tbl.get("path").and_then(toml::Value::as_str) else {
        return Ok(());
    };
    let p = Path::new(rel_str);
    let joined = if p.is_absolute() {
        p.to_path_buf()
    } else {
        base_dir.join(p)
    };
    let resolved = fs::canonicalize(&joined)
        .map(strip_windows_verbatim)
        .unwrap_or_else(|_| normalize_lexical_path(&joined));
    // Prefer the verified snapshot mirrored inside `canon_out` for intra-project path deps
    // so Cargo compiles the exact hash-verified bytes rather than live files on disk.
    if let Ok(rel_in_proj) = resolved.strip_prefix(canon_project) {
        let rel_norm = normalize_rel(&rel_in_proj.to_string_lossy());
        if mirrored_dep_dirs.contains(&rel_norm) {
            let snap_path = canon_out.join(&rel_norm);
            if let Some(s) = snap_path.to_str() {
                dep_tbl.insert("path".into(), toml::Value::String(s.to_owned()));
                return Ok(());
            }
        }
    }
    if is_pinned {
        return Err(error("door-hash-mismatch"));
    }
    if let Some(s) = resolved.to_str() {
        dep_tbl.insert("path".into(), toml::Value::String(s.to_owned()));
    }
    Ok(())
}

struct DepRewriteCtx<'a> {
    canon_project: &'a Path,
    canon_out: &'a Path,
    mirrored_dep_dirs: &'a BTreeSet<String>,
    manifest_dir: &'a Path,
    ws_dir: Option<&'a Path>,
    ws_deps: Option<&'a toml::map::Map<String, toml::Value>>,
    is_pinned: bool,
}

fn resolve_dep_table(
    ctx: &DepRewriteCtx<'_>,
    deps: &mut toml::map::Map<String, toml::Value>,
) -> io::Result<()> {
    let keys: Vec<String> = deps.keys().cloned().collect();
    for key in keys {
        let Some(entry) = deps.get_mut(&key) else {
            continue;
        };
        if let Some(tbl) = entry.as_table_mut() {
            if tbl.get("workspace").and_then(toml::Value::as_bool) == Some(true) {
                if let (Some(wdir), Some(wdeps)) = (ctx.ws_dir, ctx.ws_deps) {
                    if let Some(ws_spec) = wdeps.get(&key) {
                        let mut merged = match ws_spec {
                            toml::Value::String(ver) => {
                                let mut m = toml::map::Map::new();
                                m.insert("version".into(), toml::Value::String(ver.clone()));
                                m
                            }
                            toml::Value::Table(wt) => {
                                let mut m = wt.clone();
                                absolutize_dep_path(
                                    ctx.canon_project,
                                    ctx.canon_out,
                                    ctx.mirrored_dep_dirs,
                                    wdir,
                                    &mut m,
                                    ctx.is_pinned,
                                )?;
                                m
                            }
                            _ => toml::map::Map::new(),
                        };
                        if let Some(extra_feats) =
                            tbl.get("features").and_then(toml::Value::as_array)
                        {
                            let mut combined: Vec<toml::Value> = merged
                                .get("features")
                                .and_then(toml::Value::as_array)
                                .cloned()
                                .unwrap_or_default();
                            for f in extra_feats {
                                if !combined.contains(f) {
                                    combined.push(f.clone());
                                }
                            }
                            merged.insert("features".into(), toml::Value::Array(combined));
                        }
                        for (mk, mv) in tbl.iter() {
                            if mk != "workspace" && mk != "features" {
                                merged.insert(mk.clone(), mv.clone());
                            }
                        }
                        *entry = toml::Value::Table(merged);
                        continue;
                    }
                }
            }
            absolutize_dep_path(
                ctx.canon_project,
                ctx.canon_out,
                ctx.mirrored_dep_dirs,
                ctx.manifest_dir,
                tbl,
                ctx.is_pinned,
            )?;
        }
    }
    Ok(())
}

fn rewrite_manifest_dep_tables(
    ctx: &DepRewriteCtx<'_>,
    table: &mut toml::map::Map<String, toml::Value>,
) -> io::Result<()> {
    for dep_section in ["dependencies", "dev-dependencies", "build-dependencies"] {
        if let Some(d_tbl) = table
            .get_mut(dep_section)
            .and_then(toml::Value::as_table_mut)
        {
            resolve_dep_table(ctx, d_tbl)?;
        }
    }
    if let Some(targets) = table.get_mut("target").and_then(toml::Value::as_table_mut) {
        for (_, target_cfg) in targets.iter_mut() {
            if let Some(t_tbl) = target_cfg.as_table_mut() {
                for dep_section in ["dependencies", "dev-dependencies", "build-dependencies"] {
                    if let Some(d_tbl) = t_tbl
                        .get_mut(dep_section)
                        .and_then(toml::Value::as_table_mut)
                    {
                        resolve_dep_table(ctx, d_tbl)?;
                    }
                }
            }
        }
    }
    if let Some(patches) = table.get_mut("patch").and_then(toml::Value::as_table_mut) {
        for (_, source_tbl) in patches.iter_mut() {
            if let Some(d_tbl) = source_tbl.as_table_mut() {
                resolve_dep_table(ctx, d_tbl)?;
            }
        }
    }
    if table.contains_key("replace") {
        if ctx.is_pinned {
            return Err(error("door-hash-mismatch"));
        }
        if let Some(rep_tbl) = table.get_mut("replace").and_then(toml::Value::as_table_mut) {
            resolve_dep_table(ctx, rep_tbl)?;
        }
    }
    Ok(())
}

fn collect_dep_table_paths(
    manifest_dir: &Path,
    d_tbl: &toml::map::Map<String, toml::Value>,
    ws_dir: Option<&Path>,
    ws_deps: Option<&toml::map::Map<String, toml::Value>>,
    out: &mut Vec<PathBuf>,
) {
    for (key, dep) in d_tbl {
        if let Some(tbl) = dep.as_table() {
            if let Some(rel_dep) = tbl.get("path").and_then(toml::Value::as_str) {
                out.push(manifest_dir.join(rel_dep));
            }
            if tbl.get("workspace").and_then(toml::Value::as_bool) == Some(true) {
                if let (Some(wdir), Some(wdeps)) = (ws_dir, ws_deps) {
                    if let Some(rel_dep) = wdeps
                        .get(key)
                        .and_then(toml::Value::as_table)
                        .and_then(|wt| wt.get("path"))
                        .and_then(toml::Value::as_str)
                    {
                        out.push(wdir.join(rel_dep));
                    }
                }
            }
        }
    }
}

fn collect_manifest_path_deps(
    manifest_dir: &Path,
    doc: &toml::Value,
    ws_dir: Option<&Path>,
    ws_deps: Option<&toml::map::Map<String, toml::Value>>,
) -> Vec<PathBuf> {
    let mut out = Vec::new();
    for dep_section in ["dependencies", "dev-dependencies", "build-dependencies"] {
        if let Some(d_tbl) = doc.get(dep_section).and_then(toml::Value::as_table) {
            collect_dep_table_paths(manifest_dir, d_tbl, ws_dir, ws_deps, &mut out);
        }
    }
    if let Some(targets) = doc.get("target").and_then(toml::Value::as_table) {
        for target_cfg in targets.values() {
            for dep_section in ["dependencies", "dev-dependencies", "build-dependencies"] {
                if let Some(d_tbl) = target_cfg.get(dep_section).and_then(toml::Value::as_table) {
                    collect_dep_table_paths(manifest_dir, d_tbl, ws_dir, ws_deps, &mut out);
                }
            }
        }
    }
    if let Some(patches) = doc.get("patch").and_then(toml::Value::as_table) {
        for source_tbl in patches.values() {
            if let Some(d_tbl) = source_tbl.as_table() {
                collect_dep_table_paths(manifest_dir, d_tbl, ws_dir, ws_deps, &mut out);
            }
        }
    }
    if let Some(rep_tbl) = doc.get("replace").and_then(toml::Value::as_table) {
        collect_dep_table_paths(manifest_dir, rep_tbl, ws_dir, ws_deps, &mut out);
    }
    out
}

fn collect_inherited_ws_dep_names_from_doc(doc: &toml::Value, out: &mut BTreeSet<String>) {
    let Some(tbl) = doc.as_table() else {
        return;
    };
    let mut scan_dep_map = |m: &toml::map::Map<String, toml::Value>| {
        for (k, v) in m {
            if v.as_table()
                .and_then(|t| t.get("workspace"))
                .and_then(toml::Value::as_bool)
                == Some(true)
            {
                let dep_key = v
                    .as_table()
                    .and_then(|t| t.get("package"))
                    .and_then(toml::Value::as_str)
                    .unwrap_or(k.as_str());
                out.insert(dep_key.to_owned());
            }
        }
    };
    for sec in ["dependencies", "dev-dependencies", "build-dependencies"] {
        if let Some(m) = tbl.get(sec).and_then(toml::Value::as_table) {
            scan_dep_map(m);
        }
    }
    if let Some(targets) = tbl.get("target").and_then(toml::Value::as_table) {
        for tval in targets.values() {
            if let Some(ttbl) = tval.as_table() {
                for sec in ["dependencies", "dev-dependencies", "build-dependencies"] {
                    if let Some(m) = ttbl.get(sec).and_then(toml::Value::as_table) {
                        scan_dep_map(m);
                    }
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn patch_cargo_manifest(
    canon_project: &Path,
    canon_out: &Path,
    mirrored_dep_dirs: &BTreeSet<String>,
    pinned_rel_set: &BTreeSet<String>,
    is_pinned: bool,
    raw: &str,
    source_bytes: &BTreeMap<String, Vec<u8>>,
    extra_serde_features: &BTreeSet<String>,
) -> io::Result<(String, String, bool, bool)> {
    let mut doc: toml::Value = toml::from_str(raw).map_err(|_| error("build-failed"))?;
    // Support packages that are themselves the workspace root (`[package]` + `[workspace]`).
    let self_ws = doc.get("workspace").cloned();
    let enclosing = if self_ws.as_ref().and_then(toml::Value::as_table).is_some() {
        Some((
            canon_project.to_path_buf(),
            toml::Value::Table(toml::map::Map::from_iter([(
                "workspace".to_owned(),
                self_ws.clone().unwrap(),
            )])),
        ))
    } else {
        find_enclosing_workspace(canon_project)
    };
    let table = doc.as_table_mut().ok_or_else(|| error("build-failed"))?;

    let ws_dir = enclosing.as_ref().map(|(d, _)| d.as_path());
    let ws_pkg = enclosing
        .as_ref()
        .and_then(|(_, v)| v.get("workspace"))
        .and_then(|w| w.get("package"))
        .and_then(toml::Value::as_table);
    let ws_deps = enclosing
        .as_ref()
        .and_then(|(_, v)| v.get("workspace"))
        .and_then(|w| w.get("dependencies"))
        .and_then(toml::Value::as_table);
    let ws_lints = enclosing
        .as_ref()
        .and_then(|(_, v)| v.get("workspace"))
        .and_then(|w| w.get("lints"))
        .cloned();

    if let Some(pkg_tbl) = table.get_mut("package").and_then(toml::Value::as_table_mut) {
        if let Some(wpkg) = ws_pkg {
            let pkg_keys: Vec<String> = pkg_tbl.keys().cloned().collect();
            for k in pkg_keys {
                let is_ws_inherited = pkg_tbl
                    .get(&k)
                    .and_then(toml::Value::as_table)
                    .and_then(|t| t.get("workspace"))
                    .and_then(toml::Value::as_bool)
                    == Some(true);
                if is_ws_inherited {
                    if let Some(val) = wpkg.get(&k) {
                        pkg_tbl.insert(k, val.clone());
                    }
                }
            }
        }
        // Strip stale `default-run` (all original bins are removed) and explicit `workspace` link.
        pkg_tbl.remove("default-run");
        pkg_tbl.remove("workspace");
        // Disable auto-discovery of uncopied bins/tests/benches/examples in the temporary copy.
        pkg_tbl.insert("autobins".into(), toml::Value::Boolean(false));
        pkg_tbl.insert("autotests".into(), toml::Value::Boolean(false));
        pkg_tbl.insert("autobenches".into(), toml::Value::Boolean(false));
        pkg_tbl.insert("autoexamples".into(), toml::Value::Boolean(false));
    }

    let _ = ws_lints;
    // Strip `[lints]` in the temporary copy so crate-wide `unsafe_code = "forbid"` or
    // `missing_docs = "deny"` never breaks compilation of the generated `pdd_door` binary.
    table.remove("lints");

    validate_manifest_source_paths(table, "", pinned_rel_set, is_pinned, false)?;
    rewrite_manifest_dep_tables(
        &DepRewriteCtx {
            canon_project,
            canon_out,
            mirrored_dep_dirs,
            manifest_dir: canon_project,
            ws_dir,
            ws_deps,
            is_pinned,
        },
        table,
    )?;

    let pkg_name = table
        .get("lib")
        .and_then(|l| l.get("name"))
        .and_then(toml::Value::as_str)
        .or_else(|| {
            table
                .get("package")
                .and_then(|p| p.get("name"))
                .and_then(toml::Value::as_str)
        })
        .ok_or_else(|| error("build-failed"))?
        .replace('-', "_");

    if syn::parse_str::<syn::Ident>(&pkg_name).is_err() {
        return Err(error("build-failed"));
    }

    let deps = table
        .entry("dependencies")
        .or_insert_with(|| toml::Value::Table(toml::map::Map::new()))
        .as_table_mut()
        .ok_or_else(|| error("build-failed"))?;

    let mut injected_deps = false;
    let mut cleared_optional_deps: Vec<String> = Vec::new();
    let serde_dep_key = if deps
        .get("serde")
        .is_some_and(|v| resolved_dep_package_name("serde", v, ws_deps) == "serde")
    {
        "serde".to_owned()
    } else {
        deps.iter()
            .find_map(|(k, v)| {
                (resolved_dep_package_name(k, v, ws_deps) == "serde").then(|| k.clone())
            })
            .unwrap_or_else(|| "serde".to_owned())
    };
    match deps.get_mut(&serde_dep_key) {
        None => {
            let mut serde_tbl = toml::map::Map::new();
            serde_tbl.insert("version".into(), toml::Value::String("1".into()));
            serde_tbl.insert(
                "features".into(),
                toml::Value::Array(vec![toml::Value::String("derive".into())]),
            );
            deps.insert(serde_dep_key.clone(), toml::Value::Table(serde_tbl));
            injected_deps = true;
        }
        Some(toml::Value::String(ver)) => {
            let v = ver.clone();
            let mut serde_tbl = toml::map::Map::new();
            serde_tbl.insert("version".into(), toml::Value::String(v));
            serde_tbl.insert(
                "features".into(),
                toml::Value::Array(vec![toml::Value::String("derive".into())]),
            );
            deps.insert(serde_dep_key.clone(), toml::Value::Table(serde_tbl));
            injected_deps = true;
        }
        Some(toml::Value::Table(serde_tbl)) => {
            if serde_tbl.get("optional").and_then(toml::Value::as_bool) == Some(true) {
                serde_tbl.remove("optional");
                cleared_optional_deps.push(serde_dep_key.clone());
                injected_deps = true;
            }
            let features = serde_tbl
                .entry("features")
                .or_insert_with(|| toml::Value::Array(Vec::new()));
            if let Some(arr) = features.as_array_mut() {
                if !arr.iter().any(|f| f.as_str() == Some("derive")) {
                    arr.push(toml::Value::String("derive".into()));
                    injected_deps = true;
                }
            }
        }
        _ => {}
    }

    let sj_dep_key = if deps
        .get("serde_json")
        .is_some_and(|v| resolved_dep_package_name("serde_json", v, ws_deps) == "serde_json")
    {
        "serde_json".to_owned()
    } else {
        deps.iter()
            .find_map(|(k, v)| {
                (resolved_dep_package_name(k, v, ws_deps) == "serde_json").then(|| k.clone())
            })
            .unwrap_or_else(|| "serde_json".to_owned())
    };
    match deps.get_mut(&sj_dep_key) {
        None => {
            deps.insert(sj_dep_key.clone(), toml::Value::String("1".into()));
            injected_deps = true;
        }
        Some(toml::Value::Table(sj_tbl)) => {
            if sj_tbl.get("optional").and_then(toml::Value::as_bool) == Some(true) {
                sj_tbl.remove("optional");
                cleared_optional_deps.push(sj_dep_key.clone());
                injected_deps = true;
            }
            let local_def = sj_tbl
                .get("default-features")
                .or_else(|| sj_tbl.get("default_features"))
                .and_then(toml::Value::as_bool);
            let ws_def = if sj_tbl.get("workspace").and_then(toml::Value::as_bool) == Some(true) {
                ws_deps
                    .and_then(|wd| wd.get(&sj_dep_key))
                    .and_then(toml::Value::as_table)
                    .and_then(|t| {
                        t.get("default-features")
                            .or_else(|| t.get("default_features"))
                    })
                    .and_then(toml::Value::as_bool)
            } else {
                None
            };
            if local_def == Some(false) || (local_def.is_none() && ws_def == Some(false)) {
                let feats = sj_tbl
                    .entry("features")
                    .or_insert_with(|| toml::Value::Array(Vec::new()));
                if let Some(arr) = feats.as_array_mut() {
                    if !arr.iter().any(|f| f.as_str() == Some("std")) {
                        arr.push(toml::Value::String("std".into()));
                        injected_deps = true;
                    }
                }
            }
        }
        _ => {}
    }
    if !mirrored_dep_dirs.is_empty() && !deps.contains_key("pdd_door_clock") {
        let mut clock_dep = toml::map::Map::new();
        clock_dep.insert(
            "path".into(),
            toml::Value::String(canon_out.join(".pdd_door_clock").display().to_string()),
        );
        deps.insert("pdd_door_clock".into(), toml::Value::Table(clock_dep));
        injected_deps = true;
    }

    // If `serde` or `serde_json` was converted from `optional = true` to required, update
    // `[features]` so `dep:<name>` / `<name>?/<feat>` entries stay valid under Cargo.
    if !cleared_optional_deps.is_empty() {
        let feats_tbl = table
            .entry("features")
            .or_insert_with(|| toml::Value::Table(toml::map::Map::new()))
            .as_table_mut();
        if let Some(feats) = feats_tbl {
            for dep_name in &cleared_optional_deps {
                let dep_prefix = format!("dep:{dep_name}");
                let weak_prefix = format!("{dep_name}?/");
                let strong_prefix = format!("{dep_name}/");
                for (_, val) in feats.iter_mut() {
                    if let Some(arr) = val.as_array_mut() {
                        let mut next = Vec::with_capacity(arr.len());
                        for item in arr.iter() {
                            if let Some(s) = item.as_str() {
                                if s == dep_prefix {
                                    continue;
                                }
                                if let Some(rest) = s.strip_prefix(&weak_prefix) {
                                    next.push(toml::Value::String(format!(
                                        "{strong_prefix}{rest}"
                                    )));
                                    continue;
                                }
                            }
                            next.push(item.clone());
                        }
                        *arr = next;
                    }
                }
                feats
                    .entry((*dep_name).to_owned())
                    .or_insert_with(|| toml::Value::Array(Vec::new()));
            }
        }
    }

    // Strip existing bin/test/bench/example declarations so missing paths or a conflicting
    // `[[bin]] name = "pdd_door"` can never break or hijack the generated door binary.
    for target_kind in ["bin", "test", "bench", "example"] {
        table.remove(target_kind);
    }
    let mut bin_tbl = toml::map::Map::new();
    bin_tbl.insert("name".into(), toml::Value::String("pdd_door".into()));
    bin_tbl.insert(
        "path".into(),
        toml::Value::String("src/bin/pdd_door.rs".into()),
    );
    table.insert(
        "bin".into(),
        toml::Value::Array(vec![toml::Value::Table(bin_tbl)]),
    );

    // Ensure the temporary `[lib]` target produces an `rlib` so the generated `pdd_door` binary
    // can link against it even when the crate specifies `crate-type = ["cdylib"]` or `["staticlib"]`.
    if let Some(lib_tbl) = table.get_mut("lib").and_then(toml::Value::as_table_mut) {
        let ct_key = if lib_tbl.contains_key("crate-type") {
            Some("crate-type")
        } else if lib_tbl.contains_key("crate_type") {
            Some("crate_type")
        } else {
            None
        };
        if let Some(k) = ct_key {
            if let Some(arr) = lib_tbl.get_mut(k).and_then(toml::Value::as_array_mut) {
                if !arr
                    .iter()
                    .any(|v| matches!(v.as_str(), Some("rlib") | Some("lib")))
                {
                    arr.push(toml::Value::String("rlib".into()));
                }
            }
        }
    }

    // Ensure `std::panic::catch_unwind` works in the door binary even if the project sets
    // `panic = "abort"` in `[profile.dev]` or `[profile.release]`.
    let profile_tbl = table
        .entry("profile")
        .or_insert_with(|| toml::Value::Table(toml::map::Map::new()))
        .as_table_mut()
        .ok_or_else(|| error("build-failed"))?;
    for prof_name in ["dev", "release"] {
        let p = profile_tbl
            .entry(prof_name)
            .or_insert_with(|| toml::Value::Table(toml::map::Map::new()))
            .as_table_mut()
            .ok_or_else(|| error("build-failed"))?;
        p.insert("panic".into(), toml::Value::String("unwind".into()));
    }

    // Enable any boundary serde cfg_attr feature declared in root `[features]` so feature-gated
    // `#[cfg_attr(feature = "...", derive(Serialize, Deserialize))]` and `serde(...)` field attrs
    // stay active with their original wire contract without duplicate derives.
    if !extra_serde_features.is_empty() {
        let feats_tbl = table
            .entry("features")
            .or_insert_with(|| toml::Value::Table(toml::map::Map::new()))
            .as_table_mut();
        if let Some(feats) = feats_tbl {
            let def_arr = feats
                .entry("default".to_owned())
                .or_insert_with(|| toml::Value::Array(Vec::new()))
                .as_array_mut();
            if let Some(arr) = def_arr {
                for feat in extra_serde_features {
                    if !arr.iter().any(|v| v.as_str() == Some(feat.as_str())) {
                        arr.push(toml::Value::String(feat.clone()));
                        injected_deps = true;
                    }
                }
            }
        }
    }

    // Collect workspace dependency keys actually inherited by the root package or mirrored deps.
    let mut inherited_ws_deps = BTreeSet::new();
    if let Ok(orig_root_doc) = toml::from_str::<toml::Value>(raw) {
        collect_inherited_ws_dep_names_from_doc(&orig_root_doc, &mut inherited_ws_deps);
    }
    for dep_dir in mirrored_dep_dirs {
        let dep_manifest_rel = format!("{dep_dir}/Cargo.toml");
        if let Some(bytes) = source_bytes.get(&dep_manifest_rel) {
            if let Ok(text) = std::str::from_utf8(bytes) {
                if let Ok(dep_doc) = toml::from_str::<toml::Value>(text) {
                    collect_inherited_ws_dep_names_from_doc(&dep_doc, &mut inherited_ws_deps);
                }
            }
        }
    }

    // Preserve `workspace.package`, `workspace.resolver`, `workspace.dependencies` (re-pointed at
    // verified snapshots, dropping unreferenced unmirrored path deps), and `workspace.lints` when
    // the root package is itself a workspace root, while stripping `members`/`exclude`.
    let mut clean_ws = toml::map::Map::new();
    let mut stripped_workspace_members = false;
    if let Some(orig_ws_tbl) = self_ws.and_then(|v| v.as_table().cloned()) {
        stripped_workspace_members = orig_ws_tbl
            .get("members")
            .and_then(toml::Value::as_array)
            .is_some_and(|arr| !arr.is_empty())
            || orig_ws_tbl
                .get("exclude")
                .and_then(toml::Value::as_array)
                .is_some_and(|arr| !arr.is_empty());
        if let Some(wp) = orig_ws_tbl.get("package") {
            clean_ws.insert("package".into(), wp.clone());
        }
        if let Some(wr) = orig_ws_tbl.get("resolver") {
            clean_ws.insert("resolver".into(), wr.clone());
        }
        // Do not propagate `[workspace.lints]` into the temporary copy.
        if let Some(wd) = orig_ws_tbl
            .get("dependencies")
            .and_then(toml::Value::as_table)
            .cloned()
        {
            let mut filtered_wd = toml::map::Map::new();
            for (dep_key, mut dep_val) in wd {
                if let Some(dep_tbl) = dep_val.as_table_mut() {
                    if dep_tbl.contains_key("path") {
                        match absolutize_dep_path(
                            canon_project,
                            canon_out,
                            mirrored_dep_dirs,
                            canon_project,
                            dep_tbl,
                            is_pinned,
                        ) {
                            Ok(()) => {
                                filtered_wd.insert(dep_key, dep_val);
                            }
                            Err(_) if !inherited_ws_deps.contains(&dep_key) => {
                                // Drop unused workspace path dependency (e.g. for stripped members).
                            }
                            Err(e) => return Err(e),
                        }
                    } else {
                        filtered_wd.insert(dep_key, dep_val);
                    }
                } else {
                    filtered_wd.insert(dep_key, dep_val);
                }
            }
            if !filtered_wd.is_empty() {
                clean_ws.insert("dependencies".into(), toml::Value::Table(filtered_wd));
            }
        }
    }
    table.insert("workspace".into(), toml::Value::Table(clean_ws));

    let rendered = toml::to_string(&doc).map_err(|_| error("build-failed"))?;
    Ok((
        pkg_name,
        rendered,
        injected_deps,
        stripped_workspace_members,
    ))
}

fn fn_params(function: &ItemFn) -> io::Result<Vec<(syn::Ident, Type)>> {
    let mut out = Vec::new();
    for (idx, arg) in function.sig.inputs.iter().enumerate() {
        match arg {
            FnArg::Typed(pat_ty) => match &*pat_ty.pat {
                Pat::Ident(pat_ident) => out.push((pat_ident.ident.clone(), (*pat_ty.ty).clone())),
                Pat::Wild(_) => out.push((format_ident!("__pdd_arg_{idx}"), (*pat_ty.ty).clone())),
                _ => return Err(error("build-failed")),
            },
            FnArg::Receiver(_) => return Err(error("build-failed")),
        }
    }
    Ok(out)
}

fn bind_wildcard_params(function: &mut ItemFn) {
    for (idx, arg) in function.sig.inputs.iter_mut().enumerate() {
        if let FnArg::Typed(pat_ty) = arg {
            if matches!(&*pat_ty.pat, Pat::Wild(_)) {
                let ident = format_ident!("__pdd_arg_{idx}");
                *pat_ty.pat = parse_quote!(#ident);
            }
        }
    }
}

fn is_structured_payload_type(ty: &Type, cur_rel: &str, crate_index: &CrateIndex) -> bool {
    let resolved_outer = resolve_type_through_aliases(cur_rel, ty, crate_index, 0);
    let inner = option_inner_type(&resolved_outer).unwrap_or(&resolved_outer);
    let inner = match inner {
        Type::Reference(r) => &*r.elem,
        other => other,
    };
    let resolved = resolve_type_through_aliases(cur_rel, inner, crate_index, 0);
    let inner = &resolved;
    let Type::Path(tp) = inner else {
        return false;
    };
    let segs: Vec<String> = tp
        .path
        .segments
        .iter()
        .map(|s| s.ident.to_string())
        .collect();
    if matches!(
        segs.last().map(String::as_str),
        Some("Value" | "Map" | "BTreeMap" | "HashMap")
    ) {
        return true;
    }
    crate_index.resolve_non_fn_key(cur_rel, &segs).is_some()
}

fn validate_declared_param_count(module: &DoorModule, op: &str, total: usize) -> io::Result<()> {
    if let Some(declared) = module.operations.get(op) {
        if !declared.is_empty() && declared.len() != total {
            return Err(error("door-invalid-setup"));
        }
    }
    Ok(())
}

fn json_key_for_param(
    module: &DoorModule,
    op: &str,
    idx: usize,
    total: usize,
    rust_ident: &syn::Ident,
) -> String {
    if let Some(declared) = module.operations.get(op) {
        if declared.len() == total {
            return declared[idx].clone();
        }
    }
    ident_json_key(rust_ident)
}

fn follow_error_type_aliases(mut key: TypeKey, crate_index: &CrateIndex) -> TypeKey {
    for _ in 0..4 {
        let Some(alias_def) = crate_index.type_aliases.get(&key) else {
            break;
        };
        let Some(next) = crate_index.resolve_canonical_error_type(&key.0, &alias_def.ty, 0) else {
            break;
        };
        key = next;
    }
    key
}

fn split_error_spec_symbol(
    spec: &str,
    crate_index: &CrateIndex,
) -> Option<(TypeKey, Option<String>)> {
    let (file, sym) = spec.split_once('#')?;
    let rel = normalize_rel(file);
    let segs: Vec<String> = sym
        .split("::")
        .filter(|s| !s.is_empty())
        .map(str::to_owned)
        .collect();
    if segs.is_empty() {
        return None;
    }
    if let Some(key) = crate_index.resolve_non_fn_key(&rel, &segs) {
        return Some((follow_error_type_aliases(key, crate_index), None));
    }
    if segs.len() >= 2 {
        let prefix = &segs[..segs.len() - 1];
        let variant = segs.last().unwrap();
        if let Some(raw_key) = crate_index.resolve_non_fn_key(&rel, prefix) {
            let canon_key = follow_error_type_aliases(raw_key, crate_index);
            if crate_index
                .enum_variants
                .get(&canon_key)
                .is_some_and(|vs| vs.contains(variant))
            {
                return Some((canon_key, Some(variant.clone())));
            }
        }
    }
    if segs.len() >= 2
        && segs[segs.len() - 2]
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_uppercase())
    {
        let prefix = &segs[..segs.len() - 1];
        let variant = segs.last().unwrap().clone();
        if let Some(raw_key) = crate_index.resolve_non_fn_key(&rel, prefix) {
            return Some((
                follow_error_type_aliases(raw_key, crate_index),
                Some(variant),
            ));
        }
        return Some(((rel, prefix.last()?.clone()), Some(variant)));
    }
    Some(((rel, segs.last()?.clone()), None))
}

fn error_spec_type_key(spec: &str, crate_index: &CrateIndex) -> Option<TypeKey> {
    split_error_spec_symbol(spec, crate_index).map(|(k, _)| k)
}

fn function_result_err_key(
    function: &ItemFn,
    cur_rel: &str,
    crate_index: &CrateIndex,
) -> Option<Option<TypeKey>> {
    let ReturnType::Type(_, ty) = &function.sig.output else {
        return None;
    };
    crate_index.resolve_result_return_err(cur_rel, ty)
}

fn function_result_is_door_call_error(
    function: &ItemFn,
    cur_rel: &str,
    crate_index: &CrateIndex,
) -> bool {
    let ReturnType::Type(_, ty) = &function.sig.output else {
        return false;
    };
    let Some(expanded) = crate_index.expand_result_type(cur_rel, ty) else {
        return false;
    };
    let Some((err_rel, err_ty)) = expanded.err_part else {
        return false;
    };
    let Type::Path(tp) = err_ty else {
        return false;
    };
    let segs: Vec<String> = tp
        .path
        .segments
        .iter()
        .map(|s| s.ident.to_string())
        .collect();
    if segs.last().map(String::as_str) != Some("DoorCallError") {
        return false;
    }
    if crate_index.resolve_non_fn_key(&err_rel, &segs).is_some() {
        return false;
    }
    segs.len() == 1
        || segs.get(segs.len().saturating_sub(2)).map(String::as_str) == Some("pdd_door")
}

#[derive(Clone)]
enum ErrorShape {
    Unit,
    TupleUnnamed(Vec<(Type, syn::Visibility)>),
    StructNamed(Vec<(syn::Ident, Type, syn::Visibility)>),
}

fn mod_key_segments(mod_key: &str, crate_index: &CrateIndex) -> Vec<String> {
    let mut parts = mod_key.split("::");
    let file_part = parts.next().unwrap_or(mod_key);
    let mut segs = mod_segments_for_rel_with_overrides(
        file_part,
        &crate_index.lib_root,
        &crate_index.file_mod_overrides,
    );
    for inline_seg in parts {
        if !inline_seg.is_empty() {
            segs.push(inline_seg.to_owned());
        }
    }
    segs
}

fn is_vis_accessible_from(
    vis: &syn::Visibility,
    def_mod_segs: &[String],
    call_mod_segs: &[String],
) -> bool {
    match vis {
        syn::Visibility::Public(_) => true,
        syn::Visibility::Inherited => call_mod_segs.starts_with(def_mod_segs),
        syn::Visibility::Restricted(r) => {
            let path_segs: Vec<String> = r
                .path
                .segments
                .iter()
                .map(|s| s.ident.to_string())
                .collect();
            if path_segs.as_slice() == ["crate"] {
                true
            } else if path_segs.as_slice() == ["self"] {
                call_mod_segs.starts_with(def_mod_segs)
            } else if path_segs.first().map(String::as_str) == Some("super") {
                let ups = path_segs
                    .iter()
                    .take_while(|s| s.as_str() == "super")
                    .count();
                let base_len = def_mod_segs.len().saturating_sub(ups);
                let mut target = def_mod_segs[..base_len].to_vec();
                target.extend_from_slice(&path_segs[ups..]);
                call_mod_segs.starts_with(&target)
            } else if path_segs.first().map(String::as_str) == Some("crate") {
                call_mod_segs.starts_with(&path_segs[1..])
            } else {
                false
            }
        }
    }
}

fn error_shape_fields_accessible(
    shape: &ErrorShape,
    def_mod_segs: &[String],
    call_mod_segs: &[String],
) -> bool {
    match shape {
        ErrorShape::Unit => true,
        ErrorShape::TupleUnnamed(fields) => fields
            .iter()
            .all(|(_, vis)| is_vis_accessible_from(vis, def_mod_segs, call_mod_segs)),
        ErrorShape::StructNamed(fields) => fields
            .iter()
            .all(|(_, _, vis)| is_vis_accessible_from(vis, def_mod_segs, call_mod_segs)),
    }
}

fn is_string_type(ty: &Type) -> bool {
    let Type::Path(tp) = ty else {
        return false;
    };
    tp.qself.is_none()
        && tp
            .path
            .segments
            .last()
            .is_some_and(|s| s.ident == "String" && s.arguments.is_empty())
}

fn find_error_shape_in_items(
    items: &[Item],
    segs: &[&str],
    enabled_features: &BTreeSet<String>,
) -> Option<(ErrorShape, syn::Visibility, Vec<String>)> {
    let pub_vis: syn::Visibility = parse_quote!(pub);
    match segs {
        [type_name] => {
            for item in items {
                if let Item::Struct(s) = item {
                    if !is_cfg_test_attrs(&s.attrs)
                        && eval_cfg_attrs_for_host(&s.attrs, enabled_features)
                        && s.ident == type_name
                    {
                        let shape = match &s.fields {
                            Fields::Unit => ErrorShape::Unit,
                            Fields::Unnamed(u) => ErrorShape::TupleUnnamed(
                                u.unnamed
                                    .iter()
                                    .filter(|f| eval_cfg_attrs_for_host(&f.attrs, enabled_features))
                                    .map(|f| (f.ty.clone(), f.vis.clone()))
                                    .collect(),
                            ),
                            Fields::Named(n) => ErrorShape::StructNamed(
                                n.named
                                    .iter()
                                    .filter(|f| eval_cfg_attrs_for_host(&f.attrs, enabled_features))
                                    .filter_map(|f| {
                                        Some((f.ident.clone()?, f.ty.clone(), f.vis.clone()))
                                    })
                                    .collect(),
                            ),
                        };
                        return Some((shape, s.vis.clone(), Vec::new()));
                    }
                }
            }
            None
        }
        [first, second] => {
            for item in items {
                if let Item::Enum(e) = item {
                    if !is_cfg_test_attrs(&e.attrs)
                        && eval_cfg_attrs_for_host(&e.attrs, enabled_features)
                        && e.ident == first
                    {
                        for v in &e.variants {
                            if v.ident == second
                                && eval_cfg_attrs_for_host(&v.attrs, enabled_features)
                            {
                                let shape = match &v.fields {
                                    Fields::Unit => ErrorShape::Unit,
                                    Fields::Unnamed(u) => ErrorShape::TupleUnnamed(
                                        u.unnamed
                                            .iter()
                                            .filter(|f| {
                                                eval_cfg_attrs_for_host(&f.attrs, enabled_features)
                                            })
                                            .map(|f| (f.ty.clone(), pub_vis.clone()))
                                            .collect(),
                                    ),
                                    Fields::Named(n) => ErrorShape::StructNamed(
                                        n.named
                                            .iter()
                                            .filter(|f| {
                                                eval_cfg_attrs_for_host(&f.attrs, enabled_features)
                                            })
                                            .filter_map(|f| {
                                                Some((
                                                    f.ident.clone()?,
                                                    f.ty.clone(),
                                                    pub_vis.clone(),
                                                ))
                                            })
                                            .collect(),
                                    ),
                                };
                                return Some((shape, e.vis.clone(), Vec::new()));
                            }
                        }
                    }
                }
            }
            for item in items {
                if let Item::Mod(m) = item {
                    if !is_cfg_test_attrs(&m.attrs)
                        && eval_cfg_attrs_for_host(&m.attrs, enabled_features)
                        && m.ident == first
                    {
                        if let Some((_, ref sub_items)) = m.content {
                            if let Some((shape, vis, mut sub_mod)) =
                                find_error_shape_in_items(sub_items, &[second], enabled_features)
                            {
                                sub_mod.insert(0, first.to_string());
                                return Some((shape, vis, sub_mod));
                            }
                        }
                    }
                }
            }
            None
        }
        [mod_name, rest @ ..] => {
            for item in items {
                if let Item::Mod(m) = item {
                    if !is_cfg_test_attrs(&m.attrs) && m.ident == mod_name {
                        if let Some((_, ref sub_items)) = m.content {
                            if let Some((shape, vis, mut sub_mod)) =
                                find_error_shape_in_items(sub_items, rest, enabled_features)
                            {
                                sub_mod.insert(0, mod_name.to_string());
                                return Some((shape, vis, sub_mod));
                            }
                        }
                    }
                }
            }
            None
        }
        _ => None,
    }
}

fn items_for_mod_key<'a>(
    parsed_files: &'a BTreeMap<String, syn::File>,
    mod_key: &str,
) -> Option<&'a [Item]> {
    let (file_part, inline_part) = match mod_key.split_once("::") {
        Some((f, rest)) => (f, Some(rest)),
        None => (mod_key, None),
    };
    let parsed = parsed_files.get(&normalize_rel(file_part))?;
    let mut cur: &[Item] = &parsed.items;
    if let Some(rest) = inline_part {
        for seg in rest.split("::").filter(|s| !s.is_empty()) {
            let mut found = None;
            for item in cur {
                if let Item::Mod(m) = item {
                    if !is_cfg_test_attrs(&m.attrs) && m.ident == seg {
                        if let Some((_, ref sub)) = m.content {
                            found = Some(sub.as_slice());
                            break;
                        }
                    }
                }
            }
            cur = found?;
        }
    }
    Some(cur)
}

struct ResolvedErrorInfo {
    err_path: syn::Path,
    shape: ErrorShape,
    fields_accessible: bool,
}

fn build_canonical_error_path(
    canon_mod_segs: &[String],
    type_name: &str,
    variant: Option<&str>,
) -> io::Result<syn::Path> {
    let mut path = syn::Path {
        leading_colon: None,
        segments: syn::punctuated::Punctuated::new(),
    };
    path.segments
        .push(syn::PathSegment::from(format_ident!("crate")));
    for seg in canon_mod_segs {
        let ident = syn::parse_str::<syn::Ident>(seg).map_err(|_| error("door-invalid-setup"))?;
        path.segments.push(syn::PathSegment::from(ident));
    }
    let type_ident =
        syn::parse_str::<syn::Ident>(type_name).map_err(|_| error("door-invalid-setup"))?;
    path.segments.push(syn::PathSegment::from(type_ident));
    if let Some(v) = variant {
        let v_ident = syn::parse_str::<syn::Ident>(v).map_err(|_| error("door-invalid-setup"))?;
        path.segments.push(syn::PathSegment::from(v_ident));
    }
    Ok(path)
}

fn resolve_error_info(
    parsed_files: &BTreeMap<String, syn::File>,
    crate_index: &CrateIndex,
    spec: &str,
    call_rel: &str,
) -> io::Result<ResolvedErrorInfo> {
    let Some((file, sym)) = spec.split_once('#') else {
        return Err(error("door-invalid-setup"));
    };
    let segs: Vec<&str> = sym.split("::").filter(|s| !s.is_empty()).collect();
    if segs.is_empty() {
        return Err(error("door-invalid-setup"));
    }
    let fallback_path = validated_error_path_with_overrides(
        spec,
        &crate_index.lib_root,
        &crate_index.file_mod_overrides,
    )?;
    let call_mod_segs = mod_segments_for_rel_with_overrides(
        call_rel,
        &crate_index.lib_root,
        &crate_index.file_mod_overrides,
    );
    // Resolve via canonical TypeKey so `mod errors; pub use errors::E;` and type aliases
    // locate the exact struct or enum-variant definition AND emit the canonical path
    // (avoiding invalid Rust tuple-struct constructors/patterns through type aliases).
    if let Some(((canon_mod_key, canon_type_name), resolved_variant)) =
        split_error_spec_symbol(spec, crate_index)
    {
        if let Some(items) = items_for_mod_key(parsed_files, &canon_mod_key) {
            let def_mod_segs = mod_key_segments(&canon_mod_key, crate_index);
            if let Some(variant_name) = resolved_variant.as_deref() {
                if let Some((shape, type_vis, _)) = find_error_shape_in_items(
                    items,
                    &[canon_type_name.as_str(), variant_name],
                    &crate_index.enabled_features,
                ) {
                    let err_path =
                        if is_vis_accessible_from(&type_vis, &def_mod_segs, &call_mod_segs) {
                            build_canonical_error_path(
                                &def_mod_segs,
                                &canon_type_name,
                                Some(variant_name),
                            )?
                        } else {
                            fallback_path
                        };
                    let fields_accessible =
                        error_shape_fields_accessible(&shape, &def_mod_segs, &call_mod_segs);
                    return Ok(ResolvedErrorInfo {
                        err_path,
                        shape,
                        fields_accessible,
                    });
                }
            } else if let Some((shape, type_vis, _)) = find_error_shape_in_items(
                items,
                &[canon_type_name.as_str()],
                &crate_index.enabled_features,
            ) {
                let canon_accessible =
                    is_vis_accessible_from(&type_vis, &def_mod_segs, &call_mod_segs);
                let err_path = if canon_accessible {
                    build_canonical_error_path(&def_mod_segs, &canon_type_name, None)?
                } else {
                    fallback_path
                };
                let fields_accessible = canon_accessible
                    && error_shape_fields_accessible(&shape, &def_mod_segs, &call_mod_segs);
                return Ok(ResolvedErrorInfo {
                    err_path,
                    shape,
                    fields_accessible,
                });
            }
        }
    }
    let norm_file = normalize_rel(file);
    if let Some(parsed) = parsed_files.get(&norm_file) {
        if let Some((shape, _type_vis, sub_mod)) =
            find_error_shape_in_items(&parsed.items, &segs, &crate_index.enabled_features)
        {
            let mut def_mod_segs = mod_segments_for_rel_with_overrides(
                &norm_file,
                &crate_index.lib_root,
                &crate_index.file_mod_overrides,
            );
            def_mod_segs.extend(sub_mod);
            let fields_accessible =
                error_shape_fields_accessible(&shape, &def_mod_segs, &call_mod_segs);
            return Ok(ResolvedErrorInfo {
                err_path: fallback_path,
                shape,
                fields_accessible,
            });
        }
    }
    Err(error("door-invalid-setup"))
}

fn error_reply_match_arm(code: &str, info: &ResolvedErrorInfo) -> TokenStream {
    let err_path = &info.err_path;
    if !info.fields_accessible {
        return match &info.shape {
            ErrorShape::Unit => {
                quote!(#err_path => crate::pdd_door::DoorReplyError::declared(#code))
            }
            ErrorShape::TupleUnnamed(_) | ErrorShape::StructNamed(_) => {
                quote!(#err_path { .. } => crate::pdd_door::DoorReplyError::declared(#code))
            }
        };
    }
    match &info.shape {
        ErrorShape::Unit => {
            quote!(#err_path => crate::pdd_door::DoorReplyError::declared(#code))
        }
        ErrorShape::TupleUnnamed(tys) if tys.len() == 1 && is_string_type(&tys[0].0) => {
            quote!(#err_path(__pdd_msg) => crate::pdd_door::DoorReplyError::declared_with(#code, ::std::option::Option::Some(__pdd_msg), ::std::option::Option::None))
        }
        ErrorShape::TupleUnnamed(tys)
            if tys.len() == 1 && option_inner_type(&tys[0].0).is_some_and(is_string_type) =>
        {
            quote!(#err_path(__pdd_msg) => crate::pdd_door::DoorReplyError::declared_with(#code, __pdd_msg, ::std::option::Option::None))
        }
        ErrorShape::TupleUnnamed(_) => {
            quote!(#err_path { .. } => crate::pdd_door::DoorReplyError::declared(#code))
        }
        ErrorShape::StructNamed(fields) if fields.len() == 1 && is_string_type(&fields[0].1) => {
            let field_ident = &fields[0].0;
            quote!(#err_path { #field_ident, .. } => crate::pdd_door::DoorReplyError::declared_with(#code, ::std::option::Option::Some(#field_ident), ::std::option::Option::None))
        }
        ErrorShape::StructNamed(fields)
            if fields.len() == 1 && option_inner_type(&fields[0].1).is_some_and(is_string_type) =>
        {
            let field_ident = &fields[0].0;
            quote!(#err_path { #field_ident, .. } => crate::pdd_door::DoorReplyError::declared_with(#code, #field_ident, ::std::option::Option::None))
        }
        ErrorShape::StructNamed(_) => {
            quote!(#err_path { .. } => crate::pdd_door::DoorReplyError::declared(#code))
        }
    }
}

fn error_construct_expr(info: &ResolvedErrorInfo) -> io::Result<TokenStream> {
    let err_path = &info.err_path;
    if !info.fields_accessible {
        return Err(error("door-invalid-setup"));
    }
    match &info.shape {
        ErrorShape::Unit => Ok(quote!(#err_path)),
        ErrorShape::TupleUnnamed(tys) if tys.len() == 1 => {
            if is_string_type(&tys[0].0) {
                Ok(quote!({
                    let __pdd_code = __pdd_err.code.clone();
                    #err_path(__pdd_err.message.unwrap_or(__pdd_code))
                }))
            } else if option_inner_type(&tys[0].0).is_some_and(is_string_type) {
                Ok(quote!(#err_path(__pdd_err.message)))
            } else {
                Err(error("door-invalid-setup"))
            }
        }
        ErrorShape::StructNamed(fields) if fields.len() == 1 => {
            let field_ident = &fields[0].0;
            let field_ty = &fields[0].1;
            if is_string_type(field_ty) {
                Ok(quote!({
                    let __pdd_code = __pdd_err.code.clone();
                    #err_path { #field_ident: __pdd_err.message.unwrap_or(__pdd_code) }
                }))
            } else if option_inner_type(field_ty).is_some_and(is_string_type) {
                Ok(quote!(#err_path { #field_ident: __pdd_err.message }))
            } else {
                Err(error("door-invalid-setup"))
            }
        }
        _ => Err(error("door-invalid-setup")),
    }
}

fn matching_errors_for_fn<'a>(
    fn_err_key: Option<&TypeKey>,
    errors: &'a BTreeMap<String, String>,
    crate_index: &CrateIndex,
    parsed_files: &BTreeMap<String, syn::File>,
    call_rel: &str,
) -> io::Result<Vec<(&'a str, ResolvedErrorInfo)>> {
    let mut matched = Vec::new();
    for (code, spec) in errors {
        let _ = validated_error_path_with_overrides(
            spec,
            &crate_index.lib_root,
            &crate_index.file_mod_overrides,
        )?;
        let compatible = match fn_err_key {
            Some(expected) => error_spec_type_key(spec, crate_index).as_ref() == Some(expected),
            None => false,
        };
        if compatible {
            let info = resolve_error_info(parsed_files, crate_index, spec, call_rel)?;
            matched.push((code.as_str(), info));
        }
    }
    Ok(matched)
}

fn option_inner_type(ty: &Type) -> Option<&Type> {
    let Type::Path(tp) = ty else {
        return None;
    };
    let last = tp.path.segments.last()?;
    if last.ident != "Option" {
        return None;
    }
    let PathArguments::AngleBracketed(args) = &last.arguments else {
        return None;
    };
    if args.args.len() != 1 {
        return None;
    }
    match args.args.first()? {
        GenericArgument::Type(inner) => Some(inner),
        _ => None,
    }
}

#[derive(Clone, Copy)]
enum ParamPassing {
    Direct,
    ByRef,
    ByMutRef,
    OptionDirect,
    OptionAsDeref,
    OptionAsDerefMut,
    OptionAsRef,
    OptionAsMut,
}

impl ParamPassing {
    fn needs_mut(self) -> bool {
        matches!(
            self,
            Self::ByMutRef | Self::OptionAsDerefMut | Self::OptionAsMut
        )
    }

    fn is_option(self) -> bool {
        matches!(
            self,
            Self::OptionDirect
                | Self::OptionAsDeref
                | Self::OptionAsDerefMut
                | Self::OptionAsRef
                | Self::OptionAsMut
        )
    }

    fn pass_expr(self, binding: &syn::Ident) -> TokenStream {
        match self {
            Self::Direct | Self::OptionDirect => quote!(#binding),
            Self::ByRef => quote!(&#binding),
            Self::ByMutRef => quote!(&mut #binding),
            Self::OptionAsDeref => quote!(#binding.as_deref()),
            Self::OptionAsDerefMut => quote!(#binding.as_deref_mut()),
            Self::OptionAsRef => quote!(#binding.as_ref()),
            Self::OptionAsMut => quote!(#binding.as_mut()),
        }
    }
}

fn deserialize_type_for_param(ty: &Type) -> (Type, ParamPassing) {
    if let Some(inner) = option_inner_type(ty) {
        match inner {
            Type::Reference(r) => {
                let is_mut = r.mutability.is_some();
                match &*r.elem {
                    Type::Slice(s) => {
                        let item = &s.elem;
                        (
                            parse_quote!(::std::option::Option<::std::vec::Vec<#item>>),
                            if is_mut {
                                ParamPassing::OptionAsDerefMut
                            } else {
                                ParamPassing::OptionAsDeref
                            },
                        )
                    }
                    Type::Path(p) if p.path.is_ident("str") => (
                        parse_quote!(::std::option::Option<::std::string::String>),
                        if is_mut {
                            ParamPassing::OptionAsDerefMut
                        } else {
                            ParamPassing::OptionAsDeref
                        },
                    ),
                    other => (
                        parse_quote!(::std::option::Option<#other>),
                        if is_mut {
                            ParamPassing::OptionAsMut
                        } else {
                            ParamPassing::OptionAsRef
                        },
                    ),
                }
            }
            other => (
                parse_quote!(::std::option::Option<#other>),
                ParamPassing::OptionDirect,
            ),
        }
    } else {
        match ty {
            Type::Reference(r) => {
                let mode = if r.mutability.is_some() {
                    ParamPassing::ByMutRef
                } else {
                    ParamPassing::ByRef
                };
                match &*r.elem {
                    Type::Slice(s) => {
                        let item = &s.elem;
                        (parse_quote!(::std::vec::Vec<#item>), mode)
                    }
                    Type::Path(p) if p.path.is_ident("str") => {
                        (parse_quote!(::std::string::String), mode)
                    }
                    other => (other.clone(), mode),
                }
            }
            other => (other.clone(), ParamPassing::Direct),
        }
    }
}

fn validated_error_path_with_overrides(
    spec: &str,
    lib_root: &str,
    overrides: &BTreeMap<String, Vec<String>>,
) -> io::Result<syn::Path> {
    let Some((file, sym)) = spec.split_once('#') else {
        return Err(error("door-invalid-setup"));
    };
    if !is_safe_rel_path(file) || sym.is_empty() {
        return Err(error("door-invalid-setup"));
    }
    let mut path = rust_module_path_from_rel_with_overrides(file, lib_root, overrides)?;
    for seg in sym.split("::") {
        if seg.is_empty() {
            return Err(error("door-invalid-setup"));
        }
        let ident = syn::parse_str::<syn::Ident>(seg).map_err(|_| error("door-invalid-setup"))?;
        path.segments.push(syn::PathSegment::from(ident));
    }
    Ok(path)
}

fn rust_module_path_from_rel_with_overrides(
    rel_file: &str,
    lib_root: &str,
    overrides: &BTreeMap<String, Vec<String>>,
) -> io::Result<syn::Path> {
    let norm = normalize_rel(rel_file);
    if !is_library_rs_file_with_root(&norm, lib_root) {
        return Err(error("door-invalid-setup"));
    }
    let segs = mod_segments_for_rel_with_overrides(&norm, lib_root, overrides);
    let mut path: syn::Path = parse_quote!(crate);
    for seg in segs {
        if seg.is_empty() {
            return Err(error("door-invalid-setup"));
        }
        let ident = syn::parse_str::<syn::Ident>(&seg).map_err(|_| error("door-invalid-setup"))?;
        path.segments.push(syn::PathSegment::from(ident));
    }
    Ok(path)
}

fn resolve_type_through_aliases(
    cur_rel: &str,
    ty: &Type,
    crate_index: &CrateIndex,
    depth: usize,
) -> Type {
    if depth >= 8 {
        return ty.clone();
    }
    let Type::Path(tp) = ty else {
        return ty.clone();
    };
    if tp.qself.is_some() {
        return ty.clone();
    }
    let segs: Vec<String> = tp
        .path
        .segments
        .iter()
        .map(|s| s.ident.to_string())
        .collect();
    if let Some(alias_key) = crate_index.resolve_non_fn_key(cur_rel, &segs) {
        if let Some(alias_def) = crate_index.type_aliases.get(&alias_key) {
            return resolve_type_through_aliases(
                &alias_key.0,
                &alias_def.ty,
                crate_index,
                depth + 1,
            );
        }
    }
    ty.clone()
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DbVecItemKind {
    None,
    ObjectRow,
    PositionalRow,
}

fn vec_item_is_positional_row(
    rel: &str,
    item_ty: &Type,
    crate_index: &CrateIndex,
    parsed_files: &BTreeMap<String, syn::File>,
) -> bool {
    let resolved = resolve_type_through_aliases(rel, item_ty, crate_index, 0);
    match resolved {
        Type::Tuple(_) | Type::Array(_) => true,
        Type::Path(tp) => {
            if tp.path.segments.last().is_some_and(|s| s.ident == "Vec") {
                return true;
            }
            let segs: Vec<String> = tp
                .path
                .segments
                .iter()
                .map(|s| s.ident.to_string())
                .collect();
            if let Some(raw_key) = crate_index.resolve_non_fn_key(rel, &segs) {
                let canon_key = follow_error_type_aliases(raw_key, crate_index);
                if let Some(items) = items_for_mod_key(parsed_files, &canon_key.0) {
                    return items.iter().any(|item| match item {
                        Item::Struct(s)
                            if s.ident == canon_key.1
                                && !is_cfg_test_attrs(&s.attrs)
                                && eval_cfg_attrs_for_host(
                                    &s.attrs,
                                    &crate_index.enabled_features,
                                ) =>
                        {
                            matches!(s.fields, Fields::Unnamed(_))
                        }
                        _ => false,
                    });
                }
            }
            false
        }
        _ => false,
    }
}

fn fn_db_vec_item_kind(
    f: &ItemFn,
    cur_rel: &str,
    crate_index: &CrateIndex,
    parsed_files: &BTreeMap<String, syn::File>,
) -> DbVecItemKind {
    let ReturnType::Type(_, ret_ty) = &f.sig.output else {
        return DbVecItemKind::None;
    };
    let classify = |rel: &str, ty: &Type| -> DbVecItemKind {
        let resolved = resolve_type_through_aliases(rel, ty, crate_index, 0);
        let Type::Path(tp) = resolved else {
            return DbVecItemKind::None;
        };
        let Some(last) = tp.path.segments.last() else {
            return DbVecItemKind::None;
        };
        if last.ident != "Vec" {
            return DbVecItemKind::None;
        }
        if let PathArguments::AngleBracketed(ab) = &last.arguments {
            if let Some(GenericArgument::Type(elem_ty)) = ab.args.first() {
                if vec_item_is_positional_row(rel, elem_ty, crate_index, parsed_files) {
                    return DbVecItemKind::PositionalRow;
                }
            }
        }
        DbVecItemKind::ObjectRow
    };
    if let Some(expanded) = crate_index.expand_result_type(cur_rel, ret_ty) {
        return expanded
            .ok_parts
            .last()
            .map_or(DbVecItemKind::None, |(rel, ty)| classify(rel, ty));
    }
    classify(cur_rel, ret_ty)
}

fn fn_returns_unit_ok(f: &ItemFn, cur_rel: &str, crate_index: &CrateIndex) -> bool {
    let ReturnType::Type(_, ret_ty) = &f.sig.output else {
        return true;
    };
    let is_unit = |rel: &str, ty: &Type| -> bool {
        let resolved = resolve_type_through_aliases(rel, ty, crate_index, 0);
        matches!(resolved, Type::Tuple(t) if t.elems.is_empty())
    };
    if let Some(expanded) = crate_index.expand_result_type(cur_rel, ret_ty) {
        return expanded
            .ok_parts
            .last()
            .is_some_and(|(rel, ty)| is_unit(rel, ty));
    }
    is_unit(cur_rel, ret_ty)
}

fn rewrite_database_fn(
    f: &mut ItemFn,
    cur_rel: &str,
    op: &str,
    resource: &str,
    module: &DoorModule,
    crate_index: &CrateIndex,
    parsed_files: &BTreeMap<String, syn::File>,
) -> io::Result<()> {
    bind_wildcard_params(f);
    let params = fn_params(f)?;
    if params.len() != 2 {
        return Err(error("door-invalid-setup"));
    }
    validate_declared_param_count(module, op, params.len())?;
    let first = &params[0].0;
    let second = &params[1].0;
    let vec_kind = fn_db_vec_item_kind(f, cur_rel, crate_index, parsed_files);
    let returns_unit = fn_returns_unit_ok(f, cur_rel, crate_index);
    let ask_call = match (op, vec_kind) {
        ("execute", _) => {
            quote!(crate::pdd_door::try_sql_execute_err(#resource, &#first, &#second))
        }
        ("local_query", _) | (_, DbVecItemKind::None) => {
            quote!(crate::pdd_door::try_local_query_err(#resource, &#first, &#second))
        }
        (_, DbVecItemKind::PositionalRow) => {
            quote!(crate::pdd_door::try_sql_rows_err(#resource, &#first, &#second))
        }
        (_, DbVecItemKind::ObjectRow) => {
            quote!(crate::pdd_door::try_sql_err(#resource, &#first, &#second))
        }
    };
    let ok_expr = if returns_unit {
        quote!(())
    } else {
        quote!(crate::pdd_door::serde_json::from_value(__pdd_val).unwrap())
    };
    if let Some(fn_err_key) = function_result_err_key(f, cur_rel, crate_index) {
        let matched_errors = matching_errors_for_fn(
            fn_err_key.as_ref(),
            &module.errors,
            crate_index,
            parsed_files,
            cur_rel,
        )?;
        let returns_door_call_error = function_result_is_door_call_error(f, cur_rel, crate_index);
        let has_matched_errors = !matched_errors.is_empty();
        let err_branch = if has_matched_errors {
            let mut arms = Vec::new();
            for (code, info) in matched_errors {
                let ctor = error_construct_expr(&info)?;
                arms.push(quote!(#code => #ctor));
            }
            quote! {
                Err(match __pdd_err.code.as_str() {
                    #(#arms,)*
                    other => panic!("undeclared-door-error:{}", other),
                })
            }
        } else if returns_door_call_error {
            quote!(Err(__pdd_err))
        } else {
            swap_unmatched_err_expr(f)
        };
        f.block = parse_quote!({
            match #ask_call {
                Ok(__pdd_val) => Ok(#ok_expr),
                Err(__pdd_err) => {
                    if !__pdd_err.declared {
                        panic!("undeclared-door-error:{}", __pdd_err.code);
                    }
                    #err_branch
                }
            }
        });
    } else {
        f.block = parse_quote!({
            match #ask_call {
                Ok(__pdd_val) => #ok_expr,
                Err(__pdd_err) => panic!("undeclared-door-error:{}", __pdd_err.code),
            }
        });
    }
    Ok(())
}

fn rewrite_prompt_fn(
    f: &mut ItemFn,
    cur_rel: &str,
    prompt: &str,
    op: &str,
    module: &DoorModule,
    crate_index: &CrateIndex,
    parsed_files: &BTreeMap<String, syn::File>,
) -> io::Result<()> {
    bind_wildcard_params(f);
    let params = fn_params(f)?;
    let total = params.len();
    let structured_single_arg = total == 1 && module.operations.get(op).is_some_and(Vec::is_empty);
    if !structured_single_arg {
        validate_declared_param_count(module, op, total)?;
    }
    let ask = if structured_single_arg {
        let only_name = &params[0].0;
        quote! {
            crate::pdd_door::ask(
                "invoke",
                crate::pdd_door::serde_json::json!({
                    "prompt": #prompt,
                    "op": #op,
                    "input": crate::pdd_door::serde_json::json!(#only_name),
                }),
            )
        }
    } else {
        let mut inserts = Vec::new();
        for (idx, (name, ty)) in params.iter().enumerate() {
            let key = json_key_for_param(module, op, idx, total, name);
            if option_inner_type(ty).is_some() {
                inserts.push(quote! {
                    if let Some(ref __pdd_v) = #name {
                        __pdd_input.insert(#key.to_string(), crate::pdd_door::serde_json::json!(__pdd_v));
                    }
                });
            } else {
                inserts.push(quote! {
                    __pdd_input.insert(#key.to_string(), crate::pdd_door::serde_json::json!(#name));
                });
            }
        }
        quote! {
            {
                let mut __pdd_input = crate::pdd_door::serde_json::Map::new();
                #(#inserts)*
                crate::pdd_door::ask(
                    "invoke",
                    crate::pdd_door::serde_json::json!({
                        "prompt": #prompt,
                        "op": #op,
                        "input": crate::pdd_door::serde_json::Value::Object(__pdd_input),
                    }),
                )
            }
        }
    };

    let returns_unit = fn_returns_unit_ok(f, cur_rel, crate_index);
    let ok_expr = if returns_unit {
        quote!(())
    } else {
        quote!(crate::pdd_door::serde_json::from_value(__pdd_val).unwrap())
    };
    if let Some(fn_err_key) = function_result_err_key(f, cur_rel, crate_index) {
        let matched_errors = matching_errors_for_fn(
            fn_err_key.as_ref(),
            &module.errors,
            crate_index,
            parsed_files,
            cur_rel,
        )?;
        let returns_door_call_error = function_result_is_door_call_error(f, cur_rel, crate_index);
        let has_matched_errors = !matched_errors.is_empty();
        let err_branch = if has_matched_errors {
            let mut arms = Vec::new();
            for (code, info) in matched_errors {
                let ctor = error_construct_expr(&info)?;
                arms.push(quote!(#code => #ctor));
            }
            quote! {
                Err(match __pdd_err.code.as_str() {
                    #(#arms,)*
                    other => panic!("undeclared-door-error:{}", other),
                })
            }
        } else if returns_door_call_error {
            quote!(Err(__pdd_err))
        } else {
            swap_unmatched_err_expr(f)
        };
        // Only hand a nested error to caller code when the Host explicitly marked `declared: true`.
        f.block = parse_quote!({
            match #ask {
                Ok(__pdd_val) => Ok(#ok_expr),
                Err(__pdd_err) => {
                    if !__pdd_err.declared {
                        panic!("undeclared-door-error:{}", __pdd_err.code);
                    }
                    #err_branch
                }
            }
        });
    } else if returns_unit {
        f.block = parse_quote!({
            let _ = #ask.unwrap();
        });
    } else {
        f.block = parse_quote!({
            crate::pdd_door::serde_json::from_value(#ask.unwrap()).unwrap()
        });
    }
    Ok(())
}

fn type_contains_impl_trait(ty: &Type) -> bool {
    match ty {
        Type::ImplTrait(_) => true,
        Type::Path(tp) => tp.path.segments.iter().any(|seg| match &seg.arguments {
            PathArguments::AngleBracketed(ab) => ab.args.iter().any(|a| match a {
                GenericArgument::Type(t) => type_contains_impl_trait(t),
                _ => false,
            }),
            PathArguments::Parenthesized(p) => {
                p.inputs.iter().any(type_contains_impl_trait)
                    || matches!(&p.output, ReturnType::Type(_, out) if type_contains_impl_trait(out))
            }
            PathArguments::None => false,
        }),
        Type::Reference(r) => type_contains_impl_trait(&r.elem),
        Type::Tuple(t) => t.elems.iter().any(type_contains_impl_trait),
        Type::Slice(s) => type_contains_impl_trait(&s.elem),
        Type::Array(a) => type_contains_impl_trait(&a.elem),
        Type::Paren(p) => type_contains_impl_trait(&p.elem),
        Type::Group(g) => type_contains_impl_trait(&g.elem),
        _ => false,
    }
}

fn swap_unmatched_err_expr(f: &ItemFn) -> TokenStream {
    if let ReturnType::Type(_, ret_ty) = &f.sig.output {
        if !type_contains_impl_trait(ret_ty) {
            return quote! {{
                use crate::pdd_door::{
                    __PddBuildErrFromString as _,
                    __PddBuildErrPanic as _,
                };
                (&&crate::pdd_door::__PddErrTarget::<#ret_ty>(::std::marker::PhantomData))
                    .__pdd_make_err(__pdd_err.code)
            }};
        }
    }
    quote!(panic!("undeclared-door-error:{}", __pdd_err.code))
}

fn finish_reply_autoref(call_expr: TokenStream) -> TokenStream {
    quote! {{
        use crate::pdd_door::{
            __PddIntoReplyResultAny as _,
            __PddIntoReplyResultDisplay as _,
            __PddIntoReplyValue as _,
        };
        (&&&crate::pdd_door::__PddRetWrap(::std::cell::Cell::new(
            ::std::option::Option::Some(#call_expr),
        )))
        .__pdd_into_reply()
    }}
}

fn build_dispatch_fallback_arm(
    f: &ItemFn,
    cur_rel: &str,
    op: Option<&str>,
    module: &DoorModule,
    crate_index: &CrateIndex,
    parsed_files: &BTreeMap<String, syn::File>,
) -> io::Result<TokenStream> {
    let params = fn_params(f)?;
    let ident = &f.sig.ident;
    let mut reads = Vec::new();
    let mut passes = Vec::new();
    match params.as_slice() {
        [(_, p_ty), (_, o_ty), (_, i_ty)] => {
            let pass_str = |ty: &Type, val: TokenStream| match ty {
                Type::Reference(_) => val,
                _ => quote!(#val.to_string()),
            };
            passes.push(pass_str(p_ty, quote!(__pdd_prompt)));
            passes.push(pass_str(o_ty, quote!(__pdd_op)));
            let (owned_ty, mode) = deserialize_type_for_param(i_ty);
            let arg_ident = format_ident!("__pdd_arg_in");
            let mut_kw = if mode.needs_mut() {
                quote!(mut)
            } else {
                quote!()
            };
            reads.push(quote! {
                let #mut_kw #arg_ident: #owned_ty = crate::pdd_door::serde_json::from_value(__pdd_input.clone())
                    .map_err(|_| crate::pdd_door::DoorReplyError::undeclared())?;
            });
            passes.push(mode.pass_expr(&arg_ident));
        }
        [(_, o_ty), (_, i_ty)] => {
            let pass_str = |ty: &Type, val: TokenStream| match ty {
                Type::Reference(_) => val,
                _ => quote!(#val.to_string()),
            };
            passes.push(pass_str(o_ty, quote!(__pdd_op)));
            let (owned_ty, mode) = deserialize_type_for_param(i_ty);
            let arg_ident = format_ident!("__pdd_arg_in");
            let mut_kw = if mode.needs_mut() {
                quote!(mut)
            } else {
                quote!()
            };
            reads.push(quote! {
                let #mut_kw #arg_ident: #owned_ty = crate::pdd_door::serde_json::from_value(__pdd_input.clone())
                    .map_err(|_| crate::pdd_door::DoorReplyError::undeclared())?;
            });
            passes.push(mode.pass_expr(&arg_ident));
        }
        _ => return Err(error("door-invalid-setup")),
    }
    let call_expr = quote!(#ident(#(#passes),*));
    let matched_errors = if let Some(fn_err_key) = function_result_err_key(f, cur_rel, crate_index)
    {
        matching_errors_for_fn(
            fn_err_key.as_ref(),
            &module.errors,
            crate_index,
            parsed_files,
            cur_rel,
        )?
    } else {
        Vec::new()
    };
    let body = if !matched_errors.is_empty() {
        let mut arms = Vec::new();
        for (code, info) in matched_errors {
            arms.push(error_reply_match_arm(code, &info));
        }
        quote! {
            let __pdd_out = #call_expr.map_err(|__pdd_e| match __pdd_e {
                #(#arms,)*
                _ => crate::pdd_door::DoorReplyError::undeclared(),
            })?;
            crate::pdd_door::serde_json::to_value(__pdd_out)
                .map_err(|_| crate::pdd_door::DoorReplyError::undeclared())
        }
    } else {
        finish_reply_autoref(call_expr)
    };
    let cfg_attrs = extract_cfg_attrs(&f.attrs);
    let pat = match op {
        Some(op_name) => quote!(#op_name),
        None => quote!(_),
    };
    Ok(quote! {
        #(#cfg_attrs)*
        #pat => {
            #(#reads)*
            #body
        }
    })
}

#[allow(clippy::too_many_arguments)]
fn build_callable_arm(
    f: &ItemFn,
    cur_rel: &str,
    match_pat: Option<&str>,
    param_op: Option<&str>,
    module: &DoorModule,
    crate_index: &CrateIndex,
    parsed_files: &BTreeMap<String, syn::File>,
    structured_override: bool,
    use_fn_param_names: bool,
) -> io::Result<TokenStream> {
    let params = fn_params(f)?;
    let total = params.len();
    let structured_single_arg = total == 1
        && (structured_override
            || param_op.is_some_and(|name| module.operations.get(name).is_some_and(Vec::is_empty)));
    let mut reads = Vec::new();
    let mut passes = Vec::new();

    if structured_single_arg {
        let (_, ty) = &params[0];
        let binding = format_ident!("__pdd_arg_0");
        let (owned_ty, mode) = deserialize_type_for_param(ty);
        let mut_kw = if mode.needs_mut() {
            quote!(mut)
        } else {
            quote!()
        };
        if mode.is_option() {
            reads.push(quote! {
                let #mut_kw #binding: #owned_ty = match __pdd_input {
                    crate::pdd_door::serde_json::Value::Null => ::std::option::Option::None,
                    __pdd_v => crate::pdd_door::serde_json::from_value(__pdd_v.clone())
                        .map_err(|_| crate::pdd_door::DoorReplyError::undeclared())?,
                };
            });
        } else {
            reads.push(quote! {
                let #mut_kw #binding: #owned_ty = crate::pdd_door::serde_json::from_value(__pdd_input.clone())
                    .map_err(|_| crate::pdd_door::DoorReplyError::undeclared())?;
            });
        }
        passes.push(mode.pass_expr(&binding));
    } else {
        if !use_fn_param_names {
            if let Some(op_name) = param_op {
                validate_declared_param_count(module, op_name, total)?;
            }
        }
        for (idx, (name, ty)) in params.iter().enumerate() {
            let key = if use_fn_param_names {
                ident_json_key(name)
            } else {
                match param_op {
                    Some(op_name) => json_key_for_param(module, op_name, idx, total, name),
                    None => ident_json_key(name),
                }
            };
            let binding = format_ident!("__pdd_arg_{idx}");
            let (owned_ty, mode) = deserialize_type_for_param(ty);
            let mut_kw = if mode.needs_mut() {
                quote!(mut)
            } else {
                quote!()
            };
            if mode.is_option() {
                reads.push(quote! {
                    let #mut_kw #binding: #owned_ty = match __pdd_input.get(#key) {
                        ::std::option::Option::None
                        | ::std::option::Option::Some(crate::pdd_door::serde_json::Value::Null) => ::std::option::Option::None,
                        ::std::option::Option::Some(__pdd_v) => crate::pdd_door::serde_json::from_value(__pdd_v.clone())
                            .map_err(|_| crate::pdd_door::DoorReplyError::undeclared())?,
                    };
                });
            } else {
                reads.push(quote! {
                    let #mut_kw #binding: #owned_ty = match __pdd_input.get(#key) {
                        ::std::option::Option::Some(__pdd_v) => crate::pdd_door::serde_json::from_value(__pdd_v.clone())
                            .map_err(|_| crate::pdd_door::DoorReplyError::undeclared())?,
                        ::std::option::Option::None => {
                            return ::std::result::Result::Err(crate::pdd_door::DoorReplyError::undeclared());
                        }
                    };
                });
            }
            passes.push(mode.pass_expr(&binding));
        }
    }

    let ident = &f.sig.ident;
    let call_expr = quote!(#ident(#(#passes),*));
    let matched_errors = if let Some(fn_err_key) = function_result_err_key(f, cur_rel, crate_index)
    {
        matching_errors_for_fn(
            fn_err_key.as_ref(),
            &module.errors,
            crate_index,
            parsed_files,
            cur_rel,
        )?
    } else {
        Vec::new()
    };
    let body = if !matched_errors.is_empty() {
        let mut arms = Vec::new();
        for (code, info) in matched_errors {
            arms.push(error_reply_match_arm(code, &info));
        }
        quote! {
            let __pdd_out = #call_expr.map_err(|__pdd_e| match __pdd_e {
                #(#arms,)*
                _ => crate::pdd_door::DoorReplyError::undeclared(),
            })?;
            crate::pdd_door::serde_json::to_value(__pdd_out)
                .map_err(|_| crate::pdd_door::DoorReplyError::undeclared())
        }
    } else {
        finish_reply_autoref(call_expr)
    };

    let cfg_attrs = extract_cfg_attrs(&f.attrs);
    let pat = match match_pat {
        Some(op_name) => quote!(#op_name),
        None => quote!(_),
    };
    Ok(quote! {
        #(#cfg_attrs)*
        #pat => {
            #(#reads)*
            #body
        }
    })
}

fn eval_cfg_meta_for_host(meta: &syn::Meta, enabled_features: &BTreeSet<String>) -> Option<bool> {
    match meta {
        syn::Meta::Path(p) => {
            if p.is_ident("unix") {
                Some(cfg!(unix))
            } else if p.is_ident("windows") {
                Some(cfg!(windows))
            } else if p.is_ident("test") || p.is_ident("doc") {
                Some(false)
            } else if p.is_ident("debug_assertions") {
                Some(true)
            } else {
                None
            }
        }
        syn::Meta::NameValue(nv) => {
            let val = match &nv.value {
                syn::Expr::Lit(syn::ExprLit {
                    lit: syn::Lit::Str(s),
                    ..
                }) => s.value(),
                _ => return None,
            };
            if nv.path.is_ident("target_os") {
                Some(val == std::env::consts::OS)
            } else if nv.path.is_ident("target_family") {
                Some(val == std::env::consts::FAMILY)
            } else if nv.path.is_ident("target_arch") {
                Some(val == std::env::consts::ARCH)
            } else if nv.path.is_ident("target_pointer_width") {
                let width = if cfg!(target_pointer_width = "64") {
                    "64"
                } else if cfg!(target_pointer_width = "32") {
                    "32"
                } else {
                    "16"
                };
                Some(val == width)
            } else if nv.path.is_ident("target_endian") {
                let endian = if cfg!(target_endian = "little") {
                    "little"
                } else {
                    "big"
                };
                Some(val == endian)
            } else if nv.path.is_ident("feature") {
                Some(enabled_features.contains(&val))
            } else {
                None
            }
        }
        syn::Meta::List(list) => {
            let parsed = list.parse_args_with(
                syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
            );
            let Ok(items) = parsed else {
                return None;
            };
            if list.path.is_ident("all") {
                let mut saw_unknown = false;
                for m in &items {
                    match eval_cfg_meta_for_host(m, enabled_features) {
                        Some(false) => return Some(false),
                        None => saw_unknown = true,
                        Some(true) => {}
                    }
                }
                if saw_unknown {
                    None
                } else {
                    Some(true)
                }
            } else if list.path.is_ident("any") {
                let mut saw_unknown = false;
                for m in &items {
                    match eval_cfg_meta_for_host(m, enabled_features) {
                        Some(true) => return Some(true),
                        None => saw_unknown = true,
                        Some(false) => {}
                    }
                }
                if saw_unknown {
                    None
                } else {
                    Some(false)
                }
            } else if list.path.is_ident("not") {
                match items.first() {
                    Some(m) => eval_cfg_meta_for_host(m, enabled_features).map(|b| !b),
                    None => None,
                }
            } else {
                None
            }
        }
    }
}

fn eval_nested_cfg_in_meta(meta: &syn::Meta, enabled_features: &BTreeSet<String>) -> bool {
    match meta {
        syn::Meta::List(list) if list.path.is_ident("cfg") => {
            if let Ok(inner) = list.parse_args::<syn::Meta>() {
                if eval_cfg_meta_for_host(&inner, enabled_features) == Some(false) {
                    return false;
                }
            }
            true
        }
        syn::Meta::List(list) if list.path.is_ident("cfg_attr") => {
            if let Ok(args) = list.parse_args_with(
                syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
            ) {
                let mut iter = args.iter();
                if let Some(cond) = iter.next() {
                    if eval_cfg_meta_for_host(cond, enabled_features) == Some(true) {
                        for nested in iter {
                            if !eval_nested_cfg_in_meta(nested, enabled_features) {
                                return false;
                            }
                        }
                    }
                }
            }
            true
        }
        _ => true,
    }
}

fn eval_cfg_attrs_for_host(attrs: &[Attribute], enabled_features: &BTreeSet<String>) -> bool {
    for attr in attrs {
        if attr.path().is_ident("cfg") {
            if let Ok(inner) = attr.parse_args::<syn::Meta>() {
                if eval_cfg_meta_for_host(&inner, enabled_features) == Some(false) {
                    return false;
                }
            }
        } else if attr.path().is_ident("cfg_attr")
            && !eval_nested_cfg_in_meta(&attr.meta, enabled_features)
        {
            return false;
        }
    }
    true
}

fn attrs_forbid_lint(attrs: &[Attribute], lint_name: &str) -> bool {
    for attr in attrs {
        if !attr.path().is_ident("forbid") {
            continue;
        }
        if let Ok(list) = attr.parse_args_with(
            syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
        ) {
            for meta in &list {
                if meta.path().is_ident(lint_name) {
                    return true;
                }
            }
        }
    }
    false
}

fn expand_feature_into(
    feats_map: &BTreeMap<String, Vec<String>>,
    feat: &str,
    enabled: &mut BTreeSet<String>,
) {
    let mut stack = vec![feat.to_owned()];
    while let Some(f) = stack.pop() {
        if enabled.insert(f.clone()) {
            if let Some(children) = feats_map.get(&f) {
                for c in children {
                    if !c.starts_with("dep:") && !c.contains('/') {
                        stack.push(c.clone());
                    }
                }
            }
        }
    }
}

fn parse_manifest_features_map(bytes: &[u8]) -> BTreeMap<String, Vec<String>> {
    let Ok(text) = std::str::from_utf8(bytes) else {
        return BTreeMap::new();
    };
    let Ok(doc) = toml::from_str::<toml::Value>(text) else {
        return BTreeMap::new();
    };
    doc.get("features")
        .and_then(toml::Value::as_table)
        .map(|tbl| {
            tbl.iter()
                .map(|(k, v)| {
                    let list = v
                        .as_array()
                        .map(|arr| {
                            arr.iter()
                                .filter_map(toml::Value::as_str)
                                .map(str::to_owned)
                                .collect()
                        })
                        .unwrap_or_default();
                    (k.clone(), list)
                })
                .collect()
        })
        .unwrap_or_default()
}

#[derive(Default)]
struct ParentDepFeatureSpec {
    any_default_features: bool,
    saw_explicit_entry: bool,
    extra_features: BTreeSet<String>,
}

fn cargo_target_key_matches_host(target_key: &str, enabled_features: &BTreeSet<String>) -> bool {
    let trimmed = target_key.trim();
    if let Some(inner) = trimmed
        .strip_prefix("cfg(")
        .and_then(|s| s.strip_suffix(')'))
    {
        if let Ok(meta) = syn::parse_str::<syn::Meta>(inner) {
            return eval_cfg_meta_for_host(&meta, enabled_features) != Some(false);
        }
        return true;
    }
    let lower = trimmed.to_ascii_lowercase();
    if lower.contains("windows") && !cfg!(target_os = "windows") {
        return false;
    }
    if (lower.contains("apple-darwin") || lower.contains("macos")) && !cfg!(target_os = "macos") {
        return false;
    }
    if lower.contains("linux") && !cfg!(target_os = "linux") {
        return false;
    }
    true
}

fn collect_parent_enabled_dep_features(
    source_bytes: &BTreeMap<String, Vec<u8>>,
    canon_project: &Path,
    mirrored_dep_dirs: &BTreeSet<String>,
    root_enabled_features: &BTreeSet<String>,
) -> BTreeMap<String, ParentDepFeatureSpec> {
    let mut out: BTreeMap<String, ParentDepFeatureSpec> = BTreeMap::new();
    if mirrored_dep_dirs.is_empty() {
        return out;
    }
    let root_ws_deps: Option<toml::map::Map<String, toml::Value>> = source_bytes
        .get("Cargo.toml")
        .and_then(|b| std::str::from_utf8(b).ok())
        .and_then(|t| toml::from_str::<toml::Value>(t).ok())
        .and_then(|d| {
            d.get("workspace")
                .and_then(|w| w.get("dependencies"))
                .and_then(toml::Value::as_table)
                .cloned()
        });
    let mut manifests: Vec<(Option<String>, PathBuf, &Vec<u8>)> = Vec::new();
    if let Some(root_b) = source_bytes.get("Cargo.toml") {
        manifests.push((None, canon_project.to_path_buf(), root_b));
    }
    for dep_dir in mirrored_dep_dirs {
        let rel = format!("{dep_dir}/Cargo.toml");
        if let Some(b) = source_bytes.get(&rel) {
            manifests.push((Some(dep_dir.clone()), canon_project.join(dep_dir), b));
        }
    }

    for _ in 0..4 {
        let prev_count: usize = out
            .values()
            .map(|s| {
                s.extra_features.len()
                    + usize::from(s.any_default_features)
                    + usize::from(s.saw_explicit_entry)
            })
            .sum();
        for (self_dep_rel, mdir, bytes) in &manifests {
            let Ok(text) = std::str::from_utf8(bytes) else {
                continue;
            };
            let Ok(doc) = toml::from_str::<toml::Value>(text) else {
                continue;
            };
            let parent_enabled: BTreeSet<String> = match self_dep_rel {
                None => root_enabled_features.clone(),
                Some(rel) => resolve_dep_enabled_features(bytes, out.get(rel)),
            };
            let mut dep_key_to_rel: BTreeMap<String, String> = BTreeMap::new();
            let mut record_dep_tbl =
                |dep_key: &str, dep_tbl: &toml::map::Map<String, toml::Value>| {
                    let ws_entry =
                        if dep_tbl.get("workspace").and_then(toml::Value::as_bool) == Some(true) {
                            root_ws_deps
                                .as_ref()
                                .and_then(|wd| wd.get(dep_key))
                                .and_then(toml::Value::as_table)
                        } else {
                            None
                        };
                    let path_base_and_str =
                        if let Some(p) = dep_tbl.get("path").and_then(toml::Value::as_str) {
                            Some((mdir.as_path(), p))
                        } else {
                            ws_entry
                                .and_then(|w| w.get("path"))
                                .and_then(toml::Value::as_str)
                                .map(|p| (canon_project, p))
                        };
                    let Some((base_dir, rel_p)) = path_base_and_str else {
                        return;
                    };
                    let Ok(canon_dep) =
                        fs::canonicalize(base_dir.join(rel_p)).map(strip_windows_verbatim)
                    else {
                        return;
                    };
                    let Ok(dep_rel_path) = canon_dep.strip_prefix(canon_project) else {
                        return;
                    };
                    let dep_rel = normalize_rel(&dep_rel_path.to_string_lossy());
                    if !mirrored_dep_dirs.contains(&dep_rel) {
                        return;
                    }
                    dep_key_to_rel.insert(dep_key.to_owned(), dep_rel.clone());
                    let spec = out.entry(dep_rel).or_default();
                    spec.saw_explicit_entry = true;
                    let ws_default = ws_entry
                        .and_then(|w| {
                            w.get("default-features")
                                .or_else(|| w.get("default_features"))
                        })
                        .and_then(toml::Value::as_bool)
                        .unwrap_or(true);
                    let local_default = dep_tbl
                        .get("default-features")
                        .or_else(|| dep_tbl.get("default_features"))
                        .and_then(toml::Value::as_bool)
                        .unwrap_or(ws_default);
                    if local_default {
                        spec.any_default_features = true;
                    }
                    for src_tbl in [ws_entry, Some(dep_tbl)].into_iter().flatten() {
                        if let Some(arr) = src_tbl.get("features").and_then(toml::Value::as_array) {
                            for v in arr {
                                if let Some(s) = v.as_str() {
                                    spec.extra_features.insert(s.to_owned());
                                }
                            }
                        }
                    }
                };
            for section in ["dependencies", "build-dependencies"] {
                if let Some(tbl) = doc.get(section).and_then(toml::Value::as_table) {
                    for (k, v) in tbl {
                        if let Some(dt) = v.as_table() {
                            record_dep_tbl(k, dt);
                        }
                    }
                }
            }
            if let Some(targets) = doc.get("target").and_then(toml::Value::as_table) {
                for (tk, tv) in targets {
                    if !cargo_target_key_matches_host(tk, &parent_enabled) {
                        continue;
                    }
                    if let Some(tbl) = tv.get("dependencies").and_then(toml::Value::as_table) {
                        for (k, v) in tbl {
                            if let Some(dt) = v.as_table() {
                                record_dep_tbl(k, dt);
                            }
                        }
                    }
                }
            }
            let feats_map = parse_manifest_features_map(bytes);
            for enabled_feat in &parent_enabled {
                if let Some(entries) = feats_map.get(enabled_feat) {
                    for entry in entries {
                        if let Some((raw_dep, fwd_feat)) = entry.split_once('/') {
                            let dep_key = raw_dep.strip_suffix('?').unwrap_or(raw_dep);
                            if let Some(dep_rel) = dep_key_to_rel.get(dep_key) {
                                out.entry(dep_rel.clone())
                                    .or_default()
                                    .extra_features
                                    .insert(fwd_feat.to_owned());
                            }
                        }
                    }
                }
            }
        }
        let next_count: usize = out
            .values()
            .map(|s| {
                s.extra_features.len()
                    + usize::from(s.any_default_features)
                    + usize::from(s.saw_explicit_entry)
            })
            .sum();
        if next_count == prev_count {
            break;
        }
    }
    out
}

fn resolve_dep_enabled_features(
    dep_manifest_bytes: &[u8],
    parent_spec: Option<&ParentDepFeatureSpec>,
) -> BTreeSet<String> {
    let feats_map = parse_manifest_features_map(dep_manifest_bytes);
    let mut enabled = BTreeSet::new();
    let enable_defaults = parent_spec
        .map(|s| !s.saw_explicit_entry || s.any_default_features)
        .unwrap_or(true);
    if enable_defaults && feats_map.contains_key("default") {
        expand_feature_into(&feats_map, "default", &mut enabled);
    }
    if let Some(spec) = parent_spec {
        for feat in &spec.extra_features {
            expand_feature_into(&feats_map, feat, &mut enabled);
        }
    }
    enabled
}

fn resolved_dep_package_name<'a>(
    dep_key: &'a str,
    dep_val: &'a toml::Value,
    ws_deps: Option<&'a toml::map::Map<String, toml::Value>>,
) -> &'a str {
    if let Some(tbl) = dep_val.as_table() {
        if let Some(pkg) = tbl.get("package").and_then(toml::Value::as_str) {
            return pkg;
        }
        if tbl.get("workspace").and_then(toml::Value::as_bool) == Some(true) {
            if let Some(ws_pkg) = ws_deps
                .and_then(|wd| wd.get(dep_key))
                .and_then(toml::Value::as_table)
                .and_then(|wt| wt.get("package"))
                .and_then(toml::Value::as_str)
            {
                return ws_pkg;
            }
        }
    }
    dep_key
}

fn detect_serde_dep_names(
    manifest_bytes: Option<&Vec<u8>>,
    ws_deps: Option<&toml::map::Map<String, toml::Value>>,
) -> (String, String) {
    let mut serde_key = "serde".to_owned();
    let mut sj_key = "serde_json".to_owned();
    let Some(bytes) = manifest_bytes else {
        return (serde_key, sj_key);
    };
    let Ok(text) = std::str::from_utf8(bytes) else {
        return (serde_key, sj_key);
    };
    let Ok(doc) = toml::from_str::<toml::Value>(text) else {
        return (serde_key, sj_key);
    };
    if let Some(deps) = doc.get("dependencies").and_then(toml::Value::as_table) {
        if !deps
            .get("serde")
            .is_some_and(|v| resolved_dep_package_name("serde", v, ws_deps) == "serde")
        {
            for (k, v) in deps {
                if resolved_dep_package_name(k, v, ws_deps) == "serde" {
                    serde_key = k.clone();
                    break;
                }
            }
        }
        if !deps
            .get("serde_json")
            .is_some_and(|v| resolved_dep_package_name("serde_json", v, ws_deps) == "serde_json")
        {
            for (k, v) in deps {
                if resolved_dep_package_name(k, v, ws_deps) == "serde_json" {
                    sj_key = k.clone();
                    break;
                }
            }
        }
    }
    (serde_key, sj_key)
}

fn inspect_manifest_features(
    manifest_bytes: Option<&Vec<u8>>,
    serde_dep_key: &str,
    serde_json_dep_key: &str,
) -> (
    BTreeSet<String>,
    BTreeSet<String>,
    BTreeMap<String, Vec<String>>,
) {
    let mut enabled = BTreeSet::new();
    let mut serde_opt_features = BTreeSet::new();
    let Some(bytes) = manifest_bytes else {
        return (enabled, serde_opt_features, BTreeMap::new());
    };
    let feats_map = parse_manifest_features_map(bytes);
    if feats_map.contains_key("default") {
        expand_feature_into(&feats_map, "default", &mut enabled);
    }

    let serde_keys = [serde_dep_key, serde_json_dep_key];
    let is_safe_serde_entry = |entry: &str, feats: &BTreeMap<String, Vec<String>>| -> bool {
        if feats.contains_key(entry) {
            return true;
        }
        serde_keys.iter().any(|&k| {
            entry == k
                || entry.strip_prefix("dep:") == Some(k)
                || entry
                    .strip_prefix(k)
                    .is_some_and(|rest| rest.starts_with('/') || rest.starts_with("?/"))
        })
    };
    for (fname, entries) in &feats_map {
        if fname == "default" {
            continue;
        }
        let mut visited = BTreeSet::new();
        let mut stack = vec![fname.clone()];
        let mut safe = true;
        while let Some(cur) = stack.pop() {
            if !visited.insert(cur.clone()) {
                continue;
            }
            if let Some(list) = feats_map.get(&cur) {
                for e in list {
                    if !is_safe_serde_entry(e, &feats_map) {
                        safe = false;
                        break;
                    }
                    if feats_map.contains_key(e) {
                        stack.push(e.clone());
                    }
                }
            }
            if !safe {
                break;
            }
        }
        if safe && (fname.contains("serde") || !entries.is_empty()) {
            serde_opt_features.insert(fname.clone());
        }
    }
    if let Some(deps) = std::str::from_utf8(bytes)
        .ok()
        .and_then(|text| toml::from_str::<toml::Value>(text).ok())
        .as_ref()
        .and_then(|doc| doc.get("dependencies"))
        .and_then(toml::Value::as_table)
    {
        for dep_name in serde_keys {
            if deps
                .get(dep_name)
                .and_then(toml::Value::as_table)
                .and_then(|t| t.get("optional"))
                .and_then(toml::Value::as_bool)
                == Some(true)
            {
                serde_opt_features.insert(dep_name.to_owned());
            }
        }
    }
    (enabled, serde_opt_features, feats_map)
}

fn scan_derive_meta_for_serde(
    meta_list: &syn::MetaList,
    ser_aliases: &BTreeSet<String>,
    de_aliases: &BTreeSet<String>,
    has_serialize: &mut bool,
    has_deserialize: &mut bool,
) {
    let _ = meta_list.parse_nested_meta(|meta| {
        if let Some(last) = meta.path.segments.last() {
            let ident = last.ident.to_string();
            if ident == "Serialize" || ser_aliases.contains(&ident) {
                *has_serialize = true;
            }
            if ident == "Deserialize" || de_aliases.contains(&ident) {
                *has_deserialize = true;
            }
        }
        Ok(())
    });
}

fn collect_serde_cfg_features_from_attrs(
    attrs: &[Attribute],
    ser_aliases: &BTreeSet<String>,
    de_aliases: &BTreeSet<String>,
    enabled_features: &BTreeSet<String>,
    serde_opt_features: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    for attr in attrs {
        if !attr.path().is_ident("cfg_attr") {
            continue;
        }
        let Ok(args) = attr.parse_args_with(
            syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
        ) else {
            continue;
        };
        let mut iter = args.iter();
        let Some(cond) = iter.next() else {
            continue;
        };
        let syn::Meta::NameValue(nv) = cond else {
            continue;
        };
        if !nv.path.is_ident("feature") {
            continue;
        }
        let syn::Expr::Lit(syn::ExprLit {
            lit: syn::Lit::Str(feat_lit),
            ..
        }) = &nv.value
        else {
            continue;
        };
        let feat = feat_lit.value();
        if enabled_features.contains(&feat) || !serde_opt_features.contains(&feat) {
            continue;
        }
        let mut has_s = false;
        let mut has_d = false;
        for inner in iter {
            if let syn::Meta::List(ml) = inner {
                if ml.path.is_ident("derive") {
                    scan_derive_meta_for_serde(ml, ser_aliases, de_aliases, &mut has_s, &mut has_d);
                } else if ml.path.is_ident("serde") {
                    has_s = true;
                }
            }
        }
        if has_s || has_d {
            out.insert(feat);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_needed_boundary_serde_features_in_items(
    items: &[Item],
    mod_key: &str,
    boundary_reqs: &BoundarySerdeReqs,
    manual_ser: &BTreeSet<TypeKey>,
    manual_de: &BTreeSet<TypeKey>,
    crate_index: &CrateIndex,
    enabled_features: &BTreeSet<String>,
    serde_opt_features: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    let (ser_aliases, de_aliases) = serde_derive_aliases_in_mod(mod_key, crate_index);
    for item in items {
        match item {
            Item::Struct(s) if !is_cfg_test_attrs(&s.attrs) => {
                let key = (mod_key.to_owned(), s.ident.to_string());
                if (boundary_reqs.need_ser.contains(&key) && !manual_ser.contains(&key))
                    || (boundary_reqs.need_de.contains(&key) && !manual_de.contains(&key))
                {
                    collect_serde_cfg_features_from_attrs(
                        &s.attrs,
                        &ser_aliases,
                        &de_aliases,
                        enabled_features,
                        serde_opt_features,
                        out,
                    );
                    for field in &s.fields {
                        collect_serde_cfg_features_from_attrs(
                            &field.attrs,
                            &ser_aliases,
                            &de_aliases,
                            enabled_features,
                            serde_opt_features,
                            out,
                        );
                    }
                }
            }
            Item::Enum(e) if !is_cfg_test_attrs(&e.attrs) => {
                let key = (mod_key.to_owned(), e.ident.to_string());
                if (boundary_reqs.need_ser.contains(&key) && !manual_ser.contains(&key))
                    || (boundary_reqs.need_de.contains(&key) && !manual_de.contains(&key))
                {
                    collect_serde_cfg_features_from_attrs(
                        &e.attrs,
                        &ser_aliases,
                        &de_aliases,
                        enabled_features,
                        serde_opt_features,
                        out,
                    );
                    for var in &e.variants {
                        collect_serde_cfg_features_from_attrs(
                            &var.attrs,
                            &ser_aliases,
                            &de_aliases,
                            enabled_features,
                            serde_opt_features,
                            out,
                        );
                        for field in &var.fields {
                            collect_serde_cfg_features_from_attrs(
                                &field.attrs,
                                &ser_aliases,
                                &de_aliases,
                                enabled_features,
                                serde_opt_features,
                                out,
                            );
                        }
                    }
                }
            }
            Item::Mod(m) if !is_cfg_test_attrs(&m.attrs) => {
                if let Some((_, sub_items)) = &m.content {
                    let child_key = format!("{mod_key}::{}", m.ident);
                    collect_needed_boundary_serde_features_in_items(
                        sub_items,
                        &child_key,
                        boundary_reqs,
                        manual_ser,
                        manual_de,
                        crate_index,
                        enabled_features,
                        serde_opt_features,
                        out,
                    );
                }
            }
            _ => {}
        }
    }
}

fn collect_needed_boundary_serde_features(
    parsed_files: &BTreeMap<String, syn::File>,
    boundary_reqs: &BoundarySerdeReqs,
    manual_ser: &BTreeSet<TypeKey>,
    manual_de: &BTreeSet<TypeKey>,
    crate_index: &CrateIndex,
    enabled_features: &BTreeSet<String>,
    serde_opt_features: &BTreeSet<String>,
) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    if serde_opt_features.is_empty() {
        return out;
    }
    for (rel, file) in parsed_files {
        collect_needed_boundary_serde_features_in_items(
            &file.items,
            rel,
            boundary_reqs,
            manual_ser,
            manual_de,
            crate_index,
            enabled_features,
            serde_opt_features,
            &mut out,
        );
    }
    out
}

fn meta_has_serde_crate_attr(meta: &syn::Meta, enabled_features: &BTreeSet<String>) -> bool {
    let syn::Meta::List(ml) = meta else {
        return false;
    };
    if ml.path.is_ident("serde") {
        if let Ok(nested) = ml.parse_args_with(
            syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
        ) {
            if nested
                .iter()
                .any(|m| matches!(m, syn::Meta::NameValue(nv) if nv.path.is_ident("crate")))
            {
                return true;
            }
        }
    } else if ml.path.is_ident("cfg_attr") {
        if let Ok(args) = ml.parse_args_with(
            syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
        ) {
            let mut iter = args.iter();
            if let Some(cond) = iter.next() {
                if eval_cfg_meta_for_host(cond, enabled_features) != Some(false) {
                    for inner in iter {
                        if meta_has_serde_crate_attr(inner, enabled_features) {
                            return true;
                        }
                    }
                }
            }
        }
    }
    false
}

fn has_serde_crate_attr(attrs: &[Attribute], enabled_features: &BTreeSet<String>) -> bool {
    attrs
        .iter()
        .any(|attr| meta_has_serde_crate_attr(&attr.meta, enabled_features))
}

fn ensure_serde_derives(
    attrs: &mut Vec<Attribute>,
    need_ser: bool,
    need_de: bool,
    ser_aliases: &BTreeSet<String>,
    de_aliases: &BTreeSet<String>,
    enabled_features: &BTreeSet<String>,
    serde_crate: &str,
) {
    let mut has_serialize = !need_ser;
    let mut has_deserialize = !need_de;
    fn scan_meta_for_active_serde_derives(
        meta: &syn::Meta,
        ser_aliases: &BTreeSet<String>,
        de_aliases: &BTreeSet<String>,
        enabled_features: &BTreeSet<String>,
        has_serialize: &mut bool,
        has_deserialize: &mut bool,
    ) {
        let syn::Meta::List(ml) = meta else {
            return;
        };
        if ml.path.is_ident("derive") {
            scan_derive_meta_for_serde(ml, ser_aliases, de_aliases, has_serialize, has_deserialize);
        } else if ml.path.is_ident("cfg_attr") {
            if let Ok(args) = ml.parse_args_with(
                syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
            ) {
                let mut iter = args.iter();
                if let Some(cond) = iter.next() {
                    if eval_cfg_meta_for_host(cond, enabled_features) == Some(true) {
                        for inner in iter {
                            scan_meta_for_active_serde_derives(
                                inner,
                                ser_aliases,
                                de_aliases,
                                enabled_features,
                                has_serialize,
                                has_deserialize,
                            );
                        }
                    }
                }
            }
        }
    }
    for attr in attrs.iter() {
        scan_meta_for_active_serde_derives(
            &attr.meta,
            ser_aliases,
            de_aliases,
            enabled_features,
            &mut has_serialize,
            &mut has_deserialize,
        );
    }
    let injected = !(has_serialize && has_deserialize);
    let derive_attr: Option<Attribute> = if serde_crate == "serde" {
        match (has_serialize, has_deserialize) {
            (true, true) => None,
            (false, false) => {
                Some(parse_quote!(#[derive(::serde::Serialize, ::serde::Deserialize)]))
            }
            (false, true) => Some(parse_quote!(#[derive(::serde::Serialize)])),
            (true, false) => Some(parse_quote!(#[derive(::serde::Deserialize)])),
        }
    } else if injected {
        let sc_ident = format_ident!("{}", serde_crate);
        match (has_serialize, has_deserialize) {
            (true, true) => None,
            (false, false) => {
                Some(parse_quote!(#[derive(::#sc_ident::Serialize, ::#sc_ident::Deserialize)]))
            }
            (false, true) => Some(parse_quote!(#[derive(::#sc_ident::Serialize)])),
            (true, false) => Some(parse_quote!(#[derive(::#sc_ident::Deserialize)])),
        }
    } else {
        None
    };
    if let Some(attr_to_add) = derive_attr {
        let insert_pos = attrs
            .iter()
            .position(|a| {
                a.path().is_ident("serde")
                    || (a.path().is_ident("cfg_attr")
                        && a.to_token_stream().to_string().contains("serde"))
            })
            .unwrap_or(attrs.len());
        attrs.insert(insert_pos, attr_to_add);
        if serde_crate != "serde" && !has_serde_crate_attr(attrs, enabled_features) {
            let crate_path_str = format!("::{serde_crate}");
            attrs.push(parse_quote!(#[serde(crate = #crate_path_str)]));
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum NameBinding {
    StdRoot,
    StdSystemTime,
    StdTimeMod,
    Other,
}

fn collect_inline_mod_entries<'a>(
    base_segs: &[String],
    items: &'a [Item],
    out: &mut Vec<(Vec<String>, &'a [Item])>,
) {
    for item in items {
        if let Item::Mod(m) = item {
            if is_cfg_test_attrs(&m.attrs) {
                continue;
            }
            if let Some((_, sub_items)) = &m.content {
                let mut child_segs = base_segs.to_vec();
                child_segs.push(m.ident.to_string());
                out.push((child_segs.clone(), sub_items.as_slice()));
                collect_inline_mod_entries(&child_segs, sub_items, out);
            }
        }
    }
}

fn build_crate_time_scopes_with_root(
    parsed_files: &BTreeMap<String, syn::File>,
    lib_root: &str,
    overrides: &BTreeMap<String, Vec<String>>,
    enabled_features: &BTreeSet<String>,
) -> BTreeMap<Vec<String>, BTreeMap<String, NameBinding>> {
    let mut crate_scopes: BTreeMap<Vec<String>, BTreeMap<String, NameBinding>> = BTreeMap::new();
    let mut entries: Vec<(Vec<String>, &[Item])> = Vec::new();
    for (rel, file) in parsed_files {
        if rel.as_str() == "src/main.rs" || rel.starts_with("src/bin/") {
            continue;
        }
        let mod_segs = mod_segments_for_rel_with_overrides(rel, lib_root, overrides);
        entries.push((mod_segs.clone(), file.items.as_slice()));
        collect_inline_mod_entries(&mod_segs, &file.items, &mut entries);
    }
    entries.sort_by_key(|(segs, _)| segs.len());

    for _ in 0..4 {
        let mut changed = false;
        for (mod_segs, items) in &entries {
            let rewriter = ClockRewriter::for_module(mod_segs, &crate_scopes, enabled_features);
            let scope = rewriter.collect_scope_from_items(items);
            if crate_scopes.get(mod_segs) != Some(&scope) {
                crate_scopes.insert(mod_segs.clone(), scope);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    crate_scopes
}

#[derive(Clone)]
struct IncludeSiteScope {
    cur_mod_segs: Vec<String>,
    mod_scopes: Vec<BTreeMap<String, NameBinding>>,
    scopes: Vec<BTreeMap<String, NameBinding>>,
}

#[derive(Default)]
struct ClockRewriter {
    scopes: Vec<BTreeMap<String, NameBinding>>,
    mod_scopes: Vec<BTreeMap<String, NameBinding>>,
    cur_mod_segs: Vec<String>,
    crate_scopes: BTreeMap<Vec<String>, BTreeMap<String, NameBinding>>,
    enabled_features: BTreeSet<String>,
    use_external_clock: bool,
    cur_file_dir: String,
    include_site_scopes: BTreeMap<String, IncludeSiteScope>,
}

impl ClockRewriter {
    fn for_module(
        mod_segs: &[String],
        crate_scopes: &BTreeMap<Vec<String>, BTreeMap<String, NameBinding>>,
        enabled_features: &BTreeSet<String>,
    ) -> Self {
        Self::new_with_mode(mod_segs, crate_scopes, enabled_features, false)
    }

    fn for_module_external(
        mod_segs: &[String],
        crate_scopes: &BTreeMap<Vec<String>, BTreeMap<String, NameBinding>>,
        enabled_features: &BTreeSet<String>,
    ) -> Self {
        Self::new_with_mode(mod_segs, crate_scopes, enabled_features, true)
    }

    fn new_with_mode(
        mod_segs: &[String],
        crate_scopes: &BTreeMap<Vec<String>, BTreeMap<String, NameBinding>>,
        enabled_features: &BTreeSet<String>,
        use_external_clock: bool,
    ) -> Self {
        let mut mod_scopes = Vec::with_capacity(mod_segs.len());
        for depth in 0..mod_segs.len() {
            mod_scopes.push(
                crate_scopes
                    .get(&mod_segs[..depth])
                    .cloned()
                    .unwrap_or_default(),
            );
        }
        Self {
            scopes: Vec::new(),
            mod_scopes,
            cur_mod_segs: mod_segs.to_vec(),
            crate_scopes: crate_scopes.clone(),
            enabled_features: enabled_features.clone(),
            use_external_clock,
            cur_file_dir: String::new(),
            include_site_scopes: BTreeMap::new(),
        }
    }

    fn set_file_rel(&mut self, file_rel: &str) {
        self.cur_file_dir = Path::new(file_rel)
            .parent()
            .map(|p| normalize_rel(&p.to_string_lossy()))
            .unwrap_or_default();
    }

    fn take_include_site_scopes(&mut self) -> BTreeMap<String, IncludeSiteScope> {
        std::mem::take(&mut self.include_site_scopes)
    }

    fn apply_include_site_scope(&mut self, site: &IncludeSiteScope) {
        self.cur_mod_segs = site.cur_mod_segs.clone();
        self.mod_scopes = site.mod_scopes.clone();
        self.scopes = site.scopes.clone();
    }

    fn resolve_binding(&self, name: &str) -> Option<NameBinding> {
        for scope in self.scopes.iter().rev() {
            if let Some(&binding) = scope.get(name) {
                return Some(binding);
            }
        }
        None
    }

    fn resolve_super_scope(&self, super_count: usize) -> Option<&BTreeMap<String, NameBinding>> {
        self.mod_scopes
            .len()
            .checked_sub(super_count)
            .and_then(|idx| self.mod_scopes.get(idx))
    }

    fn resolve_path_binding(
        &self,
        segs: &[String],
        has_leading_colon: bool,
        local: Option<&BTreeMap<String, NameBinding>>,
    ) -> Option<NameBinding> {
        if segs.is_empty() {
            return None;
        }
        if matches!(segs, [a] if a == "std") {
            let std_shadowed = !has_leading_colon
                && (local.and_then(|m| m.get("std")).copied() == Some(NameBinding::Other)
                    || self.resolve_binding("std") == Some(NameBinding::Other));
            return if std_shadowed {
                None
            } else {
                Some(NameBinding::StdRoot)
            };
        }
        if matches!(segs, [a, b, c] if a == "std" && b == "time" && c == "SystemTime") {
            let std_shadowed = !has_leading_colon
                && (local.and_then(|m| m.get("std")).copied() == Some(NameBinding::Other)
                    || self.resolve_binding("std") == Some(NameBinding::Other));
            return if std_shadowed {
                None
            } else {
                Some(NameBinding::StdSystemTime)
            };
        }
        if matches!(segs, [a, b] if a == "std" && b == "time") {
            let std_shadowed = !has_leading_colon
                && (local.and_then(|m| m.get("std")).copied() == Some(NameBinding::Other)
                    || self.resolve_binding("std") == Some(NameBinding::Other));
            return if std_shadowed {
                None
            } else {
                Some(NameBinding::StdTimeMod)
            };
        }
        if has_leading_colon {
            return None;
        }
        if segs[0] == "super" {
            let super_count = segs.iter().take_while(|s| s.as_str() == "super").count();
            let rest = &segs[super_count..];
            if rest.is_empty() {
                return None;
            }
            if let Some(ancestor) = self.resolve_super_scope(super_count) {
                match rest {
                    [item] => {
                        if let Some(&b) = ancestor.get(item) {
                            return Some(b);
                        }
                    }
                    [mod_alias, item]
                        if item == "SystemTime"
                            && ancestor.get(mod_alias) == Some(&NameBinding::StdTimeMod) =>
                    {
                        return Some(NameBinding::StdSystemTime);
                    }
                    _ => {}
                }
            }
            if let Some(base_len) = self.cur_mod_segs.len().checked_sub(super_count) {
                let mut abs = self.cur_mod_segs[..base_len].to_vec();
                abs.extend_from_slice(rest);
                return resolve_crate_relative_time_binding(&abs, &self.crate_scopes);
            }
            return None;
        }
        if segs[0] == "crate" {
            return resolve_crate_relative_time_binding(&segs[1..], &self.crate_scopes);
        }
        if segs[0] == "self" {
            let rest = &segs[1..];
            if let Some(cur) = local.or_else(|| self.scopes.first()) {
                match rest {
                    [item] => {
                        if let Some(&b) = cur.get(item) {
                            return Some(b);
                        }
                    }
                    [mod_alias, item]
                        if item == "SystemTime"
                            && cur.get(mod_alias) == Some(&NameBinding::StdTimeMod) =>
                    {
                        return Some(NameBinding::StdSystemTime);
                    }
                    _ => {}
                }
            }
            if !rest.is_empty() {
                let mut abs = self.cur_mod_segs.clone();
                abs.extend_from_slice(rest);
                return resolve_crate_relative_time_binding(&abs, &self.crate_scopes);
            }
            return None;
        }
        let lookup = |name: &str| {
            local
                .and_then(|m| m.get(name).copied())
                .or_else(|| self.resolve_binding(name))
        };
        match segs {
            [a] => lookup(a),
            [a, b] if b == "time" && lookup(a) == Some(NameBinding::StdRoot) => {
                Some(NameBinding::StdTimeMod)
            }
            [a, b] if b == "SystemTime" && lookup(a) == Some(NameBinding::StdTimeMod) => {
                Some(NameBinding::StdSystemTime)
            }
            [a, b, c]
                if b == "time" && c == "SystemTime" && lookup(a) == Some(NameBinding::StdRoot) =>
            {
                Some(NameBinding::StdSystemTime)
            }
            _ if segs.len() >= 2 => {
                // Direct child module path (e.g., `clocks::SystemTime::now()` inside `src/lib.rs`).
                let item = segs.last().unwrap();
                let mut child_mod = self.cur_mod_segs.clone();
                child_mod.extend_from_slice(&segs[..segs.len() - 1]);
                if let Some(binding) = self
                    .crate_scopes
                    .get(&child_mod)
                    .and_then(|m| m.get(item))
                    .copied()
                {
                    return Some(binding);
                }
                if segs.len() >= 3 && item == "SystemTime" {
                    let mod_alias = &segs[segs.len() - 2];
                    let mut parent_mod = self.cur_mod_segs.clone();
                    parent_mod.extend_from_slice(&segs[..segs.len() - 2]);
                    if self
                        .crate_scopes
                        .get(&parent_mod)
                        .and_then(|m| m.get(mod_alias))
                        == Some(&NameBinding::StdTimeMod)
                    {
                        return Some(NameBinding::StdSystemTime);
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn matches_std_now_segments(&self, segs: &[String], has_leading_colon: bool) -> bool {
        if segs.len() < 2 || segs.last().map(String::as_str) != Some("now") {
            return false;
        }
        self.resolve_path_binding(&segs[..segs.len() - 1], has_leading_colon, None)
            == Some(NameBinding::StdSystemTime)
    }

    fn resolve_type_system_time(&self, ty: &Type, local: &BTreeMap<String, NameBinding>) -> bool {
        let Type::Path(tp) = ty else {
            return false;
        };
        if tp.qself.is_some() {
            return false;
        }
        let segs: Vec<String> = tp
            .path
            .segments
            .iter()
            .map(|s| s.ident.to_string())
            .collect();
        self.resolve_path_binding(&segs, tp.path.leading_colon.is_some(), Some(local))
            == Some(NameBinding::StdSystemTime)
    }

    fn collect_scope_from_items(&self, items: &[Item]) -> BTreeMap<String, NameBinding> {
        let mut scope = BTreeMap::new();
        // Pass 0: local definitions (`struct`, `enum`, `mod`, `trait`, `fn`, etc.) that shadow.
        for item in items {
            if !matches!(item, Item::Type(_) | Item::Use(_)) {
                self.record_item_in_scope(item, &mut scope);
            }
        }
        // Fixed-point passes for `use` imports AND `type` aliases so declaration order
        // (e.g. `use t::SystemTime; use std::time as t;`) does not matter.
        for _ in 0..8 {
            let before = scope.clone();
            for item in items {
                if matches!(item, Item::Use(_)) {
                    self.record_item_in_scope(item, &mut scope);
                }
            }
            for item in items {
                if let Item::Type(t) = item {
                    if is_cfg_test_attrs(&t.attrs)
                        || !eval_cfg_attrs_for_host(&t.attrs, &self.enabled_features)
                    {
                        continue;
                    }
                    let binding = if self.resolve_type_system_time(&t.ty, &scope) {
                        NameBinding::StdSystemTime
                    } else {
                        NameBinding::Other
                    };
                    scope.insert(t.ident.to_string(), binding);
                }
            }
            if scope == before {
                break;
            }
        }
        scope
    }

    fn collect_scope_from_stmts(&self, stmts: &[Stmt]) -> BTreeMap<String, NameBinding> {
        let items: Vec<Item> = stmts
            .iter()
            .filter_map(|stmt| match stmt {
                Stmt::Item(item) => Some(item.clone()),
                _ => None,
            })
            .collect();
        self.collect_scope_from_items(&items)
    }

    fn record_item_in_scope(&self, item: &Item, scope: &mut BTreeMap<String, NameBinding>) {
        match item {
            Item::Struct(s)
                if !is_cfg_test_attrs(&s.attrs)
                    && eval_cfg_attrs_for_host(&s.attrs, &self.enabled_features) =>
            {
                scope.insert(s.ident.to_string(), NameBinding::Other);
            }
            Item::Enum(e)
                if !is_cfg_test_attrs(&e.attrs)
                    && eval_cfg_attrs_for_host(&e.attrs, &self.enabled_features) =>
            {
                scope.insert(e.ident.to_string(), NameBinding::Other);
            }
            Item::Type(t)
                if !is_cfg_test_attrs(&t.attrs)
                    && eval_cfg_attrs_for_host(&t.attrs, &self.enabled_features) =>
            {
                let binding = if self.resolve_type_system_time(&t.ty, scope) {
                    NameBinding::StdSystemTime
                } else {
                    NameBinding::Other
                };
                scope.insert(t.ident.to_string(), binding);
            }
            Item::Mod(m)
                if !is_cfg_test_attrs(&m.attrs)
                    && eval_cfg_attrs_for_host(&m.attrs, &self.enabled_features) =>
            {
                scope.insert(m.ident.to_string(), NameBinding::Other);
            }
            Item::Use(u)
                if !is_cfg_test_attrs(&u.attrs)
                    && eval_cfg_attrs_for_host(&u.attrs, &self.enabled_features) =>
            {
                let mut prefix = Vec::new();
                collect_use_time_bindings(
                    &u.tree,
                    u.leading_colon.is_some(),
                    &mut prefix,
                    scope,
                    &self.scopes,
                    &self.cur_mod_segs,
                    &self.mod_scopes,
                    &self.crate_scopes,
                );
            }
            _ => {}
        }
    }

    fn match_qself_in_tokens(&self, trees: &[TokenTree], start: usize) -> Option<usize> {
        if !matches!(trees.get(start), Some(TokenTree::Punct(p)) if p.as_char() == '<') {
            return None;
        }
        let mut pos = start + 1;
        let has_leading = is_double_colon(trees, pos);
        if has_leading {
            pos += 2;
        }
        let mut segs = Vec::new();
        while let Some(TokenTree::Ident(ident)) = trees.get(pos) {
            segs.push(ident.to_string());
            pos += 1;
            if is_double_colon(trees, pos) && segs.len() < 8 {
                pos += 2;
            } else {
                break;
            }
        }
        if segs.is_empty()
            || !matches!(trees.get(pos), Some(TokenTree::Punct(p)) if p.as_char() == '>')
        {
            return None;
        }
        pos += 1;
        if !is_double_colon(trees, pos) {
            return None;
        }
        pos += 2;
        if !matches!(trees.get(pos), Some(TokenTree::Ident(id)) if id == "now") {
            return None;
        }
        pos += 1;
        if self.resolve_path_binding(&segs, has_leading, None) == Some(NameBinding::StdSystemTime) {
            return Some(pos - start);
        }
        None
    }

    fn rewrite_token_stream(&mut self, stream: TokenStream) -> TokenStream {
        let trees: Vec<TokenTree> = stream.into_iter().collect();
        let mut out: Vec<TokenTree> = Vec::with_capacity(trees.len());
        let mut i = 0usize;
        while i < trees.len() {
            // Preserve token-inspecting macros (e.g. nested `stringify!(SystemTime::now())`) verbatim.
            if let Some(TokenTree::Ident(mac_id)) = trees.get(i) {
                if matches!(
                    mac_id.to_string().as_str(),
                    "stringify"
                        | "concat"
                        | "env"
                        | "option_env"
                        | "include_str"
                        | "include_bytes"
                        | "file"
                        | "line"
                        | "column"
                        | "module_path"
                ) && matches!(trees.get(i + 1), Some(TokenTree::Punct(p)) if p.as_char() == '!')
                    && matches!(trees.get(i + 2), Some(TokenTree::Group(_)))
                {
                    out.push(trees[i].clone());
                    out.push(trees[i + 1].clone());
                    out.push(trees[i + 2].clone());
                    i += 3;
                    continue;
                }
            }
            let preceded_by_colon = i >= 2 && is_double_colon(&trees, i - 2);
            if !preceded_by_colon {
                if let Some(consumed) = self
                    .match_qself_in_tokens(&trees, i)
                    .or_else(|| self.match_path_in_tokens(&trees, i))
                {
                    let replacement: TokenStream = if self.use_external_clock {
                        quote!(::pdd_door_clock::system_time_now)
                    } else {
                        quote!(crate::pdd_door::system_time_now)
                    };
                    out.extend(replacement);
                    i += consumed;
                    continue;
                }
            }
            match &trees[i] {
                TokenTree::Group(g) => {
                    if g.delimiter() == proc_macro2::Delimiter::Brace {
                        if let Ok(mut block) = syn::parse2::<syn::Block>(TokenStream::from(
                            TokenTree::Group(g.clone()),
                        )) {
                            self.visit_block_mut(&mut block);
                            out.extend(block.to_token_stream());
                            i += 1;
                            continue;
                        }
                    }
                    let inner = self.rewrite_token_stream(g.stream());
                    let mut ng = Group::new(g.delimiter(), inner);
                    ng.set_span(g.span());
                    out.push(TokenTree::Group(ng));
                }
                other => out.push(other.clone()),
            }
            i += 1;
        }
        out.into_iter().collect()
    }

    fn match_path_in_tokens(&self, trees: &[TokenTree], start: usize) -> Option<usize> {
        let mut pos = start;
        let has_leading = is_double_colon(trees, pos);
        if has_leading {
            pos += 2;
        }
        let mut segs = Vec::new();
        while let Some(TokenTree::Ident(ident)) = trees.get(pos) {
            segs.push(ident.to_string());
            pos += 1;
            if segs.len() <= 8 && self.matches_std_now_segments(&segs, has_leading) {
                return Some(pos - start);
            }
            if is_double_colon(trees, pos) && segs.len() < 8 {
                pos += 2;
            } else {
                break;
            }
        }
        None
    }
}

fn is_double_colon(trees: &[TokenTree], idx: usize) -> bool {
    matches!(
        (trees.get(idx), trees.get(idx + 1)),
        (Some(TokenTree::Punct(p1)), Some(TokenTree::Punct(p2)))
            if p1.as_char() == ':' && p1.spacing() == Spacing::Joint && p2.as_char() == ':'
    )
}

fn resolve_crate_relative_time_binding(
    abs: &[String],
    crate_scopes: &BTreeMap<Vec<String>, BTreeMap<String, NameBinding>>,
) -> Option<NameBinding> {
    if abs.is_empty() {
        return None;
    }
    let item = abs.last().unwrap();
    let mod_prefix = &abs[..abs.len() - 1];
    if let Some(&binding) = crate_scopes.get(mod_prefix).and_then(|m| m.get(item)) {
        return Some(binding);
    }
    if abs.len() >= 2 && item == "time" {
        let root_alias = &abs[abs.len() - 2];
        let parent_prefix = &abs[..abs.len() - 2];
        if crate_scopes
            .get(parent_prefix)
            .and_then(|m| m.get(root_alias))
            == Some(&NameBinding::StdRoot)
        {
            return Some(NameBinding::StdTimeMod);
        }
    }
    if abs.len() >= 2 && item == "SystemTime" {
        let mod_alias = &abs[abs.len() - 2];
        let parent_prefix = &abs[..abs.len() - 2];
        if crate_scopes
            .get(parent_prefix)
            .and_then(|m| m.get(mod_alias))
            == Some(&NameBinding::StdTimeMod)
        {
            return Some(NameBinding::StdSystemTime);
        }
    }
    if abs.len() >= 3 && item == "SystemTime" && abs[abs.len() - 2] == "time" {
        let root_alias = &abs[abs.len() - 3];
        let parent_prefix = &abs[..abs.len() - 3];
        if crate_scopes
            .get(parent_prefix)
            .and_then(|m| m.get(root_alias))
            == Some(&NameBinding::StdRoot)
        {
            return Some(NameBinding::StdSystemTime);
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn resolve_use_time_target(
    full: &[String],
    leading_colon: bool,
    local_scope: &BTreeMap<String, NameBinding>,
    enclosing_scopes: &[BTreeMap<String, NameBinding>],
    cur_mod_segs: &[String],
    mod_scopes: &[BTreeMap<String, NameBinding>],
    crate_scopes: &BTreeMap<Vec<String>, BTreeMap<String, NameBinding>>,
) -> NameBinding {
    let lookup_lexical = |name: &str| -> Option<NameBinding> {
        local_scope.get(name).copied().or_else(|| {
            enclosing_scopes
                .iter()
                .rev()
                .find_map(|s| s.get(name).copied())
        })
    };
    let std_shadowed = !leading_colon && matches!(lookup_lexical("std"), Some(NameBinding::Other));
    match full {
        [a] if a == "std" && !std_shadowed => NameBinding::StdRoot,
        [a, b, c] if a == "std" && b == "time" && c == "SystemTime" && !std_shadowed => {
            NameBinding::StdSystemTime
        }
        [a, b] if a == "std" && b == "time" && !std_shadowed => NameBinding::StdTimeMod,
        [alias, b, c]
            if b == "time"
                && c == "SystemTime"
                && lookup_lexical(alias) == Some(NameBinding::StdRoot) =>
        {
            NameBinding::StdSystemTime
        }
        [alias, b] if b == "time" && lookup_lexical(alias) == Some(NameBinding::StdRoot) => {
            NameBinding::StdTimeMod
        }
        [alias, c]
            if c == "SystemTime" && lookup_lexical(alias) == Some(NameBinding::StdTimeMod) =>
        {
            NameBinding::StdSystemTime
        }
        _ if full.first().map(String::as_str) == Some("super") => {
            let super_count = full.iter().take_while(|s| s.as_str() == "super").count();
            let rest = &full[super_count..];
            if let Some(ancestor) = mod_scopes
                .len()
                .checked_sub(super_count)
                .and_then(|idx| mod_scopes.get(idx))
            {
                match rest {
                    [item] => {
                        if let Some(&b) = ancestor.get(item) {
                            return b;
                        }
                    }
                    [mod_alias, item]
                        if item == "SystemTime"
                            && ancestor.get(mod_alias) == Some(&NameBinding::StdTimeMod) =>
                    {
                        return NameBinding::StdSystemTime;
                    }
                    _ => {}
                }
            }
            if let Some(base_len) = cur_mod_segs.len().checked_sub(super_count) {
                let mut abs = cur_mod_segs[..base_len].to_vec();
                abs.extend_from_slice(rest);
                if let Some(b) = resolve_crate_relative_time_binding(&abs, crate_scopes) {
                    return b;
                }
            }
            NameBinding::Other
        }
        _ if full.first().map(String::as_str) == Some("crate") => {
            resolve_crate_relative_time_binding(&full[1..], crate_scopes)
                .unwrap_or(NameBinding::Other)
        }
        _ if full.first().map(String::as_str) == Some("self") => {
            let mut abs = cur_mod_segs.to_vec();
            abs.extend_from_slice(&full[1..]);
            resolve_crate_relative_time_binding(&abs, crate_scopes).unwrap_or(NameBinding::Other)
        }
        _ if full.len() >= 2 => {
            let mut abs = cur_mod_segs.to_vec();
            abs.extend_from_slice(full);
            resolve_crate_relative_time_binding(&abs, crate_scopes).unwrap_or(NameBinding::Other)
        }
        _ => NameBinding::Other,
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_use_time_bindings(
    tree: &UseTree,
    leading_colon: bool,
    prefix: &mut Vec<String>,
    scope: &mut BTreeMap<String, NameBinding>,
    enclosing_scopes: &[BTreeMap<String, NameBinding>],
    cur_mod_segs: &[String],
    mod_scopes: &[BTreeMap<String, NameBinding>],
    crate_scopes: &BTreeMap<Vec<String>, BTreeMap<String, NameBinding>>,
) {
    match tree {
        UseTree::Path(p) => {
            prefix.push(p.ident.to_string());
            collect_use_time_bindings(
                &p.tree,
                leading_colon,
                prefix,
                scope,
                enclosing_scopes,
                cur_mod_segs,
                mod_scopes,
                crate_scopes,
            );
            prefix.pop();
        }
        UseTree::Group(g) => {
            for item in &g.items {
                collect_use_time_bindings(
                    item,
                    leading_colon,
                    prefix,
                    scope,
                    enclosing_scopes,
                    cur_mod_segs,
                    mod_scopes,
                    crate_scopes,
                );
            }
        }
        UseTree::Name(n) => {
            let name = n.ident.to_string();
            let mut full = prefix.clone();
            if name != "self" {
                full.push(name.clone());
            }
            let bind_name = if name == "self" {
                full.last().cloned()
            } else {
                Some(name)
            };
            if let Some(bind) = bind_name {
                let binding = resolve_use_time_target(
                    &full,
                    leading_colon,
                    scope,
                    enclosing_scopes,
                    cur_mod_segs,
                    mod_scopes,
                    crate_scopes,
                );
                scope.insert(bind, binding);
            }
        }
        UseTree::Rename(r) => {
            let orig = r.ident.to_string();
            let alias = r.rename.to_string();
            let mut full = prefix.clone();
            if orig != "self" {
                full.push(orig);
            }
            let binding = resolve_use_time_target(
                &full,
                leading_colon,
                scope,
                enclosing_scopes,
                cur_mod_segs,
                mod_scopes,
                crate_scopes,
            );
            scope.insert(alias, binding);
        }
        UseTree::Glob(_) => {
            let apply_crate_glob = |abs: &[String], scope: &mut BTreeMap<String, NameBinding>| {
                if let Some(target) = crate_scopes.get(abs) {
                    for (k, &v) in target {
                        scope.entry(k.clone()).or_insert(v);
                    }
                } else if !abs.is_empty() {
                    let mod_alias = abs.last().unwrap();
                    let parent_prefix = &abs[..abs.len() - 1];
                    if crate_scopes
                        .get(parent_prefix)
                        .and_then(|m| m.get(mod_alias))
                        == Some(&NameBinding::StdTimeMod)
                    {
                        scope
                            .entry("SystemTime".into())
                            .or_insert(NameBinding::StdSystemTime);
                    }
                }
            };
            let std_shadowed = !leading_colon
                && matches!(
                    scope.get("std").copied().or_else(|| {
                        enclosing_scopes
                            .iter()
                            .rev()
                            .find_map(|s| s.get("std").copied())
                    }),
                    Some(NameBinding::Other)
                );
            let glob_is_time_mod = matches!(prefix.as_slice(), [a, b] if a == "std" && b == "time" && !std_shadowed)
                || matches!(
                    prefix.as_slice(),
                    [alias]
                        if scope
                            .get(alias)
                            .copied()
                            .or_else(|| {
                                enclosing_scopes
                                    .iter()
                                    .rev()
                                    .find_map(|sc| sc.get(alias).copied())
                            })
                            == Some(NameBinding::StdTimeMod)
                )
                || matches!(
                    prefix.as_slice(),
                    [alias, b]
                        if b == "time"
                            && scope
                                .get(alias)
                                .copied()
                                .or_else(|| {
                                    enclosing_scopes
                                        .iter()
                                        .rev()
                                        .find_map(|sc| sc.get(alias).copied())
                                })
                                == Some(NameBinding::StdRoot)
                );
            if glob_is_time_mod {
                scope
                    .entry("SystemTime".into())
                    .or_insert(NameBinding::StdSystemTime);
            } else if prefix.first().map(String::as_str) == Some("super") {
                let super_count = prefix.iter().take_while(|s| s.as_str() == "super").count();
                let rest = &prefix[super_count..];
                if rest.is_empty() {
                    if let Some(ancestor) = mod_scopes
                        .len()
                        .checked_sub(super_count)
                        .and_then(|idx| mod_scopes.get(idx))
                    {
                        for (k, &v) in ancestor {
                            scope.entry(k.clone()).or_insert(v);
                        }
                    }
                } else {
                    if let [mod_alias] = rest {
                        if mod_scopes
                            .len()
                            .checked_sub(super_count)
                            .and_then(|idx| mod_scopes.get(idx))
                            .and_then(|a| a.get(mod_alias))
                            == Some(&NameBinding::StdTimeMod)
                        {
                            scope
                                .entry("SystemTime".into())
                                .or_insert(NameBinding::StdSystemTime);
                        }
                    }
                    if let Some(base_len) = cur_mod_segs.len().checked_sub(super_count) {
                        let mut abs = cur_mod_segs[..base_len].to_vec();
                        abs.extend_from_slice(rest);
                        apply_crate_glob(&abs, scope);
                    }
                }
            } else if prefix.first().map(String::as_str) == Some("crate") {
                apply_crate_glob(&prefix[1..], scope);
            } else if prefix.first().map(String::as_str) == Some("self") {
                let mut abs = cur_mod_segs.to_vec();
                abs.extend_from_slice(&prefix[1..]);
                apply_crate_glob(&abs, scope);
            } else if !prefix.is_empty() {
                let mut abs = cur_mod_segs.to_vec();
                abs.extend_from_slice(prefix);
                apply_crate_glob(&abs, scope);
            }
        }
    }
}

impl VisitMut for ClockRewriter {
    fn visit_file_mut(&mut self, file: &mut syn::File) {
        let scope = self.collect_scope_from_items(&file.items);
        self.scopes.push(scope);
        visit_mut::visit_file_mut(self, file);
        self.scopes.pop();
    }

    fn visit_item_mod_mut(&mut self, item_mod: &mut syn::ItemMod) {
        if let Some((_, items)) = &item_mod.content {
            // Inline `mod foo { ... }` starts a fresh module namespace whose `super` is the enclosing module.
            let saved = std::mem::take(&mut self.scopes);
            let parent_mod_scope = saved.first().cloned().unwrap_or_default();
            self.mod_scopes.push(parent_mod_scope);
            self.cur_mod_segs.push(item_mod.ident.to_string());
            let scope = self.collect_scope_from_items(items);
            self.scopes.push(scope);
            visit_mut::visit_item_mod_mut(self, item_mod);
            self.cur_mod_segs.pop();
            self.mod_scopes.pop();
            self.scopes = saved;
        } else {
            visit_mut::visit_item_mod_mut(self, item_mod);
        }
    }

    fn visit_item_fn_mut(&mut self, f: &mut ItemFn) {
        let mut gen_scope = BTreeMap::new();
        for gp in &f.sig.generics.params {
            if let syn::GenericParam::Type(tp) = gp {
                gen_scope.insert(tp.ident.to_string(), NameBinding::Other);
            }
        }
        self.scopes.push(gen_scope);
        visit_mut::visit_item_fn_mut(self, f);
        self.scopes.pop();
    }

    fn visit_item_impl_mut(&mut self, imp: &mut syn::ItemImpl) {
        let mut gen_scope = BTreeMap::new();
        for gp in &imp.generics.params {
            if let syn::GenericParam::Type(tp) = gp {
                gen_scope.insert(tp.ident.to_string(), NameBinding::Other);
            }
        }
        self.scopes.push(gen_scope);
        visit_mut::visit_item_impl_mut(self, imp);
        self.scopes.pop();
    }

    fn visit_impl_item_fn_mut(&mut self, f: &mut syn::ImplItemFn) {
        let mut gen_scope = BTreeMap::new();
        for gp in &f.sig.generics.params {
            if let syn::GenericParam::Type(tp) = gp {
                gen_scope.insert(tp.ident.to_string(), NameBinding::Other);
            }
        }
        self.scopes.push(gen_scope);
        visit_mut::visit_impl_item_fn_mut(self, f);
        self.scopes.pop();
    }

    fn visit_item_trait_mut(&mut self, tr: &mut syn::ItemTrait) {
        let mut gen_scope = BTreeMap::new();
        for gp in &tr.generics.params {
            if let syn::GenericParam::Type(tp) = gp {
                gen_scope.insert(tp.ident.to_string(), NameBinding::Other);
            }
        }
        self.scopes.push(gen_scope);
        visit_mut::visit_item_trait_mut(self, tr);
        self.scopes.pop();
    }

    fn visit_trait_item_fn_mut(&mut self, f: &mut syn::TraitItemFn) {
        let mut gen_scope = BTreeMap::new();
        for gp in &f.sig.generics.params {
            if let syn::GenericParam::Type(tp) = gp {
                gen_scope.insert(tp.ident.to_string(), NameBinding::Other);
            }
        }
        self.scopes.push(gen_scope);
        visit_mut::visit_trait_item_fn_mut(self, f);
        self.scopes.pop();
    }

    fn visit_block_mut(&mut self, block: &mut Block) {
        let scope = self.collect_scope_from_stmts(&block.stmts);
        self.scopes.push(scope);
        visit_mut::visit_block_mut(self, block);
        self.scopes.pop();
    }

    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        visit_mut::visit_expr_mut(self, expr);
        if let Expr::Path(ep) = expr {
            let matched = if let Some(qself) = &ep.qself {
                qself.position == 0
                    && ep.path.segments.len() == 1
                    && ep.path.segments[0].ident == "now"
                    && match qself.ty.as_ref() {
                        Type::Path(tp) if tp.qself.is_none() => {
                            let ty_segs: Vec<String> = tp
                                .path
                                .segments
                                .iter()
                                .map(|s| s.ident.to_string())
                                .collect();
                            self.resolve_path_binding(
                                &ty_segs,
                                tp.path.leading_colon.is_some(),
                                None,
                            ) == Some(NameBinding::StdSystemTime)
                        }
                        _ => false,
                    }
            } else {
                let segs: Vec<String> = ep
                    .path
                    .segments
                    .iter()
                    .map(|s| s.ident.to_string())
                    .collect();
                let has_leading = ep.path.leading_colon.is_some();
                self.matches_std_now_segments(&segs, has_leading)
            };
            if matched {
                *expr = if self.use_external_clock {
                    parse_quote!(::pdd_door_clock::system_time_now)
                } else {
                    parse_quote!(crate::pdd_door::system_time_now)
                };
            }
        }
    }

    fn visit_macro_mut(&mut self, mac: &mut Macro) {
        visit_mut::visit_macro_mut(self, mac);
        let mac_name = mac
            .path
            .segments
            .last()
            .map(|s| s.ident.to_string())
            .unwrap_or_default();
        if mac_name == "include" {
            if let Ok(lit) = syn::parse2::<syn::LitStr>(mac.tokens.clone()) {
                if let Some(target_rel) = join_rel_path(&self.cur_file_dir, &lit.value()) {
                    self.include_site_scopes
                        .entry(target_rel)
                        .or_insert_with(|| IncludeSiteScope {
                            cur_mod_segs: self.cur_mod_segs.clone(),
                            mod_scopes: self.mod_scopes.clone(),
                            scopes: self.scopes.clone(),
                        });
                }
            }
            return;
        }
        if matches!(
            mac_name.as_str(),
            "stringify" | "concat" | "env" | "option_env" | "include_str" | "include_bytes"
        ) {
            return;
        }
        let rewritten = self.rewrite_token_stream(mac.tokens.clone());
        mac.tokens = rewritten;
    }
}

fn normalize_rel(s: &str) -> String {
    s.replace('\\', "/").trim_start_matches("./").to_owned()
}

fn is_safe_rel_path(rel: &str) -> bool {
    if rel.is_empty() || rel.len() > 1024 || rel.contains('\0') {
        return false;
    }
    if rel.starts_with('/') || rel.starts_with('\\') || rel.ends_with('/') || rel.ends_with('\\') {
        return false;
    }
    let bytes = rel.as_bytes();
    if bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' {
        return false;
    }
    let p = Path::new(rel);
    let mut any = false;
    for comp in p.components() {
        match comp {
            Component::Normal(_) => any = true,
            _ => return false,
        }
    }
    any
}

fn strip_windows_verbatim(path: PathBuf) -> PathBuf {
    #[cfg(windows)]
    {
        if let Some(s) = path.to_str() {
            if let Some(rest) = s.strip_prefix(r"\\?\UNC\") {
                return PathBuf::from(format!(r"\\{rest}"));
            }
            if let Some(rest) = s.strip_prefix(r"\\?\") {
                return PathBuf::from(rest);
            }
        }
    }
    path
}

const DOOR_RUST_RUNTIME: &str = r#"//! Generated by PDD Rust door adapter (`pdd.door.v2`).
#![allow(missing_docs, warnings, dead_code, unused_imports, unused_variables)]
use serde_json::{json, Map, Value};
use std::{
    cell::Cell,
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{BufRead, Read, Write},
    path::{Component, Path},
    sync::{Condvar, Mutex, OnceLock},
    time::{Duration, SystemTime, UNIX_EPOCH},
};

const VERSION: &str = "pdd.door.v2";
const FRAME_LIMIT: usize = 256 * 1024;
const MAX_SAFE_INT: u64 = 9_007_199_254_740_991;
const MAX_REENTRY_DEPTH: usize = 16;
const MAX_HASHED_FILES: usize = 256;
const MAX_HASHED_FILE_BYTES: u64 = 16 * 1024 * 1024;
const MAX_TOTAL_HASHED_BYTES: u64 = 32 * 1024 * 1024;

#[derive(Debug, Clone)]
pub struct DoorCallError {
    pub code: String,
    pub declared: bool,
    pub message: Option<String>,
    pub details: Option<Value>,
}

#[derive(Debug, Clone)]
pub struct DoorReplyError {
    pub code: String,
    pub explicit_declared: bool,
    pub message: Option<String>,
    pub details: Option<Value>,
}

impl DoorReplyError {
    pub fn declared(code: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            explicit_declared: true,
            message: None,
            details: None,
        }
    }

    pub fn declared_with(
        code: impl Into<String>,
        message: Option<String>,
        details: Option<Value>,
    ) -> Self {
        Self {
            code: code.into(),
            explicit_declared: true,
            message,
            details,
        }
    }

    pub fn from_display(text: String) -> Self {
        Self {
            code: text,
            explicit_declared: false,
            message: None,
            details: None,
        }
    }

    pub fn undeclared() -> Self {
        Self {
            code: "door-application-error".into(),
            explicit_declared: false,
            message: None,
            details: None,
        }
    }
}

pub struct __PddErrTarget<R>(pub ::std::marker::PhantomData<fn() -> R>);

pub trait __PddBuildErrFromString<R> {
    fn __pdd_make_err(&self, code: String) -> R;
}

impl<T, E: From<String>> __PddBuildErrFromString<::std::result::Result<T, E>>
    for &__PddErrTarget<::std::result::Result<T, E>>
{
    fn __pdd_make_err(&self, code: String) -> ::std::result::Result<T, E> {
        ::std::result::Result::Err(E::from(code))
    }
}

pub trait __PddBuildErrPanic<R> {
    fn __pdd_make_err(&self, code: String) -> R;
}

impl<R> __PddBuildErrPanic<R> for __PddErrTarget<R> {
    fn __pdd_make_err(&self, code: String) -> R {
        panic!("undeclared-door-error:{}", code);
    }
}

pub struct __PddRetWrap<T>(pub ::std::cell::Cell<::std::option::Option<T>>);

pub trait __PddIntoReplyResultDisplay {
    fn __pdd_into_reply(&self) -> ::std::result::Result<serde_json::Value, DoorReplyError>;
}

impl<T: serde::Serialize> __PddIntoReplyResultDisplay
    for &&__PddRetWrap<::std::result::Result<T, String>>
{
    fn __pdd_into_reply(&self) -> ::std::result::Result<serde_json::Value, DoorReplyError> {
        match self.0.take().unwrap() {
            ::std::result::Result::Ok(v) => {
                serde_json::to_value(v).map_err(|_| DoorReplyError::undeclared())
            }
            ::std::result::Result::Err(e) => {
                ::std::result::Result::Err(DoorReplyError::from_display(e))
            }
        }
    }
}

impl<T: serde::Serialize> __PddIntoReplyResultDisplay
    for &&__PddRetWrap<::std::result::Result<T, &str>>
{
    fn __pdd_into_reply(&self) -> ::std::result::Result<serde_json::Value, DoorReplyError> {
        match self.0.take().unwrap() {
            ::std::result::Result::Ok(v) => {
                serde_json::to_value(v).map_err(|_| DoorReplyError::undeclared())
            }
            ::std::result::Result::Err(e) => {
                ::std::result::Result::Err(DoorReplyError::from_display(e.to_owned()))
            }
        }
    }
}

impl<T: serde::Serialize> __PddIntoReplyResultDisplay
    for &&__PddRetWrap<::std::result::Result<T, ::std::borrow::Cow<'_, str>>>
{
    fn __pdd_into_reply(&self) -> ::std::result::Result<serde_json::Value, DoorReplyError> {
        match self.0.take().unwrap() {
            ::std::result::Result::Ok(v) => {
                serde_json::to_value(v).map_err(|_| DoorReplyError::undeclared())
            }
            ::std::result::Result::Err(e) => {
                ::std::result::Result::Err(DoorReplyError::from_display(e.into_owned()))
            }
        }
    }
}

impl<T: serde::Serialize> __PddIntoReplyResultDisplay
    for &&__PddRetWrap<::std::result::Result<T, DoorCallError>>
{
    fn __pdd_into_reply(&self) -> ::std::result::Result<serde_json::Value, DoorReplyError> {
        match self.0.take().unwrap() {
            ::std::result::Result::Ok(v) => {
                serde_json::to_value(v).map_err(|_| DoorReplyError::undeclared())
            }
            ::std::result::Result::Err(e) if e.declared => {
                ::std::result::Result::Err(DoorReplyError::declared_with(
                    e.code,
                    e.message,
                    e.details,
                ))
            }
            ::std::result::Result::Err(_) => {
                ::std::result::Result::Err(DoorReplyError::undeclared())
            }
        }
    }
}

pub trait __PddIntoReplyResultAny {
    fn __pdd_into_reply(&self) -> ::std::result::Result<serde_json::Value, DoorReplyError>;
}

impl<T: serde::Serialize, E> __PddIntoReplyResultAny
    for &__PddRetWrap<::std::result::Result<T, E>>
{
    fn __pdd_into_reply(&self) -> ::std::result::Result<serde_json::Value, DoorReplyError> {
        match self.0.take().unwrap() {
            ::std::result::Result::Ok(v) => {
                serde_json::to_value(v).map_err(|_| DoorReplyError::undeclared())
            }
            ::std::result::Result::Err(_) => {
                ::std::result::Result::Err(DoorReplyError::undeclared())
            }
        }
    }
}

pub trait __PddIntoReplyValue {
    fn __pdd_into_reply(&self) -> ::std::result::Result<serde_json::Value, DoorReplyError>;
}

impl<T: serde::Serialize> __PddIntoReplyValue for __PddRetWrap<T> {
    fn __pdd_into_reply(&self) -> ::std::result::Result<serde_json::Value, DoorReplyError> {
        serde_json::to_value(self.0.take().unwrap()).map_err(|_| DoorReplyError::undeclared())
    }
}

struct RuntimeConfig {
    fixed_time_str: Option<String>,
    fixed_time_sys: Option<SystemTime>,
    declared_errors: BTreeSet<String>,
    module_declared_errors: BTreeMap<String, BTreeSet<String>>,
}

struct WireState {
    stack: Vec<u64>,
    closed: BTreeSet<u64>,
    in_flight: BTreeMap<u64, usize>,
    wire_in_flight: bool,
    prev_id: u64,
    reentry_depth: usize,
}

static RUNTIME_CFG: OnceLock<RuntimeConfig> = OnceLock::new();
static WIRE_IN: OnceLock<Mutex<std::io::BufReader<fs::File>>> = OnceLock::new();
static WIRE_OUT: OnceLock<Mutex<fs::File>> = OnceLock::new();
static WIRE_STATE: OnceLock<(Mutex<WireState>, Condvar)> = OnceLock::new();

fn wire_state() -> &'static (Mutex<WireState>, Condvar) {
    WIRE_STATE.get_or_init(|| {
        (
            Mutex::new(WireState {
                stack: Vec::new(),
                closed: BTreeSet::new(),
                in_flight: BTreeMap::new(),
                wire_in_flight: false,
                prev_id: 0,
                reentry_depth: 0,
            }),
            Condvar::new(),
        )
    })
}

struct WireReleaseGuard {
    call_id: u64,
    active: bool,
}

impl Drop for WireReleaseGuard {
    fn drop(&mut self) {
        if self.active {
            let (mtx, cv) = wire_state();
            let mut st = mtx.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
            st.wire_in_flight = false;
            if let Some(cnt) = st.in_flight.get_mut(&self.call_id) {
                if *cnt <= 1 {
                    st.in_flight.remove(&self.call_id);
                } else {
                    *cnt -= 1;
                }
            }
            cv.notify_all();
        }
    }
}

struct CallIdGuard {
    prev: u64,
}

impl Drop for CallIdGuard {
    fn drop(&mut self) {
        CALL_ID.set(self.prev);
    }
}

thread_local! {
    static CALL_ID: Cell<u64> = const { Cell::new(0) };
}

pub fn call_token() -> u64 {
    CALL_ID.get()
}

pub fn with_call_token<R>(token: u64, f: impl FnOnce() -> R) -> R {
    let _guard = CallIdGuard {
        prev: CALL_ID.get(),
    };
    CALL_ID.set(token);
    f()
}

pub fn fixed_time() -> Option<String> {
    RUNTIME_CFG.get().and_then(|c| c.fixed_time_str.clone())
}

pub fn system_time_now() -> SystemTime {
    RUNTIME_CFG
        .get()
        .and_then(|c| c.fixed_time_sys)
        .unwrap_or_else(SystemTime::now)
}

pub fn clock_now() -> Result<String, DoorCallError> {
    let val = ask("port", json!({"op": "clock.now", "args": {}}))?;
    let s = val
        .as_str()
        .unwrap_or_else(|| protocol_fail("door-invalid-frame"));
    Ok(s.to_owned())
}

struct BoundedWriter {
    buf: Vec<u8>,
    max: usize,
}

impl std::io::Write for BoundedWriter {
    fn write(&mut self, data: &[u8]) -> std::io::Result<usize> {
        if self.buf.len().saturating_add(data.len()) > self.max {
            return Err(std::io::Error::new(
                std::io::ErrorKind::WriteZero,
                "frame-limit-exceeded",
            ));
        }
        self.buf.extend_from_slice(data);
        Ok(data.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

fn check_json_depth(val: &Value, depth: usize) -> bool {
    if depth > 64 {
        return false;
    }
    match val {
        Value::Array(arr) => arr.iter().all(|v| check_json_depth(v, depth + 1)),
        Value::Object(map) => map.values().all(|v| check_json_depth(v, depth + 1)),
        _ => true,
    }
}

fn serialize_frame_bounded(frame: &Value) -> Option<Vec<u8>> {
    if !check_json_depth(frame, 0) {
        return None;
    }
    let mut w = BoundedWriter {
        buf: Vec::new(),
        max: FRAME_LIMIT - 1,
    };
    serde_json::to_writer(&mut w, frame).ok()?;
    w.buf.push(b'\n');
    Some(w.buf)
}

fn send_raw(bytes: &[u8]) {
    let Some(m) = WIRE_OUT.get() else {
        protocol_fail("door-invalid-frame");
    };
    let mut out = m.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    if out.write_all(bytes).is_err() || out.flush().is_err() {
        protocol_fail("door-invalid-frame");
    }
}

fn send(frame: Value) {
    let Some(bytes) = serialize_frame_bounded(&frame) else {
        protocol_fail("door-invalid-frame");
    };
    send_raw(&bytes);
}

fn protocol_fail(code: &str) -> ! {
    let _ = writeln!(std::io::stderr(), "{code}");
    std::process::exit(1);
}

fn receive() -> Option<Value> {
    let mut wire_in_guard = WIRE_IN
        .get()
        .map(|m| m.lock().unwrap_or_else(std::sync::PoisonError::into_inner));
    let mut fallback_stdin = if wire_in_guard.is_none() {
        Some(std::io::stdin().lock())
    } else {
        None
    };
    loop {
        let mut buf = Vec::new();
        let n = if let Some(reader) = wire_in_guard.as_mut() {
            reader
                .by_ref()
                .take((FRAME_LIMIT + 2) as u64)
                .read_until(b'\n', &mut buf)
                .ok()?
        } else {
            fallback_stdin
                .as_mut()
                .unwrap()
                .by_ref()
                .take((FRAME_LIMIT + 2) as u64)
                .read_until(b'\n', &mut buf)
                .ok()?
        };
        if n == 0 {
            return None;
        }
        if buf.ends_with(b"\n") {
            buf.pop();
        }
        if buf.ends_with(b"\r") {
            buf.pop();
        }
        if buf.is_empty() {
            continue;
        }
        if buf.len() > FRAME_LIMIT {
            protocol_fail("door-invalid-frame");
        }
        let line =
            std::str::from_utf8(&buf).unwrap_or_else(|_| protocol_fail("door-invalid-frame"));
        if !validate_envelope_json(line) {
            protocol_fail("door-invalid-frame");
        }
        let parsed: Value =
            serde_json::from_str(line).unwrap_or_else(|_| protocol_fail("door-invalid-frame"));
        return Some(parsed);
    }
}

fn validate_envelope_json(line: &str) -> bool {
    let bytes = line.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;
    let skip_ws = |idx: &mut usize| {
        while *idx < n && matches!(bytes[*idx], b' ' | b'\t' | b'\r' | b'\n') {
            *idx += 1;
        }
    };
    let read_str = |idx: &mut usize| -> Option<String> {
        if *idx >= n || bytes[*idx] != b'"' {
            return None;
        }
        let start = *idx;
        *idx += 1;
        while *idx < n {
            if bytes[*idx] == b'\\' {
                *idx += 2;
                continue;
            }
            if bytes[*idx] == b'"' {
                *idx += 1;
                return serde_json::from_str(&line[start..*idx]).ok();
            }
            *idx += 1;
        }
        None
    };
    let skip_val = |idx: &mut usize| -> bool {
        skip_ws(idx);
        if *idx >= n {
            return false;
        }
        match bytes[*idx] {
            b'"' => read_str(idx).is_some(),
            b'{' | b'[' => {
                let mut depth = 0usize;
                while *idx < n {
                    if bytes[*idx] == b'"' {
                        if read_str(idx).is_none() {
                            return false;
                        }
                        continue;
                    }
                    if matches!(bytes[*idx], b'{' | b'[') {
                        depth += 1;
                    } else if matches!(bytes[*idx], b'}' | b']') {
                        depth -= 1;
                        *idx += 1;
                        if depth == 0 {
                            return true;
                        }
                        continue;
                    }
                    *idx += 1;
                }
                false
            }
            _ => {
                while *idx < n
                    && !matches!(bytes[*idx], b',' | b'}' | b']' | b' ' | b'\t' | b'\r' | b'\n')
                {
                    *idx += 1;
                }
                true
            }
        }
    };

    skip_ws(&mut i);
    if i >= n || bytes[i] != b'{' {
        return false;
    }
    i += 1;
    let mut seen = BTreeSet::new();
    skip_ws(&mut i);
    if i < n && bytes[i] == b'}' {
        return true;
    }
    while i < n {
        skip_ws(&mut i);
        let Some(key) = read_str(&mut i) else {
            return false;
        };
        if !seen.insert(key.clone()) {
            return false;
        }
        skip_ws(&mut i);
        if i >= n || bytes[i] != b':' {
            return false;
        }
        i += 1;
        skip_ws(&mut i);
        if key == "id" {
            let start = i;
            if !skip_val(&mut i) {
                return false;
            }
            let tok = line[start..i].trim();
            if tok.is_empty()
                || tok.len() > 16
                || tok.starts_with('0')
                || !tok.bytes().all(|b| b.is_ascii_digit())
            {
                return false;
            }
            let Ok(num) = tok.parse::<u64>() else {
                return false;
            };
            if num == 0 || num > MAX_SAFE_INT {
                return false;
            }
        } else if !skip_val(&mut i) {
            return false;
        }
        skip_ws(&mut i);
        if i < n && bytes[i] == b',' {
            i += 1;
            continue;
        }
        if i < n && bytes[i] == b'}' {
            return true;
        }
        return false;
    }
    false
}

pub fn ask(kind: &str, payload: Value) -> Result<Value, DoorCallError> {
    let (mtx, cv) = wire_state();
    let id = {
        let mut st = mtx.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        let my_id = CALL_ID.get();
        if my_id == 0 || !st.stack.contains(&my_id) || st.closed.contains(&my_id) {
            panic!("door-no-active-call");
        }
        while st.wire_in_flight || st.stack.last().copied() != Some(my_id) {
            if !st.stack.contains(&my_id) || st.closed.contains(&my_id) {
                panic!("door-no-active-call");
            }
            st = cv.wait(st).unwrap_or_else(std::sync::PoisonError::into_inner);
        }
        if !st.stack.contains(&my_id)
            || st.closed.contains(&my_id)
            || st.stack.last().copied() != Some(my_id)
        {
            panic!("door-no-active-call");
        }
        st.wire_in_flight = true;
        *st.in_flight.entry(my_id).or_insert(0) += 1;
        my_id
    };
    let _wire_guard = WireReleaseGuard {
        call_id: id,
        active: true,
    };
    send(json!({"id": id, kind: payload}));
    let mut answer = loop {
        let frame = receive().unwrap_or_else(|| protocol_fail("door-invalid-frame"));
        if kind == "invoke" && frame.get("call").is_some() {
            {
                let mut st = mtx.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
                if st.reentry_depth >= MAX_REENTRY_DEPTH {
                    protocol_fail("door-invalid-frame");
                }
                st.reentry_depth += 1;
            }
            let prev_tls_id = CALL_ID.get();
            serve_call(&frame, true);
            CALL_ID.set(prev_tls_id);
            {
                let mut st = mtx.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
                st.reentry_depth -= 1;
            }
            continue;
        }
        break frame;
    };
    drop(_wire_guard);
    let obj = answer
        .as_object()
        .filter(|m| m.len() == 2 && m.get("id").and_then(Value::as_u64) == Some(id))
        .unwrap_or_else(|| protocol_fail("door-invalid-frame"));
    if let Some(err_val) = obj.get("error") {
        let Some(err) = err_val.as_object() else {
            protocol_fail("door-invalid-frame");
        };
        for k in err.keys() {
            if !matches!(k.as_str(), "code" | "declared" | "message" | "details") {
                protocol_fail("door-invalid-frame");
            }
        }
        let code = err
            .get("code")
            .and_then(Value::as_str)
            .filter(|s| is_valid_error_code(s))
            .unwrap_or_else(|| protocol_fail("door-invalid-frame"))
            .to_owned();
        let declared = match err.get("declared") {
            None => false,
            Some(v) => v.as_bool().unwrap_or_else(|| protocol_fail("door-invalid-frame")),
        };
        let message = match err.get("message") {
            None => None,
            Some(v) => {
                let s = v
                    .as_str()
                    .unwrap_or_else(|| protocol_fail("door-invalid-frame"));
                if s.len() > 1024 {
                    protocol_fail("door-invalid-frame");
                }
                Some(s.replace('\0', ""))
            }
        };
        let details = err.get("details").cloned();
        return Err(DoorCallError {
            code,
            declared,
            message,
            details,
        });
    }
    let expected_key = if kind == "invoke" {
        "invoke_result"
    } else {
        "reply"
    };
    if !obj.contains_key(expected_key) {
        protocol_fail("door-invalid-frame");
    }
    Ok(answer[expected_key].take())
}

pub fn try_local_query_err<S: AsRef<str> + ?Sized, P: serde::Serialize + ?Sized>(
    resource: &str,
    text: &S,
    params: &P,
) -> Result<Value, DoorCallError> {
    ask(
        "port",
        json!({"op": "sql.local_query", "args": {"resource": resource, "sql": text.as_ref(), "params": params}}),
    )
}

pub fn try_local_query<S: AsRef<str> + ?Sized, P: serde::Serialize + ?Sized>(
    resource: &str,
    text: &S,
    params: &P,
) -> Result<Value, String> {
    try_local_query_err(resource, text, params).map_err(|e| {
        if !e.declared {
            panic!("undeclared-door-error:{}", e.code);
        }
        e.code
    })
}

pub fn local_query<S: AsRef<str> + ?Sized, P: serde::Serialize + ?Sized>(
    resource: &str,
    text: &S,
    params: &P,
) -> Value {
    try_local_query(resource, text, params).unwrap()
}

pub fn try_sql_rows_err<S: AsRef<str> + ?Sized, P: serde::Serialize + ?Sized>(
    resource: &str,
    text: &S,
    params: &P,
) -> Result<Value, DoorCallError> {
    let got = try_local_query_err(resource, text, params)?;
    let names: Vec<String> = serde_json::from_value(got["columns"].clone())
        .unwrap_or_else(|_| protocol_fail("door-invalid-frame"));
    let rows = got["rows"]
        .as_array()
        .unwrap_or_else(|| protocol_fail("door-invalid-frame"));
    let mut out = Vec::with_capacity(rows.len());
    for row in rows {
        let cells = row
            .as_array()
            .unwrap_or_else(|| protocol_fail("door-invalid-frame"));
        if cells.len() != names.len() {
            protocol_fail("door-invalid-frame");
        }
        out.push(Value::Array(cells.clone()));
    }
    Ok(Value::Array(out))
}

pub fn try_sql_err<S: AsRef<str> + ?Sized, P: serde::Serialize + ?Sized>(
    resource: &str,
    text: &S,
    params: &P,
) -> Result<Value, DoorCallError> {
    let got = try_local_query_err(resource, text, params)?;
    let names: Vec<String> = serde_json::from_value(got["columns"].clone())
        .unwrap_or_else(|_| protocol_fail("door-invalid-frame"));
    let mut seen_cols = std::collections::BTreeSet::new();
    for col in &names {
        if !seen_cols.insert(col.as_str()) {
            return Err(DoorCallError {
                code: "door-application-error".to_owned(),
                message: Some("duplicate SQL column name in object row".to_owned()),
                declared: false,
                details: None,
            });
        }
    }
    let rows = got["rows"]
        .as_array()
        .unwrap_or_else(|| protocol_fail("door-invalid-frame"));
    Ok(Value::Array(
        rows.iter()
            .map(|row| {
                let cells = row
                    .as_array()
                    .unwrap_or_else(|| protocol_fail("door-invalid-frame"));
                if cells.len() != names.len() {
                    protocol_fail("door-invalid-frame");
                }
                names
                    .iter()
                    .cloned()
                    .zip(cells.iter().cloned())
                    .collect::<Map<_, _>>()
                    .into()
            })
            .collect(),
    ))
}

pub fn try_sql<S: AsRef<str> + ?Sized, P: serde::Serialize + ?Sized>(
    resource: &str,
    text: &S,
    params: &P,
) -> Result<Vec<Value>, String> {
    let arr = try_sql_err(resource, text, params).map_err(|e| {
        if !e.declared {
            panic!("undeclared-door-error:{}", e.code);
        }
        e.code
    })?;
    Ok(match arr {
        Value::Array(v) => v,
        _ => Vec::new(),
    })
}

pub fn sql<S: AsRef<str> + ?Sized, P: serde::Serialize + ?Sized>(
    resource: &str,
    text: &S,
    params: &P,
) -> Vec<Value> {
    try_sql(resource, text, params).unwrap()
}

pub fn try_sql_execute_err<S: AsRef<str> + ?Sized, P: serde::Serialize + ?Sized>(
    resource: &str,
    statement: &S,
    params: &P,
) -> Result<Value, DoorCallError> {
    ask(
        "port",
        json!({"op": "sql.execute", "args": {"resource": resource, "statement": statement.as_ref(), "params": params}}),
    )
}

pub fn try_sql_execute<S: AsRef<str> + ?Sized, P: serde::Serialize + ?Sized>(
    resource: &str,
    statement: &S,
    params: &P,
) -> Result<Value, String> {
    try_sql_execute_err(resource, statement, params).map_err(|e| {
        if !e.declared {
            panic!("undeclared-door-error:{}", e.code);
        }
        e.code
    })
}

pub fn sql_execute<S: AsRef<str> + ?Sized, P: serde::Serialize + ?Sized>(
    resource: &str,
    statement: &S,
    params: &P,
) -> Value {
    try_sql_execute(resource, statement, params).unwrap()
}

fn is_valid_error_code(code: &str) -> bool {
    let bytes = code.as_bytes();
    !bytes.is_empty()
        && bytes.len() <= 128
        && bytes
            .iter()
            .all(|b| b.is_ascii_alphanumeric() || matches!(*b, b'_' | b'-' | b'.'))
}

fn is_disallowed_system_code(code: &str) -> bool {
    code.starts_with("door-")
        || code.starts_with("ERR_")
        || code.starts_with("UV_")
        || code.starts_with("EAI_")
        || code.starts_with("SQLITE_")
        || matches!(
            code,
            "E2BIG" | "EACCES" | "EADDRINUSE" | "EADDRNOTAVAIL" | "EAFNOSUPPORT" | "EAGAIN"
                | "EALREADY" | "EBADF" | "EBADMSG" | "EBUSY" | "ECANCELED" | "ECHILD"
                | "ECONNABORTED" | "ECONNREFUSED" | "ECONNRESET" | "EDEADLK" | "EDESTADDRREQ"
                | "EDOM" | "EDQUOT" | "EEXIST" | "EFAULT" | "EFBIG" | "EHOSTDOWN"
                | "EHOSTUNREACH" | "EIDRM" | "EILSEQ" | "EINPROGRESS" | "EINTR" | "EINVAL"
                | "EIO" | "EISCONN" | "EISDIR" | "ELOOP" | "EMFILE" | "EMLINK" | "EMSGSIZE"
                | "EMULTIHOP" | "ENAMETOOLONG" | "ENETDOWN" | "ENETRESET" | "ENETUNREACH"
                | "ENFILE" | "ENOBUFS" | "ENODATA" | "ENODEV" | "ENOENT" | "ENOEXEC"
                | "ENOLCK" | "ENOLINK" | "ENOMEM" | "ENOMSG" | "ENOPROTOOPT" | "ENOSPC"
                | "ENOSR" | "ENOSTR" | "ENOSYS" | "ENOTBLK" | "ENOTCONN" | "ENOTDIR"
                | "ENOTEMPTY" | "ENOTRECOVERABLE" | "ENOTSOCK" | "ENOTSUP" | "ENOTTY"
                | "ENXIO" | "EOPNOTSUPP" | "EOVERFLOW" | "EOWNERDEAD" | "EPERM"
                | "EPFNOSUPPORT" | "EPIPE" | "EPROTO" | "EPROTONOSUPPORT" | "EPROTOTYPE"
                | "ERANGE" | "EREMOTE" | "EROFS" | "ESHUTDOWN" | "ESOCKTNOSUPPORT" | "ESPIPE"
                | "ESRCH" | "ESTALE" | "ETIME" | "ETIMEDOUT" | "ETOOMANYREFS" | "ETXTBSY"
                | "EUSERS" | "EWOULDBLOCK" | "EXDEV" | "MODULE_NOT_FOUND"
        )
}

fn truncate_utf8_bytes(s: &str, max_bytes: usize) -> String {
    if s.len() <= max_bytes {
        return s.to_owned();
    }
    let mut end = max_bytes;
    while end > 0 && !s.is_char_boundary(end) {
        end -= 1;
    }
    s[..end].to_owned()
}

fn sanitize_reply_error(prompt: &str, err: DoorReplyError) -> Value {
    if !is_valid_error_code(&err.code) || err.code.starts_with("door-") {
        return json!({"code": "door-application-error"});
    }
    let allowed = if err.explicit_declared {
        true
    } else if is_disallowed_system_code(&err.code) {
        false
    } else if let Some(cfg) = RUNTIME_CFG.get() {
        cfg.declared_errors.contains(&err.code)
            || cfg
                .module_declared_errors
                .get(prompt)
                .is_some_and(|codes| codes.contains(&err.code))
    } else {
        false
    };
    if !allowed {
        return json!({"code": "door-application-error"});
    }
    let mut out = Map::new();
    out.insert("code".into(), json!(err.code));
    if let Some(msg) = err.message {
        let cleaned = msg.replace('\0', "");
        let trimmed = truncate_utf8_bytes(&cleaned, 1024);
        if !trimmed.is_empty() && trimmed != err.code {
            out.insert("message".into(), json!(trimmed));
        }
    }
    if let Some(details) = err.details {
        if check_json_depth(&details, 0) {
            let mut w = BoundedWriter {
                buf: Vec::new(),
                max: 32 * 1024,
            };
            if serde_json::to_writer(&mut w, &details).is_ok() {
                out.insert("details".into(), details);
            }
        }
    }
    Value::Object(out)
}

fn send_sanitized_error(id: u64, prompt: &str, err: DoorReplyError) {
    let mut err_val = sanitize_reply_error(prompt, err);
    let candidate = json!({"id": id, "error": err_val});
    if let Some(bytes) = serialize_frame_bounded(&candidate) {
        send_raw(&bytes);
        return;
    }
    if let Some(obj) = err_val.as_object_mut() {
        if obj.remove("details").is_some() {
            let without_details = json!({"id": id, "error": Value::Object(obj.clone())});
            if let Some(bytes) = serialize_frame_bounded(&without_details) {
                send_raw(&bytes);
                return;
            }
        }
        if obj.remove("message").is_some() {
            let code_only = json!({"id": id, "error": Value::Object(obj.clone())});
            if let Some(bytes) = serialize_frame_bounded(&code_only) {
                send_raw(&bytes);
                return;
            }
        }
    }
    send(json!({"id": id, "error": {"code": "door-application-error"}}));
}

fn serve_call(frame: &Value, keep_wire_locked_on_return: bool) {
    let Some(obj) = frame.as_object() else {
        protocol_fail("door-invalid-frame");
    };
    if obj.len() != 3 || obj.get("v").and_then(Value::as_str) != Some(VERSION) {
        protocol_fail("door-invalid-frame");
    }
    let Some(id) = obj.get("id").and_then(Value::as_u64) else {
        protocol_fail("door-invalid-frame");
    };
    let (mtx, cv) = wire_state();
    {
        let mut st = mtx.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        if id == 0 || id > MAX_SAFE_INT || id <= st.prev_id {
            protocol_fail("door-invalid-frame");
        }
        st.prev_id = id;
    }
    let Some(call) = obj.get("call").and_then(Value::as_object) else {
        protocol_fail("door-invalid-frame");
    };
    if call.len() != 3 {
        protocol_fail("door-invalid-frame");
    }
    let prompt = call
        .get("prompt")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty() && s.len() <= 512 && !s.contains('\0'))
        .unwrap_or_else(|| protocol_fail("door-invalid-frame"));
    let op = call
        .get("op")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty() && s.len() <= 512 && !s.contains('\0'))
        .unwrap_or_else(|| protocol_fail("door-invalid-frame"));
    let Some(input) = call.get("input") else {
        protocol_fail("door-invalid-frame");
    };

    {
        let mut st = mtx.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        st.stack.push(id);
        st.wire_in_flight = false;
        cv.notify_all();
    }
    let result = {
        let _call_guard = CallIdGuard {
            prev: CALL_ID.get(),
        };
        CALL_ID.set(id);
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            dispatch(prompt, op, input)
        }))
    };
    {
        let mut st = mtx.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        st.closed.insert(id);
        cv.notify_all();
        while st.wire_in_flight || st.in_flight.get(&id).copied().unwrap_or(0) > 0 {
            st = cv.wait(st).unwrap_or_else(std::sync::PoisonError::into_inner);
        }
        st.wire_in_flight = true;
    }
    match result {
        Ok(Ok(val)) => {
            let candidate = json!({"id": id, "result": val});
            if let Some(bytes) = serialize_frame_bounded(&candidate) {
                send_raw(&bytes);
            } else {
                send(json!({"id": id, "error": {"code": "door-application-error"}}));
            }
        }
        Ok(Err(err)) => send_sanitized_error(id, prompt, err),
        Err(_) => send(json!({"id": id, "error": {"code": "door-application-error"}})),
    }
    {
        let mut st = mtx.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        let popped = st.stack.pop();
        st.closed.remove(&id);
        st.in_flight.remove(&id);
        if popped != Some(id) {
            protocol_fail("door-invalid-frame");
        }
        st.wire_in_flight = keep_wire_locked_on_return;
        if !keep_wire_locked_on_return {
            cv.notify_all();
        }
    }
}

fn parse_utc_rfc3339_system_time(ts: &str) -> Option<SystemTime> {
    let b = ts.as_bytes();
    if b.len() < 20 {
        return None;
    }
    let dig = |start: usize, len: usize| -> Option<i64> {
        let s = std::str::from_utf8(b.get(start..start + len)?).ok()?;
        if !s.bytes().all(|c| c.is_ascii_digit()) {
            return None;
        }
        s.parse().ok()
    };
    if b[4] != b'-' || b[7] != b'-' || !matches!(b[10], b'T' | b't') || b[13] != b':' || b[16] != b':' {
        return None;
    }
    let year = dig(0, 4)?;
    let month = dig(5, 2)?;
    let day = dig(8, 2)?;
    let hour = dig(11, 2)?;
    let minute = dig(14, 2)?;
    let second = dig(17, 2)?;
    if !(1..=12).contains(&month) || !(0..=23).contains(&hour) || !(0..=59).contains(&minute) || !(0..=59).contains(&second) {
        return None;
    }
    let max_day = match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 => {
            if (year % 4 == 0 && year % 100 != 0) || year % 400 == 0 {
                29
            } else {
                28
            }
        }
        _ => return None,
    };
    if day < 1 || day > max_day {
        return None;
    }
    let mut idx = 19usize;
    let mut nanos: u32 = 0;
    if idx < b.len() && b[idx] == b'.' {
        idx += 1;
        let frac_start = idx;
        while idx < b.len() && b[idx].is_ascii_digit() {
            idx += 1;
        }
        let frac_len = idx - frac_start;
        if frac_len == 0 || frac_len > 9 {
            return None;
        }
        let mut mul = 100_000_000u32;
        for &ch in &b[frac_start..idx] {
            nanos += ((ch - b'0') as u32) * mul;
            mul /= 10;
        }
    }
    let tz = std::str::from_utf8(&b[idx..]).ok()?;
    if !matches!(tz, "Z" | "z" | "+00:00" | "-00:00") {
        return None;
    }
    let y = year - if month <= 2 { 1 } else { 0 };
    let era = if y >= 0 { y } else { y - 399 } / 400;
    let yoe = y - era * 400;
    let m_adj = if month > 2 { month - 3 } else { month + 9 };
    let doy = (153 * m_adj + 2) / 5 + day - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    let days = era * 146_097 + doe - 719_468;
    let secs = days.checked_mul(86_400)? + hour * 3600 + minute * 60 + second;
    if secs >= 0 {
        UNIX_EPOCH.checked_add(Duration::new(secs as u64, nanos))
    } else {
        let abs_secs = secs.unsigned_abs();
        if nanos == 0 {
            UNIX_EPOCH.checked_sub(Duration::from_secs(abs_secs))
        } else {
            UNIX_EPOCH.checked_sub(Duration::new(abs_secs - 1, 1_000_000_000 - nanos))
        }
    }
}

fn is_safe_runtime_rel(rel: &str) -> bool {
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
    for comp in Path::new(rel).components() {
        match comp {
            Component::Normal(_) => any = true,
            _ => return false,
        }
    }
    any
}

fn canonical_json_str(v: &Value) -> String {
    match v {
        Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => {
            serde_json::to_string(v).unwrap_or_default()
        }
        Value::Array(arr) => {
            let items: Vec<String> = arr.iter().map(canonical_json_str).collect();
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
                        canonical_json_str(&map[k])
                    )
                })
                .collect();
            format!("{{{}}}", items.join(","))
        }
    }
}

fn validate_runtime_setup_structure(setup: &Map<String, Value>) {
    if let Some(v) = setup.get("file") {
        if !v.is_string() || v.as_str().unwrap_or("").is_empty() {
            protocol_fail("door-invalid-frame");
        }
    }
    if let Some(v) = setup.get("export") {
        if !v.is_string() || v.as_str().unwrap_or("").is_empty() {
            protocol_fail("door-invalid-frame");
        }
    }
    if let Some(v) = setup.get("params") {
        let Some(arr) = v.as_array() else {
            protocol_fail("door-invalid-frame");
        };
        if arr.len() > 64 || arr.iter().any(|p| !p.is_string() || p.as_str().unwrap_or("").is_empty()) {
            protocol_fail("door-invalid-frame");
        }
    }
    if let Some(v) = setup.get("imports") {
        let Some(map) = v.as_object() else {
            protocol_fail("door-invalid-frame");
        };
        if map.values().any(|t| !t.is_string()) {
            protocol_fail("door-invalid-frame");
        }
    }
    let validate_swap_obj = |so: &Map<String, Value>| {
        if so
            .keys()
            .any(|k| !matches!(k.as_str(), "kind" | "prompt" | "resource" | "returns"))
        {
            protocol_fail("door-invalid-frame");
        }
        match so.get("kind").and_then(Value::as_str) {
            Some("prompt") => {
                if !so
                    .get("prompt")
                    .and_then(Value::as_str)
                    .is_some_and(|s| !s.is_empty() && !s.contains('\0'))
                    || !so.get("resource").map_or(true, Value::is_null)
                    || !so.get("returns").map_or(true, Value::is_null)
                {
                    protocol_fail("door-invalid-frame");
                }
            }
            Some("database") => {
                if !so
                    .get("resource")
                    .and_then(Value::as_str)
                    .is_some_and(|s| !s.is_empty() && !s.contains('\0'))
                    || !so.get("prompt").map_or(true, Value::is_null)
                {
                    protocol_fail("door-invalid-frame");
                }
                if let Some(ret) = so.get("returns") {
                    if !ret.is_null() {
                        let Some(rmap) = ret.as_object() else {
                            protocol_fail("door-invalid-frame");
                        };
                        let is_valid_shape = |s: &str| {
                            matches!(
                                s,
                                "rows"
                                    | "row"
                                    | "tuples"
                                    | "tuple"
                                    | "scalar"
                                    | "columns"
                                    | "row_count"
                                    | "changes"
                                    | "last_insert_id"
                                    | "none"
                                    | "raw"
                            )
                        };
                        for (k, v) in rmap {
                            if k.is_empty() || k.contains('\0') {
                                protocol_fail("door-invalid-frame");
                            }
                            if let Some(s) = v.as_str() {
                                if !is_valid_shape(s) {
                                    protocol_fail("door-invalid-frame");
                                }
                            } else if let Some(obj) = v.as_object() {
                                if obj.is_empty()
                                    || obj.len() > 32
                                    || obj.iter().any(|(fk, fv)| {
                                        fk.is_empty()
                                            || fk.contains('\0')
                                            || !fv.as_str().is_some_and(is_valid_shape)
                                    })
                                {
                                    protocol_fail("door-invalid-frame");
                                }
                            } else {
                                protocol_fail("door-invalid-frame");
                            }
                        }
                    }
                }
            }
            _ => protocol_fail("door-invalid-frame"),
        }
    };
    if let Some(v) = setup.get("substitutions") {
        let Some(map) = v.as_object() else {
            protocol_fail("door-invalid-frame");
        };
        for sw in map.values() {
            let Some(so) = sw.as_object() else {
                protocol_fail("door-invalid-frame");
            };
            validate_swap_obj(so);
        }
    }
    if let Some(v) = setup.get("modules") {
        let Some(map) = v.as_object() else {
            protocol_fail("door-invalid-frame");
        };
        for mo_val in map.values() {
            let Some(mo) = mo_val.as_object() else {
                protocol_fail("door-invalid-frame");
            };
            if mo.keys().any(|k| !matches!(k.as_str(), "file" | "operations" | "swap" | "errors"))
                || !mo.get("file").is_some_and(Value::is_string)
            {
                protocol_fail("door-invalid-frame");
            }
            if let Some(ops) = mo.get("operations") {
                let Some(op_map) = ops.as_object() else {
                    protocol_fail("door-invalid-frame");
                };
                for p_list in op_map.values() {
                    let Some(arr) = p_list.as_array() else {
                        protocol_fail("door-invalid-frame");
                    };
                    if arr.iter().any(|p| !p.is_string()) {
                        protocol_fail("door-invalid-frame");
                    }
                }
            }
            if let Some(sw) = mo.get("swap") {
                if !sw.is_null() {
                    let Some(so) = sw.as_object() else {
                        protocol_fail("door-invalid-frame");
                    };
                    validate_swap_obj(so);
                }
            }
            if let Some(errs) = mo.get("errors") {
                let Some(emap) = errs.as_object() else {
                    protocol_fail("door-invalid-frame");
                };
                if emap.values().any(|s| !s.is_string()) {
                    protocol_fail("door-invalid-frame");
                }
            }
        }
    }
}

fn runtime_build_setup_fingerprint(setup: &Map<String, Value>) -> String {
    let mut norm = Map::new();
    norm.insert("pinned".into(), json!(setup.contains_key("file_hashes")));
    if let Some(mods) = setup.get("modules").and_then(Value::as_object) {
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
                        if let Some(ret) = sw.get("returns").and_then(Value::as_object) {
                            if !ret.is_empty() {
                                nsw.insert("returns".into(), Value::Object(ret.clone()));
                            }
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
    if let Some(f) = setup.get("file").and_then(Value::as_str) {
        norm.insert("file".into(), json!(f));
    }
    if let Some(e) = setup.get("export").and_then(Value::as_str) {
        norm.insert("export".into(), json!(e));
    }
    if let Some(ps) = setup.get("params").and_then(Value::as_array) {
        if !ps.is_empty() {
            norm.insert("params".into(), Value::Array(ps.clone()));
        }
    }
    if let Some(imps) = setup.get("imports").and_then(Value::as_object) {
        if !imps.is_empty() {
            norm.insert("imports".into(), Value::Object(imps.clone()));
        }
    }
    if let Some(subs) = setup.get("substitutions").and_then(Value::as_object) {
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
                    if let Some(ret) = sw.get("returns").and_then(Value::as_object) {
                        if !ret.is_empty() {
                            nsw.insert("returns".into(), Value::Object(ret.clone()));
                        }
                    }
                    nsubs.insert(k.clone(), Value::Object(nsw));
                }
            }
            norm.insert("substitutions".into(), Value::Object(nsubs));
        }
    }
    sha256_hex(canonical_json_str(&Value::Object(norm)).as_bytes())
}

fn verify_runtime_file_hashes(hashes: &Map<String, Value>) -> bool {
    if hashes.is_empty() || hashes.len() > MAX_HASHED_FILES {
        return false;
    }
    let compiled: BTreeMap<&str, &str> = PDD_BUILD_FILE_HASHES.iter().copied().collect();
    let Ok(canon_root) = fs::canonicalize(Path::new(PDD_PROJECT_ROOT)) else {
        return false;
    };
    let mut matched_compiled: BTreeSet<String> = BTreeSet::new();
    let mut total = 0u64;
    for (rel, expected_val) in hashes {
        let Some(expected) = expected_val.as_str() else {
            return false;
        };
        if !is_safe_runtime_rel(rel)
            || expected.len() != 64
            || !expected.bytes().all(|b| b.is_ascii_hexdigit())
        {
            return false;
        }
        let norm_rel = rel.replace('\\', "/");
        let Some(&compiled_digest) = compiled.get(norm_rel.as_str()) else {
            return false;
        };
        if !compiled_digest.eq_ignore_ascii_case(expected) {
            return false;
        }
        if !matched_compiled.insert(norm_rel.clone()) {
            return false;
        }
        let Ok(canon) = fs::canonicalize(canon_root.join(&norm_rel)) else {
            return false;
        };
        if !canon.starts_with(&canon_root) || canon == canon_root {
            return false;
        }
        let Ok(meta) = fs::metadata(&canon) else {
            return false;
        };
        if !meta.is_file() || meta.len() > MAX_HASHED_FILE_BYTES {
            return false;
        }
        let Some(next_total) = total.checked_add(meta.len()) else {
            return false;
        };
        if next_total > MAX_TOTAL_HASHED_BYTES {
            return false;
        }
        total = next_total;
        let Ok(bytes) = fs::read(&canon) else {
            return false;
        };
        let digest = sha256_hex(&bytes);
        if !digest.eq_ignore_ascii_case(expected) {
            return false;
        }
    }
    matched_compiled.len() == compiled.len()
}

fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let bit_len = (data.len() as u64) * 8;
    let mut msg = data.to_vec();
    msg.push(0x80);
    while (msg.len() % 64) != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in msg.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([chunk[4 * i], chunk[4 * i + 1], chunk[4 * i + 2], chunk[4 * i + 3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        let next = [a, b, c, d, e, f, g, hh];
        for i in 0..8 {
            h[i] = h[i].wrapping_add(next[i]);
        }
    }
    let mut out = String::with_capacity(64);
    for word in h {
        use std::fmt::Write as _;
        let _ = write!(out, "{word:08x}");
    }
    out
}

pub fn serve(wire_in: fs::File, wire_out: fs::File) {
    let _ = WIRE_IN.set(Mutex::new(std::io::BufReader::new(wire_in)));
    let _ = WIRE_OUT.set(Mutex::new(wire_out));
    let Some(first) = receive() else {
        return;
    };
    let Some(obj) = first.as_object() else {
        protocol_fail("door-invalid-frame");
    };
    if obj.len() != 2 || obj.get("v").and_then(Value::as_str) != Some(VERSION) {
        protocol_fail("door-invalid-frame");
    }
    let Some(setup) = obj.get("setup").and_then(Value::as_object) else {
        protocol_fail("door-invalid-frame");
    };
    for k in setup.keys() {
        if !matches!(
            k.as_str(),
            "modules"
                | "file"
                | "export"
                | "params"
                | "imports"
                | "substitutions"
                | "file_hashes"
                | "fixed_time"
                | "record"
                | "declared_errors"
        ) {
            protocol_fail("door-invalid-frame");
        }
    }
    validate_runtime_setup_structure(setup);
    if let Some(rec_val) = setup.get("record") {
        if !rec_val.is_boolean() {
            protocol_fail("door-invalid-frame");
        }
    }
    let mut fixed_time_str = None;
    let mut fixed_time_sys = None;
    if let Some(ft_val) = setup.get("fixed_time") {
        if !ft_val.is_null() {
            let Some(ft) = ft_val.as_str() else {
                protocol_fail("door-invalid-frame");
            };
            let Some(sys) = parse_utc_rfc3339_system_time(ft) else {
                protocol_fail("door-invalid-frame");
            };
            fixed_time_str = Some(ft.to_owned());
            fixed_time_sys = Some(sys);
        }
    }
    let mut declared_errors = BTreeSet::new();
    if let Some(de_val) = setup.get("declared_errors") {
        let Some(arr) = de_val.as_array() else {
            protocol_fail("door-invalid-frame");
        };
        if arr.len() > 256 {
            protocol_fail("door-invalid-frame");
        }
        for v in arr {
            let Some(code) = v.as_str() else {
                protocol_fail("door-invalid-frame");
            };
            if code.is_empty()
                || code.len() > 128
                || code.starts_with("door-")
                || !code
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.'))
            {
                protocol_fail("door-invalid-frame");
            }
            declared_errors.insert(code.to_owned());
        }
    }
    if runtime_build_setup_fingerprint(setup) != PDD_BUILD_SETUP_FINGERPRINT {
        send(json!({"v": VERSION, "error": {"code": "door-hash-mismatch"}}));
        return;
    }
    if let Some(hashes_val) = setup.get("file_hashes") {
        let Some(hashes) = hashes_val.as_object() else {
            send(json!({"v": VERSION, "error": {"code": "door-hash-mismatch"}}));
            return;
        };
        if !verify_runtime_file_hashes(hashes) {
            send(json!({"v": VERSION, "error": {"code": "door-hash-mismatch"}}));
            return;
        }
    }
    let mut module_declared_errors: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    if let Some(mods) = setup.get("modules").and_then(Value::as_object) {
        for (prompt_key, mod_val) in mods {
            if let Some(errs) = mod_val.get("errors").and_then(Value::as_object) {
                let mut codes = BTreeSet::new();
                for code in errs.keys() {
                    if is_valid_error_code(code) && !code.starts_with("door-") {
                        codes.insert(code.to_owned());
                    }
                }
                if !codes.is_empty() {
                    module_declared_errors.insert(prompt_key.to_owned(), codes);
                }
            }
        }
    }
    sync_external_clock(fixed_time_sys);
    let _ = RUNTIME_CFG.set(RuntimeConfig {
        fixed_time_str,
        fixed_time_sys,
        declared_errors,
        module_declared_errors,
    });
    send(json!({"v": VERSION, "setup_ok": true}));
    while let Some(frame) = receive() {
        if frame.get("setup").is_some() {
            protocol_fail("door-invalid-frame");
        }
        serve_call(&frame, false);
    }
}
"#;

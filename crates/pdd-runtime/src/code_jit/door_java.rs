// Prompt: prompts/cli/code-space-jit.prompt.md

//! Temporary-copy Java adapter builder for the shared `pdd.door.v2` Host protocol.
//!
//! Discovers Java sources across plain `.java`, `src/`, Maven (`src/main/java`), and Gradle
//! (`src/main/java`) layouts, verifies pinned SHA-256 `file_hashes` fail-closed from a single
//! in-memory read at build time (and embeds them for re-verification against live disk on the
//! runtime `setup` frame), rewrites swapped `prompt` and `database` method bodies while preserving
//! original class and method signatures, rewrites lexical `java.time` / `System.currentTimeMillis`
//! / `new Date()` clock calls to honor runtime `fixed_time` without rebuilding when only
//! `fixed_time` or `record` changes, caches `javac -parameters` (`shell: false`) builds by fingerprint,
//! and packages a deterministic zero-dependency executable JAR (`target/pdd-door-java/pdd-door.jar`).

use super::door::{validate_setup, DoorModule, DoorSetup, Substitution};
use super::executor::error;
use serde_json::{json, Map, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs, io,
    path::{Component, Path, PathBuf},
    process::{Command, Stdio},
    sync::{Condvar, Mutex, OnceLock},
};

pub const DOOR_BUILD_JAVA_ARG: &str = "__pdd-door-build-java";
pub const JAVA_DOOR_REL_DIR: &str = "target/pdd-door-java";
pub const JAVA_DOOR_JAR_REL_PATH: &str = "target/pdd-door-java/pdd-door.jar";
const MANAGED_MARKER_FILE: &str = ".pdd-door-managed";
const MANAGED_MARKER_CONTENT: &[u8] = b"pdd.door.v2.java\n";
const OUT_DIR_LOCK_FILE: &str = ".pdd-door.lock";
const BUILD_STAMP_FILE: &str = ".build-fingerprint";

const MAX_HASHED_FILE_BYTES: u64 = 16 * 1024 * 1024;
const MAX_TOTAL_HASHED_BYTES: u64 = 32 * 1024 * 1024;
const MAX_HASHED_FILES: usize = 256;

pub fn java_door_jar_rel_path() -> &'static str {
    JAVA_DOOR_JAR_REL_PATH
}

#[derive(Debug, Clone)]
pub struct JavaDoorPrepared {
    pub out_dir: PathBuf,
    pub jar_path: PathBuf,
    pub source_roots: Vec<String>,
    pub rewritten_files: Vec<String>,
    pub compiled_files: Vec<String>,
    pub build_fingerprint: String,
}

static ACTIVE_JAVA_OUT_DIRS: OnceLock<(Mutex<BTreeSet<PathBuf>>, Condvar)> = OnceLock::new();

struct InProcessOutDirLock {
    key: PathBuf,
}

impl InProcessOutDirLock {
    fn acquire(key: PathBuf) -> Self {
        let (mtx, cv) =
            ACTIVE_JAVA_OUT_DIRS.get_or_init(|| (Mutex::new(BTreeSet::new()), Condvar::new()));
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
        if let Some((mtx, cv)) = ACTIVE_JAVA_OUT_DIRS.get() {
            let mut guard = mtx
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            guard.remove(&self.key);
            cv.notify_all();
        }
    }
}

struct OutDirLockGuard {
    _out_lock_file: fs::File,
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
        let dir = base.join(format!("pdd-door-java-locks-{uid}"));
        let mut builder = fs::DirBuilder::new();
        builder.mode(0o700);
        match builder.create(&dir) {
            Ok(()) => {}
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
            Err(e) => return Err(e),
        }
        let meta = fs::symlink_metadata(&dir)?;
        if meta.file_type().is_symlink() || !meta.is_dir() || meta.uid() != uid {
            return Err(error("permission"));
        }
        Ok(dir)
    }
    #[cfg(not(unix))]
    {
        let dir = env::temp_dir().join("pdd-door-java-locks");
        fs::create_dir_all(&dir)?;
        Ok(dir)
    }
}

fn canonicalize_deepest_existing(path: &Path) -> PathBuf {
    let mut existing = path.to_path_buf();
    let mut tail = Vec::new();
    while !existing.exists() {
        let Some(name) = existing.file_name() else {
            break;
        };
        tail.push(name.to_os_string());
        let Some(parent) = existing.parent() else {
            break;
        };
        existing = parent.to_path_buf();
    }
    let mut resolved = fs::canonicalize(&existing)
        .map(strip_windows_verbatim)
        .unwrap_or(existing);
    for seg in tail.into_iter().rev() {
        resolved.push(seg);
    }
    resolved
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
    let abs_out = canonicalize_deepest_existing(&normalize_lexical_path(&lexical));
    let key_hash = hex::encode(Sha256::digest(abs_out.to_string_lossy().as_bytes()));
    let proc_lock = InProcessOutDirLock::acquire(abs_out);

    let lock_root = stable_lock_root()?;
    let lock_path = lock_root.join(format!("{key_hash}.lock"));
    let lock_file = fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .read(true)
        .write(true)
        .open(&lock_path)?;
    lock_file.lock()?;

    let canon_out = validate_and_claim_out_dir(canon_project, out_dir)?;
    let out_lock_path = canon_out.join(OUT_DIR_LOCK_FILE);
    if let Ok(meta) = fs::symlink_metadata(&out_lock_path) {
        if meta.file_type().is_symlink() || !meta.is_file() {
            return Err(error("permission"));
        }
    }
    let out_lock_file = fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .read(true)
        .write(true)
        .open(&out_lock_path)?;
    out_lock_file.lock()?;
    Ok((
        canon_out,
        OutDirLockGuard {
            _out_lock_file: out_lock_file,
            _file: lock_file,
            _proc: proc_lock,
        },
    ))
}

fn strip_windows_verbatim(path: PathBuf) -> PathBuf {
    #[cfg(windows)]
    {
        let s = path.to_string_lossy();
        if let Some(rest) = s.strip_prefix(r"\\?\UNC\") {
            return PathBuf::from(format!(r"\\{rest}"));
        }
        if let Some(rest) = s.strip_prefix(r"\\?\") {
            return PathBuf::from(rest);
        }
    }
    path
}

fn normalize_rel(rel: &str) -> String {
    let mut s = rel.replace('\\', "/");
    while let Some(stripped) = s.strip_prefix("./") {
        s = stripped.to_owned();
    }
    s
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

fn has_control_chars(s: &str) -> bool {
    s.bytes().any(|b| b < 0x20 || b == 0x7f)
}

fn is_safe_rel_path(rel: &str) -> bool {
    if rel.is_empty()
        || rel.len() > 512
        || has_control_chars(rel)
        || rel.starts_with('/')
        || rel.starts_with('\\')
    {
        return false;
    }
    let bytes = rel.as_bytes();
    if bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' {
        return false;
    }
    for seg in rel.split(['/', '\\']) {
        if seg.is_empty() || seg == "." || seg == ".." {
            return false;
        }
    }
    true
}

fn validate_and_normalize_rel(raw: &str, err_code: &str) -> io::Result<String> {
    if raw.is_empty()
        || raw.len() > 512
        || has_control_chars(raw)
        || raw.starts_with('/')
        || raw.starts_with('\\')
    {
        return Err(error(err_code));
    }
    let bytes = raw.as_bytes();
    if bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' {
        return Err(error(err_code));
    }
    let norm = normalize_rel(raw);
    if !is_safe_rel_path(&norm) {
        return Err(error(err_code));
    }
    Ok(norm)
}

fn dir_contains_managed_marker(dir: &Path) -> io::Result<bool> {
    let marker = dir.join(MANAGED_MARKER_FILE);
    match fs::symlink_metadata(&marker) {
        Ok(m) => {
            if m.file_type().is_symlink() || !m.is_file() {
                return Err(error("permission"));
            }
            let bytes = fs::read(&marker).map_err(|_| error("permission"))?;
            Ok(bytes == MANAGED_MARKER_CONTENT)
        }
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(false),
        Err(_) => Err(error("permission")),
    }
}

fn has_nested_managed_descendant(dir: &Path, depth: usize) -> io::Result<bool> {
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
            if dir_contains_managed_marker(&path)? {
                return Ok(true);
            }
            if has_nested_managed_descendant(&path, depth + 1)? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

fn reject_escaping_symlinks_under(dir: &Path, canon_root: &Path, depth: usize) -> io::Result<()> {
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
            let canon = strip_windows_verbatim(fs::canonicalize(&path)?);
            if !canon.starts_with(canon_root) {
                return Err(error("permission"));
            }
            reject_escaping_symlinks_under(&path, canon_root, depth + 1)?;
        }
    }
    Ok(())
}

fn validate_and_claim_out_dir(canon_project: &Path, out_dir: &Path) -> io::Result<PathBuf> {
    if out_dir.as_os_str().is_empty()
        || out_dir.to_string_lossy().contains('\0')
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
    if abs_out == canon_project || canon_project.starts_with(&abs_out) {
        return Err(error("permission"));
    }
    for protected in [
        canon_project.join("src"),
        canon_project.join(".git"),
        canon_project.join("target/classes"),
        canon_project.join("target/test-classes"),
        canon_project.join("build/classes"),
        canon_project.join("build/libs"),
    ] {
        if abs_out == protected
            || abs_out.starts_with(&protected)
            || protected.starts_with(&abs_out)
        {
            return Err(error("permission"));
        }
    }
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
    {
        let mut anc = abs_out.parent();
        while let Some(parent_dir) = anc {
            if parent_dir.exists() && dir_contains_managed_marker(parent_dir)? {
                return Err(error("permission"));
            }
            anc = parent_dir.parent();
        }
    }
    let canon_preview = canonicalize_deepest_existing(&abs_out);
    {
        let mut anc = canon_preview.parent();
        while let Some(parent_dir) = anc {
            if parent_dir.exists() && dir_contains_managed_marker(parent_dir)? {
                return Err(error("permission"));
            }
            anc = parent_dir.parent();
        }
    }
    if let Ok(meta) = fs::symlink_metadata(&abs_out) {
        if !meta.is_dir() {
            return Err(error("permission"));
        }
        if has_nested_managed_descendant(&abs_out, 0)? {
            return Err(error("permission"));
        }
        if !dir_contains_managed_marker(&abs_out)? {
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
    {
        let mut anc = canon_out.parent();
        while let Some(parent_dir) = anc {
            if dir_contains_managed_marker(parent_dir)? {
                return Err(error("permission"));
            }
            anc = parent_dir.parent();
        }
    }
    for protected in [
        canon_project.join("src"),
        canon_project.join(".git"),
        canon_project.join("target/classes"),
        canon_project.join("target/test-classes"),
        canon_project.join("build/classes"),
        canon_project.join("build/libs"),
    ] {
        if canon_out == protected
            || canon_out.starts_with(&protected)
            || protected.starts_with(&canon_out)
        {
            return Err(error("permission"));
        }
    }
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
            if fs::read(&marker_path)? != MANAGED_MARKER_CONTENT {
                return Err(error("permission"));
            }
        }
        Err(e) => return Err(e),
    }
    Ok(canon_out)
}

/// Reads `DoorSetup` JSON from the path in `PDD_DOOR_SETUP` and builds `pdd-door.jar` in `cwd`.
pub fn run_java_door_build_cli(cwd: &Path, args: &[String]) -> io::Result<()> {
    let mut out_rel = JAVA_DOOR_REL_DIR.to_owned();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--out" => {
                let Some(val) = args.get(i + 1) else {
                    return Err(error("door-invalid-setup"));
                };
                if val.is_empty() || val.starts_with('-') {
                    return Err(error("door-invalid-setup"));
                }
                out_rel = val.clone();
                i += 2;
            }
            _ => return Err(error("door-invalid-setup")),
        }
    }
    let setup_path = env::var("PDD_DOOR_SETUP").map_err(|_| error("door-invalid-setup"))?;
    let raw = fs::read_to_string(&setup_path).map_err(|_| error("door-invalid-setup"))?;
    let setup: DoorSetup = serde_json::from_str(&raw).map_err(|_| error("door-invalid-setup"))?;
    let out_dir = Path::new(&out_rel);
    build_java_door(cwd, &setup, out_dir)?;
    Ok(())
}

/// Prepares the transformed Java temporary copy (without running `javac`).
pub fn prepare_java_door(
    project_dir: &Path,
    setup: &DoorSetup,
    out_dir: &Path,
) -> io::Result<JavaDoorPrepared> {
    validate_setup(setup, None)?;
    if !setup.imports.is_empty() {
        return Err(error("door-invalid-setup"));
    }
    let canon_project = strip_windows_verbatim(fs::canonicalize(project_dir)?);
    if !canon_project.is_dir() {
        return Err(error("door-invalid-setup"));
    }
    let (canon_out, _lock) = acquire_out_dir_lock(&canon_project, out_dir)?;
    prepare_java_door_locked(&canon_project, &canon_out, setup)
}

/// Verifies pinned `file_hashes`, prepares the transformed temporary Java copy, caches
/// `javac -parameters` (`shell: false`) builds by fingerprint, and packages `pdd-door.jar`.
pub fn build_java_door(
    project_dir: &Path,
    setup: &DoorSetup,
    out_dir: &Path,
) -> io::Result<PathBuf> {
    validate_setup(setup, None)?;
    if !setup.imports.is_empty() {
        return Err(error("door-invalid-setup"));
    }
    let canon_project = strip_windows_verbatim(fs::canonicalize(project_dir)?);
    if !canon_project.is_dir() {
        return Err(error("door-invalid-setup"));
    }
    let (canon_out, _lock) = acquire_out_dir_lock(&canon_project, out_dir)?;
    let prepared = prepare_java_door_locked(&canon_project, &canon_out, setup)?;

    let javac = find_javac_executable()?;
    let javac_ver = javac_version_tag(&javac)?;
    let full_stamp = hex::encode(Sha256::digest(
        format!("{}\n{}", prepared.build_fingerprint, javac_ver).as_bytes(),
    ));

    let stamp_path = prepared.out_dir.join(BUILD_STAMP_FILE);
    let jar_path = prepared.jar_path.clone();
    if let Ok(meta) = fs::symlink_metadata(&jar_path) {
        if !meta.file_type().is_symlink() && meta.is_file() {
            if let Ok(prev) = fs::read_to_string(&stamp_path) {
                if prev.trim() == full_stamp {
                    return Ok(jar_path);
                }
            }
        } else if meta.file_type().is_symlink() {
            return Err(error("permission"));
        }
    }

    let classes_dir = prepared.out_dir.join("classes");
    if let Ok(meta) = fs::symlink_metadata(&classes_dir) {
        if meta.file_type().is_symlink() || !meta.is_dir() {
            return Err(error("permission"));
        }
        let canon_classes = strip_windows_verbatim(fs::canonicalize(&classes_dir)?);
        reject_escaping_symlinks_under(&classes_dir, &canon_classes, 0)?;
        fs::remove_dir_all(&classes_dir)?;
    }
    fs::create_dir_all(&classes_dir)?;

    let src_dir = prepared.out_dir.join("src");
    let mut java_sources = Vec::new();
    collect_staged_java_files(&src_dir, &mut java_sources)?;
    java_sources.sort();
    if java_sources.is_empty() {
        return Err(error("build-failed"));
    }

    let argfile_path = prepared.out_dir.join("sources.argfile");
    let mut argfile_content = String::new();
    for p in &java_sources {
        let rel = p
            .strip_prefix(&prepared.out_dir)
            .map_err(|_| error("permission"))?;
        let rel_str = rel.to_str().ok_or_else(|| error("permission"))?;
        if has_control_chars(rel_str) {
            return Err(error("permission"));
        }
        let escaped = rel_str.replace('\\', "\\\\").replace('"', "\\\"");
        argfile_content.push('"');
        argfile_content.push_str(&escaped);
        argfile_content.push_str("\"\n");
    }
    fs::write(&argfile_path, argfile_content.as_bytes())?;

    let mut cmd = Command::new(&javac);
    cmd.arg("-parameters")
        .arg("-encoding")
        .arg("UTF-8")
        .arg("-Xlint:none")
        .arg("-d")
        .arg("classes")
        .arg("-sourcepath")
        .arg("src")
        .arg("@sources.argfile")
        .current_dir(&prepared.out_dir)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let output = cmd.output().map_err(|_| error("build-failed"))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(io::Error::other(format!("build-failed: {stderr}")));
    }

    // Package deterministic zero-dependency JAR with pure-Rust ZIP writer.
    // Keep META-INF/MANIFEST.MF first per JAR specification before sorted class entries.
    let mut class_entries: Vec<(String, Vec<u8>)> = Vec::new();
    collect_class_entries(&classes_dir, &classes_dir, &mut class_entries)?;
    class_entries.sort_by(|a, b| a.0.cmp(&b.0));
    let mut entries: Vec<(String, Vec<u8>)> = Vec::with_capacity(class_entries.len() + 1);
    entries.push((
        "META-INF/MANIFEST.MF".to_owned(),
        b"Manifest-Version: 1.0\r\nMain-Class: pdd.door.PddDoorMain\r\n\r\n".to_vec(),
    ));
    entries.extend(class_entries);

    let jar_bytes = build_deterministic_zip(&entries)?;
    let tmp_name = format!(".pdd-door.jar.tmp.{}", std::process::id());
    let tmp_path = prepared.out_dir.join(tmp_name);
    {
        use std::io::Write as _;
        let mut f = fs::OpenOptions::new()
            .write(true)
            .create(true)
            .truncate(true)
            .open(&tmp_path)?;
        f.write_all(&jar_bytes)?;
        f.sync_all().ok();
    }
    if let Err(err) = fs::rename(&tmp_path, &jar_path) {
        let _ = fs::remove_file(&tmp_path);
        return Err(err);
    }
    fs::write(&stamp_path, format!("{full_stamp}\n").as_bytes())?;
    Ok(jar_path)
}

fn find_javac_executable() -> io::Result<PathBuf> {
    let exe_name = if cfg!(windows) { "javac.exe" } else { "javac" };
    if let Ok(path_var) = env::var("PATH") {
        for dir in env::split_paths(&path_var) {
            let cand = dir.join(exe_name);
            if cand.is_file() {
                return Ok(cand);
            }
        }
    }
    if let Ok(java_home) = env::var("JAVA_HOME") {
        let cand = PathBuf::from(java_home).join("bin").join(exe_name);
        if cand.is_file() {
            return Ok(cand);
        }
    }
    Ok(PathBuf::from(exe_name))
}

fn javac_version_tag(javac: &Path) -> io::Result<String> {
    let out = Command::new(javac)
        .arg("-version")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .map_err(|_| error("build-failed"))?;
    if !out.status.success() {
        return Err(error("build-failed"));
    }
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(combined.trim().to_owned())
}

fn collect_staged_java_files(dir: &Path, out: &mut Vec<PathBuf>) -> io::Result<()> {
    if !dir.is_dir() {
        return Ok(());
    }
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        let meta = fs::symlink_metadata(&path)?;
        if meta.file_type().is_symlink() {
            return Err(error("permission"));
        }
        if meta.is_dir() {
            collect_staged_java_files(&path, out)?;
        } else if meta.is_file() && path.extension().and_then(|s| s.to_str()) == Some("java") {
            out.push(path);
        }
    }
    Ok(())
}

fn collect_class_entries(
    base: &Path,
    dir: &Path,
    out: &mut Vec<(String, Vec<u8>)>,
) -> io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        let meta = fs::symlink_metadata(&path)?;
        if meta.file_type().is_symlink() {
            return Err(error("permission"));
        }
        if meta.is_dir() {
            collect_class_entries(base, &path, out)?;
        } else if meta.is_file() {
            let rel = path
                .strip_prefix(base)
                .map_err(|_| error("permission"))?
                .to_string_lossy()
                .replace('\\', "/");
            let bytes = fs::read(&path)?;
            out.push((rel, bytes));
        }
    }
    Ok(())
}

/// Deterministic pure-Rust STORED ZIP/JAR writer (zero external CLI/crate dependencies).
fn build_deterministic_zip(entries: &[(String, Vec<u8>)]) -> io::Result<Vec<u8>> {
    let mut buf = Vec::new();
    let mut central = Vec::new();
    let mut count: u16 = 0;

    for (name, data) in entries {
        let name_bytes = name.as_bytes();
        if name_bytes.len() > u16::MAX as usize || data.len() > u32::MAX as usize {
            return Err(error("build-failed"));
        }
        let offset = u32::try_from(buf.len()).map_err(|_| error("build-failed"))?;
        let crc = crc32_ieee(data);
        let size = data.len() as u32;
        let name_len = name_bytes.len() as u16;

        // Local file header
        buf.extend_from_slice(&0x0403_4b50u32.to_le_bytes());
        buf.extend_from_slice(&20u16.to_le_bytes());
        buf.extend_from_slice(&0x0800u16.to_le_bytes());
        buf.extend_from_slice(&0u16.to_le_bytes());
        buf.extend_from_slice(&0u16.to_le_bytes());
        buf.extend_from_slice(&0x0021u16.to_le_bytes());
        buf.extend_from_slice(&crc.to_le_bytes());
        buf.extend_from_slice(&size.to_le_bytes());
        buf.extend_from_slice(&size.to_le_bytes());
        buf.extend_from_slice(&name_len.to_le_bytes());
        buf.extend_from_slice(&0u16.to_le_bytes());
        buf.extend_from_slice(name_bytes);
        buf.extend_from_slice(data);

        // Central directory entry
        central.extend_from_slice(&0x0201_4b50u32.to_le_bytes());
        central.extend_from_slice(&20u16.to_le_bytes());
        central.extend_from_slice(&20u16.to_le_bytes());
        central.extend_from_slice(&0x0800u16.to_le_bytes());
        central.extend_from_slice(&0u16.to_le_bytes());
        central.extend_from_slice(&0u16.to_le_bytes());
        central.extend_from_slice(&0x0021u16.to_le_bytes());
        central.extend_from_slice(&crc.to_le_bytes());
        central.extend_from_slice(&size.to_le_bytes());
        central.extend_from_slice(&size.to_le_bytes());
        central.extend_from_slice(&name_len.to_le_bytes());
        central.extend_from_slice(&0u16.to_le_bytes());
        central.extend_from_slice(&0u16.to_le_bytes());
        central.extend_from_slice(&0u16.to_le_bytes());
        central.extend_from_slice(&0u16.to_le_bytes());
        central.extend_from_slice(&0u32.to_le_bytes());
        central.extend_from_slice(&offset.to_le_bytes());
        central.extend_from_slice(name_bytes);

        count = count.checked_add(1).ok_or_else(|| error("build-failed"))?;
    }

    let cd_offset = u32::try_from(buf.len()).map_err(|_| error("build-failed"))?;
    let cd_size = u32::try_from(central.len()).map_err(|_| error("build-failed"))?;
    buf.extend_from_slice(&central);

    // End of central directory record
    buf.extend_from_slice(&0x0605_4b50u32.to_le_bytes());
    buf.extend_from_slice(&0u16.to_le_bytes());
    buf.extend_from_slice(&0u16.to_le_bytes());
    buf.extend_from_slice(&count.to_le_bytes());
    buf.extend_from_slice(&count.to_le_bytes());
    buf.extend_from_slice(&cd_size.to_le_bytes());
    buf.extend_from_slice(&cd_offset.to_le_bytes());
    buf.extend_from_slice(&0u16.to_le_bytes());
    Ok(buf)
}

fn crc32_ieee(data: &[u8]) -> u32 {
    let mut crc: u32 = 0xffff_ffff;
    for &b in data {
        crc ^= u32::from(b);
        for _ in 0..8 {
            let mask = (crc & 1).wrapping_neg();
            crc = (crc >> 1) ^ (0xedb8_8320 & mask);
        }
    }
    !crc
}

// ============================================================================
// Project Layout Detection & Fail-Closed SHA-256 File Verification
// ============================================================================

fn read_contained_file(
    canon_project: &Path,
    rel: &str,
    total_bytes: &mut u64,
    err_code: &str,
) -> io::Result<Vec<u8>> {
    use std::io::Read as _;
    if !is_safe_rel_path(rel) {
        return Err(error(err_code));
    }
    let full = canon_project.join(rel);
    let canon = strip_windows_verbatim(fs::canonicalize(&full).map_err(|_| error(err_code))?);
    if !canon.starts_with(canon_project) || canon == canon_project {
        return Err(error(err_code));
    }
    let file = fs::File::open(&canon).map_err(|_| error(err_code))?;
    let meta = file.metadata().map_err(|_| error(err_code))?;
    if !meta.is_file() || meta.len() > MAX_HASHED_FILE_BYTES {
        return Err(error(err_code));
    }
    let mut bytes = Vec::with_capacity(meta.len().min(64 * 1024) as usize);
    file.take(MAX_HASHED_FILE_BYTES + 1)
        .read_to_end(&mut bytes)
        .map_err(|_| error(err_code))?;
    let actual_len = bytes.len() as u64;
    if actual_len > MAX_HASHED_FILE_BYTES {
        return Err(error(err_code));
    }
    let next_total = total_bytes
        .checked_add(actual_len)
        .ok_or_else(|| error(err_code))?;
    if next_total > MAX_TOTAL_HASHED_BYTES {
        return Err(error(err_code));
    }
    *total_bytes = next_total;
    Ok(bytes)
}

fn detect_source_roots(canon_project: &Path, setup: &DoorSetup) -> Vec<String> {
    let mut roots = BTreeSet::new();
    let maven_gradle_main = canon_project.join("src/main/java");
    if maven_gradle_main.is_dir() {
        roots.insert("src/main/java".to_owned());
    } else if canon_project.join("src").is_dir() {
        roots.insert("src".to_owned());
    }
    let mut refs: Vec<&str> = Vec::new();
    if let Some(f) = setup.file.as_deref() {
        refs.push(f);
    }
    for m in setup.modules.values() {
        refs.push(&m.file);
        for spec in m.errors.values() {
            if let Some((ef, _)) = spec.split_once('#') {
                refs.push(ef);
            }
        }
    }
    for sub_key in setup.substitutions.keys() {
        if sub_key.ends_with(".java") {
            refs.push(sub_key);
        }
    }
    for r in refs {
        let norm = normalize_rel(r);
        if norm.starts_with("src/main/java/") {
            roots.insert("src/main/java".to_owned());
        } else if norm.starts_with("src/") && !roots.contains("src/main/java") {
            roots.insert("src".to_owned());
        } else {
            roots.insert(".".to_owned());
        }
    }
    if roots.is_empty() {
        roots.insert(".".to_owned());
    }
    roots.into_iter().collect()
}

fn collect_java_files_under(
    dir: &Path,
    canon_project: &Path,
    canon_out: &Path,
    out: &mut BTreeSet<String>,
    depth: usize,
) -> io::Result<()> {
    if depth > 64 {
        return Err(error("permission"));
    }
    if !dir.is_dir() {
        return Ok(());
    }
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        let meta = fs::symlink_metadata(&path)?;
        if meta.file_type().is_symlink() {
            let Ok(canon) = fs::canonicalize(&path).map(strip_windows_verbatim) else {
                continue;
            };
            if !canon.starts_with(canon_project) {
                return Err(error("door-hash-mismatch"));
            }
            if canon.is_file() && canon.extension().and_then(|s| s.to_str()) == Some("java") {
                if let Ok(rel) = path.strip_prefix(canon_project) {
                    out.insert(normalize_rel(&rel.to_string_lossy()));
                }
            }
            continue;
        }
        let canon = strip_windows_verbatim(fs::canonicalize(&path)?);
        if canon == canon_out || canon.starts_with(canon_out) {
            continue;
        }
        let rel = path
            .strip_prefix(canon_project)
            .map_err(|_| error("permission"))?;
        let rel_str = normalize_rel(&rel.to_string_lossy());
        if meta.is_dir() {
            let name = entry.file_name();
            let name_s = name.to_string_lossy();
            if matches!(
                name_s.as_ref(),
                "target" | "build" | ".git" | ".gradle" | ".mvn" | "node_modules" | ".pdd"
            ) || rel_str == "src/test"
                || rel_str.starts_with("src/test/")
            {
                continue;
            }
            collect_java_files_under(&path, canon_project, canon_out, out, depth + 1)?;
        } else if meta.is_file() && path.extension().and_then(|s| s.to_str()) == Some("java") {
            out.insert(rel_str);
            if out.len() > MAX_HASHED_FILES {
                return Err(error("door-hash-mismatch"));
            }
        }
    }
    Ok(())
}

type VerifiedJavaInputs = (
    BTreeMap<String, Vec<u8>>,
    BTreeMap<String, String>,
    BTreeSet<String>,
    Vec<String>,
);

fn load_and_verify_java_inputs(
    canon_project: &Path,
    canon_out: &Path,
    setup: &DoorSetup,
) -> io::Result<VerifiedJavaInputs> {
    let pinned_mode = setup.file_hashes.is_some();
    let source_roots = detect_source_roots(canon_project, setup);
    let mut java_files = BTreeSet::new();

    for root in &source_roots {
        let dir = if root == "." {
            canon_project.to_path_buf()
        } else {
            canon_project.join(root)
        };
        if dir.exists() {
            let root_err = if pinned_mode {
                "door-hash-mismatch"
            } else {
                "permission"
            };
            let canon_dir =
                strip_windows_verbatim(fs::canonicalize(&dir).map_err(|_| error(root_err))?);
            if !canon_dir.starts_with(canon_project) {
                return Err(error(root_err));
            }
            collect_java_files_under(&dir, canon_project, canon_out, &mut java_files, 0)?;
        }
    }

    let ref_err = if pinned_mode {
        "door-hash-mismatch"
    } else {
        "door-invalid-setup"
    };
    let mut explicit_refs = BTreeSet::new();
    if let Some(f) = setup.file.as_deref() {
        explicit_refs.insert(validate_and_normalize_rel(f, ref_err)?);
    }
    for m in setup.modules.values() {
        explicit_refs.insert(validate_and_normalize_rel(&m.file, ref_err)?);
        for spec in m.errors.values() {
            if let Some((ef, _)) = spec.split_once('#') {
                explicit_refs.insert(validate_and_normalize_rel(ef, ref_err)?);
            }
        }
    }
    for sub_key in setup.substitutions.keys() {
        if sub_key.ends_with(".java") {
            explicit_refs.insert(validate_and_normalize_rel(sub_key, ref_err)?);
        }
    }
    for r in &explicit_refs {
        if r.ends_with(".java") {
            java_files.insert(r.clone());
        }
    }

    let mut all_to_read: BTreeSet<String> = java_files.clone();
    if let Some(expected) = &setup.file_hashes {
        if expected.len() > MAX_HASHED_FILES {
            return Err(error("door-hash-mismatch"));
        }
        for k in expected.keys() {
            all_to_read.insert(validate_and_normalize_rel(k, "door-hash-mismatch")?);
        }
    }
    if all_to_read.len() > MAX_HASHED_FILES {
        return Err(error("door-hash-mismatch"));
    }

    let mut source_bytes = BTreeMap::new();
    let mut compiled_hashes = BTreeMap::new();
    let mut total_bytes = 0u64;

    for rel in &all_to_read {
        let err_code = if pinned_mode {
            "door-hash-mismatch"
        } else {
            "door-invalid-setup"
        };
        let bytes = read_contained_file(canon_project, rel, &mut total_bytes, err_code)?;
        let digest = hex::encode(Sha256::digest(&bytes));
        compiled_hashes.insert(rel.clone(), digest);
        source_bytes.insert(rel.clone(), bytes);
    }

    if let Some(expected) = &setup.file_hashes {
        let mut normalized_expected = BTreeMap::new();
        for (k, v) in expected {
            let norm = validate_and_normalize_rel(k, "door-hash-mismatch")?;
            if normalized_expected.insert(norm, v.as_str()).is_some() {
                return Err(error("door-hash-mismatch"));
            }
        }
        for jf in &java_files {
            if !normalized_expected.contains_key(jf) {
                return Err(error("door-hash-mismatch"));
            }
        }
        for (rel, expected_hex) in &normalized_expected {
            let Some(actual) = compiled_hashes.get(rel) else {
                return Err(error("door-hash-mismatch"));
            };
            if !actual.eq_ignore_ascii_case(expected_hex) {
                return Err(error("door-hash-mismatch"));
            }
        }
    }

    if java_files.is_empty() {
        return Err(error("door-invalid-setup"));
    }

    Ok((source_bytes, compiled_hashes, java_files, source_roots))
}

// ============================================================================
// Pure-Rust Java 17 Lexer & Structural Parser
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum TokKind {
    Ident,
    Punct,
    StringLit,
    CharLit,
    Number,
}

#[derive(Debug, Clone)]
struct Token {
    kind: TokKind,
    text: String,
    start: usize,
    end: usize,
}

fn lex_java(src: &str) -> Vec<Token> {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut i = 0;
    let mut tokens = Vec::new();

    while i < len {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'/' {
            i += 2;
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < len && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(len);
            continue;
        }
        if b == b'"' && i + 2 < len && bytes[i + 1] == b'"' && bytes[i + 2] == b'"' {
            let start = i;
            i += 3;
            while i < len {
                if bytes[i] == b'\\' && i + 1 < len {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' && i + 2 < len && bytes[i + 1] == b'"' && bytes[i + 2] == b'"' {
                    i += 3;
                    break;
                }
                i += 1;
            }
            tokens.push(Token {
                kind: TokKind::StringLit,
                text: src[start..i].to_owned(),
                start,
                end: i,
            });
            continue;
        }
        if b == b'"' {
            let start = i;
            i += 1;
            while i < len {
                if bytes[i] == b'\\' && i + 1 < len {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            tokens.push(Token {
                kind: TokKind::StringLit,
                text: src[start..i].to_owned(),
                start,
                end: i,
            });
            continue;
        }
        if b == b'\'' {
            let start = i;
            i += 1;
            while i < len {
                if bytes[i] == b'\\' && i + 1 < len {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'\'' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            tokens.push(Token {
                kind: TokKind::CharLit,
                text: src[start..i].to_owned(),
                start,
                end: i,
            });
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' || b == b'$' || b >= 0x80 {
            let start = i;
            while i < len {
                let ch = src[i..].chars().next().unwrap();
                if ch.is_alphanumeric() || ch == '_' || ch == '$' {
                    i += ch.len_utf8();
                } else {
                    break;
                }
            }
            tokens.push(Token {
                kind: TokKind::Ident,
                text: src[start..i].to_owned(),
                start,
                end: i,
            });
            continue;
        }
        if b.is_ascii_digit() {
            let start = i;
            while i < len
                && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'.')
            {
                i += 1;
            }
            tokens.push(Token {
                kind: TokKind::Number,
                text: src[start..i].to_owned(),
                start,
                end: i,
            });
            continue;
        }
        if b == b'.' && i + 2 < len && bytes[i + 1] == b'.' && bytes[i + 2] == b'.' {
            tokens.push(Token {
                kind: TokKind::Punct,
                text: "...".to_owned(),
                start: i,
                end: i + 3,
            });
            i += 3;
            continue;
        }
        let ch = src[i..].chars().next().unwrap();
        let next = i + ch.len_utf8();
        tokens.push(Token {
            kind: TokKind::Punct,
            text: src[i..next].to_owned(),
            start: i,
            end: next,
        });
        i = next;
    }
    tokens
}

#[derive(Debug, Clone)]
struct JavaImport {
    path: String,
    is_static: bool,
}

#[derive(Debug, Clone)]
struct JavaParam {
    name: String,
}

#[derive(Debug, Clone)]
struct JavaMethod {
    name: String,
    return_type: String,
    params: Vec<JavaParam>,
    body_span: (usize, usize),
}

#[derive(Debug, Clone)]
struct JavaTypeDecl {
    nested_name: String,
    binary_name: String,
    simple_name: String,
    methods: Vec<JavaMethod>,
}

#[derive(Debug, Clone)]
struct ParsedJavaFile {
    imports: Vec<JavaImport>,
    types: Vec<JavaTypeDecl>,
    primary_type_binary: Option<String>,
    staged_rel: String,
}

fn find_matching_delim(
    tokens: &[Token],
    open_idx: usize,
    open: &str,
    close: &str,
) -> Option<usize> {
    let mut depth = 0usize;
    let mut i = open_idx;
    while i < tokens.len() {
        if tokens[i].kind == TokKind::Punct {
            if tokens[i].text == open {
                depth += 1;
            } else if tokens[i].text == close {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(i);
                }
            }
        }
        i += 1;
    }
    None
}

fn find_matching_angle(tokens: &[Token], open_idx: usize) -> Option<usize> {
    let mut depth = 0usize;
    let mut i = open_idx;
    while i < tokens.len() {
        if tokens[i].kind == TokKind::Punct {
            if tokens[i].text == "<" {
                depth += 1;
            } else if tokens[i].text == ">" {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(i);
                }
            }
        }
        i += 1;
    }
    None
}

fn skip_annotations(tokens: &[Token], mut idx: usize) -> usize {
    while idx < tokens.len() && tokens[idx].kind == TokKind::Punct && tokens[idx].text == "@" {
        idx += 1;
        while idx < tokens.len()
            && (tokens[idx].kind == TokKind::Ident
                || (tokens[idx].kind == TokKind::Punct && tokens[idx].text == "."))
        {
            idx += 1;
        }
        if idx < tokens.len() && tokens[idx].kind == TokKind::Punct && tokens[idx].text == "(" {
            if let Some(close) = find_matching_delim(tokens, idx, "(", ")") {
                idx = close + 1;
            } else {
                break;
            }
        }
    }
    idx
}

fn is_java_modifier(s: &str) -> bool {
    matches!(
        s,
        "public"
            | "protected"
            | "private"
            | "static"
            | "final"
            | "abstract"
            | "synchronized"
            | "native"
            | "strictfp"
            | "transient"
            | "volatile"
            | "default"
            | "sealed"
            | "non-sealed"
    )
}

fn parse_java_params(tokens: &[Token], open_paren: usize, close_paren: usize) -> Vec<JavaParam> {
    let mut params = Vec::new();
    let mut i = open_paren + 1;
    while i < close_paren {
        let seg_start = i;
        let mut angle = 0usize;
        let mut paren = 0usize;
        while i < close_paren {
            if tokens[i].kind == TokKind::Punct {
                match tokens[i].text.as_str() {
                    "<" => angle += 1,
                    ">" => angle = angle.saturating_sub(1),
                    "(" => paren += 1,
                    ")" => paren = paren.saturating_sub(1),
                    "," if angle == 0 && paren == 0 => break,
                    _ => {}
                }
            }
            i += 1;
        }
        let seg_end = i;
        if i < close_paren && tokens[i].text == "," {
            i += 1;
        }
        if seg_start >= seg_end {
            continue;
        }
        let mut j = seg_start;
        while j < seg_end {
            let next = skip_annotations(tokens, j);
            if next != j {
                j = next;
                continue;
            }
            if tokens[j].kind == TokKind::Ident && tokens[j].text == "final" {
                j += 1;
                continue;
            }
            break;
        }
        let mut name_idx = seg_end.saturating_sub(1);
        while name_idx >= j + 2
            && tokens[name_idx].kind == TokKind::Punct
            && tokens[name_idx].text == "]"
            && tokens[name_idx - 1].kind == TokKind::Punct
            && tokens[name_idx - 1].text == "["
        {
            name_idx -= 2;
        }
        if name_idx <= j || tokens[name_idx].kind != TokKind::Ident {
            continue;
        }
        params.push(JavaParam {
            name: tokens[name_idx].text.clone(),
        });
    }
    params
}

#[allow(clippy::too_many_arguments)]
fn parse_java_type_body(
    src: &str,
    tokens: &[Token],
    body_open: usize,
    body_close: usize,
    enclosing_nested: &str,
    enclosing_binary: &str,
    enclosing_simple: &str,
    out_types: &mut Vec<JavaTypeDecl>,
    out_methods: &mut Vec<JavaMethod>,
) {
    let mut i = body_open + 1;
    while i < body_close {
        if tokens[i].kind == TokKind::Punct && tokens[i].text == ";" {
            i += 1;
            continue;
        }
        if tokens[i].kind == TokKind::Punct && tokens[i].text == "{" {
            if let Some(c) = find_matching_delim(tokens, i, "{", "}") {
                i = c + 1;
                continue;
            }
            break;
        }
        loop {
            let next = skip_annotations(tokens, i);
            if next != i {
                i = next;
                continue;
            }
            if i + 2 < body_close
                && tokens[i].kind == TokKind::Ident
                && tokens[i].text == "non"
                && tokens[i + 1].kind == TokKind::Punct
                && tokens[i + 1].text == "-"
                && tokens[i + 2].kind == TokKind::Ident
                && tokens[i + 2].text == "sealed"
            {
                i += 3;
                continue;
            }
            if i < body_close
                && tokens[i].kind == TokKind::Ident
                && is_java_modifier(&tokens[i].text)
            {
                if tokens[i].text == "static"
                    && i + 1 < body_close
                    && tokens[i + 1].kind == TokKind::Punct
                    && tokens[i + 1].text == "{"
                {
                    i += 1;
                    break;
                }
                i += 1;
                continue;
            }
            break;
        }
        if i >= body_close {
            break;
        }
        if tokens[i].kind == TokKind::Punct && tokens[i].text == "{" {
            if let Some(c) = find_matching_delim(tokens, i, "{", "}") {
                i = c + 1;
                continue;
            }
            break;
        }
        if tokens[i].kind == TokKind::Ident
            && matches!(
                tokens[i].text.as_str(),
                "class" | "interface" | "enum" | "record"
            )
            && i + 1 < body_close
            && tokens[i + 1].kind == TokKind::Ident
        {
            let nested_simple = tokens[i + 1].text.clone();
            let mut j = i + 2;
            while j < body_close && !(tokens[j].kind == TokKind::Punct && tokens[j].text == "{") {
                if tokens[j].kind == TokKind::Punct && tokens[j].text == "(" {
                    if let Some(c) = find_matching_delim(tokens, j, "(", ")") {
                        j = c + 1;
                        continue;
                    }
                }
                j += 1;
            }
            if j < body_close && tokens[j].text == "{" {
                if let Some(c) = find_matching_delim(tokens, j, "{", "}") {
                    let next_nested = format!("{enclosing_nested}.{nested_simple}");
                    let next_binary = format!("{enclosing_binary}${nested_simple}");
                    let mut nested_methods = Vec::new();
                    parse_java_type_body(
                        src,
                        tokens,
                        j,
                        c,
                        &next_nested,
                        &next_binary,
                        &nested_simple,
                        out_types,
                        &mut nested_methods,
                    );
                    out_types.push(JavaTypeDecl {
                        nested_name: next_nested,
                        binary_name: next_binary,
                        simple_name: nested_simple,
                        methods: nested_methods,
                    });
                    i = c + 1;
                    continue;
                }
            }
            break;
        }

        if tokens[i].kind == TokKind::Punct && tokens[i].text == "<" {
            if let Some(close_ang) = find_matching_angle(tokens, i) {
                i = close_ang + 1;
            }
        }
        let type_start = i;
        let mut scan = i;
        let mut angle = 0usize;
        while scan < body_close {
            if tokens[scan].kind == TokKind::Punct {
                match tokens[scan].text.as_str() {
                    "<" => angle += 1,
                    ">" => angle = angle.saturating_sub(1),
                    "(" | ";" | "=" | "{" if angle == 0 => break,
                    _ => {}
                }
            }
            scan += 1;
        }
        if scan >= body_close {
            break;
        }
        if tokens[scan].kind == TokKind::Punct && tokens[scan].text == "(" {
            let Some(close_paren) = find_matching_delim(tokens, scan, "(", ")") else {
                break;
            };
            let name_tok = scan.saturating_sub(1);
            let is_ctor = name_tok == type_start
                && tokens[name_tok].kind == TokKind::Ident
                && tokens[name_tok].text == enclosing_simple;
            let is_enum_const = name_tok == type_start && !is_ctor;
            let mut after = close_paren + 1;
            while after < body_close {
                if tokens[after].kind == TokKind::Punct {
                    let s = tokens[after].text.as_str();
                    if s == "{" || s == ";" || (is_enum_const && s == ",") {
                        break;
                    }
                }
                after += 1;
            }
            if after < body_close && tokens[after].text == "{" {
                if let Some(body_end) = find_matching_delim(tokens, after, "{", "}") {
                    if !is_ctor && name_tok > type_start && tokens[name_tok].kind == TokKind::Ident
                    {
                        let method_name = tokens[name_tok].text.clone();
                        let return_type = src[tokens[type_start].start..tokens[name_tok - 1].end]
                            .trim()
                            .to_owned();
                        let params = parse_java_params(tokens, scan, close_paren);
                        out_methods.push(JavaMethod {
                            name: method_name,
                            return_type,
                            params,
                            body_span: (tokens[after].start, tokens[body_end].end),
                        });
                    }
                    i = body_end + 1;
                    continue;
                }
            } else if after < body_close && matches!(tokens[after].text.as_str(), ";" | ",") {
                i = after + 1;
                continue;
            }
            i = close_paren + 1;
            continue;
        }

        let mut cur = scan;
        let mut brace = 0usize;
        let mut paren = 0usize;
        while cur < body_close {
            if tokens[cur].kind == TokKind::Punct {
                match tokens[cur].text.as_str() {
                    "{" => brace += 1,
                    "}" => brace = brace.saturating_sub(1),
                    "(" => paren += 1,
                    ")" => paren = paren.saturating_sub(1),
                    ";" if brace == 0 && paren == 0 => {
                        cur += 1;
                        break;
                    }
                    _ => {}
                }
            }
            cur += 1;
        }
        i = cur.max(scan + 1);
    }
}

fn parse_java_file(rel_path: &str, src: &str) -> io::Result<ParsedJavaFile> {
    let tokens = lex_java(src);
    let mut package_name = String::new();
    let mut imports = Vec::new();
    let mut types = Vec::new();
    let mut i = 0usize;

    while i < tokens.len() {
        if tokens[i].kind == TokKind::Punct && tokens[i].text == ";" {
            i += 1;
            continue;
        }
        if tokens[i].kind == TokKind::Ident && tokens[i].text == "package" {
            i += 1;
            let start = i;
            while i < tokens.len() && !(tokens[i].kind == TokKind::Punct && tokens[i].text == ";") {
                i += 1;
            }
            if i > start {
                package_name = tokens[start..i]
                    .iter()
                    .map(|t| t.text.as_str())
                    .collect::<String>();
            }
            i += 1;
            continue;
        }
        if tokens[i].kind == TokKind::Ident && tokens[i].text == "import" {
            i += 1;
            let mut is_static = false;
            if i < tokens.len() && tokens[i].kind == TokKind::Ident && tokens[i].text == "static" {
                is_static = true;
                i += 1;
            }
            let start = i;
            while i < tokens.len() && !(tokens[i].kind == TokKind::Punct && tokens[i].text == ";") {
                i += 1;
            }
            if i > start {
                let raw: String = tokens[start..i].iter().map(|t| t.text.as_str()).collect();
                imports.push(JavaImport {
                    path: raw,
                    is_static,
                });
            }
            i += 1;
            continue;
        }
        loop {
            let next = skip_annotations(&tokens, i);
            if next != i {
                i = next;
                continue;
            }
            if i + 2 < tokens.len()
                && tokens[i].kind == TokKind::Ident
                && tokens[i].text == "non"
                && tokens[i + 1].kind == TokKind::Punct
                && tokens[i + 1].text == "-"
                && tokens[i + 2].kind == TokKind::Ident
                && tokens[i + 2].text == "sealed"
            {
                i += 3;
                continue;
            }
            if i < tokens.len()
                && tokens[i].kind == TokKind::Ident
                && is_java_modifier(&tokens[i].text)
            {
                i += 1;
                continue;
            }
            break;
        }
        if i >= tokens.len() {
            break;
        }
        if tokens[i].kind == TokKind::Ident
            && matches!(
                tokens[i].text.as_str(),
                "class" | "interface" | "enum" | "record"
            )
            && i + 1 < tokens.len()
            && tokens[i + 1].kind == TokKind::Ident
        {
            let simple_name = tokens[i + 1].text.clone();
            let mut j = i + 2;
            while j < tokens.len() && !(tokens[j].kind == TokKind::Punct && tokens[j].text == "{") {
                if tokens[j].kind == TokKind::Punct && tokens[j].text == "(" {
                    if let Some(c) = find_matching_delim(&tokens, j, "(", ")") {
                        j = c + 1;
                        continue;
                    }
                }
                j += 1;
            }
            if j < tokens.len() && tokens[j].text == "{" {
                if let Some(c) = find_matching_delim(&tokens, j, "{", "}") {
                    let binary_name = if package_name.is_empty() {
                        simple_name.clone()
                    } else {
                        format!("{package_name}.{simple_name}")
                    };
                    let mut methods = Vec::new();
                    parse_java_type_body(
                        src,
                        &tokens,
                        j,
                        c,
                        &simple_name,
                        &binary_name,
                        &simple_name,
                        &mut types,
                        &mut methods,
                    );
                    types.push(JavaTypeDecl {
                        nested_name: simple_name.clone(),
                        binary_name,
                        simple_name,
                        methods,
                    });
                    i = c + 1;
                    continue;
                }
            }
        }
        i += 1;
    }

    if package_name == "pdd.door" || package_name.starts_with("pdd.door.") {
        return Err(error("door-invalid-setup"));
    }

    let file_stem = Path::new(rel_path)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    let primary_type_binary = types
        .iter()
        .find(|t| t.nested_name == file_stem)
        .or_else(|| types.iter().find(|t| !t.nested_name.contains('.')))
        .map(|t| t.binary_name.clone());

    let file_name = Path::new(rel_path)
        .file_name()
        .and_then(|s| s.to_str())
        .ok_or_else(|| error("door-invalid-setup"))?;
    let staged_rel = if package_name.is_empty() {
        format!("src/{file_name}")
    } else {
        format!("src/{}/{file_name}", package_name.replace('.', "/"))
    };

    Ok(ParsedJavaFile {
        imports,
        types,
        primary_type_binary,
        staged_rel,
    })
}

// ============================================================================
// Java Source Rewriters (Swapped Modules + Lexical Fixed Clock)
// ============================================================================

fn boxed_java_type(raw: &str) -> (&'static str, Option<&'static str>) {
    match raw.trim() {
        "boolean" => ("Boolean", Some("booleanValue")),
        "byte" => ("Byte", Some("byteValue")),
        "short" => ("Short", Some("shortValue")),
        "int" => ("Integer", Some("intValue")),
        "long" => ("Long", Some("longValue")),
        "float" => ("Float", Some("floatValue")),
        "double" => ("Double", Some("doubleValue")),
        "char" => ("Character", Some("charValue")),
        _ => ("", None),
    }
}

fn java_str_lit(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn is_connection_return_type(ret: &str, imports: &[JavaImport]) -> bool {
    let trimmed = ret.trim();
    if trimmed == "java.sql.Connection" {
        return true;
    }
    if trimmed == "Connection" {
        return imports.iter().any(|imp| {
            !imp.is_static && (imp.path == "java.sql.Connection" || imp.path == "java.sql.*")
        });
    }
    false
}

fn generate_swapped_method_body(
    method: &JavaMethod,
    module_prompt: &str,
    module: &DoorModule,
    swap: &Substitution,
    imports: &[JavaImport],
) -> io::Result<String> {
    let ret = method.return_type.trim();
    let (boxed_prim, unbox_fn) = boxed_java_type(ret);
    let type_ref_arg = if boxed_prim.is_empty() {
        ret
    } else {
        boxed_prim
    };

    match swap.kind.as_str() {
        "prompt" => {
            let target_prompt = swap
                .prompt
                .as_deref()
                .ok_or_else(|| error("door-invalid-setup"))?;
            let param_names: Vec<String> =
                if let Some(declared) = module.operations.get(&method.name) {
                    if !declared.is_empty() && declared.len() != method.params.len() {
                        return Err(error("door-invalid-setup"));
                    }
                    if declared.is_empty() {
                        method.params.iter().map(|p| p.name.clone()).collect()
                    } else {
                        declared.clone()
                    }
                } else {
                    method.params.iter().map(|p| p.name.clone()).collect()
                };

            let mut body = String::from("{\n        java.util.LinkedHashMap<String, Object> __pddArgs = new java.util.LinkedHashMap<>();\n");
            for (p, key_name) in method.params.iter().zip(param_names.iter()) {
                body.push_str(&format!(
                    "        __pddArgs.put({}, {});\n",
                    java_str_lit(key_name),
                    p.name
                ));
            }
            if ret == "void" {
                body.push_str(&format!(
                    "        pdd.door.PddDoorRuntime.invokeVoid({}, {}, __pddArgs, {});\n    }}",
                    java_str_lit(target_prompt),
                    java_str_lit(&method.name),
                    java_str_lit(module_prompt),
                ));
            } else if let Some(unbox) = unbox_fn {
                body.push_str(&format!(
                    "        {type_ref_arg} __pddRes = pdd.door.PddDoorRuntime.invoke({}, {}, __pddArgs, new pdd.door.PddTypeRef<{type_ref_arg}>() {{}}, {});\n        if (__pddRes == null) throw new pdd.door.PddDoorRuntime.PddUndeclaredError(\"door-application-error\");\n        return __pddRes.{unbox}();\n    }}",
                    java_str_lit(target_prompt),
                    java_str_lit(&method.name),
                    java_str_lit(module_prompt),
                ));
            } else {
                body.push_str(&format!(
                    "        return pdd.door.PddDoorRuntime.invoke({}, {}, __pddArgs, new pdd.door.PddTypeRef<{type_ref_arg}>() {{}}, {});\n    }}",
                    java_str_lit(target_prompt),
                    java_str_lit(&method.name),
                    java_str_lit(module_prompt),
                ));
            }
            Ok(body)
        }
        "database" => {
            let resource = swap
                .resource
                .as_deref()
                .ok_or_else(|| error("door-invalid-setup"))?;
            if is_connection_return_type(ret, imports) {
                return Ok(format!(
                    "{{\n        return pdd.door.PddDoorJdbc.openConnection({});\n    }}",
                    java_str_lit(resource)
                ));
            }
            let is_named_execute = matches!(
                method.name.as_str(),
                "execute" | "executeStatement" | "sqlExecute"
            );
            let sql_arg = method
                .params
                .first()
                .map(|p| p.name.as_str())
                .ok_or_else(|| error("door-invalid-setup"))?;
            let params_expr = method
                .params
                .get(1)
                .map(|p| p.name.as_str())
                .unwrap_or("null");
            let runtime_fn = if is_named_execute {
                "sqlExecute"
            } else {
                "sqlLocalQuery"
            };
            if ret == "void" {
                Ok(format!(
                    "{{\n        pdd.door.PddDoorRuntime.{runtime_fn}({}, {}, {}, new pdd.door.PddTypeRef<Void>() {{}});\n    }}",
                    java_str_lit(resource),
                    sql_arg,
                    params_expr,
                ))
            } else if let Some(unbox) = unbox_fn {
                Ok(format!(
                    "{{\n        {type_ref_arg} __pddRes = pdd.door.PddDoorRuntime.{runtime_fn}({}, {}, {}, new pdd.door.PddTypeRef<{type_ref_arg}>() {{}});\n        if (__pddRes == null) throw new pdd.door.PddDoorRuntime.PddUndeclaredError(\"door-application-error\");\n        return __pddRes.{unbox}();\n    }}",
                    java_str_lit(resource),
                    sql_arg,
                    params_expr,
                ))
            } else {
                Ok(format!(
                    "{{\n        return pdd.door.PddDoorRuntime.{runtime_fn}({}, {}, {}, new pdd.door.PddTypeRef<{type_ref_arg}>() {{}});\n    }}",
                    java_str_lit(resource),
                    sql_arg,
                    params_expr,
                ))
            }
        }
        _ => Err(error("door-invalid-setup")),
    }
}

fn rewrite_swapped_java_file(
    src: &str,
    parsed: &ParsedJavaFile,
    module_prompt: &str,
    module: &DoorModule,
    swap: &Substitution,
) -> io::Result<String> {
    let primary_binary = parsed
        .primary_type_binary
        .as_deref()
        .ok_or_else(|| error("door-invalid-setup"))?;
    let primary_type = parsed
        .types
        .iter()
        .find(|t| t.binary_name == primary_binary)
        .ok_or_else(|| error("door-invalid-setup"))?;

    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    let mut matched_ops = BTreeSet::new();

    for method in &primary_type.methods {
        let should_swap = if module.operations.is_empty() {
            true
        } else {
            module.operations.contains_key(&method.name)
        };
        if !should_swap {
            continue;
        }
        matched_ops.insert(method.name.clone());
        let replacement =
            generate_swapped_method_body(method, module_prompt, module, swap, &parsed.imports)?;
        edits.push((method.body_span.0, method.body_span.1, replacement));
    }

    if !module.operations.is_empty() {
        for expected_op in module.operations.keys() {
            if !matched_ops.contains(expected_op) {
                return Err(error("door-invalid-setup"));
            }
        }
    }

    Ok(apply_byte_edits(src, edits))
}

fn rewrite_clock_calls_in_java(src: &str, parsed: &ParsedJavaFile) -> String {
    let tokens = lex_java(src);
    let local_type_names: BTreeSet<&str> = parsed
        .types
        .iter()
        .map(|t| t.simple_name.as_str())
        .collect();

    let imports_java_time = |name: &str| -> bool {
        if local_type_names.contains(name) {
            return false;
        }
        let fq = format!("java.time.{name}");
        parsed
            .imports
            .iter()
            .any(|imp| !imp.is_static && (imp.path == fq || imp.path == "java.time.*"))
    };
    let imports_util_date = || -> bool {
        if local_type_names.contains("Date") {
            return false;
        }
        let explicit_sql_date = parsed
            .imports
            .iter()
            .any(|imp| !imp.is_static && imp.path == "java.sql.Date");
        if explicit_sql_date {
            return false;
        }
        parsed.imports.iter().any(|imp| {
            !imp.is_static && (imp.path == "java.util.Date" || imp.path == "java.util.*")
        })
    };
    let static_imports_method = |fq: &str, star_owner: &str| -> bool {
        parsed
            .imports
            .iter()
            .any(|imp| imp.is_static && (imp.path == fq || imp.path == star_owner))
    };

    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    let n = tokens.len();
    let mut i = 0usize;

    while i < n {
        let prev_is_dot =
            i > 0 && tokens[i - 1].kind == TokKind::Punct && tokens[i - 1].text == ".";
        if prev_is_dot {
            i += 1;
            continue;
        }

        if i + 7 < n
            && tokens[i].kind == TokKind::Ident
            && tokens[i].text == "java"
            && tokens[i + 1].text == "."
            && tokens[i + 2].text == "time"
            && tokens[i + 3].text == "."
            && tokens[i + 4].kind == TokKind::Ident
            && tokens[i + 5].text == "."
            && tokens[i + 6].kind == TokKind::Ident
            && tokens[i + 7].text == "("
        {
            if let Some(repl) = map_java_time_call(&tokens[i + 4].text, &tokens[i + 6].text) {
                edits.push((tokens[i].start, tokens[i + 6].end, repl.to_owned()));
                i += 7;
                continue;
            }
        }

        if i + 8 < n
            && tokens[i].text == "java"
            && tokens[i + 1].text == "."
            && tokens[i + 2].text == "lang"
            && tokens[i + 3].text == "."
            && tokens[i + 4].text == "System"
            && tokens[i + 5].text == "."
            && tokens[i + 6].text == "currentTimeMillis"
            && tokens[i + 7].text == "("
            && tokens[i + 8].text == ")"
        {
            edits.push((
                tokens[i].start,
                tokens[i + 8].end,
                "pdd.door.PddDoorClock.currentTimeMillis()".to_owned(),
            ));
            i += 9;
            continue;
        }

        if i + 7 < n
            && tokens[i].text == "new"
            && tokens[i + 1].text == "java"
            && tokens[i + 2].text == "."
            && tokens[i + 3].text == "util"
            && tokens[i + 4].text == "."
            && tokens[i + 5].text == "Date"
            && tokens[i + 6].text == "("
            && tokens[i + 7].text == ")"
            && !(i + 8 < n && tokens[i + 8].text == "{")
        {
            edits.push((
                tokens[i].start,
                tokens[i + 7].end,
                "pdd.door.PddDoorClock.newUtilDate()".to_owned(),
            ));
            i += 8;
            continue;
        }

        if i + 3 < n
            && tokens[i].text == "new"
            && tokens[i + 1].text == "Date"
            && tokens[i + 2].text == "("
            && tokens[i + 3].text == ")"
            && !(i + 4 < n && tokens[i + 4].text == "{")
            && imports_util_date()
        {
            edits.push((
                tokens[i].start,
                tokens[i + 3].end,
                "pdd.door.PddDoorClock.newUtilDate()".to_owned(),
            ));
            i += 4;
            continue;
        }

        if i + 4 < n
            && tokens[i].text == "System"
            && tokens[i + 1].text == "."
            && tokens[i + 2].text == "currentTimeMillis"
            && tokens[i + 3].text == "("
            && tokens[i + 4].text == ")"
            && !local_type_names.contains("System")
        {
            edits.push((
                tokens[i].start,
                tokens[i + 4].end,
                "pdd.door.PddDoorClock.currentTimeMillis()".to_owned(),
            ));
            i += 5;
            continue;
        }

        if i + 2 < n
            && tokens[i].text == "currentTimeMillis"
            && tokens[i + 1].text == "("
            && tokens[i + 2].text == ")"
            && static_imports_method("java.lang.System.currentTimeMillis", "java.lang.System.*")
        {
            edits.push((
                tokens[i].start,
                tokens[i + 2].end,
                "pdd.door.PddDoorClock.currentTimeMillis()".to_owned(),
            ));
            i += 3;
            continue;
        }

        if i + 3 < n
            && tokens[i].kind == TokKind::Ident
            && tokens[i + 1].text == "."
            && tokens[i + 2].kind == TokKind::Ident
            && tokens[i + 3].text == "("
            && imports_java_time(&tokens[i].text)
        {
            if let Some(repl) = map_java_time_call(&tokens[i].text, &tokens[i + 2].text) {
                edits.push((tokens[i].start, tokens[i + 2].end, repl.to_owned()));
                i += 3;
                continue;
            }
        }

        i += 1;
    }

    apply_byte_edits(src, edits)
}

fn map_java_time_call(cls: &str, method: &str) -> Option<&'static str> {
    match (cls, method) {
        ("Instant", "now") => Some("pdd.door.PddDoorClock.instantNow"),
        ("LocalDate", "now") => Some("pdd.door.PddDoorClock.localDateNow"),
        ("LocalDateTime", "now") => Some("pdd.door.PddDoorClock.localDateTimeNow"),
        ("OffsetDateTime", "now") => Some("pdd.door.PddDoorClock.offsetDateTimeNow"),
        ("ZonedDateTime", "now") => Some("pdd.door.PddDoorClock.zonedDateTimeNow"),
        ("Clock", "systemUTC") => Some("pdd.door.PddDoorClock.clockUtc"),
        ("Clock", "systemDefaultZone") => Some("pdd.door.PddDoorClock.clockDefaultZone"),
        ("Clock", "system") => Some("pdd.door.PddDoorClock.clockFor"),
        _ => None,
    }
}

/// Strips PDD ownership comments (`Prompt:` / `Generated from `) from staged temporary copies
/// under `target/pdd-door-java/src/` (preserving line numbers and leaving string/char literals
/// untouched) so PDD's ownership scanner never treats generated build copies as authored sources.
fn strip_staged_ownership_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    let mut i = 0usize;
    while i < len {
        let b = bytes[i];
        // Line comment
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'/' {
            let start = i;
            i += 2;
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            let comment = &src[start..i];
            if comment.contains("Prompt:") || comment.contains("Generated from ") {
                edits.push((start, i, "//".to_owned()));
            }
            continue;
        }
        // Block comment
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
            let start = i;
            i += 2;
            while i + 1 < len && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(len);
            let comment = &src[start..i];
            if comment.contains("Prompt:") || comment.contains("Generated from ") {
                let newlines = comment.bytes().filter(|&c| c == b'\n').count();
                let mut repl = String::from("/*");
                for _ in 0..newlines {
                    repl.push('\n');
                }
                repl.push_str("*/");
                edits.push((start, i, repl));
            }
            continue;
        }
        // Text block
        if b == b'"' && i + 2 < len && bytes[i + 1] == b'"' && bytes[i + 2] == b'"' {
            i += 3;
            while i < len {
                if bytes[i] == b'\\' && i + 1 < len {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' && i + 2 < len && bytes[i + 1] == b'"' && bytes[i + 2] == b'"' {
                    i += 3;
                    break;
                }
                i += 1;
            }
            continue;
        }
        // String literal
        if b == b'"' {
            i += 1;
            while i < len {
                if bytes[i] == b'\\' && i + 1 < len {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        // Char literal
        if b == b'\'' {
            i += 1;
            while i < len {
                if bytes[i] == b'\\' && i + 1 < len {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'\'' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        i += 1;
    }
    apply_byte_edits(src, edits)
}

fn apply_byte_edits(src: &str, mut edits: Vec<(usize, usize, String)>) -> String {
    if edits.is_empty() {
        return src.to_owned();
    }
    edits.sort_by_key(|e| e.0);
    let mut out = String::with_capacity(src.len() + 256);
    let mut cursor = 0usize;
    for (start, end, repl) in edits {
        if start < cursor || end > src.len() {
            continue;
        }
        out.push_str(&src[cursor..start]);
        out.push_str(&repl);
        cursor = end;
    }
    out.push_str(&src[cursor..]);
    out
}

// ============================================================================
// Setup Fingerprinting, File Syncing, and Manifest Generation
// ============================================================================

fn canonical_json_string(v: &Value) -> String {
    match v {
        Value::Null => "null".to_owned(),
        Value::Bool(b) => if *b { "true" } else { "false" }.to_owned(),
        Value::Number(n) => n.to_string(),
        Value::String(s) => serde_json::to_string(s).unwrap_or_else(|_| "\"\"".to_owned()),
        Value::Array(arr) => {
            let mut out = String::from("[");
            for (idx, item) in arr.iter().enumerate() {
                if idx > 0 {
                    out.push(',');
                }
                out.push_str(&canonical_json_string(item));
            }
            out.push(']');
            out
        }
        Value::Object(map) => {
            let mut keys: Vec<&String> = map.keys().collect();
            keys.sort();
            let mut out = String::from("{");
            for (idx, k) in keys.into_iter().enumerate() {
                if idx > 0 {
                    out.push(',');
                }
                out.push_str(&serde_json::to_string(k).unwrap_or_else(|_| "\"\"".to_owned()));
                out.push(':');
                out.push_str(&canonical_json_string(&map[k]));
            }
            out.push('}');
            out
        }
    }
}

fn build_setup_fingerprint(setup: &DoorSetup) -> String {
    let mut norm = Map::new();
    if !setup.modules.is_empty() {
        let mut norm_mods = Map::new();
        for (k, m) in &setup.modules {
            let mut nm = Map::new();
            nm.insert("file".into(), json!(normalize_rel(&m.file)));
            if !m.operations.is_empty() {
                nm.insert("operations".into(), json!(m.operations));
            }
            if let Some(sw) = &m.swap {
                let mut nsw = Map::new();
                nsw.insert("kind".into(), json!(sw.kind));
                if let Some(p) = &sw.prompt {
                    nsw.insert("prompt".into(), json!(p));
                }
                if let Some(r) = &sw.resource {
                    nsw.insert("resource".into(), json!(r));
                }
                nm.insert("swap".into(), Value::Object(nsw));
            }
            if !m.errors.is_empty() {
                let mut nerrs = Map::new();
                for (ec, spec) in &m.errors {
                    let norm_spec = if let Some((ef, sym)) = spec.split_once('#') {
                        format!("{}#{sym}", normalize_rel(ef))
                    } else {
                        spec.clone()
                    };
                    nerrs.insert(ec.clone(), json!(norm_spec));
                }
                nm.insert("errors".into(), Value::Object(nerrs));
            }
            norm_mods.insert(k.clone(), Value::Object(nm));
        }
        norm.insert("modules".into(), Value::Object(norm_mods));
    }
    if let Some(f) = &setup.file {
        norm.insert("file".into(), json!(normalize_rel(f)));
    }
    if let Some(e) = &setup.export {
        norm.insert("export".into(), json!(e));
    }
    if !setup.params.is_empty() {
        norm.insert("params".into(), json!(setup.params));
    }
    if !setup.imports.is_empty() {
        norm.insert("imports".into(), json!(setup.imports));
    }
    if !setup.substitutions.is_empty() {
        let mut nsubs = Map::new();
        for (k, sw) in &setup.substitutions {
            let mut nsw = Map::new();
            nsw.insert("kind".into(), json!(sw.kind));
            if let Some(p) = &sw.prompt {
                nsw.insert("prompt".into(), json!(p));
            }
            if let Some(r) = &sw.resource {
                nsw.insert("resource".into(), json!(r));
            }
            nsubs.insert(normalize_rel(k), Value::Object(nsw));
        }
        norm.insert("substitutions".into(), Value::Object(nsubs));
    }
    hex::encode(Sha256::digest(
        canonical_json_string(&Value::Object(norm)).as_bytes(),
    ))
}

fn write_safe_rel_if_changed(canon_out: &Path, rel: &str, bytes: &[u8]) -> io::Result<bool> {
    if !is_safe_rel_path(rel) {
        return Err(error("permission"));
    }
    let dst = canon_out.join(rel);
    if let Some(parent) = dst.parent() {
        let mut cur = canon_out.to_path_buf();
        let rel_parent = parent
            .strip_prefix(canon_out)
            .map_err(|_| error("permission"))?;
        for comp in rel_parent.components() {
            cur.push(comp);
            if let Ok(meta) = fs::symlink_metadata(&cur) {
                if meta.file_type().is_symlink() || !meta.is_dir() {
                    return Err(error("permission"));
                }
            } else {
                fs::create_dir(&cur)?;
            }
        }
    }
    if let Ok(meta) = fs::symlink_metadata(&dst) {
        if meta.file_type().is_symlink() || !meta.is_file() {
            return Err(error("permission"));
        }
        if let Ok(existing) = fs::read(&dst) {
            if existing == bytes {
                return Ok(false);
            }
        }
    }
    fs::write(&dst, bytes)?;
    Ok(true)
}

fn prune_stale_files(
    canon_out: &Path,
    rel_dir: &Path,
    synced_files: &BTreeSet<String>,
) -> io::Result<()> {
    let dir = canon_out.join(rel_dir);
    if !dir.is_dir() {
        return Ok(());
    }
    for entry in fs::read_dir(&dir)? {
        let entry = entry?;
        let path = entry.path();
        let meta = fs::symlink_metadata(&path)?;
        if meta.file_type().is_symlink() {
            return Err(error("permission"));
        }
        let child_rel = rel_dir.join(entry.file_name());
        let child_rel_str = normalize_rel(&child_rel.to_string_lossy());
        if meta.is_dir() {
            prune_stale_files(canon_out, &child_rel, synced_files)?;
            if fs::read_dir(&path)?.next().is_none() {
                let _ = fs::remove_dir(&path);
            }
        } else if meta.is_file() && !synced_files.contains(&child_rel_str) {
            fs::remove_file(&path)?;
        }
    }
    Ok(())
}

fn resolve_error_binary_class(
    spec: &str,
    parsed_files: &BTreeMap<String, ParsedJavaFile>,
) -> io::Result<String> {
    let Some((raw_file, sym)) = spec.split_once('#') else {
        return Err(error("door-invalid-setup"));
    };
    let norm_file = normalize_rel(raw_file);
    let parsed = parsed_files
        .get(&norm_file)
        .ok_or_else(|| error("door-invalid-setup"))?;
    let sym_dot = sym.replace("::", ".").replace('$', ".");
    if let Some(found) = parsed.types.iter().find(|t| t.nested_name == sym_dot) {
        return Ok(found.binary_name.clone());
    }
    if let Some(found) = parsed.types.iter().find(|t| t.simple_name == sym_dot) {
        return Ok(found.binary_name.clone());
    }
    Err(error("door-invalid-setup"))
}

fn prepare_java_door_locked(
    canon_project: &Path,
    canon_out: &Path,
    setup: &DoorSetup,
) -> io::Result<JavaDoorPrepared> {
    let (source_bytes, compiled_hashes, java_files, source_roots) =
        load_and_verify_java_inputs(canon_project, canon_out, setup)?;

    let mut parsed_files: BTreeMap<String, ParsedJavaFile> = BTreeMap::new();
    for rel in &java_files {
        let bytes = source_bytes
            .get(rel)
            .ok_or_else(|| error("door-invalid-setup"))?;
        let text = std::str::from_utf8(bytes).map_err(|_| error("build-failed"))?;
        let parsed = parse_java_file(rel, text)?;
        parsed_files.insert(rel.clone(), parsed);
    }

    let mut swapped_by_file: BTreeMap<String, (String, DoorModule, Substitution)> = BTreeMap::new();
    for (prompt_key, module) in &setup.modules {
        let norm_file = normalize_rel(&module.file);
        if !parsed_files.contains_key(&norm_file) {
            return Err(error("door-invalid-setup"));
        }
        if let Some(sw) = &module.swap {
            swapped_by_file.insert(norm_file, (prompt_key.clone(), module.clone(), sw.clone()));
        }
    }
    for (spec, sw) in &setup.substitutions {
        let norm_spec = normalize_rel(spec);
        let matched_rel = if parsed_files.contains_key(&norm_spec) {
            Some(norm_spec)
        } else {
            parsed_files
                .iter()
                .find(|(_, p)| {
                    p.primary_type_binary.as_deref() == Some(spec.as_str())
                        || p.types.iter().any(|t| t.nested_name == *spec)
                })
                .map(|(rel, _)| rel.clone())
        };
        let Some(rel) = matched_rel else {
            return Err(error("door-invalid-setup"));
        };
        swapped_by_file.entry(rel.clone()).or_insert_with(|| {
            (
                sw.prompt.clone().unwrap_or_else(|| rel.clone()),
                DoorModule {
                    file: rel,
                    operations: BTreeMap::new(),
                    swap: Some(sw.clone()),
                    errors: BTreeMap::new(),
                },
                sw.clone(),
            )
        });
    }

    let mut staged_to_orig: BTreeMap<String, String> = BTreeMap::new();
    for (rel, parsed) in &parsed_files {
        if let Some(prev) = staged_to_orig.insert(parsed.staged_rel.clone(), rel.clone()) {
            if prev != *rel {
                return Err(error("door-invalid-setup"));
            }
        }
    }

    let mut synced_files = BTreeSet::new();
    let mut rewritten_files = Vec::new();
    let mut fingerprint_hasher = Sha256::new();

    for (rel, parsed) in &parsed_files {
        let raw_text =
            std::str::from_utf8(&source_bytes[rel]).map_err(|_| error("build-failed"))?;
        let clock_rewritten = rewrite_clock_calls_in_java(raw_text, parsed);
        let transformed = if let Some((mod_prompt, module, swap)) = swapped_by_file.get(rel) {
            let reparsed = parse_java_file(rel, &clock_rewritten)?;
            rewrite_swapped_java_file(&clock_rewritten, &reparsed, mod_prompt, module, swap)?
        } else {
            clock_rewritten
        };
        let transformed = strip_staged_ownership_comments(&transformed);
        fingerprint_hasher.update(parsed.staged_rel.as_bytes());
        fingerprint_hasher.update(b"\0");
        fingerprint_hasher.update(transformed.as_bytes());
        fingerprint_hasher.update(b"\0");

        if write_safe_rel_if_changed(canon_out, &parsed.staged_rel, transformed.as_bytes())? {
            rewritten_files.push(parsed.staged_rel.clone());
        }
        synced_files.insert(parsed.staged_rel.clone());
    }

    let setup_fp = build_setup_fingerprint(setup);
    let mut manifest_modules_json = Map::new();
    let mut global_errors_by_class: BTreeMap<String, String> = BTreeMap::new();

    for (prompt_key, module) in &setup.modules {
        let norm_file = normalize_rel(&module.file);
        let parsed = parsed_files
            .get(&norm_file)
            .ok_or_else(|| error("door-invalid-setup"))?;
        let fqcn = parsed
            .primary_type_binary
            .clone()
            .ok_or_else(|| error("door-invalid-setup"))?;
        let mut err_map = Map::new();
        for (code, spec) in &module.errors {
            let err_binary = resolve_error_binary_class(spec, &parsed_files)?;
            err_map.insert(code.clone(), json!(err_binary));
            global_errors_by_class
                .entry(err_binary)
                .or_insert_with(|| code.clone());
        }
        manifest_modules_json.insert(
            prompt_key.clone(),
            json!({
                "file": norm_file,
                "className": fqcn,
                "swapped": module.swap.is_some(),
                "operations": module.operations,
                "errors": err_map,
            }),
        );
    }

    let single_file_class = if let Some(sf) = setup.file.as_deref() {
        let norm = normalize_rel(sf);
        let parsed = parsed_files
            .get(&norm)
            .ok_or_else(|| error("door-invalid-setup"))?;
        Some(
            parsed
                .primary_type_binary
                .clone()
                .ok_or_else(|| error("door-invalid-setup"))?,
        )
    } else {
        None
    };

    let manifest_java = generate_manifest_java(
        &canon_project.to_string_lossy(),
        setup.file_hashes.is_some(),
        &setup_fp,
        &compiled_hashes,
        &Value::Object(manifest_modules_json),
        single_file_class.as_deref(),
        setup.export.as_deref(),
        &setup.params,
        &global_errors_by_class,
    );

    let runtime_files: [(&str, &str); 7] = [
        ("src/pdd/door/PddTypeRef.java", JAVA_TYPE_REF_SRC),
        ("src/pdd/door/PddDoorClock.java", JAVA_CLOCK_SRC),
        ("src/pdd/door/PddJson.java", JAVA_JSON_SRC),
        ("src/pdd/door/PddDoorJdbc.java", JAVA_JDBC_SRC),
        ("src/pdd/door/PddDoorRuntime.java", JAVA_RUNTIME_SRC),
        ("src/pdd/door/PddDoorMain.java", JAVA_MAIN_SRC),
        ("src/pdd/door/PddDoorManifest.java", &manifest_java),
    ];

    for (staged_rel, src_str) in runtime_files {
        fingerprint_hasher.update(staged_rel.as_bytes());
        fingerprint_hasher.update(b"\0");
        fingerprint_hasher.update(src_str.as_bytes());
        fingerprint_hasher.update(b"\0");
        if write_safe_rel_if_changed(canon_out, staged_rel, src_str.as_bytes())? {
            rewritten_files.push(staged_rel.to_owned());
        }
        synced_files.insert(staged_rel.to_owned());
    }

    prune_stale_files(canon_out, Path::new("src"), &synced_files)?;

    let build_fingerprint = hex::encode(fingerprint_hasher.finalize());
    let jar_path = canon_out.join("pdd-door.jar");
    Ok(JavaDoorPrepared {
        out_dir: canon_out.to_path_buf(),
        jar_path,
        source_roots,
        rewritten_files,
        compiled_files: java_files.into_iter().collect(),
        build_fingerprint,
    })
}

#[allow(clippy::too_many_arguments)]
fn generate_manifest_java(
    project_root: &str,
    build_pinned: bool,
    setup_fingerprint: &str,
    compiled_hashes: &BTreeMap<String, String>,
    modules_json: &Value,
    single_file_class: Option<&str>,
    single_export: Option<&str>,
    single_params: &[String],
    global_errors_by_class: &BTreeMap<String, String>,
) -> String {
    let mut hashes_init = String::new();
    for (k, v) in compiled_hashes {
        hashes_init.push_str(&format!(
            "        COMPILED_HASHES.put({}, {});\n",
            java_str_lit(k),
            java_str_lit(v)
        ));
    }
    let mut global_err_init = String::new();
    for (cls, code) in global_errors_by_class {
        global_err_init.push_str(&format!(
            "        ERROR_CODE_BY_CLASS.put({}, {});\n",
            java_str_lit(cls),
            java_str_lit(code)
        ));
    }
    let mut params_init = String::new();
    for p in single_params {
        params_init.push_str(&format!(
            "        SINGLE_PARAMS.add({});\n",
            java_str_lit(p)
        ));
    }
    let single_cls_expr = single_file_class
        .map(java_str_lit)
        .unwrap_or_else(|| "null".to_owned());
    let single_exp_expr = single_export
        .map(java_str_lit)
        .unwrap_or_else(|| "null".to_owned());
    let modules_str = serde_json::to_string(modules_json).unwrap_or_else(|_| "{}".to_owned());

    format!(
        r#"package pdd.door;

import java.util.*;

public final class PddDoorManifest {{
    public static final String PROJECT_ROOT = {project_root};
    public static final boolean BUILD_PINNED = {build_pinned};
    public static final String BUILD_SETUP_FINGERPRINT = {setup_fp};
    public static final String SINGLE_FILE_CLASS = {single_cls_expr};
    public static final String SINGLE_EXPORT = {single_exp_expr};
    public static final String MODULES_JSON = {modules_lit};
    public static final Map<String, String> COMPILED_HASHES = new LinkedHashMap<>();
    public static final Map<String, String> ERROR_CODE_BY_CLASS = new LinkedHashMap<>();
    public static final List<String> SINGLE_PARAMS = new ArrayList<>();

    static {{
{hashes_init}{global_err_init}{params_init}    }}
}}
"#,
        project_root = java_str_lit(project_root),
        build_pinned = if build_pinned { "true" } else { "false" },
        setup_fp = java_str_lit(setup_fingerprint),
        single_cls_expr = single_cls_expr,
        single_exp_expr = single_exp_expr,
        modules_lit = java_str_lit(&modules_str),
        hashes_init = hashes_init,
        global_err_init = global_err_init,
        params_init = params_init,
    )
}

// ============================================================================
// Embedded Zero-Dependency Pure-Java 17 Runtime (`package pdd.door;`)
// ============================================================================

const JAVA_TYPE_REF_SRC: &str = r#"package pdd.door;

import java.lang.reflect.ParameterizedType;
import java.lang.reflect.Type;

public abstract class PddTypeRef<T> {
    private final Type type;

    protected PddTypeRef() {
        Type superClass = getClass().getGenericSuperclass();
        if (superClass instanceof ParameterizedType) {
            this.type = ((ParameterizedType) superClass).getActualTypeArguments()[0];
        } else {
            this.type = Object.class;
        }
    }

    public Type getType() {
        return type;
    }
}
"#;

const JAVA_CLOCK_SRC: &str = r#"package pdd.door;

import java.time.*;
import java.util.Date;
import java.util.TimeZone;

public final class PddDoorClock {
    private static volatile Instant fixedInstant = null;

    private PddDoorClock() {}

    public static void setFixedTime(Instant instant) {
        fixedInstant = instant;
        if (instant != null) {
            TimeZone.setDefault(TimeZone.getTimeZone("UTC"));
        }
    }

    public static Instant getFixedTime() {
        return fixedInstant;
    }

    public static Clock clockUtc() {
        Instant f = fixedInstant;
        return f != null ? Clock.fixed(f, ZoneOffset.UTC) : Clock.systemUTC();
    }

    public static Clock clockDefaultZone() {
        Instant f = fixedInstant;
        return f != null ? Clock.fixed(f, ZoneOffset.UTC) : Clock.systemDefaultZone();
    }

    public static Clock clockFor(ZoneId zone) {
        Instant f = fixedInstant;
        return f != null ? Clock.fixed(f, zone) : Clock.system(zone);
    }

    public static Instant instantNow() {
        Instant f = fixedInstant;
        return f != null ? f : Instant.now();
    }

    public static Instant instantNow(Clock clock) {
        return Instant.now(clock);
    }

    public static LocalDate localDateNow() {
        Instant f = fixedInstant;
        return f != null ? LocalDate.ofInstant(f, ZoneOffset.UTC) : LocalDate.now();
    }

    public static LocalDate localDateNow(ZoneId zone) {
        Instant f = fixedInstant;
        return f != null ? LocalDate.ofInstant(f, zone) : LocalDate.now(zone);
    }

    public static LocalDate localDateNow(Clock clock) {
        return LocalDate.now(clock);
    }

    public static LocalDateTime localDateTimeNow() {
        Instant f = fixedInstant;
        return f != null ? LocalDateTime.ofInstant(f, ZoneOffset.UTC) : LocalDateTime.now();
    }

    public static LocalDateTime localDateTimeNow(ZoneId zone) {
        Instant f = fixedInstant;
        return f != null ? LocalDateTime.ofInstant(f, zone) : LocalDateTime.now(zone);
    }

    public static LocalDateTime localDateTimeNow(Clock clock) {
        return LocalDateTime.now(clock);
    }

    public static OffsetDateTime offsetDateTimeNow() {
        Instant f = fixedInstant;
        return f != null ? OffsetDateTime.ofInstant(f, ZoneOffset.UTC) : OffsetDateTime.now();
    }

    public static OffsetDateTime offsetDateTimeNow(ZoneId zone) {
        Instant f = fixedInstant;
        return f != null ? OffsetDateTime.ofInstant(f, zone) : OffsetDateTime.now(zone);
    }

    public static OffsetDateTime offsetDateTimeNow(Clock clock) {
        return OffsetDateTime.now(clock);
    }

    public static ZonedDateTime zonedDateTimeNow() {
        Instant f = fixedInstant;
        return f != null ? ZonedDateTime.ofInstant(f, ZoneOffset.UTC) : ZonedDateTime.now();
    }

    public static ZonedDateTime zonedDateTimeNow(ZoneId zone) {
        Instant f = fixedInstant;
        return f != null ? ZonedDateTime.ofInstant(f, zone) : ZonedDateTime.now(zone);
    }

    public static ZonedDateTime zonedDateTimeNow(Clock clock) {
        return ZonedDateTime.now(clock);
    }

    public static long currentTimeMillis() {
        Instant f = fixedInstant;
        return f != null ? f.toEpochMilli() : System.currentTimeMillis();
    }

    public static Date newUtilDate() {
        Instant f = fixedInstant;
        return f != null ? Date.from(f) : new Date();
    }
}
"#;

const JAVA_JSON_SRC: &str = r#"package pdd.door;

import java.lang.reflect.*;
import java.math.BigDecimal;
import java.math.BigInteger;
import java.time.*;
import java.util.*;

public final class PddJson {
    private static final int MAX_DEPTH = 128;

    private PddJson() {}

    public static final class JsonParseException extends RuntimeException {
        public JsonParseException(String msg) { super(msg); }
    }

    public static Object parse(String text) {
        if (text == null) throw new JsonParseException("null json");
        Parser p = new Parser(text);
        Object val = p.parseValue(0);
        p.skipWs();
        if (p.pos != p.len) throw new JsonParseException("trailing input");
        return val;
    }

    private static final class Parser {
        final String s;
        final int len;
        int pos;

        Parser(String s) {
            this.s = s;
            this.len = s.length();
        }

        void skipWs() {
            while (pos < len) {
                char c = s.charAt(pos);
                if (c == ' ' || c == '\t' || c == '\r' || c == '\n') pos++;
                else break;
            }
        }

        Object parseValue(int depth) {
            if (depth > MAX_DEPTH) throw new JsonParseException("depth limit");
            skipWs();
            if (pos >= len) throw new JsonParseException("eof");
            char c = s.charAt(pos);
            switch (c) {
                case '{': return parseObject(depth + 1);
                case '[': return parseArray(depth + 1);
                case '"': return parseString();
                case 't': return parseLiteral("true", Boolean.TRUE);
                case 'f': return parseLiteral("false", Boolean.FALSE);
                case 'n': return parseLiteral("null", null);
                default:
                    if (c == '-' || (c >= '0' && c <= '9')) return parseNumber();
                    throw new JsonParseException("unexpected char: " + c);
            }
        }

        Object parseLiteral(String lit, Object val) {
            if (!s.startsWith(lit, pos)) throw new JsonParseException("bad literal");
            pos += lit.length();
            return val;
        }

        Map<String, Object> parseObject(int depth) {
            pos++; // '{'
            Map<String, Object> map = new LinkedHashMap<>();
            skipWs();
            if (pos < len && s.charAt(pos) == '}') {
                pos++;
                return map;
            }
            while (true) {
                skipWs();
                if (pos >= len || s.charAt(pos) != '"') throw new JsonParseException("expected key");
                String key = parseString();
                skipWs();
                if (pos >= len || s.charAt(pos) != ':') throw new JsonParseException("expected :");
                pos++;
                Object val = parseValue(depth);
                map.put(key, val);
                skipWs();
                if (pos >= len) throw new JsonParseException("unterminated object");
                char sep = s.charAt(pos);
                if (sep == '}') { pos++; return map; }
                if (sep != ',') throw new JsonParseException("expected , or }");
                pos++;
            }
        }

        List<Object> parseArray(int depth) {
            pos++; // '['
            List<Object> list = new ArrayList<>();
            skipWs();
            if (pos < len && s.charAt(pos) == ']') {
                pos++;
                return list;
            }
            while (true) {
                list.add(parseValue(depth));
                skipWs();
                if (pos >= len) throw new JsonParseException("unterminated array");
                char sep = s.charAt(pos);
                if (sep == ']') { pos++; return list; }
                if (sep != ',') throw new JsonParseException("expected , or ]");
                pos++;
            }
        }

        String parseString() {
            pos++; // '"'
            StringBuilder sb = new StringBuilder();
            while (pos < len) {
                char c = s.charAt(pos++);
                if (c == '"') return sb.toString();
                if (c < 0x20) throw new JsonParseException("unescaped control char");
                if (c == '\\') {
                    if (pos >= len) throw new JsonParseException("unterminated escape");
                    char esc = s.charAt(pos++);
                    switch (esc) {
                        case '"': sb.append('"'); break;
                        case '\\': sb.append('\\'); break;
                        case '/': sb.append('/'); break;
                        case 'b': sb.append('\b'); break;
                        case 'f': sb.append('\f'); break;
                        case 'n': sb.append('\n'); break;
                        case 'r': sb.append('\r'); break;
                        case 't': sb.append('\t'); break;
                        case 'u':
                            if (pos + 4 > len) throw new JsonParseException("bad unicode escape");
                            int code = 0;
                            for (int hi = 0; hi < 4; hi++) {
                                char hc = s.charAt(pos + hi);
                                int digit = (hc >= '0' && hc <= '9') ? (hc - '0')
                                        : (hc >= 'a' && hc <= 'f') ? (10 + hc - 'a')
                                        : (hc >= 'A' && hc <= 'F') ? (10 + hc - 'A')
                                        : -1;
                                if (digit < 0) throw new JsonParseException("bad unicode escape");
                                code = (code << 4) | digit;
                            }
                            pos += 4;
                            sb.append((char) code);
                            break;
                        default:
                            throw new JsonParseException("bad escape");
                    }
                } else {
                    sb.append(c);
                }
            }
            throw new JsonParseException("unterminated string");
        }

        Number parseNumber() {
            int start = pos;
            if (s.charAt(pos) == '-') pos++;
            if (pos >= len) throw new JsonParseException("bad number");
            if (s.charAt(pos) == '0') {
                pos++;
            } else if (s.charAt(pos) >= '1' && s.charAt(pos) <= '9') {
                while (pos < len && s.charAt(pos) >= '0' && s.charAt(pos) <= '9') pos++;
            } else {
                throw new JsonParseException("bad number");
            }
            boolean isFloat = false;
            if (pos < len && s.charAt(pos) == '.') {
                isFloat = true;
                pos++;
                if (pos >= len || s.charAt(pos) < '0' || s.charAt(pos) > '9') {
                    throw new JsonParseException("bad fraction");
                }
                while (pos < len && s.charAt(pos) >= '0' && s.charAt(pos) <= '9') pos++;
            }
            if (pos < len && (s.charAt(pos) == 'e' || s.charAt(pos) == 'E')) {
                isFloat = true;
                pos++;
                if (pos < len && (s.charAt(pos) == '+' || s.charAt(pos) == '-')) pos++;
                if (pos >= len || s.charAt(pos) < '0' || s.charAt(pos) > '9') {
                    throw new JsonParseException("bad exponent");
                }
                while (pos < len && s.charAt(pos) >= '0' && s.charAt(pos) <= '9') pos++;
            }
            String numStr = s.substring(start, pos);
            if (!isFloat) {
                try {
                    return Long.parseLong(numStr);
                } catch (NumberFormatException ignored) {
                    return new BigDecimal(numStr);
                }
            }
            double d = Double.parseDouble(numStr);
            if (!Double.isFinite(d)) throw new JsonParseException("non-finite number");
            return d;
        }
    }

    public static String stringify(Object val) {
        return stringifyInternal(val, false);
    }

    public static String canonicalStringify(Object val) {
        return stringifyInternal(val, true);
    }

    private static String stringifyInternal(Object val, boolean sortKeys) {
        StringBuilder sb = new StringBuilder();
        IdentityHashMap<Object, Boolean> seen = new IdentityHashMap<>();
        writeJson(val, sb, sortKeys, seen, 0);
        return sb.toString();
    }

    private static boolean isJdkClass(Class<?> cls) {
        String name = cls.getName();
        return name.startsWith("java.") || name.startsWith("javax.")
                || name.startsWith("jdk.") || name.startsWith("sun.");
    }

    private static void writeString(String s, StringBuilder sb) {
        sb.append('"');
        for (int i = 0; i < s.length(); i++) {
            char c = s.charAt(i);
            switch (c) {
                case '"': sb.append("\\\""); break;
                case '\\': sb.append("\\\\"); break;
                case '\b': sb.append("\\b"); break;
                case '\f': sb.append("\\f"); break;
                case '\n': sb.append("\\n"); break;
                case '\r': sb.append("\\r"); break;
                case '\t': sb.append("\\t"); break;
                default:
                    if (c < 0x20) {
                        sb.append(String.format("\\u%04x", (int) c));
                    } else {
                        sb.append(c);
                    }
            }
        }
        sb.append('"');
    }

    @SuppressWarnings("unchecked")
    private static void writeJson(
            Object val,
            StringBuilder sb,
            boolean sortKeys,
            IdentityHashMap<Object, Boolean> seen,
            int depth
    ) {
        if (depth > MAX_DEPTH) throw new IllegalArgumentException("json depth limit");
        if (val == null) {
            sb.append("null");
            return;
        }
        if (val instanceof Boolean) {
            sb.append(((Boolean) val) ? "true" : "false");
            return;
        }
        if (val instanceof Number) {
            if (val instanceof Double) {
                double d = (Double) val;
                if (!Double.isFinite(d)) throw new IllegalArgumentException("non-finite double");
                if (d == Math.rint(d) && d >= -9007199254740991.0 && d <= 9007199254740991.0 && Double.compare(d, -0.0) != 0) {
                    sb.append((long) d);
                } else {
                    sb.append(Double.toString(d));
                }
            } else if (val instanceof Float) {
                float f = (Float) val;
                if (!Float.isFinite(f)) throw new IllegalArgumentException("non-finite float");
                sb.append(Float.toString(f));
            } else if (val instanceof BigDecimal) {
                sb.append(((BigDecimal) val).toPlainString());
            } else {
                sb.append(val.toString());
            }
            return;
        }
        if (val instanceof CharSequence || val instanceof Character) {
            writeString(val.toString(), sb);
            return;
        }
        if (val instanceof Enum<?>) {
            writeString(((Enum<?>) val).name(), sb);
            return;
        }
        if (val instanceof Optional<?>) {
            Optional<?> opt = (Optional<?>) val;
            writeJson(opt.orElse(null), sb, sortKeys, seen, depth + 1);
            return;
        }
        if (val instanceof Instant || val instanceof LocalDate || val instanceof LocalDateTime
                || val instanceof OffsetDateTime || val instanceof ZonedDateTime || val instanceof UUID) {
            writeString(val.toString(), sb);
            return;
        }
        if (val instanceof Date) {
            writeString(((Date) val).toInstant().toString(), sb);
            return;
        }
        if (seen.put(val, Boolean.TRUE) != null) {
            throw new IllegalArgumentException("cyclic object");
        }
        try {
            if (val instanceof Map<?, ?>) {
                Map<?, ?> m = (Map<?, ?>) val;
                List<Map.Entry<String, Object>> entries = new ArrayList<>();
                for (Map.Entry<?, ?> e : m.entrySet()) {
                    entries.add(new AbstractMap.SimpleEntry<>(String.valueOf(e.getKey()), e.getValue()));
                }
                if (sortKeys) {
                    entries.sort(Comparator.comparing(Map.Entry::getKey));
                }
                sb.append('{');
                for (int i = 0; i < entries.size(); i++) {
                    if (i > 0) sb.append(',');
                    writeString(entries.get(i).getKey(), sb);
                    sb.append(':');
                    writeJson(entries.get(i).getValue(), sb, sortKeys, seen, depth + 1);
                }
                sb.append('}');
                return;
            }
            if (val instanceof Collection<?>) {
                sb.append('[');
                int idx = 0;
                for (Object item : (Collection<?>) val) {
                    if (idx++ > 0) sb.append(',');
                    writeJson(item, sb, sortKeys, seen, depth + 1);
                }
                sb.append(']');
                return;
            }
            Class<?> cls = val.getClass();
            if (cls.isArray()) {
                int n = Array.getLength(val);
                sb.append('[');
                for (int i = 0; i < n; i++) {
                    if (i > 0) sb.append(',');
                    writeJson(Array.get(val, i), sb, sortKeys, seen, depth + 1);
                }
                sb.append(']');
                return;
            }
            // Java 17 records
            if (cls.isRecord()) {
                RecordComponent[] comps = cls.getRecordComponents();
                Map<String, Object> recMap = new LinkedHashMap<>();
                for (RecordComponent rc : comps) {
                    Method acc = rc.getAccessor();
                    if (!isJdkClass(cls)) {
                        try { acc.setAccessible(true); } catch (Exception ignored) {}
                    }
                    recMap.put(rc.getName(), acc.invoke(val));
                }
                writeJson(recMap, sb, sortKeys, seen, depth + 1);
                return;
            }
            // User POJO / DTO
            if (!isJdkClass(cls)) {
                Map<String, Object> fields = new LinkedHashMap<>();
                List<Class<?>> chain = new ArrayList<>();
                for (Class<?> c = cls; c != null && c != Object.class && !isJdkClass(c); c = c.getSuperclass()) {
                    chain.add(c);
                }
                Collections.reverse(chain);
                for (Class<?> c : chain) {
                    for (Field f : c.getDeclaredFields()) {
                        int mods = f.getModifiers();
                        if (Modifier.isStatic(mods) || Modifier.isTransient(mods) || f.isSynthetic()) continue;
                        try {
                            f.setAccessible(true);
                            fields.put(f.getName(), f.get(val));
                        } catch (Exception ignored) {}
                    }
                }
                writeJson(fields, sb, sortKeys, seen, depth + 1);
                return;
            }
            writeString(val.toString(), sb);
        } catch (RuntimeException re) {
            throw re;
        } catch (Exception ex) {
            throw new RuntimeException(ex);
        } finally {
            seen.remove(val);
        }
    }

    @SuppressWarnings({"unchecked", "rawtypes"})
    public static Object convertToType(Object val, Type targetType) {
        if (targetType == Void.class || targetType == void.class) {
            return null;
        }
        if (targetType == Object.class) {
            return val;
        }
        if (targetType instanceof ParameterizedType) {
            ParameterizedType pt = (ParameterizedType) targetType;
            Class<?> raw = (Class<?>) pt.getRawType();
            Type[] args = pt.getActualTypeArguments();
            if (raw == Optional.class) {
                if (val == null) return Optional.empty();
                return Optional.ofNullable(convertToType(val, args[0]));
            }
            if (val == null) return null;
            if (List.class.isAssignableFrom(raw) || Collection.class == raw) {
                List<?> src = toList(val);
                List<Object> out = new ArrayList<>(src.size());
                for (Object item : src) out.add(convertToType(item, args[0]));
                return out;
            }
            if (Set.class.isAssignableFrom(raw)) {
                List<?> src = toList(val);
                Set<Object> out = new LinkedHashSet<>();
                for (Object item : src) out.add(convertToType(item, args[0]));
                return out;
            }
            if (Map.class.isAssignableFrom(raw)) {
                if (!(val instanceof Map<?, ?>)) {
                    throw new IllegalArgumentException("expected map");
                }
                Map<?, ?> src = (Map<?, ?>) val;
                Map<Object, Object> out = new LinkedHashMap<>();
                for (Map.Entry<?, ?> e : src.entrySet()) {
                    Object k = convertToType(e.getKey(), args[0]);
                    Object v = convertToType(e.getValue(), args[1]);
                    out.put(k, v);
                }
                return out;
            }
            return convertToType(val, raw);
        }
        if (targetType instanceof GenericArrayType) {
            if (val == null) return null;
            Type comp = ((GenericArrayType) targetType).getGenericComponentType();
            List<?> src = toList(val);
            Class<?> rawComp = rawClass(comp);
            Object arr = Array.newInstance(rawComp, src.size());
            for (int i = 0; i < src.size(); i++) {
                Array.set(arr, i, convertToType(src.get(i), comp));
            }
            return arr;
        }
        if (targetType instanceof WildcardType) {
            Type[] upper = ((WildcardType) targetType).getUpperBounds();
            return convertToType(val, upper.length > 0 ? upper[0] : Object.class);
        }
        if (!(targetType instanceof Class<?>)) {
            return val;
        }
        Class<?> cls = (Class<?>) targetType;
        if (cls == Optional.class) {
            return Optional.ofNullable(val);
        }
        if (val == null) {
            if (cls.isPrimitive()) {
                throw new IllegalArgumentException("null for primitive " + cls.getName());
            }
            return null;
        }
        if (cls.isInstance(val)) {
            return val;
        }
        if (cls == String.class) {
            if (val instanceof String) return val;
            throw new IllegalArgumentException("expected string, got " + val.getClass().getName());
        }
        if (cls == boolean.class || cls == Boolean.class) {
            if (val instanceof Boolean) return val;
            throw new IllegalArgumentException("expected boolean");
        }
        if (cls == int.class || cls == Integer.class) {
            long lv = toExactLong(val);
            if (lv < Integer.MIN_VALUE || lv > Integer.MAX_VALUE) {
                throw new IllegalArgumentException("int overflow: " + lv);
            }
            return (int) lv;
        }
        if (cls == long.class || cls == Long.class) {
            return toExactLong(val);
        }
        if (cls == double.class || cls == Double.class) {
            return toNumber(val).doubleValue();
        }
        if (cls == float.class || cls == Float.class) {
            return toNumber(val).floatValue();
        }
        if (cls == short.class || cls == Short.class) {
            long lv = toExactLong(val);
            if (lv < Short.MIN_VALUE || lv > Short.MAX_VALUE) {
                throw new IllegalArgumentException("short overflow: " + lv);
            }
            return (short) lv;
        }
        if (cls == byte.class || cls == Byte.class) {
            long lv = toExactLong(val);
            if (lv < Byte.MIN_VALUE || lv > Byte.MAX_VALUE) {
                throw new IllegalArgumentException("byte overflow: " + lv);
            }
            return (byte) lv;
        }
        if (cls == char.class || cls == Character.class) {
            if (!(val instanceof String)) throw new IllegalArgumentException("expected single char string");
            String s = (String) val;
            if (s.length() != 1) throw new IllegalArgumentException("expected single char");
            return s.charAt(0);
        }
        if (cls == BigDecimal.class) {
            if (val instanceof BigDecimal) return val;
            if (val instanceof Number) return new BigDecimal(val.toString());
            return new BigDecimal(String.valueOf(val));
        }
        if (cls == BigInteger.class) {
            if (val instanceof BigInteger) return val;
            if (val instanceof Number) return BigInteger.valueOf(((Number) val).longValue());
            return new BigInteger(String.valueOf(val));
        }
        if (cls == Number.class) {
            return toNumber(val);
        }
        if (cls.isEnum()) {
            return Enum.valueOf((Class<Enum>) cls, String.valueOf(val));
        }
        if (cls == Instant.class) return Instant.parse(String.valueOf(val));
        if (cls == LocalDate.class) return LocalDate.parse(String.valueOf(val));
        if (cls == LocalDateTime.class) return LocalDateTime.parse(String.valueOf(val));
        if (cls == OffsetDateTime.class) return OffsetDateTime.parse(String.valueOf(val));
        if (cls == ZonedDateTime.class) return ZonedDateTime.parse(String.valueOf(val));
        if (cls == UUID.class) return UUID.fromString(String.valueOf(val));
        if (cls == Date.class) return Date.from(Instant.parse(String.valueOf(val)));
        if (cls.isArray()) {
            List<?> src = toList(val);
            Class<?> comp = cls.getComponentType();
            Object arr = Array.newInstance(comp, src.size());
            for (int i = 0; i < src.size(); i++) {
                Array.set(arr, i, convertToType(src.get(i), comp));
            }
            return arr;
        }
        if (List.class.isAssignableFrom(cls) || Collection.class == cls) {
            return new ArrayList<>(toList(val));
        }
        if (Set.class.isAssignableFrom(cls)) {
            return new LinkedHashSet<>(toList(val));
        }
        if (Map.class.isAssignableFrom(cls)) {
            if (!(val instanceof Map<?, ?>)) throw new IllegalArgumentException("expected map");
            return new LinkedHashMap<>((Map<?, ?>) val);
        }
        // Java 17 Record or User POJO from JSON Object
        if (val instanceof Map<?, ?> && !isJdkClass(cls)) {
            return instantiateObjectFromMap((Map<?, ?>) val, cls);
        }
        throw new IllegalArgumentException("cannot convert " + val.getClass().getName() + " to " + cls.getName());
    }

    private static Class<?> rawClass(Type t) {
        if (t instanceof Class<?>) return (Class<?>) t;
        if (t instanceof ParameterizedType) return (Class<?>) ((ParameterizedType) t).getRawType();
        return Object.class;
    }

    private static Number toNumber(Object val) {
        if (val instanceof Number) return (Number) val;
        throw new IllegalArgumentException("expected number, got " + val.getClass().getName());
    }

    private static long toExactLong(Object val) {
        if (val instanceof Long || val instanceof Integer || val instanceof Short || val instanceof Byte) {
            return ((Number) val).longValue();
        }
        if (val instanceof BigInteger) {
            return ((BigInteger) val).longValueExact();
        }
        if (val instanceof BigDecimal) {
            return ((BigDecimal) val).longValueExact();
        }
        if (val instanceof Double || val instanceof Float) {
            double d = ((Number) val).doubleValue();
            if (!Double.isFinite(d) || d != Math.rint(d) || d < -9223372036854775808.0 || d >= 9223372036854775808.0) {
                throw new IllegalArgumentException("non-integral number for integer type: " + d);
            }
            return (long) d;
        }
        throw new IllegalArgumentException("expected integer, got " + val.getClass().getName());
    }

    private static List<?> toList(Object val) {
        if (val instanceof List<?>) return (List<?>) val;
        if (val instanceof Collection<?>) return new ArrayList<>((Collection<?>) val);
        if (val.getClass().isArray()) {
            int n = Array.getLength(val);
            List<Object> out = new ArrayList<>(n);
            for (int i = 0; i < n; i++) out.add(Array.get(val, i));
            return out;
        }
        throw new IllegalArgumentException("expected array/list");
    }

    private static Object instantiateObjectFromMap(Map<?, ?> rawMap, Class<?> cls) {
        try {
            if (cls.isRecord()) {
                RecordComponent[] comps = cls.getRecordComponents();
                Class<?>[] paramTypes = new Class<?>[comps.length];
                Object[] args = new Object[comps.length];
                for (int i = 0; i < comps.length; i++) {
                    paramTypes[i] = comps[i].getType();
                    Object v = rawMap.get(comps[i].getName());
                    args[i] = convertToType(v, comps[i].getGenericType());
                }
                Constructor<?> ctor = cls.getDeclaredConstructor(paramTypes);
                ctor.setAccessible(true);
                return ctor.newInstance(args);
            }
            // Try matching constructor by `-parameters` parameter names first
            Constructor<?>[] ctors = cls.getDeclaredConstructors();
            Constructor<?> noArg = null;
            Constructor<?> bestCtor = null;
            int bestScore = -1;
            for (Constructor<?> c : ctors) {
                Parameter[] ps = c.getParameters();
                if (ps.length == 0) {
                    noArg = c;
                    continue;
                }
                int matched = 0;
                boolean allKnown = true;
                for (Parameter p : ps) {
                    if (rawMap.containsKey(p.getName())) {
                        matched++;
                    } else if (p.getType().isPrimitive()) {
                        allKnown = false;
                        break;
                    }
                }
                if (allKnown && matched > bestScore && matched > 0) {
                    bestScore = matched;
                    bestCtor = c;
                }
            }
            if (bestCtor != null && (noArg == null || bestScore == rawMap.size())) {
                bestCtor.setAccessible(true);
                Parameter[] ps = bestCtor.getParameters();
                Type[] gtypes = bestCtor.getGenericParameterTypes();
                Object[] args = new Object[ps.length];
                for (int i = 0; i < ps.length; i++) {
                    Object v = rawMap.get(ps[i].getName());
                    args[i] = convertToType(v, gtypes[i]);
                }
                return bestCtor.newInstance(args);
            }
            if (noArg != null) {
                noArg.setAccessible(true);
                Object inst = noArg.newInstance();
                for (Class<?> c = cls; c != null && c != Object.class && !isJdkClass(c); c = c.getSuperclass()) {
                    for (Field f : c.getDeclaredFields()) {
                        if (Modifier.isStatic(f.getModifiers()) || f.isSynthetic()) continue;
                        if (rawMap.containsKey(f.getName())) {
                            f.setAccessible(true);
                            f.set(inst, convertToType(rawMap.get(f.getName()), f.getGenericType()));
                        }
                    }
                }
                return inst;
            }
            throw new IllegalArgumentException("no suitable constructor for " + cls.getName());
        } catch (RuntimeException re) {
            throw re;
        } catch (Exception ex) {
            throw new RuntimeException(ex);
        }
    }
}
"#;

const JAVA_JDBC_SRC: &str = r#"package pdd.door;

import java.lang.reflect.*;
import java.math.BigDecimal;
import java.sql.*;
import java.util.*;

/**
 * Zero-dependency java.sql.Connection / PreparedStatement / Statement / ResultSet proxy
 * routed over the shared pdd.door.v2 `sql.local_query` wire protocol.
 */
public final class PddDoorJdbc {
    private PddDoorJdbc() {}

    public static Connection openConnection(String resource) {
        final boolean[] closed = { false };
        final boolean[] autoCommit = { true };
        return (Connection) Proxy.newProxyInstance(
                Connection.class.getClassLoader(),
                new Class<?>[] { Connection.class },
                (proxy, method, args) -> {
                    String name = method.getName();
                    switch (name) {
                        case "prepareStatement":
                            checkOpen(closed[0]);
                            return createPreparedStatement(resource, (String) args[0]);
                        case "createStatement":
                            checkOpen(closed[0]);
                            return createStatement(resource);
                        case "close":
                            closed[0] = true;
                            return null;
                        case "isClosed":
                            return closed[0];
                        case "isValid":
                            return !closed[0];
                        case "getAutoCommit":
                            return autoCommit[0];
                        case "setAutoCommit":
                            if (!Boolean.TRUE.equals(args[0])) {
                                throw new SQLFeatureNotSupportedException("Manual transactions (autoCommit=false) are not supported; Host manages savepoints");
                            }
                            autoCommit[0] = true;
                            return null;
                        case "commit":
                        case "rollback":
                            throw new SQLFeatureNotSupportedException("Manual commit/rollback is not supported; Host manages savepoints");
                        case "isWrapperFor":
                            return ((Class<?>) args[0]).isAssignableFrom(Connection.class);
                        case "unwrap":
                            return proxy;
                        case "toString":
                            return "PddDoorJdbcConnection(" + resource + ")";
                        case "hashCode":
                            return System.identityHashCode(proxy);
                        case "equals":
                            return proxy == args[0];
                        default:
                            throw new SQLFeatureNotSupportedException("Unsupported Connection method: " + name);
                    }
                }
        );
    }

    private static void checkOpen(boolean isClosed) throws SQLException {
        if (isClosed) throw new SQLException("Connection is closed");
    }

    private static Statement createStatement(String resource) {
        final boolean[] closed = { false };
        final ResultSet[] lastRs = { null };
        final int[] lastUpdate = { -1 };
        return (Statement) Proxy.newProxyInstance(
                Statement.class.getClassLoader(),
                new Class<?>[] { Statement.class },
                (proxy, method, args) -> {
                    String name = method.getName();
                    switch (name) {
                        case "executeQuery": {
                            checkOpen(closed[0]);
                            Map<String, Object> raw = PddDoorRuntime.sqlLocalQueryRaw(resource, (String) args[0], Collections.emptyList());
                            lastRs[0] = createResultSet(raw);
                            lastUpdate[0] = -1;
                            return lastRs[0];
                        }
                        case "executeUpdate": {
                            checkOpen(closed[0]);
                            Map<String, Object> raw = PddDoorRuntime.sqlLocalQueryRaw(resource, (String) args[0], Collections.emptyList());
                            lastRs[0] = null;
                            lastUpdate[0] = extractAffected(raw);
                            return lastUpdate[0];
                        }
                        case "execute": {
                            checkOpen(closed[0]);
                            Map<String, Object> raw = PddDoorRuntime.sqlLocalQueryRaw(resource, (String) args[0], Collections.emptyList());
                            List<?> cols = asList(raw.get("columns"));
                            if (!cols.isEmpty()) {
                                lastRs[0] = createResultSet(raw);
                                lastUpdate[0] = -1;
                                return true;
                            }
                            lastRs[0] = null;
                            lastUpdate[0] = extractAffected(raw);
                            return false;
                        }
                        case "getResultSet":
                            return lastRs[0];
                        case "getUpdateCount":
                            return lastUpdate[0];
                        case "close":
                            closed[0] = true;
                            return null;
                        case "isClosed":
                            return closed[0];
                        case "toString":
                            return "PddDoorJdbcStatement(" + resource + ")";
                        case "hashCode":
                            return System.identityHashCode(proxy);
                        case "equals":
                            return proxy == args[0];
                        default:
                            throw new SQLFeatureNotSupportedException("Unsupported Statement method: " + name);
                    }
                }
        );
    }

    private static PreparedStatement createPreparedStatement(String resource, String sql) {
        final boolean[] closed = { false };
        final TreeMap<Integer, Object> bound = new TreeMap<>();
        final ResultSet[] lastRs = { null };
        final int[] lastUpdate = { -1 };
        return (PreparedStatement) Proxy.newProxyInstance(
                PreparedStatement.class.getClassLoader(),
                new Class<?>[] { PreparedStatement.class },
                (proxy, method, args) -> {
                    String name = method.getName();
                    switch (name) {
                        case "setString":
                        case "setInt":
                        case "setLong":
                        case "setDouble":
                        case "setFloat":
                        case "setShort":
                        case "setByte":
                        case "setBoolean":
                        case "setBigDecimal":
                        case "setObject":
                            checkOpen(closed[0]);
                            bound.put((Integer) args[0], args[1]);
                            return null;
                        case "setNull":
                            checkOpen(closed[0]);
                            bound.put((Integer) args[0], null);
                            return null;
                        case "clearParameters":
                            bound.clear();
                            return null;
                        case "executeQuery": {
                            checkOpen(closed[0]);
                            Map<String, Object> raw = PddDoorRuntime.sqlLocalQueryRaw(resource, sql, packParams(bound));
                            lastRs[0] = createResultSet(raw);
                            lastUpdate[0] = -1;
                            return lastRs[0];
                        }
                        case "executeUpdate": {
                            checkOpen(closed[0]);
                            Map<String, Object> raw = PddDoorRuntime.sqlLocalQueryRaw(resource, sql, packParams(bound));
                            lastRs[0] = null;
                            lastUpdate[0] = extractAffected(raw);
                            return lastUpdate[0];
                        }
                        case "execute": {
                            checkOpen(closed[0]);
                            Map<String, Object> raw = PddDoorRuntime.sqlLocalQueryRaw(resource, sql, packParams(bound));
                            List<?> cols = asList(raw.get("columns"));
                            if (!cols.isEmpty()) {
                                lastRs[0] = createResultSet(raw);
                                lastUpdate[0] = -1;
                                return true;
                            }
                            lastRs[0] = null;
                            lastUpdate[0] = extractAffected(raw);
                            return false;
                        }
                        case "getResultSet":
                            return lastRs[0];
                        case "getUpdateCount":
                            return lastUpdate[0];
                        case "close":
                            closed[0] = true;
                            return null;
                        case "isClosed":
                            return closed[0];
                        case "toString":
                            return "PddDoorJdbcPreparedStatement(" + resource + ")";
                        case "hashCode":
                            return System.identityHashCode(proxy);
                        case "equals":
                            return proxy == args[0];
                        default:
                            throw new SQLFeatureNotSupportedException("Unsupported PreparedStatement method: " + name);
                    }
                }
        );
    }

    private static List<Object> packParams(TreeMap<Integer, Object> bound) throws SQLException {
        if (bound.isEmpty()) return Collections.emptyList();
        int max = bound.lastKey();
        if (bound.firstKey() < 1) throw new SQLException("JDBC parameter index must be >= 1");
        List<Object> list = new ArrayList<>(max);
        for (int i = 1; i <= max; i++) {
            list.add(bound.get(i));
        }
        return list;
    }

    private static int extractAffected(Map<String, Object> raw) {
        Object v = raw.get("affectedRows");
        return v instanceof Number ? ((Number) v).intValue() : 0;
    }

    private static List<?> asList(Object v) {
        return v instanceof List<?> ? (List<?>) v : Collections.emptyList();
    }

    private static ResultSet createResultSet(Map<String, Object> raw) {
        List<?> rawCols = asList(raw.get("columns"));
        List<String> columns = new ArrayList<>(rawCols.size());
        for (Object c : rawCols) columns.add(String.valueOf(c));
        List<?> rows = asList(raw.get("rows"));
        final int[] cursor = { -1 };
        final boolean[] closed = { false };
        final boolean[] wasNull = { false };

        ResultSetMetaData meta = (ResultSetMetaData) Proxy.newProxyInstance(
                ResultSetMetaData.class.getClassLoader(),
                new Class<?>[] { ResultSetMetaData.class },
                (p, m, a) -> {
                    switch (m.getName()) {
                        case "getColumnCount": return columns.size();
                        case "getColumnName":
                        case "getColumnLabel": return columns.get(((Integer) a[0]) - 1);
                        default: throw new SQLFeatureNotSupportedException("Unsupported ResultSetMetaData: " + m.getName());
                    }
                }
        );

        return (ResultSet) Proxy.newProxyInstance(
                ResultSet.class.getClassLoader(),
                new Class<?>[] { ResultSet.class },
                (proxy, method, args) -> {
                    String name = method.getName();
                    switch (name) {
                        case "next":
                            if (closed[0]) throw new SQLException("ResultSet closed");
                            cursor[0]++;
                            return cursor[0] < rows.size();
                        case "close":
                            closed[0] = true;
                            return null;
                        case "isClosed":
                            return closed[0];
                        case "wasNull":
                            return wasNull[0];
                        case "getMetaData":
                            return meta;
                        case "findColumn":
                            return findCol(columns, (String) args[0]);
                        case "getObject":
                            return readCell(columns, rows, cursor[0], args[0], wasNull);
                        case "getString": {
                            Object cell = readCell(columns, rows, cursor[0], args[0], wasNull);
                            return cell == null ? null : String.valueOf(cell);
                        }
                        case "getInt": {
                            Object cell = readCell(columns, rows, cursor[0], args[0], wasNull);
                            return cell == null ? 0 : ((Number) cell).intValue();
                        }
                        case "getLong": {
                            Object cell = readCell(columns, rows, cursor[0], args[0], wasNull);
                            return cell == null ? 0L : ((Number) cell).longValue();
                        }
                        case "getDouble": {
                            Object cell = readCell(columns, rows, cursor[0], args[0], wasNull);
                            return cell == null ? 0.0 : ((Number) cell).doubleValue();
                        }
                        case "getFloat": {
                            Object cell = readCell(columns, rows, cursor[0], args[0], wasNull);
                            return cell == null ? 0.0f : ((Number) cell).floatValue();
                        }
                        case "getBoolean": {
                            Object cell = readCell(columns, rows, cursor[0], args[0], wasNull);
                            if (cell == null) return false;
                            if (cell instanceof Boolean) return cell;
                            if (cell instanceof Number) return ((Number) cell).intValue() != 0;
                            return Boolean.parseBoolean(String.valueOf(cell));
                        }
                        case "getBigDecimal": {
                            Object cell = readCell(columns, rows, cursor[0], args[0], wasNull);
                            return cell == null ? null : new BigDecimal(String.valueOf(cell));
                        }
                        case "toString":
                            return "PddDoorJdbcResultSet(rows=" + rows.size() + ")";
                        case "hashCode":
                            return System.identityHashCode(proxy);
                        case "equals":
                            return proxy == args[0];
                        default:
                            throw new SQLFeatureNotSupportedException("Unsupported ResultSet method: " + name);
                    }
                }
        );
    }

    private static int findCol(List<String> columns, String label) throws SQLException {
        for (int i = 0; i < columns.size(); i++) {
            if (columns.get(i).equalsIgnoreCase(label)) return i + 1;
        }
        throw new SQLException("Unknown column: " + label);
    }

    private static Object readCell(
            List<String> columns,
            List<?> rows,
            int rowIdx,
            Object colRef,
            boolean[] wasNull
    ) throws SQLException {
        if (rowIdx < 0 || rowIdx >= rows.size()) throw new SQLException("Invalid cursor position");
        int colIdx = (colRef instanceof Integer)
                ? ((Integer) colRef) - 1
                : findCol(columns, (String) colRef) - 1;
        List<?> row = asList(rows.get(rowIdx));
        if (colIdx < 0 || colIdx >= row.size()) throw new SQLException("Column index out of range");
        Object v = row.get(colIdx);
        wasNull[0] = (v == null);
        return v;
    }
}
"#;

const JAVA_RUNTIME_SRC: &str = r#"package pdd.door;

import java.io.*;
import java.lang.reflect.*;
import java.nio.charset.StandardCharsets;
import java.util.*;

public final class PddDoorRuntime {
    public static final String VERSION = "pdd.door.v2";
    private static final int MAX_REENTRY_DEPTH = 16;

    private static BufferedReader wireIn;
    private static OutputStream wireOut;
    private static final Object WIRE_LOCK = new Object();

    private static final Deque<FrameCtx> CALL_STACK = new ArrayDeque<>();
    private static int reentryDepth = 0;
    private static long lastCallId = 0L;

    private static final Map<String, Object> INSTANCE_CACHE = new HashMap<>();
    private static final IdentityHashMap<Throwable, ErrorMeta> DECLARED_THROWABLES = new IdentityHashMap<>();
    private static final Object ERR_META_LOCK = new Object();

    private static Map<String, ModuleEntry> modules = new LinkedHashMap<>();
    private static Set<String> runtimeDeclaredErrors = new LinkedHashSet<>();

    private PddDoorRuntime() {}

    static final class FrameCtx {
        final long callId;
        final String prompt;
        boolean undeclaredPoisoned = false;
        FrameCtx(long callId, String prompt) {
            this.callId = callId;
            this.prompt = prompt;
        }
    }

    static final class ErrorMeta {
        final String code;
        final String message;
        final Object details;
        ErrorMeta(String code, String message, Object details) {
            this.code = code;
            this.message = message;
            this.details = details;
        }
    }

    static final class ModuleEntry {
        final String className;
        final boolean swapped;
        final Map<String, List<String>> operations;
        final Map<String, String> errorCodeToClass;
        final Map<String, String> classToErrorCode;
        ModuleEntry(
                String className,
                boolean swapped,
                Map<String, List<String>> operations,
                Map<String, String> errorCodeToClass
        ) {
            this.className = className;
            this.swapped = swapped;
            this.operations = operations;
            this.errorCodeToClass = errorCodeToClass;
            this.classToErrorCode = new LinkedHashMap<>();
            for (Map.Entry<String, String> e : errorCodeToClass.entrySet()) {
                this.classToErrorCode.putIfAbsent(e.getValue(), e.getKey());
            }
        }
    }

    public static final class PddUndeclaredError extends Error {
        public final String code;
        public PddUndeclaredError(String code) {
            super(code);
            this.code = code;
        }
    }

    public static final class PddDoorDeclaredException extends RuntimeException {
        public final String code;
        public final Object details;
        public PddDoorDeclaredException(String code, String message, Object details) {
            super(message != null ? message : code);
            this.code = code;
            this.details = details;
        }
    }

    @SuppressWarnings("unchecked")
    static void init(
            BufferedReader in,
            OutputStream out,
            Set<String> declaredErrors
    ) {
        wireIn = in;
        wireOut = out;
        lastCallId = 0L;
        runtimeDeclaredErrors = new LinkedHashSet<>(declaredErrors);
        modules = new LinkedHashMap<>();
        Object parsed = PddJson.parse(PddDoorManifest.MODULES_JSON);
        if (parsed instanceof Map<?, ?>) {
            Map<String, Object> rawMods = (Map<String, Object>) parsed;
            for (Map.Entry<String, Object> entry : rawMods.entrySet()) {
                Map<String, Object> m = (Map<String, Object>) entry.getValue();
                String className = (String) m.get("className");
                boolean swapped = Boolean.TRUE.equals(m.get("swapped"));
                Map<String, List<String>> ops = new LinkedHashMap<>();
                Object rawOps = m.get("operations");
                if (rawOps instanceof Map<?, ?>) {
                    for (Map.Entry<?, ?> oe : ((Map<?, ?>) rawOps).entrySet()) {
                        List<String> ps = new ArrayList<>();
                        if (oe.getValue() instanceof List<?>) {
                            for (Object p : (List<?>) oe.getValue()) ps.add(String.valueOf(p));
                        }
                        ops.put(String.valueOf(oe.getKey()), ps);
                    }
                }
                Map<String, String> errs = new LinkedHashMap<>();
                Object rawErrs = m.get("errors");
                if (rawErrs instanceof Map<?, ?>) {
                    for (Map.Entry<?, ?> ee : ((Map<?, ?>) rawErrs).entrySet()) {
                        errs.put(String.valueOf(ee.getKey()), String.valueOf(ee.getValue()));
                    }
                }
                modules.put(entry.getKey(), new ModuleEntry(className, swapped, ops, errs));
            }
        }
    }

    static void sendFrame(Map<String, Object> frame) {
        try {
            byte[] line = (PddJson.stringify(frame) + "\n").getBytes(StandardCharsets.UTF_8);
            synchronized (WIRE_LOCK) {
                wireOut.write(line);
                wireOut.flush();
            }
        } catch (IOException ex) {
            System.exit(1);
        }
    }

    private static final int MAX_WIRE_LINE_CHARS = 16 * 1024 * 1024;

    private static String readLineBounded() throws IOException {
        StringBuilder sb = new StringBuilder(256);
        int ch;
        boolean any = false;
        while ((ch = wireIn.read()) != -1) {
            any = true;
            if (ch == '\n') break;
            if (sb.length() >= MAX_WIRE_LINE_CHARS) {
                protocolFail("door-invalid-frame");
            }
            sb.append((char) ch);
        }
        if (!any && sb.length() == 0) return null;
        if (sb.length() > 0 && sb.charAt(sb.length() - 1) == '\r') {
            sb.setLength(sb.length() - 1);
        }
        return sb.toString();
    }

    static Map<String, Object> readFrame() {
        try {
            String line = readLineBounded();
            if (line == null) return null;
            Object parsed = PddJson.parse(line);
            if (!(parsed instanceof Map<?, ?>)) {
                protocolFail("door-invalid-frame");
            }
            @SuppressWarnings("unchecked")
            Map<String, Object> map = (Map<String, Object>) parsed;
            return map;
        } catch (IOException | PddJson.JsonParseException ex) {
            protocolFail("door-invalid-frame");
            return null;
        }
    }

    static void protocolFail(String code) {
        Map<String, Object> err = new LinkedHashMap<>();
        err.put("code", code);
        Map<String, Object> frame = new LinkedHashMap<>();
        frame.put("v", VERSION);
        frame.put("error", err);
        try {
            sendFrame(frame);
        } catch (Throwable ignored) {}
        System.exit(1);
    }

    public static boolean isValidErrorCode(String s) {
        if (s == null || s.isEmpty() || s.length() > 128) return false;
        for (int i = 0; i < s.length(); i++) {
            char c = s.charAt(i);
            boolean ok = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')
                    || (c >= '0' && c <= '9') || c == '_' || c == '-' || c == '.';
            if (!ok) return false;
        }
        return true;
    }

    private static String sanitizeMessage(String raw) {
        if (raw == null) return null;
        String clean = raw.replace("\0", "");
        return clean.length() > 1024 ? clean.substring(0, 1024) : clean;
    }

    @SuppressWarnings("unchecked")
    private static <T extends Throwable> void sneakyThrow(Throwable t) throws T {
        throw (T) t;
    }

    private static FrameCtx activeFrame() {
        FrameCtx ctx = CALL_STACK.peek();
        if (ctx == null) protocolFail("door-invalid-frame");
        return ctx;
    }

    private static Object askWire(String kind, Map<String, Object> payload, String modulePrompt) {
        FrameCtx ctx = activeFrame();
        if (ctx.undeclaredPoisoned) {
            throw new PddUndeclaredError("door-application-error");
        }
        long id = ctx.callId;
        Map<String, Object> req = new LinkedHashMap<>();
        req.put("id", id);
        req.put(kind, payload);
        sendFrame(req);

        while (true) {
            Map<String, Object> reply = readFrame();
            if (reply == null) {
                // Host closed pipe (e.g. host-side denial/abort); exit cleanly without corrupting wire.
                System.exit(1);
            }
            if ("invoke".equals(kind) && reply.containsKey("call")) {
                if (reentryDepth >= MAX_REENTRY_DEPTH) {
                    protocolFail("door-invalid-frame");
                }
                reentryDepth++;
                try {
                    dispatchCallFrame(reply);
                } finally {
                    reentryDepth--;
                }
                continue;
            }
            Object rid = reply.get("id");
            if (reply.size() != 2 || !(rid instanceof Long) || ((Long) rid) != id) {
                protocolFail("door-invalid-frame");
            }
            if (reply.containsKey("error")) {
                Object errObj = reply.get("error");
                if (!(errObj instanceof Map<?, ?>)) protocolFail("door-invalid-frame");
                @SuppressWarnings("unchecked")
                Map<String, Object> em = (Map<String, Object>) errObj;
                for (String k : em.keySet()) {
                    if (!k.equals("code") && !k.equals("declared") && !k.equals("message") && !k.equals("details")) {
                        protocolFail("door-invalid-frame");
                    }
                }
                Object codeObj = em.get("code");
                if (!(codeObj instanceof String) || !isValidErrorCode((String) codeObj)) {
                    protocolFail("door-invalid-frame");
                }
                String code = (String) codeObj;
                boolean declared = false;
                if (em.containsKey("declared")) {
                    Object d = em.get("declared");
                    if (!(d instanceof Boolean)) protocolFail("door-invalid-frame");
                    declared = (Boolean) d;
                }
                String msg = null;
                if (em.containsKey("message") && em.get("message") != null) {
                    if (!(em.get("message") instanceof String)) protocolFail("door-invalid-frame");
                    msg = sanitizeMessage((String) em.get("message"));
                }
                Object details = em.get("details");
                if (!declared) {
                    ctx.undeclaredPoisoned = true;
                    throw new PddUndeclaredError(code);
                }
                Throwable mapped = instantiateDeclaredThrowable(code, msg, details, modulePrompt);
                sneakyThrow(mapped);
                return null;
            }
            String expectedKey = "invoke".equals(kind) ? "invoke_result" : "reply";
            if (!reply.containsKey(expectedKey)) {
                protocolFail("door-invalid-frame");
            }
            return reply.get(expectedKey);
        }
    }

    private static Throwable instantiateDeclaredThrowable(
            String code,
            String message,
            Object details,
            String modulePrompt
    ) {
        String className = null;
        ModuleEntry mod = modulePrompt != null ? modules.get(modulePrompt) : null;
        if (mod != null) {
            className = mod.errorCodeToClass.get(code);
        }
        if (className == null) {
            for (ModuleEntry me : modules.values()) {
                if (me.errorCodeToClass.containsKey(code)) {
                    className = me.errorCodeToClass.get(code);
                    break;
                }
            }
        }
        if (className != null) {
            try {
                Class<?> cls = Class.forName(className);
                if (Throwable.class.isAssignableFrom(cls)) {
                    Throwable t = constructThrowable(cls, code, message);
                    if (t != null) {
                        synchronized (ERR_META_LOCK) {
                            DECLARED_THROWABLES.put(t, new ErrorMeta(code, message, details));
                        }
                        return t;
                    }
                }
            } catch (Throwable ignored) {}
        }
        return new PddDoorDeclaredException(code, message, details);
    }

    private static Throwable constructThrowable(Class<?> cls, String code, String message) {
        String effectiveMsg = message != null ? message : code;
        try {
            Constructor<?> c = cls.getDeclaredConstructor(String.class);
            c.setAccessible(true);
            return (Throwable) c.newInstance(effectiveMsg);
        } catch (Throwable ignored) {}
        try {
            Constructor<?> c = cls.getDeclaredConstructor(String.class, String.class);
            c.setAccessible(true);
            return (Throwable) c.newInstance(code, effectiveMsg);
        } catch (Throwable ignored) {}
        try {
            Constructor<?> c = cls.getDeclaredConstructor();
            c.setAccessible(true);
            return (Throwable) c.newInstance();
        } catch (Throwable ignored) {}
        return null;
    }

    @SuppressWarnings("unchecked")
    public static <T> T invoke(
            String targetPrompt,
            String op,
            Map<String, Object> args,
            PddTypeRef<T> typeRef,
            String modulePrompt
    ) {
        Map<String, Object> payload = new LinkedHashMap<>();
        payload.put("prompt", targetPrompt);
        payload.put("op", op);
        payload.put("input", args != null ? args : Collections.emptyMap());
        Object raw = askWire("invoke", payload, modulePrompt != null ? modulePrompt : targetPrompt);
        return (T) PddJson.convertToType(raw, typeRef.getType());
    }

    public static void invokeVoid(
            String targetPrompt,
            String op,
            Map<String, Object> args,
            String modulePrompt
    ) {
        Map<String, Object> payload = new LinkedHashMap<>();
        payload.put("prompt", targetPrompt);
        payload.put("op", op);
        payload.put("input", args != null ? args : Collections.emptyMap());
        askWire("invoke", payload, modulePrompt != null ? modulePrompt : targetPrompt);
    }

    private static Object normalizeSqlParams(Object params) {
        if (params == null) return Collections.emptyList();
        if (params instanceof Map<?, ?>) return params;
        if (params instanceof List<?>) return params;
        if (params instanceof Collection<?>) return new ArrayList<>((Collection<?>) params);
        if (params.getClass().isArray()) {
            int n = Array.getLength(params);
            List<Object> out = new ArrayList<>(n);
            for (int i = 0; i < n; i++) out.add(Array.get(params, i));
            return out;
        }
        return Collections.singletonList(params);
    }

    @SuppressWarnings("unchecked")
    public static Map<String, Object> sqlLocalQueryRaw(String resource, String sql, Object params) {
        Map<String, Object> args = new LinkedHashMap<>();
        args.put("resource", resource);
        args.put("sql", sql);
        args.put("params", normalizeSqlParams(params));
        Map<String, Object> payload = new LinkedHashMap<>();
        payload.put("op", "sql.local_query");
        payload.put("args", args);
        Object raw = askWire("port", payload, null);
        if (!(raw instanceof Map<?, ?>)) protocolFail("door-invalid-frame");
        return (Map<String, Object>) raw;
    }

    @SuppressWarnings("unchecked")
    public static <T> T sqlLocalQuery(
            String resource,
            String sql,
            Object params,
            PddTypeRef<T> typeRef
    ) {
        Map<String, Object> raw = sqlLocalQueryRaw(resource, sql, params);
        Type targetType = typeRef.getType();
        if (targetType == Void.class || targetType == void.class) {
            return null;
        }
        if (targetType == Integer.class || targetType == int.class
                || targetType == Long.class || targetType == long.class) {
            List<?> cols = raw.get("columns") instanceof List<?> ? (List<?>) raw.get("columns") : Collections.emptyList();
            Object num = cols.isEmpty() ? raw.get("affectedRows") : raw.get("rowCount");
            return (T) PddJson.convertToType(num != null ? num : 0L, targetType);
        }
        if (isListType(targetType)) {
            Type elemType = listElementType(targetType);
            List<?> cols = raw.get("columns") instanceof List<?> ? (List<?>) raw.get("columns") : Collections.emptyList();
            List<?> rows = raw.get("rows") instanceof List<?> ? (List<?>) raw.get("rows") : Collections.emptyList();
            if (isListOrArrayType(elemType)) {
                return (T) PddJson.convertToType(rows, targetType);
            }
            List<String> colNames = new ArrayList<>(cols.size());
            Set<String> seen = new HashSet<>();
            for (Object c : cols) {
                String name = String.valueOf(c);
                if (!seen.add(name)) {
                    throw new PddUndeclaredError("door-application-error");
                }
                colNames.add(name);
            }
            List<Map<String, Object>> rowMaps = new ArrayList<>(rows.size());
            for (Object r : rows) {
                if (!(r instanceof List<?>)) protocolFail("door-invalid-frame");
                List<?> cells = (List<?>) r;
                if (cells.size() != colNames.size()) protocolFail("door-invalid-frame");
                Map<String, Object> obj = new LinkedHashMap<>();
                for (int i = 0; i < colNames.size(); i++) {
                    obj.put(colNames.get(i), cells.get(i));
                }
                rowMaps.add(obj);
            }
            return (T) PddJson.convertToType(rowMaps, targetType);
        }
        return (T) PddJson.convertToType(raw, targetType);
    }

    @SuppressWarnings("unchecked")
    public static <T> T sqlExecute(
            String resource,
            String statement,
            Object params,
            PddTypeRef<T> typeRef
    ) {
        Map<String, Object> args = new LinkedHashMap<>();
        args.put("resource", resource);
        args.put("statement", statement);
        args.put("params", normalizeSqlParams(params));
        Map<String, Object> payload = new LinkedHashMap<>();
        payload.put("op", "sql.execute");
        payload.put("args", args);
        Object raw = askWire("port", payload, null);
        Type targetType = typeRef.getType();
        if (targetType == Void.class || targetType == void.class) {
            return null;
        }
        if ((targetType == Integer.class || targetType == int.class
                || targetType == Long.class || targetType == long.class)
                && raw instanceof Map<?, ?>) {
            Object aff = ((Map<?, ?>) raw).get("affectedRows");
            return (T) PddJson.convertToType(aff != null ? aff : 0L, targetType);
        }
        return (T) PddJson.convertToType(raw, targetType);
    }

    public static Object portAction(String op, Map<String, Object> args) {
        Map<String, Object> payload = new LinkedHashMap<>();
        payload.put("op", op);
        payload.put("args", args != null ? args : Collections.emptyMap());
        return askWire("port", payload, null);
    }

    private static boolean isListType(Type t) {
        if (t instanceof Class<?>) return List.class.isAssignableFrom((Class<?>) t) || t == Collection.class;
        if (t instanceof ParameterizedType) {
            Type raw = ((ParameterizedType) t).getRawType();
            return raw instanceof Class<?> && (List.class.isAssignableFrom((Class<?>) raw) || raw == Collection.class);
        }
        return false;
    }

    private static Type listElementType(Type t) {
        if (t instanceof ParameterizedType) {
            Type[] args = ((ParameterizedType) t).getActualTypeArguments();
            if (args.length > 0) return args[0];
        }
        return Object.class;
    }

    private static boolean isListOrArrayType(Type t) {
        if (isListType(t)) return true;
        if (t instanceof Class<?>) return ((Class<?>) t).isArray();
        return t instanceof GenericArrayType;
    }

    @SuppressWarnings("unchecked")
    static void dispatchCallFrame(Map<String, Object> frame) {
        if (frame.size() != 3 || !VERSION.equals(frame.get("v"))) protocolFail("door-invalid-frame");
        Object idObj = frame.get("id");
        if (!(idObj instanceof Long)) protocolFail("door-invalid-frame");
        long id = (Long) idObj;
        if (id < 1L || id > 9007199254740991L || id <= lastCallId) protocolFail("door-invalid-frame");
        lastCallId = id;
        Object callObj = frame.get("call");
        if (!(callObj instanceof Map<?, ?>)) protocolFail("door-invalid-frame");
        Map<String, Object> call = (Map<String, Object>) callObj;
        for (String ck : call.keySet()) {
            if (!ck.equals("prompt") && !ck.equals("op") && !ck.equals("input")) {
                protocolFail("door-invalid-frame");
            }
        }
        Object promptObj = call.get("prompt");
        Object opObj = call.get("op");
        if (!(promptObj instanceof String) || !(opObj instanceof String)) {
            protocolFail("door-invalid-frame");
        }
        String prompt = (String) promptObj;
        String op = (String) opObj;
        Object input = call.get("input");

        FrameCtx ctx = new FrameCtx(id, prompt);
        CALL_STACK.push(ctx);
        try {
            Object result = invokeTarget(prompt, op, input);
            if (ctx.undeclaredPoisoned) {
                sendError(id, "door-application-error", false, null, null);
                return;
            }
            Map<String, Object> resp = new LinkedHashMap<>();
            resp.put("id", id);
            resp.put("result", result);
            sendFrame(resp);
        } catch (Throwable thrown) {
            Throwable cause = thrown;
            if (cause instanceof InvocationTargetException && cause.getCause() != null) {
                cause = cause.getCause();
            }
            handleCallException(ctx, cause);
        } finally {
            CALL_STACK.pop();
        }
    }

    private static void handleCallException(FrameCtx ctx, Throwable cause) {
        long id = ctx.callId;
        if (ctx.undeclaredPoisoned || cause instanceof PddUndeclaredError) {
            sendError(id, "door-application-error", false, null, null);
            return;
        }
        if (cause instanceof PddDoorDeclaredException) {
            PddDoorDeclaredException de = (PddDoorDeclaredException) cause;
            if (isAllowedDeclaredCode(de.code, ctx.prompt)) {
                sendError(id, de.code, true, sanitizeMessage(de.getMessage()), de.details);
                return;
            }
            sendError(id, "door-application-error", false, null, null);
            return;
        }
        ErrorMeta meta;
        synchronized (ERR_META_LOCK) {
            meta = DECLARED_THROWABLES.get(cause);
        }
        if (meta != null && isAllowedDeclaredCode(meta.code, ctx.prompt)) {
            sendError(id, meta.code, true, sanitizeMessage(meta.message), meta.details);
            return;
        }
        String mappedCode = findMappedErrorCode(cause.getClass(), ctx.prompt);
        if (mappedCode != null && isAllowedDeclaredCode(mappedCode, ctx.prompt)) {
            sendError(id, mappedCode, true, sanitizeMessage(cause.getMessage()), null);
            return;
        }
        sendError(id, "door-application-error", false, null, null);
    }

    private static boolean isAllowedDeclaredCode(String code, String prompt) {
        if (!isValidErrorCode(code) || code.startsWith("door-")) return false;
        if (!runtimeDeclaredErrors.isEmpty()) {
            return runtimeDeclaredErrors.contains(code);
        }
        ModuleEntry mod = modules.get(prompt);
        if (mod != null && mod.errorCodeToClass.containsKey(code)) return true;
        for (ModuleEntry me : modules.values()) {
            if (me.errorCodeToClass.containsKey(code)) return true;
        }
        return false;
    }

    private static String findMappedErrorCode(Class<?> errClass, String prompt) {
        ModuleEntry mod = modules.get(prompt);
        for (Class<?> c = errClass; c != null && c != Object.class; c = c.getSuperclass()) {
            String name = c.getName();
            if (mod != null && mod.classToErrorCode.containsKey(name)) {
                return mod.classToErrorCode.get(name);
            }
            if (PddDoorManifest.ERROR_CODE_BY_CLASS.containsKey(name)) {
                return PddDoorManifest.ERROR_CODE_BY_CLASS.get(name);
            }
        }
        return null;
    }

    private static void sendError(long id, String code, boolean declared, String message, Object details) {
        Map<String, Object> err = new LinkedHashMap<>();
        err.put("code", code);
        err.put("declared", declared);
        if (message != null && declared) err.put("message", message);
        if (details != null && declared) err.put("details", details);
        Map<String, Object> frame = new LinkedHashMap<>();
        frame.put("id", id);
        frame.put("error", err);
        sendFrame(frame);
    }

    private static Object invokeTarget(String prompt, String op, Object input) throws Throwable {
        String className;
        String methodName = op;
        List<String> declaredParamNames = null;

        ModuleEntry mod = modules.get(prompt);
        if (mod != null) {
            if (mod.swapped) {
                throw new PddUndeclaredError("door-application-error");
            }
            className = mod.className;
            if (!mod.operations.isEmpty()) {
                if (!mod.operations.containsKey(op)) {
                    throw new PddUndeclaredError("door-application-error");
                }
                declaredParamNames = mod.operations.get(op);
            }
        } else if (modules.isEmpty() && PddDoorManifest.SINGLE_FILE_CLASS != null) {
            className = PddDoorManifest.SINGLE_FILE_CLASS;
            if (PddDoorManifest.SINGLE_EXPORT != null && !PddDoorManifest.SINGLE_EXPORT.isEmpty()) {
                methodName = PddDoorManifest.SINGLE_EXPORT;
            }
            if (!PddDoorManifest.SINGLE_PARAMS.isEmpty()) {
                declaredParamNames = PddDoorManifest.SINGLE_PARAMS;
            }
        } else {
            throw new PddUndeclaredError("door-application-error");
        }

        Class<?> cls = Class.forName(className);
        List<Method> candidates = new ArrayList<>();
        for (Method m : cls.getDeclaredMethods()) {
            if (m.isSynthetic() || m.isBridge()) continue;
            if (m.getName().equals(methodName)) candidates.add(m);
        }
        if (candidates.isEmpty()) {
            for (Method m : cls.getMethods()) {
                if (m.isSynthetic() || m.isBridge()) continue;
                if (m.getName().equals(methodName)) candidates.add(m);
            }
        }
        if (candidates.isEmpty()) {
            throw new PddUndeclaredError("door-application-error");
        }
        candidates.sort(Comparator.comparing(Method::toGenericString));

        Method chosen = null;
        Object[] boundArgs = null;
        int bestScore = Integer.MIN_VALUE;

        for (Method m : candidates) {
            Object[] attempt = tryBindArgs(m, input, declaredParamNames);
            if (attempt == null) continue;
            int score = scoreCandidate(m, input, declaredParamNames);
            if (score > bestScore) {
                bestScore = score;
                chosen = m;
                boundArgs = attempt;
            }
        }
        if (chosen == null) {
            throw new PddUndeclaredError("door-application-error");
        }
        chosen.setAccessible(true);
        Object receiver = Modifier.isStatic(chosen.getModifiers()) ? null : getOrCreateInstance(cls);
        return chosen.invoke(receiver, boundArgs);
    }

    private static Object getOrCreateInstance(Class<?> cls) throws Exception {
        String key = cls.getName();
        Object cached = INSTANCE_CACHE.get(key);
        if (cached != null) return cached;
        Constructor<?> ctor = cls.getDeclaredConstructor();
        ctor.setAccessible(true);
        Object inst = ctor.newInstance();
        INSTANCE_CACHE.put(key, inst);
        return inst;
    }

    private static List<String> effectiveParamNames(Method m, List<String> declaredParamNames) {
        Parameter[] ps = m.getParameters();
        if (declaredParamNames != null && !declaredParamNames.isEmpty() && declaredParamNames.size() == ps.length) {
            return declaredParamNames;
        }
        List<String> out = new ArrayList<>(ps.length);
        for (Parameter p : ps) out.add(p.getName());
        return out;
    }

    private static int typeAffinity(Object val, Class<?> paramType) {
        if (val == null) return paramType.isPrimitive() ? -10 : 5;
        if (val instanceof String) return paramType == String.class ? 30 : (paramType == Object.class ? 5 : 10);
        if (val instanceof Boolean) return (paramType == boolean.class || paramType == Boolean.class) ? 30 : 5;
        if (val instanceof Long) {
            if (paramType == long.class || paramType == Long.class || paramType == int.class || paramType == Integer.class) return 30;
            if (paramType == double.class || paramType == Double.class || paramType == float.class || paramType == Float.class) return 15;
            return 5;
        }
        if (val instanceof Double) {
            if (paramType == double.class || paramType == Double.class || paramType == float.class || paramType == Float.class) return 30;
            return 10;
        }
        if (val instanceof List<?>) return (List.class.isAssignableFrom(paramType) || paramType.isArray()) ? 25 : 5;
        if (val instanceof Map<?, ?>) return (Map.class.isAssignableFrom(paramType) || paramType.isRecord()) ? 25 : 15;
        return 5;
    }

    private static int scoreCandidate(Method m, Object input, List<String> declaredParamNames) {
        Parameter[] ps = m.getParameters();
        if (input == null) return ps.length == 0 ? 100 : -ps.length;
        if (input instanceof List<?>) {
            List<?> list = (List<?>) input;
            if (list.size() != ps.length) return -100;
            int bonus = 0;
            for (int i = 0; i < ps.length; i++) bonus += typeAffinity(list.get(i), ps[i].getType());
            return 100 + bonus;
        }
        if (input instanceof Map<?, ?>) {
            Map<?, ?> map = (Map<?, ?>) input;
            List<String> names = effectiveParamNames(m, declaredParamNames);
            int matched = 0;
            int typeBonus = 0;
            for (int i = 0; i < names.size(); i++) {
                String n = names.get(i);
                if (map.containsKey(n)) {
                    matched++;
                    typeBonus += typeAffinity(map.get(n), ps[i].getType());
                }
            }
            if (matched == map.size() && ps.length == map.size()) return 1000 + typeBonus;
            if (matched == map.size()) return 500 - (ps.length - matched) * 5 + typeBonus;
            if (ps.length == 1 && matched == 0) return 10 + typeAffinity(map, ps[0].getType());
            return matched * 10 - ps.length + typeBonus;
        }
        return ps.length == 1 ? 50 + typeAffinity(input, ps[0].getType()) : -50;
    }

    private static Object[] tryBindArgs(Method m, Object input, List<String> declaredParamNames) {
        Parameter[] ps = m.getParameters();
        Type[] gtypes = m.getGenericParameterTypes();
        try {
            if (ps.length == 0) {
                if (input == null) return new Object[0];
                if (input instanceof Map<?, ?> && ((Map<?, ?>) input).isEmpty()) return new Object[0];
                if (input instanceof List<?> && ((List<?>) input).isEmpty()) return new Object[0];
                return null;
            }
            if (input instanceof List<?>) {
                List<?> list = (List<?>) input;
                if (list.size() != ps.length) return null;
                Object[] out = new Object[ps.length];
                for (int i = 0; i < ps.length; i++) {
                    out[i] = PddJson.convertToType(list.get(i), gtypes[i]);
                }
                return out;
            }
            if (input instanceof Map<?, ?>) {
                Map<?, ?> map = (Map<?, ?>) input;
                List<String> names = effectiveParamNames(m, declaredParamNames);
                boolean anyKeyMatches = false;
                for (String n : names) {
                    if (map.containsKey(n)) {
                        anyKeyMatches = true;
                        break;
                    }
                }
                // Reject unknown extra keys only if a key matched or arity > 1
                if (anyKeyMatches || map.isEmpty()) {
                    Set<String> allowed = new HashSet<>(names);
                    for (Object k : map.keySet()) {
                        if (!allowed.contains(String.valueOf(k))) {
                            return null;
                        }
                    }
                    Object[] out = new Object[ps.length];
                    for (int i = 0; i < ps.length; i++) {
                        String pname = names.get(i);
                        if (map.containsKey(pname)) {
                            out[i] = PddJson.convertToType(map.get(pname), gtypes[i]);
                        } else if (ps[i].getType() == Optional.class) {
                            out[i] = Optional.empty();
                        } else if (!ps[i].getType().isPrimitive()) {
                            out[i] = null;
                        } else {
                            return null;
                        }
                    }
                    return out;
                }
                // Single structured/Map parameter directly bound to the whole JSON object
                if (ps.length == 1 && !ps[0].getType().isPrimitive()
                        && ps[0].getType() != String.class
                        && !Number.class.isAssignableFrom(ps[0].getType())
                        && ps[0].getType() != Boolean.class) {
                    return new Object[] { PddJson.convertToType(map, gtypes[0]) };
                }
                return null;
            }
            if (ps.length == 1) {
                return new Object[] { PddJson.convertToType(input, gtypes[0]) };
            }
            return null;
        } catch (Throwable ignored) {
            return null;
        }
    }
}
"#;

const JAVA_MAIN_SRC: &str = r#"package pdd.door;

import java.io.*;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import java.security.MessageDigest;
import java.time.Instant;
import java.util.*;

public final class PddDoorMain {
    private static final long MAX_HASHED_FILE_BYTES = 16L * 1024L * 1024L;
    private static final long MAX_TOTAL_HASHED_BYTES = 32L * 1024L * 1024L;
    private static final int MAX_HASHED_FILES = 256;

    private PddDoorMain() {}

    public static void main(String[] args) {
        // Isolate NDJSON wire immediately before loading any user classes.
        final InputStream rawIn = System.in;
        final OutputStream rawOut = System.out;
        System.out.flush();
        System.setOut(System.err);
        System.setIn(new ByteArrayInputStream(new byte[0]));

        BufferedReader wireIn = new BufferedReader(new InputStreamReader(rawIn, StandardCharsets.UTF_8));
        PddDoorRuntime.init(wireIn, rawOut, Collections.emptySet());
        try {
            runMainLoop(wireIn, rawOut);
        } catch (Throwable t) {
            PddDoorRuntime.protocolFail("door-invalid-frame");
        }
    }

    @SuppressWarnings("unchecked")
    private static void runMainLoop(BufferedReader wireIn, OutputStream rawOut) {

        Map<String, Object> first = PddDoorRuntime.readFrame();
        if (first == null) return;
        if (first.size() != 2
                || !PddDoorRuntime.VERSION.equals(first.get("v"))
                || !(first.get("setup") instanceof Map<?, ?>)) {
            PddDoorRuntime.protocolFail("door-invalid-frame");
        }
        Map<String, Object> setup = (Map<String, Object>) first.get("setup");
        validateSetupKeys(setup);

        if (setup.containsKey("record") && !(setup.get("record") instanceof Boolean)) {
            PddDoorRuntime.protocolFail("door-invalid-frame");
        }

        Instant fixedInstant = null;
        if (setup.containsKey("fixed_time") && setup.get("fixed_time") != null) {
            if (!(setup.get("fixed_time") instanceof String)) {
                PddDoorRuntime.protocolFail("door-invalid-frame");
            }
            String ft = (String) setup.get("fixed_time");
            fixedInstant = parseStrictUtcInstant(ft);
            if (fixedInstant == null) {
                PddDoorRuntime.protocolFail("door-invalid-frame");
            }
        }

        Set<String> declaredErrors = new LinkedHashSet<>();
        if (setup.containsKey("declared_errors") && setup.get("declared_errors") != null) {
            if (!(setup.get("declared_errors") instanceof List<?>)) {
                PddDoorRuntime.protocolFail("door-invalid-frame");
            }
            List<?> list = (List<?>) setup.get("declared_errors");
            if (list.size() > 256) PddDoorRuntime.protocolFail("door-invalid-frame");
            for (Object item : list) {
                if (!(item instanceof String)) PddDoorRuntime.protocolFail("door-invalid-frame");
                String code = (String) item;
                if (!PddDoorRuntime.isValidErrorCode(code) || code.startsWith("door-")) {
                    PddDoorRuntime.protocolFail("door-invalid-frame");
                }
                declaredErrors.add(code);
            }
        }

        // Verify structural setup fingerprint matches the compiled JAR.
        String runtimeFp = computeRuntimeSetupFingerprint(setup);
        if (!runtimeFp.equals(PddDoorManifest.BUILD_SETUP_FINGERPRINT)) {
            sendSetupError("door-hash-mismatch");
            return;
        }

        // Verify pinned SHA-256 file_hashes against BOTH compiled JAR hashes and live disk.
        if (setup.containsKey("file_hashes") && setup.get("file_hashes") != null) {
            if (!(setup.get("file_hashes") instanceof Map<?, ?>)) {
                sendSetupError("door-hash-mismatch");
                return;
            }
            if (!verifyRuntimeFileHashes((Map<String, Object>) setup.get("file_hashes"))) {
                sendSetupError("door-hash-mismatch");
                return;
            }
        } else if (PddDoorManifest.BUILD_PINNED) {
            Map<String, Object> buildPins = new LinkedHashMap<>();
            for (Map.Entry<String, String> e : PddDoorManifest.COMPILED_HASHES.entrySet()) {
                buildPins.put(e.getKey(), e.getValue());
            }
            if (!verifyRuntimeFileHashes(buildPins)) {
                sendSetupError("door-hash-mismatch");
                return;
            }
        }

        if (fixedInstant != null) {
            PddDoorClock.setFixedTime(fixedInstant);
        }
        PddDoorRuntime.init(wireIn, rawOut, declaredErrors);

        Map<String, Object> ack = new LinkedHashMap<>();
        ack.put("v", PddDoorRuntime.VERSION);
        ack.put("setup_ok", Boolean.TRUE);
        PddDoorRuntime.sendFrame(ack);

        // Persistent multi-step loop
        while (true) {
            Map<String, Object> frame = PddDoorRuntime.readFrame();
            if (frame == null) return;
            if (frame.containsKey("setup")) {
                PddDoorRuntime.protocolFail("door-invalid-frame");
            }
            PddDoorRuntime.dispatchCallFrame(frame);
        }
    }

    private static void sendSetupError(String code) {
        Map<String, Object> err = new LinkedHashMap<>();
        err.put("code", code);
        Map<String, Object> resp = new LinkedHashMap<>();
        resp.put("v", PddDoorRuntime.VERSION);
        resp.put("error", err);
        PddDoorRuntime.sendFrame(resp);
    }

    private static void validateSetupKeys(Map<String, Object> setup) {
        Set<String> allowed = new HashSet<>(Arrays.asList(
                "modules", "file", "export", "params", "imports",
                "substitutions", "file_hashes", "fixed_time", "record", "declared_errors"
        ));
        for (String k : setup.keySet()) {
            if (!allowed.contains(k)) {
                PddDoorRuntime.protocolFail("door-invalid-frame");
            }
        }
    }

    private static Instant parseStrictUtcInstant(String raw) {
        if (raw == null || raw.isEmpty() || raw.contains("\0")) return null;
        if (!raw.endsWith("Z") && !raw.endsWith("+00:00") && !raw.endsWith("-00:00")) {
            return null;
        }
        try {
            return Instant.parse(raw);
        } catch (Exception ex) {
            return null;
        }
    }

    private static String normalizeRel(String rel) {
        String s = rel.replace('\\', '/');
        while (s.startsWith("./")) s = s.substring(2);
        return s;
    }

    private static boolean hasControlChars(String s) {
        for (int i = 0; i < s.length(); i++) {
            char c = s.charAt(i);
            if (c < 0x20 || c == 0x7f) return true;
        }
        return false;
    }

    private static String normalizeAndValidateRel(String raw) {
        if (raw == null || raw.isEmpty() || raw.length() > 512 || hasControlChars(raw)) return null;
        if (raw.startsWith("/") || raw.startsWith("\\")) return null;
        if (raw.length() >= 2 && Character.isLetter(raw.charAt(0)) && raw.charAt(1) == ':') return null;
        String norm = normalizeRel(raw);
        if (norm.isEmpty()) return null;
        for (String seg : norm.split("/", -1)) {
            if (seg.isEmpty() || seg.equals(".") || seg.equals("..")) return null;
        }
        return norm;
    }

    private static boolean isHex64(String s) {
        if (s == null || s.length() != 64) return false;
        for (int i = 0; i < 64; i++) {
            char c = s.charAt(i);
            boolean ok = (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F');
            if (!ok) return false;
        }
        return true;
    }

    private static String sha256Hex(byte[] data) {
        try {
            MessageDigest md = MessageDigest.getInstance("SHA-256");
            byte[] dig = md.digest(data);
            StringBuilder sb = new StringBuilder(64);
            for (byte b : dig) {
                sb.append(String.format("%02x", b & 0xff));
            }
            return sb.toString();
        } catch (Exception ex) {
            throw new RuntimeException(ex);
        }
    }

    @SuppressWarnings("unchecked")
    private static String computeRuntimeSetupFingerprint(Map<String, Object> setup) {
        Map<String, Object> norm = new LinkedHashMap<>();
        if (setup.get("modules") instanceof Map<?, ?>) {
            Map<String, Object> rawMods = (Map<String, Object>) setup.get("modules");
            if (!rawMods.isEmpty()) {
                Map<String, Object> normMods = new LinkedHashMap<>();
                for (Map.Entry<String, Object> e : rawMods.entrySet()) {
                    if (!(e.getValue() instanceof Map<?, ?>)) continue;
                    Map<String, Object> mo = (Map<String, Object>) e.getValue();
                    Map<String, Object> nm = new LinkedHashMap<>();
                    if (mo.get("file") instanceof String) {
                        nm.put("file", normalizeRel((String) mo.get("file")));
                    }
                    if (mo.get("operations") instanceof Map<?, ?> && !((Map<?, ?>) mo.get("operations")).isEmpty()) {
                        nm.put("operations", mo.get("operations"));
                    }
                    if (mo.get("swap") instanceof Map<?, ?>) {
                        Map<String, Object> sw = (Map<String, Object>) mo.get("swap");
                        Map<String, Object> nsw = new LinkedHashMap<>();
                        if (sw.get("kind") instanceof String) nsw.put("kind", sw.get("kind"));
                        if (sw.get("prompt") instanceof String) nsw.put("prompt", sw.get("prompt"));
                        if (sw.get("resource") instanceof String) nsw.put("resource", sw.get("resource"));
                        nm.put("swap", nsw);
                    }
                    if (mo.get("errors") instanceof Map<?, ?> && !((Map<?, ?>) mo.get("errors")).isEmpty()) {
                        Map<String, Object> rawErrs = (Map<String, Object>) mo.get("errors");
                        Map<String, Object> nerrs = new LinkedHashMap<>();
                        for (Map.Entry<String, Object> ee : rawErrs.entrySet()) {
                            if (ee.getValue() instanceof String) {
                                String spec = (String) ee.getValue();
                                int idx = spec.indexOf('#');
                                if (idx > 0) {
                                    spec = normalizeRel(spec.substring(0, idx)) + spec.substring(idx);
                                }
                                nerrs.put(ee.getKey(), spec);
                            }
                        }
                        nm.put("errors", nerrs);
                    }
                    normMods.put(e.getKey(), nm);
                }
                norm.put("modules", normMods);
            }
        }
        if (setup.get("file") instanceof String) {
            norm.put("file", normalizeRel((String) setup.get("file")));
        }
        if (setup.get("export") instanceof String) {
            norm.put("export", setup.get("export"));
        }
        if (setup.get("params") instanceof List<?> && !((List<?>) setup.get("params")).isEmpty()) {
            norm.put("params", setup.get("params"));
        }
        if (setup.get("imports") instanceof Map<?, ?> && !((Map<?, ?>) setup.get("imports")).isEmpty()) {
            norm.put("imports", setup.get("imports"));
        }
        if (setup.get("substitutions") instanceof Map<?, ?> && !((Map<?, ?>) setup.get("substitutions")).isEmpty()) {
            Map<String, Object> rawSubs = (Map<String, Object>) setup.get("substitutions");
            Map<String, Object> nsubs = new LinkedHashMap<>();
            for (Map.Entry<String, Object> e : rawSubs.entrySet()) {
                if (e.getValue() instanceof Map<?, ?>) {
                    Map<String, Object> sw = (Map<String, Object>) e.getValue();
                    Map<String, Object> nsw = new LinkedHashMap<>();
                    if (sw.get("kind") instanceof String) nsw.put("kind", sw.get("kind"));
                    if (sw.get("prompt") instanceof String) nsw.put("prompt", sw.get("prompt"));
                    if (sw.get("resource") instanceof String) nsw.put("resource", sw.get("resource"));
                    nsubs.put(normalizeRel(e.getKey()), nsw);
                }
            }
            norm.put("substitutions", nsubs);
        }
        return sha256Hex(PddJson.canonicalStringify(norm).getBytes(StandardCharsets.UTF_8));
    }

    private static boolean verifyRuntimeFileHashes(Map<String, Object> hashes) {
        if (hashes.isEmpty() || hashes.size() > MAX_HASHED_FILES) return false;
        Path canonRoot;
        try {
            canonRoot = Paths.get(PddDoorManifest.PROJECT_ROOT).toRealPath();
        } catch (IOException ex) {
            return false;
        }
        Set<String> matchedCompiled = new HashSet<>();
        long totalBytes = 0L;
        for (Map.Entry<String, Object> e : hashes.entrySet()) {
            String rawRel = e.getKey();
            if (!(e.getValue() instanceof String)) return false;
            String expected = (String) e.getValue();
            String normRel = normalizeAndValidateRel(rawRel);
            if (normRel == null || !isHex64(expected)) return false;
            String compiled = PddDoorManifest.COMPILED_HASHES.get(normRel);
            if (compiled == null || !compiled.equalsIgnoreCase(expected)) return false;
            if (!matchedCompiled.add(normRel)) return false;
            try {
                Path candidate = canonRoot.resolve(normRel);
                Path canon = candidate.toRealPath();
                if (!canon.startsWith(canonRoot) || canon.equals(canonRoot)) return false;
                if (!Files.isRegularFile(canon)) return false;
                byte[] bytes = readFileBounded(canon, MAX_HASHED_FILE_BYTES);
                if (bytes == null) return false;
                totalBytes += bytes.length;
                if (totalBytes > MAX_TOTAL_HASHED_BYTES) return false;
                if (!sha256Hex(bytes).equalsIgnoreCase(expected)) return false;
            } catch (IOException ex) {
                return false;
            }
        }
        return matchedCompiled.size() == PddDoorManifest.COMPILED_HASHES.size();
    }

    private static byte[] readFileBounded(Path path, long maxBytes) throws IOException {
        try (InputStream in = Files.newInputStream(path);
             ByteArrayOutputStream out = new ByteArrayOutputStream()) {
            byte[] buf = new byte[8192];
            long total = 0L;
            int n;
            while ((n = in.read(buf)) != -1) {
                total += n;
                if (total > maxBytes) return null;
                out.write(buf, 0, n);
            }
            return out.toByteArray();
        }
    }
}
"#;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn java_clock_rewriter_skips_strings_comments_and_shadowed_types() {
        let src = r#"package demo;
import java.time.Instant;
import java.time.LocalDate;
import java.time.Clock;
import java.util.Date;

public class ClockDemo {
    // Instant.now() in line comment must stay untouched
    /* LocalDate.now() in block comment must stay untouched */
    public static String info() {
        String s = "Instant.now() System.currentTimeMillis()";
        String tb = """
            Clock.systemUTC() new Date()
            """;
        Instant a = Instant.now();
        LocalDate b = LocalDate.now();
        Clock c = Clock.systemUTC();
        long ms = System.currentTimeMillis();
        Date d = new Date();
        return s + tb + a + b + c + ms + d;
    }
}
"#;
        let parsed = parse_java_file("demo/ClockDemo.java", src).unwrap();
        let out = rewrite_clock_calls_in_java(src, &parsed);
        assert!(out.contains("// Instant.now() in line comment"));
        assert!(out.contains("/* LocalDate.now() in block comment"));
        assert!(out.contains("\"Instant.now() System.currentTimeMillis()\""));
        assert!(out.contains("Clock.systemUTC() new Date()"));
        assert!(out.contains("pdd.door.PddDoorClock.instantNow()"));
        assert!(out.contains("pdd.door.PddDoorClock.localDateNow()"));
        assert!(out.contains("pdd.door.PddDoorClock.clockUtc()"));
        assert!(out.contains("pdd.door.PddDoorClock.currentTimeMillis()"));
        assert!(out.contains("pdd.door.PddDoorClock.newUtilDate()"));
    }

    #[test]
    fn deterministic_zip_has_valid_headers_and_is_reproducible() {
        let entries = vec![
            (
                "META-INF/MANIFEST.MF".to_owned(),
                b"Manifest-Version: 1.0\r\nMain-Class: pdd.door.PddDoorMain\r\n\r\n".to_vec(),
            ),
            ("demo/A.class".to_owned(), vec![0xca, 0xfe, 0xba, 0xbe]),
        ];
        let z1 = build_deterministic_zip(&entries).unwrap();
        let z2 = build_deterministic_zip(&entries).unwrap();
        assert_eq!(z1, z2);
        assert_eq!(&z1[0..4], &[0x50, 0x4b, 0x03, 0x04]);
        assert!(z1.windows(4).any(|w| w == [0x50, 0x4b, 0x05, 0x06]));
        // First local file header name starts at byte 30; verify META-INF/MANIFEST.MF is first.
        let first_name_len = u16::from_le_bytes([z1[26], z1[27]]) as usize;
        assert_eq!(&z1[30..30 + first_name_len], b"META-INF/MANIFEST.MF");
    }

    #[test]
    fn rel_path_validation_rejects_control_chars_and_normalizes_leading_dot_slash() {
        assert!(!is_safe_rel_path("src/Foo\n-processor.java"));
        assert!(!is_safe_rel_path("src/Foo\r.java"));
        assert!(!is_safe_rel_path("src/Foo\0.java"));
        assert!(!is_safe_rel_path("src/Foo\t.java"));
        assert_eq!(
            validate_and_normalize_rel("./src/main/java/App.java", "door-hash-mismatch").unwrap(),
            "src/main/java/App.java"
        );
        assert!(validate_and_normalize_rel("src/./App.java", "door-hash-mismatch").is_err());
        assert!(validate_and_normalize_rel("src/Foo\nBar.java", "door-hash-mismatch").is_err());
    }
}

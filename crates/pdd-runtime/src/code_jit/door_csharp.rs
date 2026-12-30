// Prompt: prompts/cli/code-space-jit.prompt.md

//! Temporary-copy C# (.NET) adapter builder for the shared `pdd.door.v2` Host protocol.
//!
//! Copies verified project build inputs into an owned temporary directory (default `obj/pdd-door`),
//! establishes ownership via `.pdd-door-managed` before pruning or writing, rejects any symlink
//! inside the output tree or project inputs, verifies pinned `file_hashes` fail-closed across every
//! compiled `.cs` file, `.csproj`, intra-project `<ProjectReference>`, and MSBuild config file
//! from a single in-memory read, preserves original C# method signatures while substituting
//! `prompt` and `database` method bodies, rewrites lexical `TimeProvider.System` and
//! `DateTime`/`DateTimeOffset` clock properties (and injects `TimeProvider` into service
//! constructors) to honor runtime `fixed_time` without rebuilding when only `fixed_time` or
//! `record` changes, builds offline by default using zero external NuGet dependencies
//! (`System.Text.Json` + reflection, `--no-restore` when warm), redirects `Console.Out` and native
//! stdout to stderr while isolating `Console.In` on both Unix and Windows, binds JSON fields by
//! parameter name across sync and async `Task`/`ValueTask` methods, maps typed C# `Exception`
//! classes bidirectionally while sanitizing unexpected exceptions to `door-application-error`,
//! and serves persistent multi-step and re-entrant calls on one process per case.

use super::door::{build_relevant_setup, validate_setup, DoorModule, DoorSetup, Substitution};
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

pub const DOOR_BUILD_CSHARP_ARG: &str = "__pdd-door-build-csharp";
pub const CSHARP_DOOR_REL_DIR: &str = "obj/pdd-door";
const MANAGED_MARKER_FILE: &str = ".pdd-door-managed";
const MANAGED_MARKER_CONTENT: &[u8] = b"pdd.door.v2.csharp\n";

const MAX_HASHED_FILE_BYTES: u64 = 16 * 1024 * 1024;
const MAX_TOTAL_HASHED_BYTES: u64 = 32 * 1024 * 1024;
const MAX_HASHED_FILES: usize = 256;

const MSBUILD_AUTO_IMPORT_LOWER: &[&str] = &[
    "directory.build.props",
    "directory.build.targets",
    "directory.packages.props",
    "directory.build.rsp",
    "msbuild.rsp",
    "global.json",
    "nuget.config",
    "packages.lock.json",
];

pub fn csharp_door_dll_rel_path() -> &'static str {
    "obj/pdd-door/out/pdd_door.dll"
}

pub fn csharp_door_binary_rel_path() -> &'static str {
    if cfg!(windows) {
        "obj/pdd-door/out/pdd_door.exe"
    } else {
        "obj/pdd-door/out/pdd_door"
    }
}

#[derive(Debug, Clone)]
pub struct CSharpDoorPrepared {
    pub out_dir: PathBuf,
    pub dll_path: PathBuf,
    pub binary_path: PathBuf,
    pub csproj_path: PathBuf,
    pub target_framework: String,
    pub project_file_rel: String,
    pub build_setup_fingerprint: String,
    pub rewritten_files: Vec<String>,
    pub project_files_changed: bool,
    project_msbuild_config_hashes: Vec<(String, Option<[u8; 32]>)>,
}

static ACTIVE_CSHARP_OUT_DIRS: OnceLock<(Mutex<BTreeSet<PathBuf>>, Condvar)> = OnceLock::new();

struct InProcessOutDirLock {
    key: PathBuf,
}

impl InProcessOutDirLock {
    fn acquire(key: PathBuf) -> Self {
        let (mtx, cv) =
            ACTIVE_CSHARP_OUT_DIRS.get_or_init(|| (Mutex::new(BTreeSet::new()), Condvar::new()));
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
        if let Some((mtx, cv)) = ACTIVE_CSHARP_OUT_DIRS.get() {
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

fn normalize_rel(raw: &str) -> String {
    let slash = raw.replace('\\', "/");
    let trimmed = slash.strip_prefix("./").unwrap_or(&slash);
    trimmed.trim_start_matches('/').to_owned()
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
    !path
        .split(['/', '\\'])
        .any(|seg| seg == ".." || seg.is_empty())
}

fn is_safe_cli_out_rel(raw: &str) -> bool {
    if !is_safe_rel_path(raw) {
        return false;
    }
    let norm = normalize_rel(raw);
    let parts: Vec<&str> = norm.split('/').collect();
    parts.len() >= 2
        && parts[0] == "obj"
        && (parts[1] == "pdd-door" || parts[1].starts_with("pdd-door-"))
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

fn validate_and_lock_out_dir(
    canon_project: &Path,
    out_dir: &Path,
) -> io::Result<(PathBuf, OutDirLockGuard)> {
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
        canon_project.join(".git"),
        canon_project.join("src"),
        canon_project.join("obj/Debug"),
        canon_project.join("obj/Release"),
        canon_project.join("bin/Debug"),
        canon_project.join("bin/Release"),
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
                let is_target = walk == abs_out;
                if inside_project || is_target {
                    return Err(error("permission"));
                }
            }
        }
    }

    let lock_key = canonicalize_longest_prefix(&abs_out);
    let proc_guard = InProcessOutDirLock::acquire(lock_key.clone());
    let lock_root = stable_lock_root()?;
    let digest = sha256_hex(lock_key.to_string_lossy().as_bytes());
    let lock_path = lock_root.join(format!("csharp-{digest}.lock"));
    let lock_file = fs::OpenOptions::new()
        .create(true)
        .read(true)
        .write(true)
        .truncate(false)
        .open(&lock_path)?;
    lock_file.lock()?;

    if let Ok(meta) = fs::symlink_metadata(&abs_out) {
        if meta.file_type().is_symlink() || !meta.is_dir() {
            return Err(error("permission"));
        }
        let marker = abs_out.join(MANAGED_MARKER_FILE);
        let has_valid_marker = fs::symlink_metadata(&marker)
            .is_ok_and(|m| !m.file_type().is_symlink() && m.is_file())
            && fs::read(&marker).is_ok_and(|b| b == MANAGED_MARKER_CONTENT);
        if !has_valid_marker {
            let mut entries = fs::read_dir(&abs_out)?;
            if entries.next().is_some() {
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
    let marker = canon_out.join(MANAGED_MARKER_FILE);
    if let Ok(meta) = fs::symlink_metadata(&marker) {
        if meta.file_type().is_symlink() || !meta.is_file() {
            return Err(error("permission"));
        }
    }
    write_if_changed(&marker, MANAGED_MARKER_CONTENT)?;
    let marker_file = fs::OpenOptions::new()
        .create(true)
        .read(true)
        .write(true)
        .truncate(false)
        .open(&marker)?;
    Ok((
        canon_out,
        OutDirLockGuard {
            _marker_file: marker_file,
            _file: lock_file,
            _proc: proc_guard,
        },
    ))
}

fn reject_escaping_symlinks_under(dir: &Path, canon_root: &Path, depth: usize) -> io::Result<()> {
    if depth > 64 {
        return Err(error("permission"));
    }
    let Ok(entries) = fs::read_dir(dir) else {
        return Ok(());
    };
    for entry in entries {
        let entry = entry?;
        let path = entry.path();
        let meta = fs::symlink_metadata(&path)?;
        if meta.file_type().is_symlink() {
            return Err(error("permission"));
        }
        let canon = strip_windows_verbatim(fs::canonicalize(&path)?);
        if !canon.starts_with(canon_root) {
            return Err(error("permission"));
        }
        if meta.is_dir() {
            reject_escaping_symlinks_under(&path, canon_root, depth + 1)?;
        }
    }
    Ok(())
}

fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut out = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write as _;
        let _ = write!(out, "{b:02x}");
    }
    out
}

fn write_if_changed(path: &Path, content: &[u8]) -> io::Result<bool> {
    if let Ok(meta) = fs::symlink_metadata(path) {
        if meta.file_type().is_symlink() || !meta.is_file() {
            return Err(error("permission"));
        }
        if let Ok(existing) = fs::read(path) {
            if existing == content {
                return Ok(false);
            }
        }
    }
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    fs::write(path, content)?;
    Ok(true)
}

fn read_contained_file_bounded(
    canon_root: &Path,
    rel: &str,
    total_bytes: &mut u64,
    file_count: &mut usize,
) -> io::Result<Vec<u8>> {
    if !is_safe_rel_path(rel) {
        return Err(error("door-hash-mismatch"));
    }
    let mut cur = canon_root.to_path_buf();
    for seg in rel.split('/') {
        cur.push(seg);
        let meta = fs::symlink_metadata(&cur).map_err(|_| error("door-hash-mismatch"))?;
        if meta.file_type().is_symlink() {
            return Err(error("door-hash-mismatch"));
        }
    }
    let canon =
        strip_windows_verbatim(fs::canonicalize(&cur).map_err(|_| error("door-hash-mismatch"))?);
    if !canon.starts_with(canon_root) || canon == canon_root {
        return Err(error("door-hash-mismatch"));
    }
    let meta = fs::symlink_metadata(&canon).map_err(|_| error("door-hash-mismatch"))?;
    if meta.file_type().is_symlink() || !meta.is_file() {
        return Err(error("door-hash-mismatch"));
    }
    *file_count += 1;
    if *file_count > MAX_HASHED_FILES || meta.len() > MAX_HASHED_FILE_BYTES {
        return Err(error("door-hash-mismatch"));
    }
    let bytes = fs::read(&canon).map_err(|_| error("door-hash-mismatch"))?;
    if bytes.len() as u64 > MAX_HASHED_FILE_BYTES {
        return Err(error("door-hash-mismatch"));
    }
    *total_bytes = total_bytes
        .checked_add(bytes.len() as u64)
        .ok_or_else(|| error("door-hash-mismatch"))?;
    if *total_bytes > MAX_TOTAL_HASHED_BYTES {
        return Err(error("door-hash-mismatch"));
    }
    Ok(bytes)
}

fn find_root_msbuild_config_files(canon_project: &Path) -> io::Result<Vec<String>> {
    let mut found = BTreeMap::<String, String>::new();
    let entries = fs::read_dir(canon_project)?;
    for entry in entries {
        let entry = entry?;
        let name = entry.file_name().to_string_lossy().into_owned();
        let lower = name.to_ascii_lowercase();
        if MSBUILD_AUTO_IMPORT_LOWER.contains(&lower.as_str()) {
            let meta = fs::symlink_metadata(entry.path())?;
            if meta.file_type().is_symlink() || !meta.is_file() {
                return Err(error("door-hash-mismatch"));
            }
            if found.insert(lower, name).is_some() {
                return Err(error("door-hash-mismatch"));
            }
        }
    }
    Ok(found.into_values().collect())
}

fn snapshot_msbuild_config_hashes(
    canon_project: &Path,
) -> io::Result<Vec<(String, Option<[u8; 32]>)>> {
    let mut out = Vec::new();
    let present = find_root_msbuild_config_files(canon_project)?;
    for name in present {
        let p = canon_project.join(&name);
        let bytes = fs::read(&p).map_err(|_| error("door-hash-mismatch"))?;
        let hash: [u8; 32] = Sha256::digest(&bytes).into();
        out.push((name, Some(hash)));
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(out)
}

/// Entrypoint for `pdd __pdd-door-build-csharp [--out obj/pdd-door[/<subdir>]]`.
/// Reads `DoorSetup` JSON from `PDD_DOOR_SETUP` and builds `pdd_door.dll` / `pdd_door` in `cwd`.
pub fn run_csharp_door_build_cli(cwd: &Path, args: &[String]) -> io::Result<()> {
    let mut out_rel = CSHARP_DOOR_REL_DIR.to_owned();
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
    build_csharp_door(&canon_cwd, &setup, &out_dir)?;
    Ok(())
}

fn find_dotnet_executable() -> PathBuf {
    let bin_name = if cfg!(windows) {
        "dotnet.exe"
    } else {
        "dotnet"
    };
    if let Some(root) = env::var_os("DOTNET_ROOT").filter(|v| !v.is_empty()) {
        let cand = PathBuf::from(root).join(bin_name);
        if cand.is_file() {
            return cand;
        }
    }
    if let Some(path_var) = env::var_os("PATH") {
        for dir in env::split_paths(&path_var) {
            let cand = dir.join(bin_name);
            if cand.is_file() {
                return cand;
            }
        }
    }
    if let Some(home) = env::var_os("HOME").filter(|v| !v.is_empty()) {
        let cand = PathBuf::from(home).join(".dotnet").join(bin_name);
        if cand.is_file() {
            return cand;
        }
    }
    for sys_dir in ["/usr/share/dotnet", "/usr/local/share/dotnet"] {
        let cand = Path::new(sys_dir).join(bin_name);
        if cand.is_file() {
            return cand;
        }
    }
    PathBuf::from(bin_name)
}

fn installed_sdk_majors() -> &'static Vec<u32> {
    static SDK_MAJORS: OnceLock<Vec<u32>> = OnceLock::new();
    SDK_MAJORS.get_or_init(|| {
        let dotnet = find_dotnet_executable();
        let mut majors = BTreeSet::new();
        if let Ok(out) = Command::new(&dotnet)
            .arg("--list-sdks")
            .env("DOTNET_NOLOGO", "1")
            .env("DOTNET_CLI_TELEMETRY_OPTOUT", "1")
            .env("DOTNET_SKIP_FIRST_TIME_EXPERIENCE", "1")
            .stdin(Stdio::null())
            .output()
        {
            if out.status.success() {
                for line in String::from_utf8_lossy(&out.stdout).lines() {
                    if let Some(major_str) = line.trim().split('.').next() {
                        if let Ok(major) = major_str.parse::<u32>() {
                            if major >= 8 {
                                majors.insert(major);
                            }
                        }
                    }
                }
            }
        }
        if majors.is_empty() {
            if let Ok(out) = Command::new(&dotnet)
                .arg("--version")
                .env("DOTNET_NOLOGO", "1")
                .env("DOTNET_CLI_TELEMETRY_OPTOUT", "1")
                .env("DOTNET_SKIP_FIRST_TIME_EXPERIENCE", "1")
                .stdin(Stdio::null())
                .output()
            {
                if out.status.success() {
                    let ver = String::from_utf8_lossy(&out.stdout);
                    if let Some(major_str) = ver.trim().split('.').next() {
                        if let Ok(major) = major_str.parse::<u32>() {
                            if major >= 8 {
                                majors.insert(major);
                            }
                        }
                    }
                }
            }
        }
        majors.into_iter().collect()
    })
}

fn choose_harness_tfm(csproj_tfm: Option<&str>) -> String {
    let installed = installed_sdk_majors();
    if let Some(raw) = csproj_tfm {
        let t = raw.trim();
        if let Some(rest) = t.strip_prefix("net") {
            if let Some(major_str) = rest.split('.').next() {
                if let Ok(major) = major_str.parse::<u32>() {
                    if major >= 8 && (installed.is_empty() || installed.contains(&major)) {
                        return t.to_owned();
                    }
                }
            }
        }
    }
    if let Some(&highest) = installed.last() {
        return format!("net{highest}.0");
    }
    "net8.0".to_owned()
}

/// Canonical build-relevant setup fingerprint (excludes `fixed_time` and `record`).
/// Both Rust (at build time) and C# (at runtime on the `setup` frame) compute the exact same hash.
pub fn csharp_build_setup_fingerprint(setup: &DoorSetup) -> String {
    let rel = build_relevant_setup(setup);
    let mut modules_map = Map::new();
    for (prompt, m) in &rel.modules {
        let mut ops_map = Map::new();
        for (op, params) in &m.operations {
            ops_map.insert(op.clone(), json!(params));
        }
        let swap_val = match &m.swap {
            None => Value::Null,
            Some(s) => json!({
                "kind": s.kind,
                "prompt": s.prompt,
                "resource": s.resource,
            }),
        };
        let mut errs_map = Map::new();
        for (code, spec) in &m.errors {
            errs_map.insert(code.clone(), json!(normalize_error_spec_path(spec)));
        }
        let mut mod_obj = Map::new();
        mod_obj.insert("errors".into(), Value::Object(errs_map));
        mod_obj.insert("file".into(), json!(normalize_rel(&m.file)));
        mod_obj.insert("operations".into(), Value::Object(ops_map));
        mod_obj.insert("swap".into(), swap_val);
        modules_map.insert(prompt.clone(), Value::Object(mod_obj));
    }

    let mut imports_map = Map::new();
    for (k, v) in &rel.imports {
        imports_map.insert(k.clone(), json!(v));
    }

    let mut subs_map = Map::new();
    for (k, s) in &rel.substitutions {
        subs_map.insert(
            k.clone(),
            json!({
                "kind": s.kind,
                "prompt": s.prompt,
                "resource": s.resource,
            }),
        );
    }

    let hashes_val = match &rel.file_hashes {
        None => Value::Null,
        Some(fh) => {
            let mut hmap = Map::new();
            for (fp, digest) in fh {
                hmap.insert(normalize_rel(fp), json!(digest.to_ascii_lowercase()));
            }
            Value::Object(hmap)
        }
    };

    let mut root = Map::new();
    root.insert("declared_errors".into(), json!(rel.declared_errors));
    root.insert("export".into(), json!(rel.export));
    root.insert(
        "file".into(),
        match &rel.file {
            Some(f) => json!(normalize_rel(f)),
            None => Value::Null,
        },
    );
    root.insert("file_hashes".into(), hashes_val);
    root.insert("imports".into(), Value::Object(imports_map));
    root.insert("modules".into(), Value::Object(modules_map));
    root.insert("params".into(), json!(rel.params));
    root.insert("substitutions".into(), Value::Object(subs_map));

    let canonical = serde_json::to_string(&Value::Object(root)).unwrap_or_default();
    sha256_hex(canonical.as_bytes())
}

fn normalize_error_spec_path(spec: &str) -> String {
    if let Some((file, ty)) = spec.split_once('#') {
        format!("{}#{}", normalize_rel(file), ty.trim())
    } else {
        spec.trim().to_owned()
    }
}

/// Builds the temporary-copy C# (.NET) door host into `out_dir/out/pdd_door.dll` (and apphost
/// `out_dir/out/pdd_door[.exe]`), returning the built DLL path.
pub fn build_csharp_door(
    project_dir: &Path,
    setup: &DoorSetup,
    out_dir: &Path,
) -> io::Result<PathBuf> {
    let canon_project = strip_windows_verbatim(fs::canonicalize(project_dir)?);
    let (canon_out, _lock) = validate_and_lock_out_dir(&canon_project, out_dir)?;
    let prepared = prepare_csharp_door_locked(&canon_project, setup, &canon_out)?;

    reject_escaping_symlinks_under(&prepared.out_dir, &prepared.out_dir, 0)?;
    let out_bin_dir = prepared.out_dir.join("out");

    let env_is_truthy = |key: &str| {
        env::var(key).ok().is_some_and(|v| {
            matches!(
                v.trim().to_ascii_lowercase().as_str(),
                "1" | "true" | "yes" | "on"
            )
        })
    };
    let is_pinned = setup.file_hashes.is_some();
    let explicit_offline = env_is_truthy("PDD_DOOR_OFFLINE");
    let allow_pinned_network = env_is_truthy("PDD_DOOR_ALLOW_NETWORK");
    let force_offline = explicit_offline || (is_pinned && !allow_pinned_network);

    let assets_json = prepared.out_dir.join("obj/project.assets.json");
    let can_no_restore = !prepared.project_files_changed && assets_json.is_file();

    let nuget_config_path = prepared.out_dir.join("pdd-door-offline.nuget.config");
    let build_ok = if can_no_restore {
        run_dotnet_door_build(&prepared, &out_bin_dir, &nuget_config_path, true, true)?
    } else {
        let offline_ok =
            run_dotnet_door_build(&prepared, &out_bin_dir, &nuget_config_path, true, false)?;
        if offline_ok {
            true
        } else if !force_offline {
            run_dotnet_door_build(&prepared, &out_bin_dir, &nuget_config_path, false, false)?
        } else {
            false
        }
    };
    if !build_ok {
        return Err(error("build-failed"));
    }

    // TOCTOU check: verify MSBuild auto-import config files in project root did not change during build.
    if is_pinned {
        let post_hashes = snapshot_msbuild_config_hashes(&canon_project)?;
        if post_hashes != prepared.project_msbuild_config_hashes {
            return Err(error("door-hash-mismatch"));
        }
    }

    let dll_meta = fs::symlink_metadata(&prepared.dll_path).map_err(|_| error("build-failed"))?;
    if dll_meta.file_type().is_symlink() || !dll_meta.is_file() {
        return Err(error("permission"));
    }
    let canon_dll = strip_windows_verbatim(
        fs::canonicalize(&prepared.dll_path).map_err(|_| error("build-failed"))?,
    );
    if !canon_dll.starts_with(&prepared.out_dir) {
        return Err(error("permission"));
    }
    Ok(prepared.dll_path)
}

fn run_dotnet_door_build(
    prepared: &CSharpDoorPrepared,
    out_bin_dir: &Path,
    nuget_config_path: &Path,
    offline: bool,
    no_restore: bool,
) -> io::Result<bool> {
    let dotnet = find_dotnet_executable();
    let mut cmd = Command::new(&dotnet);
    cmd.current_dir(&prepared.out_dir)
        .arg("build")
        .arg(&prepared.csproj_path)
        .arg("-c")
        .arg("Debug")
        .arg("-o")
        .arg(out_bin_dir)
        .arg("--nologo")
        .arg("-noAutoResponse")
        .arg("-v")
        .arg("minimal")
        .arg("-p:ImportDirectoryBuildProps=false")
        .arg("-p:ImportDirectoryBuildTargets=false")
        .arg("-p:ImportDirectoryPackagesProps=false")
        .arg("-p:ImportProjectExtensionProps=false")
        .arg("-p:ImportProjectExtensionTargets=false")
        .arg("-p:NuGetAudit=false")
        .arg("-p:RestoreIgnoreFailedSources=true")
        .arg("-p:UseSharedCompilation=false");
    if no_restore {
        cmd.arg("--no-restore");
    } else if offline {
        cmd.arg(format!(
            "-p:RestoreConfigFile={}",
            nuget_config_path.display()
        ));
        cmd.arg("-p:RestoreSources=");
        cmd.arg("-p:RestoreAdditionalProjectSources=");
    }
    cmd.env("DOTNET_NOLOGO", "1")
        .env("DOTNET_CLI_TELEMETRY_OPTOUT", "1")
        .env("DOTNET_SKIP_FIRST_TIME_EXPERIENCE", "1")
        .env("MSBUILDDISABLENODEREUSE", "1")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if let Some(dotnet_dir) = dotnet.parent().filter(|p| !p.as_os_str().is_empty()) {
        if env::var_os("DOTNET_ROOT").is_none() {
            cmd.env("DOTNET_ROOT", dotnet_dir);
        }
    }
    let output = cmd.output().map_err(|_| error("build-failed"))?;
    if !output.status.success() && env::var("PDD_DOOR_DEBUG").is_ok() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        let stdout = String::from_utf8_lossy(&output.stdout);
        eprintln!("pdd-door-csharp build failed:\nstdout:\n{stdout}\nstderr:\n{stderr}");
    }
    Ok(output.status.success())
}

/// Prepares the transformed C# project in `out_dir` without invoking `dotnet build`.
/// Only writes files whose bytes actually changed so MSBuild preserves incremental compilation.
pub fn prepare_csharp_door(
    project_dir: &Path,
    setup: &DoorSetup,
    out_dir: &Path,
) -> io::Result<CSharpDoorPrepared> {
    let canon_project = strip_windows_verbatim(fs::canonicalize(project_dir)?);
    let (canon_out, _lock) = validate_and_lock_out_dir(&canon_project, out_dir)?;
    prepare_csharp_door_locked(&canon_project, setup, &canon_out)
}

#[derive(Debug, Clone)]
struct CsprojUsing {
    include: Option<String>,
    alias: Option<String>,
    is_static: Option<String>,
    remove: Option<String>,
    global: Option<String>,
}

#[derive(Debug, Clone)]
struct CsprojPackageRef {
    include: String,
    version: Option<String>,
    private_assets: Option<String>,
    include_assets: Option<String>,
    exclude_assets: Option<String>,
}

#[derive(Debug, Clone, Default)]
struct ParsedCsproj {
    target_framework: Option<String>,
    implicit_usings: Option<String>,
    nullable: Option<String>,
    lang_version: Option<String>,
    allow_unsafe_blocks: Option<String>,
    root_namespace: Option<String>,
    define_constants: Option<String>,
    no_warn: Option<String>,
    enable_default_compile_items: bool,
    compile_includes: Vec<String>,
    compile_removes: Vec<String>,
    project_references: Vec<String>,
    package_references: Vec<CsprojPackageRef>,
    usings: Vec<CsprojUsing>,
}

fn contains_msbuild_expr(s: &str) -> bool {
    s.contains("$(") || s.contains("@(") || s.contains("%(") || s.contains('\0')
}

fn find_xml_tag_close(xml: &str, start: usize) -> Option<usize> {
    let bytes = xml.as_bytes();
    let mut i = start;
    let mut quote: Option<u8> = None;
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = quote {
            if b == q {
                quote = None;
            }
        } else if b == b'"' || b == b'\'' {
            quote = Some(b);
        } else if b == b'>' {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn parse_xml_attributes(open_tag: &str) -> io::Result<Vec<(String, String)>> {
    let trimmed = open_tag
        .trim()
        .strip_prefix('<')
        .ok_or_else(|| error("csharp-door-unsupported-project"))?;
    let trimmed = trimmed
        .strip_suffix("/>")
        .or_else(|| trimmed.strip_suffix('>'))
        .ok_or_else(|| error("csharp-door-unsupported-project"))?;
    let bytes = trimmed.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() && !bytes[i].is_ascii_whitespace() {
        i += 1;
    }
    let mut attrs = Vec::new();
    while i < bytes.len() {
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= bytes.len() {
            break;
        }
        let name_start = i;
        while i < bytes.len() && !bytes[i].is_ascii_whitespace() && bytes[i] != b'=' {
            i += 1;
        }
        let name = trimmed[name_start..i].to_owned();
        if name.is_empty() {
            return Err(error("csharp-door-unsupported-project"));
        }
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= bytes.len() || bytes[i] != b'=' {
            return Err(error("csharp-door-unsupported-project"));
        }
        i += 1;
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= bytes.len() || (bytes[i] != b'"' && bytes[i] != b'\'') {
            return Err(error("csharp-door-unsupported-project"));
        }
        let quote = bytes[i];
        i += 1;
        let val_start = i;
        while i < bytes.len() && bytes[i] != quote {
            i += 1;
        }
        if i >= bytes.len() {
            return Err(error("csharp-door-unsupported-project"));
        }
        let val = trimmed[val_start..i].to_owned();
        i += 1;
        attrs.push((name, val));
    }
    Ok(attrs)
}

fn strip_xml_comments(xml: &str) -> String {
    let mut out = String::with_capacity(xml.len());
    let mut rest = xml;
    while let Some(start) = rest.find("<!--") {
        out.push_str(&rest[..start]);
        let after = &rest[start + 4..];
        if let Some(end) = after.find("-->") {
            rest = &after[end + 3..];
        } else {
            return out;
        }
    }
    out.push_str(rest);
    out
}

fn extract_xml_tag_value(xml: &str, tag: &str) -> Option<String> {
    let lower = xml.to_ascii_lowercase();
    let open = format!("<{}", tag.to_ascii_lowercase());
    let close = format!("</{}>", tag.to_ascii_lowercase());
    let mut search = 0usize;
    while let Some(pos) = lower[search..].find(&open) {
        let abs = search + pos;
        let after_name = abs + open.len();
        let next_ch = xml.as_bytes().get(after_name).copied();
        if !matches!(next_ch, Some(b'>' | b' ' | b'\t' | b'\r' | b'\n')) {
            search = after_name;
            continue;
        }
        let Some(gt_rel) = xml[after_name..].find('>') else {
            break;
        };
        let content_start = after_name + gt_rel + 1;
        if xml[after_name..content_start].trim_end().ends_with("/>") {
            search = content_start;
            continue;
        }
        if let Some(end_rel) = lower[content_start..].find(&close) {
            let val = xml[content_start..content_start + end_rel].trim();
            if !val.is_empty() {
                return Some(val.to_owned());
            }
            search = content_start + end_rel + close.len();
            continue;
        }
        break;
    }
    None
}

fn extract_xml_attr(tag_slice: &str, attr_name: &str) -> Option<String> {
    let lower = tag_slice.to_ascii_lowercase();
    let needle = attr_name.to_ascii_lowercase();
    let bytes = lower.as_bytes();
    let mut i = 0usize;
    while i + needle.len() < bytes.len() {
        if let Some(rel) = lower[i..].find(&needle) {
            let pos = i + rel;
            let before_ok = pos == 0 || matches!(bytes[pos - 1], b' ' | b'\t' | b'\r' | b'\n');
            let mut j = pos + needle.len();
            while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            if before_ok && j < bytes.len() && bytes[j] == b'=' {
                j += 1;
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j < bytes.len() && (bytes[j] == b'"' || bytes[j] == b'\'') {
                    let quote = bytes[j] as char;
                    let val_start = j + 1;
                    if let Some(val_end_rel) = tag_slice[val_start..].find(quote) {
                        return Some(tag_slice[val_start..val_start + val_end_rel].to_owned());
                    }
                }
            }
            i = pos + needle.len();
        } else {
            break;
        }
    }
    None
}

fn collect_xml_elements(xml: &str, tag: &str) -> io::Result<Vec<(String, String)>> {
    let mut out = Vec::new();
    let lower = xml.to_ascii_lowercase();
    let open = format!("<{}", tag.to_ascii_lowercase());
    let close = format!("</{}>", tag.to_ascii_lowercase());
    let mut search = 0usize;
    while let Some(rel) = lower[search..].find(&open) {
        let abs = search + rel;
        let after = abs + open.len();
        let next_ch = xml.as_bytes().get(after).copied();
        if !matches!(next_ch, Some(b'>' | b'/' | b' ' | b'\t' | b'\r' | b'\n')) {
            search = after;
            continue;
        }
        let Some(gt_abs) = find_xml_tag_close(xml, after) else {
            return Err(error("csharp-door-unsupported-project"));
        };
        let open_end = gt_abs + 1;
        let open_tag = &xml[abs..open_end];
        if open_tag.trim_end().ends_with("/>") {
            out.push((open_tag.to_owned(), String::new()));
            search = open_end;
        } else if let Some(end_rel) = lower[open_end..].find(&close) {
            let inner = &xml[open_end..open_end + end_rel];
            let full_end = open_end + end_rel + close.len();
            out.push((open_tag.to_owned(), inner.to_owned()));
            search = full_end;
        } else {
            return Err(error("csharp-door-unsupported-project"));
        }
    }
    Ok(out)
}

fn validate_safe_prop_val(val: Option<String>) -> io::Result<Option<String>> {
    if let Some(ref v) = val {
        if contains_msbuild_expr(v) {
            return Err(error("csharp-door-unsupported-project"));
        }
    }
    Ok(val)
}

fn parse_csproj(xml_raw: &str, is_pinned: bool) -> io::Result<ParsedCsproj> {
    let xml = strip_xml_comments(xml_raw.strip_prefix('\u{FEFF}').unwrap_or(xml_raw));
    let mut parsed = ParsedCsproj {
        enable_default_compile_items: true,
        ..Default::default()
    };
    let tfm_single = validate_safe_prop_val(extract_xml_tag_value(&xml, "TargetFramework"))?;
    let tfm_multi = validate_safe_prop_val(extract_xml_tag_value(&xml, "TargetFrameworks"))?;
    parsed.target_framework = tfm_single.or_else(|| {
        tfm_multi.and_then(|list| {
            let parts: Vec<&str> = list
                .split(';')
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .collect();
            parts
                .iter()
                .find(|t| {
                    t.starts_with("net8.") || t.starts_with("net9.") || t.starts_with("net10.")
                })
                .or_else(|| parts.first())
                .map(|s| (*s).to_owned())
        })
    });
    parsed.implicit_usings = validate_safe_prop_val(extract_xml_tag_value(&xml, "ImplicitUsings"))?;
    if let Some(ref v) = parsed.implicit_usings {
        if !matches!(
            v.to_ascii_lowercase().as_str(),
            "enable" | "disable" | "true" | "false"
        ) {
            return Err(error("csharp-door-unsupported-project"));
        }
    }
    parsed.nullable = validate_safe_prop_val(extract_xml_tag_value(&xml, "Nullable"))?;
    if let Some(ref v) = parsed.nullable {
        if !matches!(
            v.to_ascii_lowercase().as_str(),
            "enable" | "disable" | "warnings" | "annotations"
        ) {
            return Err(error("csharp-door-unsupported-project"));
        }
    }
    parsed.lang_version = validate_safe_prop_val(extract_xml_tag_value(&xml, "LangVersion"))?;
    parsed.allow_unsafe_blocks =
        validate_safe_prop_val(extract_xml_tag_value(&xml, "AllowUnsafeBlocks"))?;
    if let Some(ref v) = parsed.allow_unsafe_blocks {
        if !matches!(v.to_ascii_lowercase().as_str(), "true" | "false") {
            return Err(error("csharp-door-unsupported-project"));
        }
    }
    parsed.root_namespace = validate_safe_prop_val(extract_xml_tag_value(&xml, "RootNamespace"))?;
    parsed.define_constants =
        validate_safe_prop_val(extract_xml_tag_value(&xml, "DefineConstants"))?;
    parsed.no_warn = validate_safe_prop_val(extract_xml_tag_value(&xml, "NoWarn"))?;

    if let Some(v) = validate_safe_prop_val(extract_xml_tag_value(&xml, "EnableDefaultItems"))? {
        if v.eq_ignore_ascii_case("false") {
            parsed.enable_default_compile_items = false;
        }
    }
    if let Some(v) =
        validate_safe_prop_val(extract_xml_tag_value(&xml, "EnableDefaultCompileItems"))?
    {
        if v.eq_ignore_ascii_case("false") {
            parsed.enable_default_compile_items = false;
        }
    }

    for (open_tag, _inner) in collect_xml_elements(&xml, "Compile")? {
        if let Some(inc) = extract_xml_attr(&open_tag, "Include") {
            if contains_msbuild_expr(&inc) {
                return Err(error("csharp-door-unsupported-project"));
            }
            for item in inc.split(';').map(str::trim).filter(|s| !s.is_empty()) {
                parsed.compile_includes.push(item.replace('\\', "/"));
            }
        }
        if let Some(rem) = extract_xml_attr(&open_tag, "Remove") {
            if contains_msbuild_expr(&rem) {
                return Err(error("csharp-door-unsupported-project"));
            }
            for item in rem.split(';').map(str::trim).filter(|s| !s.is_empty()) {
                parsed.compile_removes.push(item.replace('\\', "/"));
            }
        }
    }
    for (open_tag, _inner) in collect_xml_elements(&xml, "ProjectReference")? {
        if let Some(inc) = extract_xml_attr(&open_tag, "Include") {
            if contains_msbuild_expr(&inc) {
                return Err(error("csharp-door-unsupported-project"));
            }
            for item in inc.split(';').map(str::trim).filter(|s| !s.is_empty()) {
                parsed.project_references.push(item.replace('\\', "/"));
            }
        }
    }

    for (open_tag, inner) in collect_xml_elements(&xml, "PackageReference")? {
        if !inner.trim().is_empty() {
            return Err(error("csharp-door-unsupported-project"));
        }
        let attrs = parse_xml_attributes(&open_tag)?;
        let mut inc: Option<String> = None;
        let mut ver: Option<String> = None;
        let mut priv_a: Option<String> = None;
        let mut inc_a: Option<String> = None;
        let mut exc_a: Option<String> = None;
        for (k, v) in attrs {
            if contains_msbuild_expr(&v) {
                return Err(error("csharp-door-unsupported-project"));
            }
            match k.to_ascii_lowercase().as_str() {
                "include" => inc = Some(v),
                "version" => {
                    if is_pinned && v.contains('*') {
                        return Err(error("door-hash-mismatch"));
                    }
                    ver = Some(v);
                }
                "privateassets" => priv_a = Some(v),
                "includeassets" => inc_a = Some(v),
                "excludeassets" => exc_a = Some(v),
                _ => return Err(error("csharp-door-unsupported-project")),
            }
        }
        let include = inc
            .filter(|s| !s.is_empty())
            .ok_or_else(|| error("csharp-door-unsupported-project"))?;
        parsed.package_references.push(CsprojPackageRef {
            include,
            version: ver,
            private_assets: priv_a,
            include_assets: inc_a,
            exclude_assets: exc_a,
        });
    }

    for (open_tag, inner) in collect_xml_elements(&xml, "Using")? {
        if !inner.trim().is_empty() {
            return Err(error("csharp-door-unsupported-project"));
        }
        let attrs = parse_xml_attributes(&open_tag)?;
        let mut u = CsprojUsing {
            include: None,
            alias: None,
            is_static: None,
            remove: None,
            global: None,
        };
        for (k, v) in attrs {
            if contains_msbuild_expr(&v) {
                return Err(error("csharp-door-unsupported-project"));
            }
            match k.to_ascii_lowercase().as_str() {
                "include" => u.include = Some(v),
                "alias" => u.alias = Some(v),
                "static" => u.is_static = Some(v),
                "remove" => u.remove = Some(v),
                "global" => u.global = Some(v),
                _ => return Err(error("csharp-door-unsupported-project")),
            }
        }
        parsed.usings.push(u);
    }
    Ok(parsed)
}

fn xml_escape(raw: &str) -> String {
    raw.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
        .replace('\'', "&apos;")
}

fn should_skip_dir_name(name: &str) -> bool {
    matches!(
        name,
        ".git" | "bin" | "obj" | "target" | "node_modules" | ".pdd" | ".vs"
    )
}

fn find_csproj_files(canon_root: &Path) -> io::Result<Vec<String>> {
    let mut found = Vec::new();
    let mut queue = VecDeque::new();
    queue.push_back((canon_root.to_path_buf(), String::new(), 0usize));
    while let Some((dir, rel_prefix, depth)) = queue.pop_front() {
        if depth > 8 {
            continue;
        }
        let Ok(entries) = fs::read_dir(&dir) else {
            continue;
        };
        let mut children: Vec<_> = entries.filter_map(Result::ok).collect();
        children.sort_by_key(|e| e.file_name());
        for entry in children {
            let path = entry.path();
            let meta = fs::symlink_metadata(&path)?;
            if meta.file_type().is_symlink() {
                continue;
            }
            let name = entry.file_name().to_string_lossy().into_owned();
            let rel = if rel_prefix.is_empty() {
                name.clone()
            } else {
                format!("{rel_prefix}/{name}")
            };
            if meta.is_dir() {
                if !should_skip_dir_name(&name) {
                    queue.push_back((path, rel, depth + 1));
                }
            } else if meta.is_file() && name.to_ascii_lowercase().ends_with(".csproj") {
                found.push(rel);
            }
        }
    }
    Ok(found)
}

fn collect_cs_files_under(canon_root: &Path, rel_dir: &str) -> io::Result<Vec<String>> {
    let start_dir = if rel_dir.is_empty() {
        canon_root.to_path_buf()
    } else {
        canon_root.join(rel_dir)
    };
    let mut found = Vec::new();
    let mut queue = VecDeque::new();
    queue.push_back((start_dir, rel_dir.to_owned(), 0usize));
    while let Some((dir, rel_prefix, depth)) = queue.pop_front() {
        if depth > 32 {
            return Err(error("permission"));
        }
        let entries = fs::read_dir(&dir)?;
        let mut children: Vec<_> = entries.filter_map(Result::ok).collect();
        children.sort_by_key(|e| e.file_name());
        for entry in children {
            let path = entry.path();
            let meta = fs::symlink_metadata(&path)?;
            let name = entry.file_name().to_string_lossy().into_owned();
            if meta.file_type().is_symlink() {
                let target_is_dir = fs::metadata(&path).is_ok_and(|m| m.is_dir());
                if name.to_ascii_lowercase().ends_with(".cs") || target_is_dir {
                    return Err(error("door-hash-mismatch"));
                }
                continue;
            }
            let rel = if rel_prefix.is_empty() {
                name.clone()
            } else {
                format!("{rel_prefix}/{name}")
            };
            if meta.is_dir() {
                if !should_skip_dir_name(&name) {
                    queue.push_back((path, rel, depth + 1));
                }
            } else if meta.is_file() && name.to_ascii_lowercase().ends_with(".cs") {
                found.push(rel);
            }
        }
    }
    found.sort();
    Ok(found)
}

fn matches_simple_glob(pattern: &str, rel_from_proj: &str) -> bool {
    let pat = pattern.replace('\\', "/");
    let path = rel_from_proj.replace('\\', "/");
    if pat == path {
        return true;
    }
    if let Some(prefix) = pat.strip_suffix("/**/*.cs") {
        return path.starts_with(&format!("{prefix}/")) && path.ends_with(".cs");
    }
    if let Some(prefix) = pat.strip_suffix("/**") {
        return path == prefix || path.starts_with(&format!("{prefix}/"));
    }
    if let Some(suffix) = pat.strip_prefix("**/") {
        return path == suffix || path.ends_with(&format!("/{suffix}"));
    }
    if let Some(prefix) = pat.strip_suffix("/*") {
        if let Some(rest) = path.strip_prefix(&format!("{prefix}/")) {
            return !rest.contains('/');
        }
    }
    false
}

fn select_main_csproj(canon_project: &Path, setup: &DoorSetup) -> io::Result<String> {
    let all = find_csproj_files(canon_project)?;
    if all.is_empty() {
        return Err(error("csharp-door-unsupported-project"));
    }
    if all.len() == 1 {
        return Ok(all[0].clone());
    }
    let mut ref_files: Vec<String> = Vec::new();
    if let Some(f) = &setup.file {
        ref_files.push(normalize_rel(f));
    }
    for m in setup.modules.values() {
        ref_files.push(normalize_rel(&m.file));
    }
    if !ref_files.is_empty() {
        let mut best: Option<(usize, String)> = None;
        let mut tie = false;
        for csproj in &all {
            let dir = Path::new(csproj)
                .parent()
                .and_then(Path::to_str)
                .unwrap_or("");
            let score = ref_files
                .iter()
                .filter(|rf| {
                    if dir.is_empty() {
                        true
                    } else {
                        rf.starts_with(&format!("{dir}/"))
                    }
                })
                .count();
            if score == 0 {
                continue;
            }
            let depth = if dir.is_empty() {
                0
            } else {
                dir.split('/').count()
            };
            let rank = score * 100 + depth;
            match &best {
                None => best = Some((rank, csproj.clone())),
                Some((prev_rank, _)) if rank > *prev_rank => {
                    best = Some((rank, csproj.clone()));
                    tie = false;
                }
                Some((prev_rank, _)) if rank == *prev_rank => {
                    tie = true;
                }
                _ => {}
            }
        }
        if let Some((_, chosen)) = best {
            if !tie {
                return Ok(chosen);
            }
        }
    }
    let root_level: Vec<&String> = all.iter().filter(|p| !p.contains('/')).collect();
    if root_level.len() == 1 {
        return Ok(root_level[0].clone());
    }
    Err(error("csharp-door-unsupported-project"))
}

#[derive(Debug, Clone)]
struct LoadedCsProject {
    parsed: ParsedCsproj,
    cs_files: Vec<String>,
    project_ref_rels: Vec<String>,
}

fn resolve_relative_project_path(base_dir_rel: &str, raw_ref: &str) -> io::Result<String> {
    let combined = if base_dir_rel.is_empty() {
        PathBuf::from(raw_ref)
    } else {
        Path::new(base_dir_rel).join(raw_ref)
    };
    let mut parts: Vec<String> = Vec::new();
    for comp in combined.components() {
        match comp {
            Component::CurDir => {}
            Component::Normal(s) => parts.push(s.to_string_lossy().into_owned()),
            Component::ParentDir => {
                if parts.pop().is_none() {
                    return Err(error("permission"));
                }
            }
            Component::RootDir | Component::Prefix(_) => return Err(error("permission")),
        }
    }
    let joined = parts.join("/");
    if !is_safe_rel_path(&joined) {
        return Err(error("permission"));
    }
    Ok(joined)
}

type LoadedCsProjectGraph = (BTreeMap<String, LoadedCsProject>, BTreeMap<String, Vec<u8>>);

fn load_cs_project_graph(
    canon_project: &Path,
    main_csproj_rel: &str,
    setup: &DoorSetup,
) -> io::Result<LoadedCsProjectGraph> {
    let mut file_bytes: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    let mut projects: BTreeMap<String, LoadedCsProject> = BTreeMap::new();
    let mut queue: VecDeque<String> = VecDeque::new();
    let mut total_bytes = 0u64;
    let mut file_count = 0usize;

    queue.push_back(main_csproj_rel.to_owned());

    while let Some(csproj_rel) = queue.pop_front() {
        if projects.contains_key(&csproj_rel) {
            continue;
        }
        if projects.len() >= 16 {
            return Err(error("csharp-door-unsupported-project"));
        }
        let bytes = read_contained_file_bounded(
            canon_project,
            &csproj_rel,
            &mut total_bytes,
            &mut file_count,
        )?;
        let xml = String::from_utf8(bytes.clone())
            .map_err(|_| error("csharp-door-unsupported-project"))?;
        file_bytes.insert(csproj_rel.clone(), bytes);

        let parsed = parse_csproj(&xml, setup.file_hashes.is_some())?;
        let dir_rel = Path::new(&csproj_rel)
            .parent()
            .and_then(Path::to_str)
            .unwrap_or("")
            .replace('\\', "/");

        let mut cs_set: BTreeSet<String> = BTreeSet::new();
        if parsed.enable_default_compile_items {
            for rel_cs in collect_cs_files_under(canon_project, &dir_rel)? {
                let rel_from_proj = if dir_rel.is_empty() {
                    rel_cs.as_str()
                } else {
                    rel_cs
                        .strip_prefix(&format!("{dir_rel}/"))
                        .unwrap_or(&rel_cs)
                };
                if parsed
                    .compile_removes
                    .iter()
                    .any(|pat| matches_simple_glob(pat, rel_from_proj))
                {
                    continue;
                }
                cs_set.insert(rel_cs);
            }
        }
        if !parsed.compile_includes.is_empty() {
            let mut cached_all_cs: Option<Vec<String>> = None;
            for inc in &parsed.compile_includes {
                if inc.contains('*') {
                    let all_cs = match &cached_all_cs {
                        Some(v) => v,
                        None => {
                            cached_all_cs = Some(collect_cs_files_under(canon_project, &dir_rel)?);
                            cached_all_cs.as_ref().unwrap()
                        }
                    };
                    for rel_cs in all_cs {
                        let rel_from_proj = if dir_rel.is_empty() {
                            rel_cs.as_str()
                        } else {
                            rel_cs
                                .strip_prefix(&format!("{dir_rel}/"))
                                .unwrap_or(rel_cs)
                        };
                        if matches_simple_glob(inc, rel_from_proj) {
                            cs_set.insert(rel_cs.clone());
                        }
                    }
                } else {
                    let resolved = resolve_relative_project_path(&dir_rel, inc)?;
                    cs_set.insert(resolved);
                }
            }
        }

        let mut cs_files: Vec<String> = cs_set.into_iter().collect();
        cs_files.sort();
        for cs_rel in &cs_files {
            if !file_bytes.contains_key(cs_rel) {
                let b = read_contained_file_bounded(
                    canon_project,
                    cs_rel,
                    &mut total_bytes,
                    &mut file_count,
                )?;
                file_bytes.insert(cs_rel.clone(), b);
            }
        }

        let mut ref_rels = Vec::new();
        for raw_ref in &parsed.project_references {
            let ref_rel = resolve_relative_project_path(&dir_rel, raw_ref)?;
            if !ref_rel.to_ascii_lowercase().ends_with(".csproj") {
                return Err(error("permission"));
            }
            ref_rels.push(ref_rel.clone());
            if !projects.contains_key(&ref_rel) {
                queue.push_back(ref_rel);
            }
        }

        projects.insert(
            csproj_rel,
            LoadedCsProject {
                parsed,
                cs_files,
                project_ref_rels: ref_rels,
            },
        );
    }

    let mut required_pins: BTreeSet<String> = file_bytes.keys().cloned().collect();
    for cfg_name in find_root_msbuild_config_files(canon_project)? {
        let b = read_contained_file_bounded(
            canon_project,
            &cfg_name,
            &mut total_bytes,
            &mut file_count,
        )?;
        file_bytes.insert(cfg_name.clone(), b);
        required_pins.insert(cfg_name);
    }

    if let Some(f) = &setup.file {
        let nf = normalize_rel(f);
        if !file_bytes.contains_key(&nf) {
            let b =
                read_contained_file_bounded(canon_project, &nf, &mut total_bytes, &mut file_count)?;
            file_bytes.insert(nf.clone(), b);
        }
        required_pins.insert(nf);
    }
    for m in setup.modules.values() {
        let nf = normalize_rel(&m.file);
        if !file_bytes.contains_key(&nf) {
            let b =
                read_contained_file_bounded(canon_project, &nf, &mut total_bytes, &mut file_count)?;
            file_bytes.insert(nf.clone(), b);
        }
        required_pins.insert(nf);
        for spec in m.errors.values() {
            if let Some((err_file, _)) = spec.split_once('#') {
                let nef = normalize_rel(err_file);
                if !file_bytes.contains_key(&nef) {
                    let b = read_contained_file_bounded(
                        canon_project,
                        &nef,
                        &mut total_bytes,
                        &mut file_count,
                    )?;
                    file_bytes.insert(nef.clone(), b);
                }
                required_pins.insert(nef);
            }
        }
    }

    // Fail-closed SHA-256 `file_hashes` verification!
    if let Some(hashes) = &setup.file_hashes {
        let mut normalized_pins: BTreeMap<String, String> = BTreeMap::new();
        for (raw_fp, expected_hex) in hashes {
            if !is_safe_rel_path(raw_fp) {
                return Err(error("door-hash-mismatch"));
            }
            let norm = normalize_rel(raw_fp);
            if normalized_pins
                .insert(norm.clone(), expected_hex.to_ascii_lowercase())
                .is_some()
            {
                return Err(error("door-hash-mismatch"));
            }
            if let std::collections::btree_map::Entry::Vacant(e) = file_bytes.entry(norm) {
                let b = read_contained_file_bounded(
                    canon_project,
                    e.key(),
                    &mut total_bytes,
                    &mut file_count,
                )?;
                e.insert(b);
            }
        }
        for req in &required_pins {
            if !normalized_pins.contains_key(req) {
                return Err(error("door-hash-mismatch"));
            }
        }
        for (norm, expected_hex) in &normalized_pins {
            let Some(bytes) = file_bytes.get(norm) else {
                return Err(error("door-hash-mismatch"));
            };
            let actual = sha256_hex(bytes);
            if !actual.eq_ignore_ascii_case(expected_hex) {
                return Err(error("door-hash-mismatch"));
            }
        }
    }

    Ok((projects, file_bytes))
}

// ============================================================================
// C# Lexical Scanner, Structure Inspector, Method Substitution & Clock Rewriter
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CsTokKind {
    Ident,
    Punct,
    StringOrChar,
    Number,
    CommentOrTrivia,
    Preprocessor,
}

#[derive(Debug, Clone)]
struct CsTok {
    start: usize,
    end: usize,
    kind: CsTokKind,
}

impl CsTok {
    fn text<'a>(&self, src: &'a str) -> &'a str {
        &src[self.start..self.end]
    }
}

fn is_cs_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_' || b >= 0x80
}

fn is_cs_ident_cont(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b >= 0x80
}

fn tokenize_csharp(src: &str) -> Vec<CsTok> {
    let mut out = Vec::new();
    tokenize_csharp_range(src, 0, src.len(), &mut out);
    out
}

fn tokenize_csharp_range(src: &str, mut i: usize, end: usize, out: &mut Vec<CsTok>) {
    let bytes = src.as_bytes();
    while i < end {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if b == b'#' {
            let line_start = src[..i].rfind('\n').map_or(0, |p| p + 1);
            if src[line_start..i].bytes().all(|c| c == b' ' || c == b'\t') {
                let start = i;
                while i < end && bytes[i] != b'\n' {
                    i += 1;
                }
                out.push(CsTok {
                    start,
                    end: i,
                    kind: CsTokKind::Preprocessor,
                });
                continue;
            }
        }
        if b == b'/' && i + 1 < end && bytes[i + 1] == b'/' {
            let start = i;
            i += 2;
            while i < end && bytes[i] != b'\n' {
                i += 1;
            }
            out.push(CsTok {
                start,
                end: i,
                kind: CsTokKind::CommentOrTrivia,
            });
            continue;
        }
        if b == b'/' && i + 1 < end && bytes[i + 1] == b'*' {
            let start = i;
            i += 2;
            while i + 1 < end && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(end);
            out.push(CsTok {
                start,
                end: i,
                kind: CsTokKind::CommentOrTrivia,
            });
            continue;
        }
        if b == b'$' || b == b'"' {
            let start = i;
            let mut dollar_count = 0usize;
            while i < end && bytes[i] == b'$' {
                dollar_count += 1;
                i += 1;
            }
            let is_verbatim_after_dollar = dollar_count == 1 && i < end && bytes[i] == b'@';
            if is_verbatim_after_dollar {
                i += 1;
            }
            if !is_verbatim_after_dollar
                && i + 2 < end
                && bytes[i] == b'"'
                && bytes[i + 1] == b'"'
                && bytes[i + 2] == b'"'
            {
                let mut quote_count = 0usize;
                while i < end && bytes[i] == b'"' {
                    quote_count += 1;
                    i += 1;
                }
                let content_start = i;
                let mut found_end = end;
                let mut cur = content_start;
                while cur < end {
                    if bytes[cur] == b'"' {
                        let run_start = cur;
                        while cur < end && bytes[cur] == b'"' {
                            cur += 1;
                        }
                        if cur - run_start >= quote_count {
                            found_end = cur;
                            break;
                        }
                    } else {
                        cur += 1;
                    }
                }
                if dollar_count > 0 {
                    emit_interpolated_raw_tokens(
                        src,
                        start,
                        content_start,
                        found_end.saturating_sub(quote_count),
                        found_end,
                        dollar_count,
                        out,
                    );
                } else {
                    out.push(CsTok {
                        start,
                        end: found_end,
                        kind: CsTokKind::StringOrChar,
                    });
                }
                i = found_end;
                continue;
            }
            if dollar_count == 1 && i < end && bytes[i] == b'"' {
                i = lex_interpolated_string(src, start, i, end, is_verbatim_after_dollar, out);
                continue;
            }
            if dollar_count == 0 && b == b'"' {
                i += 1;
                while i < end {
                    if bytes[i] == b'\\' && i + 1 < end {
                        i += 2;
                    } else if bytes[i] == b'"' {
                        i += 1;
                        break;
                    } else {
                        i += 1;
                    }
                }
                out.push(CsTok {
                    start,
                    end: i,
                    kind: CsTokKind::StringOrChar,
                });
                continue;
            }
            i = start;
        }
        if b == b'@' && i + 1 < end && bytes[i + 1] == b'"' {
            let start = i;
            i += 2;
            while i < end {
                if bytes[i] == b'"' {
                    if i + 1 < end && bytes[i + 1] == b'"' {
                        i += 2;
                    } else {
                        i += 1;
                        break;
                    }
                } else {
                    i += 1;
                }
            }
            out.push(CsTok {
                start,
                end: i,
                kind: CsTokKind::StringOrChar,
            });
            continue;
        }
        if b == b'@' && i + 2 < end && bytes[i + 1] == b'$' && bytes[i + 2] == b'"' {
            let start = i;
            i = lex_interpolated_string(src, start, i + 2, end, true, out);
            continue;
        }
        if b == b'\'' {
            let start = i;
            i += 1;
            while i < end {
                if bytes[i] == b'\\' && i + 1 < end {
                    i += 2;
                } else if bytes[i] == b'\'' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            out.push(CsTok {
                start,
                end: i,
                kind: CsTokKind::StringOrChar,
            });
            continue;
        }
        if (b == b'@' && i + 1 < end && is_cs_ident_start(bytes[i + 1])) || is_cs_ident_start(b) {
            let start = i;
            if b == b'@' {
                i += 1;
            }
            while i < end && is_cs_ident_cont(bytes[i]) {
                i += 1;
            }
            out.push(CsTok {
                start,
                end: i,
                kind: CsTokKind::Ident,
            });
            continue;
        }
        if b.is_ascii_digit() {
            let start = i;
            i += 1;
            while i < end && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            out.push(CsTok {
                start,
                end: i,
                kind: CsTokKind::Number,
            });
            continue;
        }
        if i + 1 < end {
            let pair = &bytes[i..i + 2];
            if matches!(
                pair,
                b"::" | b"=>" | b"??" | b"&&" | b"||" | b"==" | b"!=" | b"<=" | b">=" | b"?."
            ) {
                out.push(CsTok {
                    start: i,
                    end: i + 2,
                    kind: CsTokKind::Punct,
                });
                i += 2;
                continue;
            }
        }
        out.push(CsTok {
            start: i,
            end: i + 1,
            kind: CsTokKind::Punct,
        });
        i += 1;
    }
}

fn lex_interpolated_string(
    src: &str,
    prefix_start: usize,
    quote_pos: usize,
    end: usize,
    verbatim: bool,
    out: &mut Vec<CsTok>,
) -> usize {
    let bytes = src.as_bytes();
    let mut i = quote_pos + 1;
    let mut seg_start = prefix_start;
    while i < end {
        if bytes[i] == b'"' {
            if verbatim && i + 1 < end && bytes[i + 1] == b'"' {
                i += 2;
                continue;
            }
            i += 1;
            out.push(CsTok {
                start: seg_start,
                end: i,
                kind: CsTokKind::StringOrChar,
            });
            return i;
        }
        if !verbatim && bytes[i] == b'\\' && i + 1 < end {
            i += 2;
            continue;
        }
        if bytes[i] == b'{' {
            if i + 1 < end && bytes[i + 1] == b'{' {
                i += 2;
                continue;
            }
            out.push(CsTok {
                start: seg_start,
                end: i + 1,
                kind: CsTokKind::StringOrChar,
            });
            i += 1;
            let expr_start = i;
            let mut brace_depth = 1usize;
            let mut paren_depth = 0usize;
            let mut expr_end = i;
            while i < end && brace_depth > 0 {
                let c = bytes[i];
                if c == b'"' {
                    i += 1;
                    while i < end {
                        if bytes[i] == b'\\' && i + 1 < end {
                            i += 2;
                        } else if bytes[i] == b'"' {
                            i += 1;
                            break;
                        } else {
                            i += 1;
                        }
                    }
                    continue;
                }
                if c == b'\'' {
                    i += 1;
                    while i < end {
                        if bytes[i] == b'\\' && i + 1 < end {
                            i += 2;
                        } else if bytes[i] == b'\'' {
                            i += 1;
                            break;
                        } else {
                            i += 1;
                        }
                    }
                    continue;
                }
                if c == b'(' {
                    paren_depth += 1;
                } else if c == b')' {
                    paren_depth = paren_depth.saturating_sub(1);
                } else if c == b'{' {
                    brace_depth += 1;
                } else if c == b'}' {
                    brace_depth -= 1;
                    if brace_depth == 0 {
                        expr_end = i;
                        i += 1;
                        break;
                    }
                } else if c == b':' && brace_depth == 1 && paren_depth == 0 {
                    let is_double_colon = (i + 1 < end && bytes[i + 1] == b':')
                        || (i > expr_start && bytes[i - 1] == b':');
                    if !is_double_colon {
                        expr_end = i;
                        while i < end && bytes[i] != b'}' {
                            i += 1;
                        }
                        if i < end {
                            i += 1;
                        }
                        break;
                    }
                }
                i += 1;
            }
            if expr_end > expr_start {
                tokenize_csharp_range(src, expr_start, expr_end, out);
            }
            seg_start = i;
            continue;
        }
        i += 1;
    }
    out.push(CsTok {
        start: seg_start,
        end: i,
        kind: CsTokKind::StringOrChar,
    });
    i
}

fn emit_interpolated_raw_tokens(
    src: &str,
    prefix_start: usize,
    content_start: usize,
    content_end: usize,
    full_end: usize,
    dollar_count: usize,
    out: &mut Vec<CsTok>,
) {
    let bytes = src.as_bytes();
    let mut i = content_start;
    let mut seg_start = prefix_start;
    while i < content_end {
        if bytes[i] == b'{' {
            let run_start = i;
            while i < content_end && bytes[i] == b'{' {
                i += 1;
            }
            if i - run_start == dollar_count {
                out.push(CsTok {
                    start: seg_start,
                    end: i,
                    kind: CsTokKind::StringOrChar,
                });
                let expr_start = i;
                let mut expr_end = content_end;
                while i < content_end {
                    if bytes[i] == b'}' {
                        let close_start = i;
                        while i < content_end && bytes[i] == b'}' {
                            i += 1;
                        }
                        if i - close_start >= dollar_count {
                            expr_end = close_start;
                            break;
                        }
                    } else if bytes[i] == b':' {
                        let is_double_colon = (i + 1 < content_end && bytes[i + 1] == b':')
                            || (i > expr_start && bytes[i - 1] == b':');
                        if !is_double_colon {
                            expr_end = i;
                            while i < content_end && bytes[i] != b'}' {
                                i += 1;
                            }
                            while i < content_end && bytes[i] == b'}' {
                                i += 1;
                            }
                            break;
                        }
                        i += 1;
                    } else {
                        i += 1;
                    }
                }
                if expr_end > expr_start {
                    tokenize_csharp_range(src, expr_start, expr_end, out);
                }
                seg_start = i;
                continue;
            }
        }
        i += 1;
    }
    out.push(CsTok {
        start: seg_start,
        end: full_end,
        kind: CsTokKind::StringOrChar,
    });
}

#[derive(Debug, Clone)]
struct CsParam {
    name: String,
    raw_ident: String,
}

#[derive(Debug, Clone)]
struct CsMethodInfo {
    type_full_name: String,
    type_simple_name: String,
    method_name: String,
    is_public: bool,
    async_span: Option<(usize, usize)>,
    return_type: String,
    params: Vec<CsParam>,
    body_span: (usize, usize),
}

#[derive(Debug, Clone)]
struct CsTypeInfo {
    full_name: String,
}

#[derive(Debug, Clone, Default)]
struct ParsedCsFile {
    types: Vec<CsTypeInfo>,
    methods: Vec<CsMethodInfo>,
    has_top_level_statements: bool,
    clock_aliases: BTreeMap<String, String>,
}

fn code_tokens(all: &[CsTok]) -> Vec<&CsTok> {
    all.iter()
        .filter(|t| !matches!(t.kind, CsTokKind::CommentOrTrivia | CsTokKind::Preprocessor))
        .collect()
}

fn skip_balanced(toks: &[&CsTok], src: &str, start: usize, open: &str, close: &str) -> usize {
    let mut depth = 0usize;
    let mut i = start;
    while i < toks.len() {
        let t = toks[i].text(src);
        if t == open {
            depth += 1;
        } else if t == close {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return i + 1;
            }
        }
        i += 1;
    }
    toks.len()
}

fn skip_angle_brackets(toks: &[&CsTok], src: &str, start: usize) -> usize {
    let mut depth = 0usize;
    let mut i = start;
    while i < toks.len() {
        let t = toks[i].text(src);
        if t == "<" {
            depth += 1;
        } else if t == ">" {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return i + 1;
            }
        } else if t == ">>" {
            depth = depth.saturating_sub(2);
            if depth == 0 {
                return i + 1;
            }
        }
        i += 1;
    }
    toks.len()
}

fn parse_csharp_file(src: &str) -> ParsedCsFile {
    let raw_toks = tokenize_csharp(src);
    let toks = code_tokens(&raw_toks);
    let mut info = ParsedCsFile::default();

    #[derive(Debug, Clone)]
    enum Scope {
        Namespace(String),
        Type { simple: String, full: String },
        OtherBlock,
    }

    let mut scopes: Vec<Scope> = Vec::new();
    let mut file_namespace: Option<String> = None;
    let mut i = 0usize;

    let current_namespace = |file_ns: &Option<String>, scopes: &[Scope]| -> String {
        let mut parts = Vec::new();
        if let Some(fns) = file_ns {
            parts.push(fns.as_str());
        }
        for s in scopes {
            if let Scope::Namespace(ns) = s {
                parts.push(ns.as_str());
            }
        }
        parts.join(".")
    };

    let current_type = |scopes: &[Scope]| -> Option<(String, String)> {
        scopes.iter().rev().find_map(|s| match s {
            Scope::Type { simple, full } => Some((simple.clone(), full.clone())),
            _ => None,
        })
    };

    let in_type_body =
        |scopes: &[Scope]| -> bool { matches!(scopes.last(), Some(Scope::Type { .. })) };

    let at_top_level =
        |scopes: &[Scope]| -> bool { scopes.iter().all(|s| matches!(s, Scope::Namespace(_))) };

    while i < toks.len() {
        let t = toks[i].text(src);

        if t == "}" {
            scopes.pop();
            i += 1;
            continue;
        }
        if t == ";" {
            i += 1;
            continue;
        }
        if t == "[" {
            i = skip_balanced(&toks, src, i, "[", "]");
            continue;
        }
        if t == "using"
            || (t == "global" && toks.get(i + 1).is_some_and(|n| n.text(src) == "using"))
        {
            let mut j = if t == "global" { i + 2 } else { i + 1 };
            let start_u = j;
            while j < toks.len() && toks[j].text(src) != ";" {
                j += 1;
            }
            if j > start_u + 2 && toks[start_u + 1].text(src) == "=" {
                let alias = toks[start_u].text(src).to_owned();
                let target: String = toks[start_u + 2..j].iter().map(|tk| tk.text(src)).collect();
                let norm_target = target.trim_start_matches("global::");
                if matches!(
                    norm_target,
                    "System.DateTime"
                        | "System.DateTimeOffset"
                        | "System.TimeProvider"
                        | "DateTime"
                        | "DateTimeOffset"
                        | "TimeProvider"
                ) {
                    let canonical = match norm_target {
                        "DateTime" | "System.DateTime" => "System.DateTime",
                        "DateTimeOffset" | "System.DateTimeOffset" => "System.DateTimeOffset",
                        _ => "System.TimeProvider",
                    };
                    info.clock_aliases.insert(alias, canonical.to_owned());
                }
            }
            i = (j + 1).min(toks.len());
            continue;
        }
        if t == "namespace" {
            let mut j = i + 1;
            let mut ns = String::new();
            while j < toks.len() && toks[j].text(src) != ";" && toks[j].text(src) != "{" {
                ns.push_str(toks[j].text(src));
                j += 1;
            }
            if j < toks.len() && toks[j].text(src) == ";" {
                file_namespace = Some(ns);
                i = j + 1;
            } else if j < toks.len() && toks[j].text(src) == "{" {
                scopes.push(Scope::Namespace(ns));
                i = j + 1;
            } else {
                i = j;
            }
            continue;
        }

        let stmt_start = i;
        let mut mods: Vec<(usize, &str)> = Vec::new();
        while i < toks.len() {
            let w = toks[i].text(src);
            if matches!(
                w,
                "public"
                    | "private"
                    | "protected"
                    | "internal"
                    | "static"
                    | "sealed"
                    | "abstract"
                    | "partial"
                    | "readonly"
                    | "ref"
                    | "unsafe"
                    | "new"
                    | "virtual"
                    | "override"
                    | "extern"
                    | "async"
                    | "file"
                    | "required"
                    | "volatile"
                    | "const"
            ) {
                mods.push((i, w));
                i += 1;
            } else if w == "[" {
                i = skip_balanced(&toks, src, i, "[", "]");
            } else {
                break;
            }
        }
        if i >= toks.len() {
            break;
        }

        let kw = toks[i].text(src);
        if matches!(kw, "class" | "struct" | "record" | "interface" | "enum") {
            let is_record = kw == "record";
            i += 1;
            if is_record && i < toks.len() && matches!(toks[i].text(src), "class" | "struct") {
                i += 1;
            }
            if i >= toks.len() {
                break;
            }
            let simple = toks[i].text(src).trim_start_matches('@').to_owned();
            i += 1;
            if i < toks.len() && toks[i].text(src) == "<" {
                i = skip_angle_brackets(&toks, src, i);
            }
            if i < toks.len() && toks[i].text(src) == "(" {
                i = skip_balanced(&toks, src, i, "(", ")");
            }
            while i < toks.len() && toks[i].text(src) != "{" && toks[i].text(src) != ";" {
                i += 1;
            }

            let full = if let Some((_, parent_full)) = current_type(&scopes) {
                format!("{parent_full}+{simple}")
            } else {
                let ns = current_namespace(&file_namespace, &scopes);
                if ns.is_empty() {
                    simple.clone()
                } else {
                    format!("{ns}.{simple}")
                }
            };
            if !matches!(kw, "interface" | "enum") {
                info.types.push(CsTypeInfo {
                    full_name: full.clone(),
                });
            }
            if i < toks.len() && toks[i].text(src) == "{" {
                if matches!(kw, "interface" | "enum") {
                    i = skip_balanced(&toks, src, i, "{", "}");
                } else {
                    scopes.push(Scope::Type { simple, full });
                    i += 1;
                }
            } else if i < toks.len() && toks[i].text(src) == ";" {
                i += 1;
            }
            continue;
        }

        if in_type_body(&scopes) {
            let Some((type_simple, type_full)) = current_type(&scopes) else {
                i += 1;
                continue;
            };
            if matches!(kw, "delegate" | "event" | "implicit" | "explicit") || kw == "~" {
                i = advance_past_member(&toks, src, i);
                continue;
            }
            let ret_start_idx = i;
            let mut paren_idx: Option<usize> = None;
            let mut scan = i;
            while scan < toks.len() {
                let st = toks[scan].text(src);
                if st == "(" {
                    let after_paren = skip_balanced(&toks, src, scan, "(", ")");
                    if after_paren < toks.len()
                        && toks[after_paren].kind == CsTokKind::Ident
                        && toks
                            .get(after_paren + 1)
                            .is_some_and(|nt| nt.text(src) == "(" || nt.text(src) == "<")
                    {
                        scan = after_paren;
                        continue;
                    }
                    paren_idx = Some(scan);
                    break;
                }
                if st == "<" {
                    scan = skip_angle_brackets(&toks, src, scan);
                    continue;
                }
                if matches!(st, ";" | "{" | "}" | "=>" | "=") {
                    break;
                }
                scan += 1;
            }

            if let Some(p_idx) = paren_idx {
                let mut name_idx = p_idx.saturating_sub(1);
                if name_idx > ret_start_idx && toks[name_idx].text(src) == ">" {
                    let mut d = 1usize;
                    while name_idx > ret_start_idx && d > 0 {
                        name_idx -= 1;
                        let tk = toks[name_idx].text(src);
                        if tk == ">" {
                            d += 1;
                        } else if tk == "<" {
                            d -= 1;
                        }
                    }
                    if name_idx > ret_start_idx {
                        name_idx -= 1;
                    }
                }
                let is_constructor =
                    name_idx == ret_start_idx && toks[name_idx].text(src) == type_simple;
                if !is_constructor
                    && name_idx > ret_start_idx
                    && toks[name_idx].kind == CsTokKind::Ident
                {
                    let method_name = toks[name_idx].text(src).trim_start_matches('@').to_owned();
                    let ret_start_byte = toks[ret_start_idx].start;
                    let ret_end_byte = toks[name_idx - 1].end;
                    let return_type = src[ret_start_byte..ret_end_byte].trim().to_owned();
                    let after_params = skip_balanced(&toks, src, p_idx, "(", ")");
                    let params =
                        parse_cs_params(src, &toks[p_idx + 1..after_params.saturating_sub(1)]);

                    let mut body_idx = after_params;
                    while body_idx < toks.len()
                        && !matches!(toks[body_idx].text(src), "{" | "=>" | ";" | "}")
                    {
                        body_idx += 1;
                    }
                    let is_public = mods.iter().any(|(_, m)| *m == "public");
                    let async_span = mods
                        .iter()
                        .find(|(_, m)| *m == "async")
                        .map(|(idx, _)| (toks[*idx].start, toks[*idx].end));

                    if body_idx < toks.len() && toks[body_idx].text(src) == "{" {
                        let body_start = toks[body_idx].start;
                        let after_body = skip_balanced(&toks, src, body_idx, "{", "}");
                        let body_end = toks[after_body - 1].end;
                        info.methods.push(CsMethodInfo {
                            type_full_name: type_full,
                            type_simple_name: type_simple,
                            method_name,
                            is_public,
                            async_span,
                            return_type,
                            params,
                            body_span: (body_start, body_end),
                        });
                        i = after_body;
                        continue;
                    } else if body_idx < toks.len() && toks[body_idx].text(src) == "=>" {
                        let body_start = toks[body_idx].start;
                        let after_expr = advance_past_expr_body(&toks, src, body_idx + 1);
                        let body_end = toks[after_expr - 1].end;
                        info.methods.push(CsMethodInfo {
                            type_full_name: type_full,
                            type_simple_name: type_simple,
                            method_name,
                            is_public,
                            async_span,
                            return_type,
                            params,
                            body_span: (body_start, body_end),
                        });
                        i = after_expr;
                        continue;
                    }
                }
            }
            i = advance_past_member(&toks, src, i);
            continue;
        }

        if at_top_level(&scopes) && stmt_start == i && mods.is_empty() {
            info.has_top_level_statements = true;
        }
        if t == "{" {
            scopes.push(Scope::OtherBlock);
            i += 1;
        } else {
            i = advance_past_member(&toks, src, i);
        }
    }

    info
}

fn advance_past_expr_body(toks: &[&CsTok], src: &str, mut i: usize) -> usize {
    let mut paren = 0usize;
    let mut brace = 0usize;
    let mut bracket = 0usize;
    while i < toks.len() {
        let t = toks[i].text(src);
        match t {
            "(" => paren += 1,
            ")" => paren = paren.saturating_sub(1),
            "{" => brace += 1,
            "}" => {
                if brace == 0 {
                    return i;
                }
                brace -= 1;
            }
            "[" => bracket += 1,
            "]" => bracket = bracket.saturating_sub(1),
            ";" if paren == 0 && brace == 0 && bracket == 0 => return i + 1,
            _ => {}
        }
        i += 1;
    }
    toks.len()
}

fn advance_past_member(toks: &[&CsTok], src: &str, mut i: usize) -> usize {
    let mut paren = 0usize;
    let mut bracket = 0usize;
    while i < toks.len() {
        let t = toks[i].text(src);
        match t {
            "(" => paren += 1,
            ")" => paren = paren.saturating_sub(1),
            "[" => bracket += 1,
            "]" => bracket = bracket.saturating_sub(1),
            "{" if paren == 0 && bracket == 0 => {
                let after = skip_balanced(toks, src, i, "{", "}");
                if after < toks.len() && toks[after].text(src) == "=" {
                    return advance_past_expr_body(toks, src, after + 1);
                }
                return after;
            }
            ";" if paren == 0 && bracket == 0 => return i + 1,
            "}" if paren == 0 && bracket == 0 => return i,
            _ => {}
        }
        i += 1;
    }
    toks.len()
}

fn parse_cs_params(src: &str, toks: &[&CsTok]) -> Vec<CsParam> {
    if toks.is_empty() {
        return Vec::new();
    }
    let mut segments: Vec<&[&CsTok]> = Vec::new();
    let mut seg_start = 0usize;
    let mut angle = 0usize;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    for (idx, tk) in toks.iter().enumerate() {
        match tk.text(src) {
            "<" => angle += 1,
            ">" => angle = angle.saturating_sub(1),
            ">>" => angle = angle.saturating_sub(2),
            "(" => paren += 1,
            ")" => paren = paren.saturating_sub(1),
            "[" => bracket += 1,
            "]" => bracket = bracket.saturating_sub(1),
            "," if angle == 0 && paren == 0 && bracket == 0 => {
                segments.push(&toks[seg_start..idx]);
                seg_start = idx + 1;
            }
            _ => {}
        }
    }
    if seg_start < toks.len() {
        segments.push(&toks[seg_start..]);
    }

    let mut params = Vec::new();
    for seg in segments {
        let mut s = 0usize;
        while s < seg.len() && seg[s].text(src) == "[" {
            s = skip_balanced(seg, src, s, "[", "]");
        }
        while s < seg.len()
            && matches!(
                seg[s].text(src),
                "this" | "ref" | "out" | "in" | "params" | "scoped"
            )
        {
            s += 1;
        }
        let mut e = s;
        let mut a = 0usize;
        let mut p = 0usize;
        while e < seg.len() {
            match seg[e].text(src) {
                "<" => a += 1,
                ">" => a = a.saturating_sub(1),
                "(" => p += 1,
                ")" => p = p.saturating_sub(1),
                "=" if a == 0 && p == 0 => break,
                _ => {}
            }
            e += 1;
        }
        if e >= s + 2 {
            let name_tok = seg[e - 1];
            let raw_ident = name_tok.text(src).to_owned();
            let name = raw_ident.trim_start_matches('@').to_owned();
            params.push(CsParam { name, raw_ident });
        }
    }
    params
}

fn canonical_method_key(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        if ch != '_' {
            out.push(ch.to_ascii_lowercase());
        }
    }
    out
}

fn method_matches_op(method: &CsMethodInfo, op: &str) -> bool {
    let (type_filter, raw_op) = if let Some((t, m)) = op.split_once('#') {
        (Some(t), m)
    } else if let Some((t, m)) = op.rsplit_once('.') {
        (Some(t), m)
    } else {
        (None, op)
    };
    if let Some(tf) = type_filter {
        let tf_norm = tf.trim();
        if !method.type_simple_name.eq_ignore_ascii_case(tf_norm)
            && !method.type_full_name.eq_ignore_ascii_case(tf_norm)
        {
            return false;
        }
    }
    if method.method_name == raw_op {
        return true;
    }
    let m_key = canonical_method_key(&method.method_name);
    let op_key = canonical_method_key(raw_op);
    m_key == op_key || m_key == format!("{op_key}async")
}

#[derive(Debug, Clone)]
enum CsReturnKind {
    Void,
    Sync(String),
    Task,
    TaskOf(String),
    ValueTask,
    ValueTaskOf(String),
}

fn classify_cs_return_type(raw_ret: &str) -> CsReturnKind {
    let ret = raw_ret.trim();
    if ret == "void" {
        return CsReturnKind::Void;
    }
    let stripped = ret
        .strip_prefix("global::")
        .unwrap_or(ret)
        .strip_prefix("System.Threading.Tasks.")
        .unwrap_or(ret);
    if stripped == "Task" {
        return CsReturnKind::Task;
    }
    if stripped == "ValueTask" {
        return CsReturnKind::ValueTask;
    }
    if let Some(inner) = stripped
        .strip_prefix("Task<")
        .and_then(|s| s.strip_suffix('>'))
    {
        return CsReturnKind::TaskOf(inner.trim().to_owned());
    }
    if let Some(inner) = stripped
        .strip_prefix("ValueTask<")
        .and_then(|s| s.strip_suffix('>'))
    {
        return CsReturnKind::ValueTaskOf(inner.trim().to_owned());
    }
    CsReturnKind::Sync(ret.to_owned())
}

fn csharp_string_literal(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\0"),
            c if (c as u32) < 0x20 => {
                use std::fmt::Write as _;
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn is_sql_execute_op(op_name: &str, params: &[CsParam]) -> bool {
    let key = canonical_method_key(op_name);
    if matches!(
        key.as_str(),
        "execute" | "sqlexecute" | "executestatement" | "executenamed"
    ) {
        return true;
    }
    if let Some(first) = params.first() {
        let pk = canonical_method_key(&first.name);
        if matches!(pk.as_str(), "statement" | "stmt" | "statementname") {
            return true;
        }
    }
    false
}

fn build_swapped_method_body(
    swap: &Substitution,
    op_name: &str,
    declared_params: &[String],
    method: &CsMethodInfo,
) -> String {
    let ret_kind = classify_cs_return_type(&method.return_type);
    if swap.kind == "prompt" {
        let prompt_path = swap.prompt.as_deref().unwrap_or("");
        let mut dict_entries = Vec::new();
        for (idx, p) in method.params.iter().enumerate() {
            let wire_key = declared_params
                .get(idx)
                .map(String::as_str)
                .unwrap_or(p.name.as_str());
            dict_entries.push(format!(
                "[{}] = {}",
                csharp_string_literal(wire_key),
                p.raw_ident
            ));
        }
        let dict_expr = format!(
            "new global::System.Collections.Generic.Dictionary<string, object?> {{ {} }}",
            dict_entries.join(", ")
        );
        let p_lit = csharp_string_literal(prompt_path);
        let o_lit = csharp_string_literal(op_name);
        match ret_kind {
            CsReturnKind::Void => format!(
                "{{ global::PddDoor.PddDoorRuntime.InvokePromptVoid({p_lit}, {o_lit}, {dict_expr}); }}"
            ),
            CsReturnKind::Sync(ty) => format!(
                "{{ return global::PddDoor.PddDoorRuntime.InvokePrompt<{ty}>({p_lit}, {o_lit}, {dict_expr}); }}"
            ),
            CsReturnKind::Task => format!(
                "{{ return global::PddDoor.PddDoorRuntime.InvokePromptTask({p_lit}, {o_lit}, {dict_expr}); }}"
            ),
            CsReturnKind::TaskOf(ty) => format!(
                "{{ return global::PddDoor.PddDoorRuntime.InvokePromptTask<{ty}>({p_lit}, {o_lit}, {dict_expr}); }}"
            ),
            CsReturnKind::ValueTask => format!(
                "{{ return new global::System.Threading.Tasks.ValueTask(global::PddDoor.PddDoorRuntime.InvokePromptTask({p_lit}, {o_lit}, {dict_expr})); }}"
            ),
            CsReturnKind::ValueTaskOf(ty) => format!(
                "{{ return new global::System.Threading.Tasks.ValueTask<{ty}>(global::PddDoor.PddDoorRuntime.InvokePromptTask<{ty}>({p_lit}, {o_lit}, {dict_expr})); }}"
            ),
        }
    } else {
        let resource = swap.resource.as_deref().unwrap_or("default");
        let is_exec = is_sql_execute_op(op_name, &method.params);
        let r_lit = csharp_string_literal(resource);
        let sql_expr = method
            .params
            .first()
            .map(|p| {
                format!(
                    "global::System.Convert.ToString({}) ?? string.Empty",
                    p.raw_ident
                )
            })
            .unwrap_or_else(|| "string.Empty".to_owned());
        let params_expr = method
            .params
            .get(1)
            .map(|p| format!("(object?){}", p.raw_ident))
            .unwrap_or_else(|| "global::System.Array.Empty<object?>()".to_owned());
        let exec_bool = if is_exec { "true" } else { "false" };
        match ret_kind {
            CsReturnKind::Void => format!(
                "{{ global::PddDoor.PddDoorRuntime.InvokeSqlVoid({r_lit}, {exec_bool}, {sql_expr}, {params_expr}); }}"
            ),
            CsReturnKind::Sync(ty) => format!(
                "{{ return global::PddDoor.PddDoorRuntime.InvokeSql<{ty}>({r_lit}, {exec_bool}, {sql_expr}, {params_expr}); }}"
            ),
            CsReturnKind::Task => format!(
                "{{ return global::PddDoor.PddDoorRuntime.InvokeSqlTask({r_lit}, {exec_bool}, {sql_expr}, {params_expr}); }}"
            ),
            CsReturnKind::TaskOf(ty) => format!(
                "{{ return global::PddDoor.PddDoorRuntime.InvokeSqlTask<{ty}>({r_lit}, {exec_bool}, {sql_expr}, {params_expr}); }}"
            ),
            CsReturnKind::ValueTask => format!(
                "{{ return new global::System.Threading.Tasks.ValueTask(global::PddDoor.PddDoorRuntime.InvokeSqlTask({r_lit}, {exec_bool}, {sql_expr}, {params_expr})); }}"
            ),
            CsReturnKind::ValueTaskOf(ty) => format!(
                "{{ return new global::System.Threading.Tasks.ValueTask<{ty}>(global::PddDoor.PddDoorRuntime.InvokeSqlTask<{ty}>({r_lit}, {exec_bool}, {sql_expr}, {params_expr})); }}"
            ),
        }
    }
}

fn rewrite_csharp_swaps(
    src: &str,
    parsed: &ParsedCsFile,
    swaps_for_file: &[(&DoorModule, &Substitution)],
) -> String {
    if swaps_for_file.is_empty() {
        return src.to_owned();
    }
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    for method in &parsed.methods {
        if matches!(
            method.method_name.as_str(),
            "ToString" | "Equals" | "GetHashCode" | "GetType"
        ) {
            continue;
        }
        let mut matched: Option<(&Substitution, String, Vec<String>)> = None;
        for (module, swap) in swaps_for_file {
            if module.operations.is_empty() {
                if method.is_public {
                    matched = Some((swap, method.method_name.clone(), Vec::new()));
                    break;
                }
            } else {
                for (op_name, declared_params) in &module.operations {
                    if method_matches_op(method, op_name) {
                        matched = Some((swap, op_name.clone(), declared_params.clone()));
                        break;
                    }
                }
                if matched.is_some() {
                    break;
                }
            }
        }
        if let Some((swap, op_name, declared_params)) = matched {
            if let Some((a_start, a_end)) = method.async_span {
                edits.push((a_start, a_end, String::new()));
            }
            let replacement = build_swapped_method_body(swap, &op_name, &declared_params, method);
            edits.push((method.body_span.0, method.body_span.1, replacement));
        }
    }
    apply_byte_edits(src, edits)
}

fn is_using_directive_at(toks: &[&CsTok], src: &str, idx: usize) -> bool {
    let Some(next) = toks.get(idx + 1).map(|tk| tk.text(src)) else {
        return false;
    };
    if next == "(" || next == "var" {
        return false;
    }
    if next == "static" {
        return true;
    }
    let mut j = idx + 1;
    while j < toks.len() && toks[j].text(src) != ";" && toks[j].text(src) != "{" {
        let tk = toks[j].text(src);
        if tk == "(" || tk == "new" || tk == "await" {
            return false;
        }
        if tk == "=" {
            return j == idx + 2;
        }
        j += 1;
    }
    toks[idx + 1..j]
        .iter()
        .all(|tk| tk.kind == CsTokKind::Ident || matches!(tk.text(src), "." | "::"))
}

fn rewrite_csharp_clock_calls(src: &str, aliases: &BTreeMap<String, String>) -> String {
    let raw_toks = tokenize_csharp(src);
    let toks = code_tokens(&raw_toks);
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    let mut i = 0usize;

    while i < toks.len() {
        let t = toks[i].text(src);
        if t == "namespace" {
            while i < toks.len() && toks[i].text(src) != ";" && toks[i].text(src) != "{" {
                i += 1;
            }
            i += 1;
            continue;
        }
        if t == "using" && is_using_directive_at(&toks, src, i) {
            while i < toks.len() && toks[i].text(src) != ";" {
                i += 1;
            }
            i += 1;
            continue;
        }
        if t == "nameof" && toks.get(i + 1).is_some_and(|n| n.text(src) == "(") {
            i = skip_balanced(&toks, src, i + 1, "(", ")");
            continue;
        }

        let prev_is_member_op = i > 0 && matches!(toks[i - 1].text(src), "." | "::" | "?.");
        if prev_is_member_op {
            i += 1;
            continue;
        }

        let start_idx = i;
        let mut cur = i;
        let mut has_global_prefix = false;
        let mut has_system_prefix = false;
        if cur + 2 < toks.len()
            && toks[cur].text(src) == "global"
            && toks[cur + 1].text(src) == "::"
        {
            has_global_prefix = true;
            cur += 2;
        }
        if cur + 2 < toks.len() && toks[cur].text(src) == "System" && toks[cur + 1].text(src) == "."
        {
            has_system_prefix = true;
            cur += 2;
        }
        if cur + 2 < toks.len() && toks[cur + 1].text(src) == "." {
            let type_tok = toks[cur].text(src);
            let member_tok = toks[cur + 2].text(src);
            let next_after = toks.get(cur + 3).map(|tk| tk.text(src));
            if matches!(next_after, Some("(" | "=")) {
                i += 1;
                continue;
            }
            let resolved_type = if !has_system_prefix && !has_global_prefix {
                aliases
                    .get(type_tok)
                    .map(String::as_str)
                    .unwrap_or(type_tok)
            } else {
                type_tok
            };
            let replacement = match (resolved_type, member_tok) {
                ("DateTime" | "System.DateTime", "UtcNow") => {
                    Some("global::PddDoor.PddDoorClock.DateTimeUtcNow")
                }
                ("DateTime" | "System.DateTime", "Now") => {
                    Some("global::PddDoor.PddDoorClock.DateTimeNow")
                }
                ("DateTime" | "System.DateTime", "Today") => {
                    Some("global::PddDoor.PddDoorClock.Today")
                }
                ("DateTimeOffset" | "System.DateTimeOffset", "UtcNow") => {
                    Some("global::PddDoor.PddDoorClock.UtcNow")
                }
                ("DateTimeOffset" | "System.DateTimeOffset", "Now") => {
                    Some("global::PddDoor.PddDoorClock.Now")
                }
                ("TimeProvider" | "System.TimeProvider", "System") => {
                    Some("global::PddDoor.PddDoorClock.Provider")
                }
                _ => None,
            };
            if let Some(rep) = replacement {
                if has_global_prefix && !has_system_prefix {
                    i += 1;
                    continue;
                }
                edits.push((toks[start_idx].start, toks[cur + 2].end, rep.to_owned()));
                i = cur + 3;
                continue;
            }
        }
        i += 1;
    }

    apply_byte_edits(src, edits)
}

fn apply_byte_edits(src: &str, mut edits: Vec<(usize, usize, String)>) -> String {
    if edits.is_empty() {
        return src.to_owned();
    }
    edits.sort_by_key(|(s, e, _)| (*s, *e));
    let mut out = String::with_capacity(src.len() + 256);
    let mut cursor = 0usize;
    for (s, e, rep) in edits {
        if s < cursor || e < s || e > src.len() {
            continue;
        }
        out.push_str(&src[cursor..s]);
        out.push_str(&rep);
        cursor = e;
    }
    out.push_str(&src[cursor..]);
    out
}

fn neutralize_prompt_ownership_headers(src: &str) -> String {
    let mut out = String::with_capacity(src.len() + 16);
    for (idx, chunk) in src.split_inclusive('\n').enumerate() {
        if idx < 64 {
            let trimmed = chunk.trim_start();
            if let Some(rest) = trimmed.strip_prefix("// Prompt:") {
                let indent_len = chunk.len() - trimmed.len();
                out.push_str(&chunk[..indent_len]);
                out.push_str("// PddDoorSource:");
                out.push_str(rest);
                continue;
            }
            if let Some(rest) = trimmed.strip_prefix("//Prompt:") {
                let indent_len = chunk.len() - trimmed.len();
                out.push_str(&chunk[..indent_len]);
                out.push_str("// PddDoorSource:");
                out.push_str(rest);
                continue;
            }
        }
        out.push_str(chunk);
    }
    out
}

fn prepare_csharp_door_locked(
    canon_project: &Path,
    setup: &DoorSetup,
    canon_out: &Path,
) -> io::Result<CSharpDoorPrepared> {
    validate_setup(setup, None)?;
    let msbuild_cfg_hashes = snapshot_msbuild_config_hashes(canon_project)?;
    let main_csproj_rel = select_main_csproj(canon_project, setup)?;
    let (projects, file_bytes) = load_cs_project_graph(canon_project, &main_csproj_rel, setup)?;
    let main_proj = projects
        .get(&main_csproj_rel)
        .ok_or_else(|| error("csharp-door-unsupported-project"))?;
    let target_framework = choose_harness_tfm(main_proj.parsed.target_framework.as_deref());
    let fingerprint = csharp_build_setup_fingerprint(setup);

    let mut file_swaps: BTreeMap<String, Vec<(&DoorModule, &Substitution)>> = BTreeMap::new();
    for module in setup.modules.values() {
        if let Some(swap) = &module.swap {
            file_swaps
                .entry(normalize_rel(&module.file))
                .or_default()
                .push((module, swap));
        }
    }

    let legacy_sub_modules: Vec<(String, DoorModule)> = setup
        .substitutions
        .iter()
        .map(|(key, sub)| {
            let norm = normalize_rel(key);
            (
                norm.clone(),
                DoorModule {
                    file: norm,
                    operations: BTreeMap::new(),
                    swap: Some(sub.clone()),
                    errors: BTreeMap::new(),
                },
            )
        })
        .collect();

    let mut referenced_files: BTreeSet<String> = BTreeSet::new();
    if let Some(f) = &setup.file {
        referenced_files.insert(normalize_rel(f));
    }
    for m in setup.modules.values() {
        referenced_files.insert(normalize_rel(&m.file));
    }

    let has_project_refs = projects.len() > 1;
    let mut rewritten_files: Vec<String> = Vec::new();
    let mut synced_files: BTreeSet<String> = BTreeSet::new();
    let mut project_files_changed = false;
    let mut file_types_map: BTreeMap<String, Vec<String>> = BTreeMap::new();

    if has_project_refs {
        let clock_csproj_rel = "PddDoorClock/PddDoorClock.csproj";
        let clock_csproj_xml = format!(
            r#"<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <OutputType>Library</OutputType>
    <TargetFramework>{tfm}</TargetFramework>
    <Nullable>enable</Nullable>
    <ImplicitUsings>disable</ImplicitUsings>
    <TreatWarningsAsErrors>false</TreatWarningsAsErrors>
    <ImportDirectoryBuildProps>false</ImportDirectoryBuildProps>
    <ImportDirectoryBuildTargets>false</ImportDirectoryBuildTargets>
    <ImportDirectoryPackagesProps>false</ImportDirectoryPackagesProps>
    <EnableDefaultCompileItems>false</EnableDefaultCompileItems>
  </PropertyGroup>
  <ItemGroup>
    <Compile Include="PddDoorClock.cs" />
  </ItemGroup>
</Project>
"#,
            tfm = xml_escape(&target_framework),
        );
        if write_if_changed(
            &canon_out.join(clock_csproj_rel),
            clock_csproj_xml.as_bytes(),
        )? {
            rewritten_files.push(clock_csproj_rel.to_owned());
            project_files_changed = true;
        }
        synced_files.insert(clock_csproj_rel.to_owned());

        let clock_cs_rel = "PddDoorClock/PddDoorClock.cs";
        if write_if_changed(
            &canon_out.join(clock_cs_rel),
            CSHARP_DOOR_CLOCK_SOURCE.as_bytes(),
        )? {
            rewritten_files.push(clock_cs_rel.to_owned());
        }
        synced_files.insert(clock_cs_rel.to_owned());
    }

    let mut project_copied_cs: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (proj_rel, proj) in &projects {
        let mut compiled_rels = Vec::new();
        for cs_rel in &proj.cs_files {
            let raw_bytes = file_bytes
                .get(cs_rel)
                .ok_or_else(|| error("door-hash-mismatch"))?;
            let raw_src = String::from_utf8(raw_bytes.clone())
                .map_err(|_| error("csharp-door-unsupported-project"))?;
            let src = raw_src.strip_prefix('\u{FEFF}').unwrap_or(&raw_src);
            let parsed = parse_csharp_file(src);

            if parsed.has_top_level_statements && !referenced_files.contains(cs_rel) {
                continue;
            }

            let declared_types: Vec<String> =
                parsed.types.iter().map(|t| t.full_name.clone()).collect();
            if !declared_types.is_empty() {
                file_types_map.insert(cs_rel.clone(), declared_types);
            }

            let mut swaps_here: Vec<(&DoorModule, &Substitution)> =
                file_swaps.get(cs_rel).cloned().unwrap_or_default();
            if swaps_here.is_empty() {
                let stem = Path::new(cs_rel)
                    .file_stem()
                    .and_then(|s| s.to_str())
                    .unwrap_or("");
                for (sub_key, sub_mod) in &legacy_sub_modules {
                    if sub_key.eq_ignore_ascii_case(cs_rel) || sub_key.eq_ignore_ascii_case(stem) {
                        if let Some(s) = &sub_mod.swap {
                            swaps_here.push((sub_mod, s));
                        }
                    }
                }
            }

            let after_swaps = rewrite_csharp_swaps(src, &parsed, &swaps_here);
            let after_clock = rewrite_csharp_clock_calls(&after_swaps, &parsed.clock_aliases);
            let final_cs = neutralize_prompt_ownership_headers(&after_clock);

            let out_rel = format!("src/{cs_rel}");
            if write_if_changed(&canon_out.join(&out_rel), final_cs.as_bytes())? {
                rewritten_files.push(out_rel.clone());
            }
            synced_files.insert(out_rel.clone());
            compiled_rels.push(out_rel);
        }
        project_copied_cs.insert(proj_rel.clone(), compiled_rels);
    }

    let mut ref_csproj_out_rels: BTreeMap<String, String> = BTreeMap::new();
    let mut ref_idx = 0usize;
    for proj_rel in projects.keys() {
        if proj_rel == &main_csproj_rel {
            continue;
        }
        let stem = Path::new(proj_rel)
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("RefLib");
        let ref_out_rel = format!("refs/r{ref_idx}/{stem}.csproj");
        ref_idx += 1;
        ref_csproj_out_rels.insert(proj_rel.clone(), ref_out_rel);
    }
    for (proj_rel, proj) in &projects {
        if proj_rel == &main_csproj_rel {
            continue;
        }
        let ref_out_rel = &ref_csproj_out_rels[proj_rel];
        let mut compile_items = String::new();
        for cs_out_rel in &project_copied_cs[proj_rel] {
            compile_items.push_str(&format!(
                "    <Compile Include=\"../../{}\" />\n",
                xml_escape(cs_out_rel)
            ));
        }
        let mut proj_refs_xml = String::from(
            "    <ProjectReference Include=\"../../PddDoorClock/PddDoorClock.csproj\" />\n",
        );
        for sub_ref in &proj.project_ref_rels {
            if let Some(sub_out) = ref_csproj_out_rels.get(sub_ref) {
                proj_refs_xml.push_str(&format!(
                    "    <ProjectReference Include=\"../../{}\" />\n",
                    xml_escape(sub_out)
                ));
            }
        }
        let ref_xml = render_csproj_xml(
            &proj.parsed,
            &target_framework,
            None,
            None,
            &compile_items,
            &proj_refs_xml,
        );
        if write_if_changed(&canon_out.join(ref_out_rel), ref_xml.as_bytes())? {
            rewritten_files.push(ref_out_rel.clone());
            project_files_changed = true;
        }
        synced_files.insert(ref_out_rel.clone());
    }

    if !has_project_refs {
        let clock_rel = "PddDoorClock.g.cs";
        if write_if_changed(
            &canon_out.join(clock_rel),
            CSHARP_DOOR_CLOCK_SOURCE.as_bytes(),
        )? {
            rewritten_files.push(clock_rel.to_owned());
        }
        synced_files.insert(clock_rel.to_owned());
    }

    let harness_rel = "PddDoorHarness.g.cs";
    let harness_src = render_csharp_harness(canon_project, &fingerprint, &file_types_map);
    if write_if_changed(&canon_out.join(harness_rel), harness_src.as_bytes())? {
        rewritten_files.push(harness_rel.to_owned());
    }
    synced_files.insert(harness_rel.to_owned());

    let nuget_cfg_rel = "pdd-door-offline.nuget.config";
    let nuget_cfg = r#"<?xml version="1.0" encoding="utf-8"?>
<configuration>
  <packageSources>
    <clear />
  </packageSources>
</configuration>
"#;
    if write_if_changed(&canon_out.join(nuget_cfg_rel), nuget_cfg.as_bytes())? {
        rewritten_files.push(nuget_cfg_rel.to_owned());
        project_files_changed = true;
    }
    synced_files.insert(nuget_cfg_rel.to_owned());

    let mut main_compile_items = String::new();
    for cs_out_rel in &project_copied_cs[&main_csproj_rel] {
        main_compile_items.push_str(&format!(
            "    <Compile Include=\"{}\" />\n",
            xml_escape(cs_out_rel)
        ));
    }
    if !has_project_refs {
        main_compile_items.push_str("    <Compile Include=\"PddDoorClock.g.cs\" />\n");
    }
    main_compile_items.push_str("    <Compile Include=\"PddDoorHarness.g.cs\" />\n");

    let mut main_proj_refs = String::new();
    if has_project_refs {
        main_proj_refs
            .push_str("    <ProjectReference Include=\"PddDoorClock/PddDoorClock.csproj\" />\n");
    }
    for sub_ref in &main_proj.project_ref_rels {
        if let Some(sub_out) = ref_csproj_out_rels.get(sub_ref) {
            main_proj_refs.push_str(&format!(
                "    <ProjectReference Include=\"{}\" />\n",
                xml_escape(sub_out)
            ));
        }
    }

    let main_csproj_out_rel = "PddDoor.csproj";
    let main_csproj_xml = render_csproj_xml(
        &main_proj.parsed,
        &target_framework,
        Some("pdd_door"),
        Some("PddDoor.PddDoorEntrypoint"),
        &main_compile_items,
        &main_proj_refs,
    );
    if write_if_changed(
        &canon_out.join(main_csproj_out_rel),
        main_csproj_xml.as_bytes(),
    )? {
        rewritten_files.push(main_csproj_out_rel.to_owned());
        project_files_changed = true;
    }
    synced_files.insert(main_csproj_out_rel.to_owned());
    synced_files.insert(MANAGED_MARKER_FILE.to_owned());

    prune_stale_managed_files(canon_out, &synced_files)?;

    let out_bin_dir = canon_out.join("out");
    let dll_path = out_bin_dir.join("pdd_door.dll");
    let binary_path = if cfg!(windows) {
        out_bin_dir.join("pdd_door.exe")
    } else {
        out_bin_dir.join("pdd_door")
    };

    Ok(CSharpDoorPrepared {
        out_dir: canon_out.to_path_buf(),
        dll_path,
        binary_path,
        csproj_path: canon_out.join(main_csproj_out_rel),
        target_framework,
        project_file_rel: main_csproj_rel,
        build_setup_fingerprint: fingerprint,
        rewritten_files,
        project_files_changed,
        project_msbuild_config_hashes: msbuild_cfg_hashes,
    })
}

fn render_csproj_xml(
    parsed: &ParsedCsproj,
    tfm: &str,
    assembly_name: Option<&str>,
    startup_object: Option<&str>,
    compile_items: &str,
    project_refs: &str,
) -> String {
    let mut props = String::new();
    if let Some(asm) = assembly_name {
        props.push_str("    <OutputType>Exe</OutputType>\n");
        props.push_str(&format!(
            "    <AssemblyName>{}</AssemblyName>\n",
            xml_escape(asm)
        ));
        props.push_str("    <RollForward>LatestMajor</RollForward>\n");
    } else {
        props.push_str("    <OutputType>Library</OutputType>\n");
    }
    if let Some(so) = startup_object {
        props.push_str(&format!(
            "    <StartupObject>{}</StartupObject>\n",
            xml_escape(so)
        ));
    }
    props.push_str(&format!(
        "    <TargetFramework>{}</TargetFramework>\n",
        xml_escape(tfm)
    ));
    if let Some(iu) = &parsed.implicit_usings {
        props.push_str(&format!(
            "    <ImplicitUsings>{}</ImplicitUsings>\n",
            xml_escape(iu)
        ));
    }
    if let Some(n) = &parsed.nullable {
        props.push_str(&format!("    <Nullable>{}</Nullable>\n", xml_escape(n)));
    }
    if let Some(lv) = &parsed.lang_version {
        props.push_str(&format!(
            "    <LangVersion>{}</LangVersion>\n",
            xml_escape(lv)
        ));
    }
    if let Some(au) = &parsed.allow_unsafe_blocks {
        props.push_str(&format!(
            "    <AllowUnsafeBlocks>{}</AllowUnsafeBlocks>\n",
            xml_escape(au)
        ));
    }
    if let Some(rn) = &parsed.root_namespace {
        props.push_str(&format!(
            "    <RootNamespace>{}</RootNamespace>\n",
            xml_escape(rn)
        ));
    }
    if let Some(dc) = &parsed.define_constants {
        props.push_str(&format!(
            "    <DefineConstants>{}</DefineConstants>\n",
            xml_escape(dc)
        ));
    }
    if let Some(nw) = &parsed.no_warn {
        props.push_str(&format!("    <NoWarn>{}</NoWarn>\n", xml_escape(nw)));
    }
    props.push_str("    <TreatWarningsAsErrors>false</TreatWarningsAsErrors>\n");
    props.push_str("    <ProduceReferenceAssembly>false</ProduceReferenceAssembly>\n");
    props.push_str("    <EnableDefaultCompileItems>false</EnableDefaultCompileItems>\n");
    props.push_str("    <ImportDirectoryBuildProps>false</ImportDirectoryBuildProps>\n");
    props.push_str("    <ImportDirectoryBuildTargets>false</ImportDirectoryBuildTargets>\n");
    props.push_str("    <ImportDirectoryPackagesProps>false</ImportDirectoryPackagesProps>\n");
    props.push_str("    <ImportProjectExtensionProps>false</ImportProjectExtensionProps>\n");
    props.push_str("    <ImportProjectExtensionTargets>false</ImportProjectExtensionTargets>\n");

    let mut extra_items = String::new();
    if !parsed.usings.is_empty() {
        extra_items.push_str("  <ItemGroup>\n");
        for u in &parsed.usings {
            extra_items.push_str("    <Using");
            if let Some(ref v) = u.include {
                extra_items.push_str(&format!(" Include=\"{}\"", xml_escape(v)));
            }
            if let Some(ref v) = u.alias {
                extra_items.push_str(&format!(" Alias=\"{}\"", xml_escape(v)));
            }
            if let Some(ref v) = u.is_static {
                extra_items.push_str(&format!(" Static=\"{}\"", xml_escape(v)));
            }
            if let Some(ref v) = u.remove {
                extra_items.push_str(&format!(" Remove=\"{}\"", xml_escape(v)));
            }
            if let Some(ref v) = u.global {
                extra_items.push_str(&format!(" Global=\"{}\"", xml_escape(v)));
            }
            extra_items.push_str(" />\n");
        }
        extra_items.push_str("  </ItemGroup>\n");
    }
    if !parsed.package_references.is_empty() {
        extra_items.push_str("  <ItemGroup>\n");
        for pkg in &parsed.package_references {
            extra_items.push_str(&format!(
                "    <PackageReference Include=\"{}\"",
                xml_escape(&pkg.include)
            ));
            if let Some(ref v) = pkg.version {
                extra_items.push_str(&format!(" Version=\"{}\"", xml_escape(v)));
            }
            if let Some(ref v) = pkg.private_assets {
                extra_items.push_str(&format!(" PrivateAssets=\"{}\"", xml_escape(v)));
            }
            if let Some(ref v) = pkg.include_assets {
                extra_items.push_str(&format!(" IncludeAssets=\"{}\"", xml_escape(v)));
            }
            if let Some(ref v) = pkg.exclude_assets {
                extra_items.push_str(&format!(" ExcludeAssets=\"{}\"", xml_escape(v)));
            }
            extra_items.push_str(" />\n");
        }
        extra_items.push_str("  </ItemGroup>\n");
    }
    if !project_refs.is_empty() {
        extra_items.push_str("  <ItemGroup>\n");
        extra_items.push_str(project_refs);
        extra_items.push_str("  </ItemGroup>\n");
    }

    format!(
        "<Project Sdk=\"Microsoft.NET.Sdk\">\n  <PropertyGroup>\n{props}  </PropertyGroup>\n  <ItemGroup>\n{compile_items}  </ItemGroup>\n{extra_items}</Project>\n"
    )
}

fn prune_stale_managed_files(canon_out: &Path, synced: &BTreeSet<String>) -> io::Result<()> {
    fn walk(
        dir: &Path,
        rel_prefix: &str,
        synced: &BTreeSet<String>,
        depth: usize,
    ) -> io::Result<()> {
        if depth > 32 {
            return Err(error("permission"));
        }
        let Ok(entries) = fs::read_dir(dir) else {
            return Ok(());
        };
        for entry in entries {
            let entry = entry?;
            let path = entry.path();
            let meta = fs::symlink_metadata(&path)?;
            if meta.file_type().is_symlink() {
                return Err(error("permission"));
            }
            let name = entry.file_name().to_string_lossy().into_owned();
            let rel = if rel_prefix.is_empty() {
                name.clone()
            } else {
                format!("{rel_prefix}/{name}")
            };
            if rel_prefix.is_empty() && matches!(name.as_str(), "obj" | "bin" | "out") {
                continue;
            }
            if meta.is_dir() {
                if matches!(name.as_str(), "obj" | "bin") {
                    continue;
                }
                walk(&path, &rel, synced, depth + 1)?;
                if fs::read_dir(&path).is_ok_and(|mut it| it.next().is_none()) {
                    let _ = fs::remove_dir(&path);
                }
            } else if meta.is_file() && !synced.contains(&rel) {
                fs::remove_file(&path)?;
            }
        }
        Ok(())
    }
    walk(canon_out, "", synced, 0)
}

fn render_csharp_harness(
    canon_project: &Path,
    fingerprint: &str,
    file_types_map: &BTreeMap<String, Vec<String>>,
) -> String {
    let project_root_lit = csharp_string_literal(&canon_project.to_string_lossy());
    let fingerprint_lit = csharp_string_literal(fingerprint);
    let mut ft_entries = String::new();
    for (file_rel, types) in file_types_map {
        let type_lits: Vec<String> = types.iter().map(|t| csharp_string_literal(t)).collect();
        ft_entries.push_str(&format!(
            "            [{}] = new string[] {{ {} }},\n",
            csharp_string_literal(file_rel),
            type_lits.join(", ")
        ));
    }
    CSHARP_DOOR_HARNESS_TEMPLATE
        .replace("__PDD_PROJECT_ROOT__", &project_root_lit)
        .replace("__PDD_BUILD_SETUP_FINGERPRINT__", &fingerprint_lit)
        .replace("__PDD_FILE_TYPES_ENTRIES__", &ft_entries)
}

const CSHARP_DOOR_CLOCK_SOURCE: &str = r#"// Auto-generated by pdd __pdd-door-build-csharp. Do not edit.
#nullable enable
using System;
using System.Threading;

namespace PddDoor
{
    public sealed class PddFixedTimeProvider : TimeProvider
    {
        public override DateTimeOffset GetUtcNow() => PddDoorClock.UtcNow;
        public override TimeZoneInfo LocalTimeZone => TimeZoneInfo.Utc;
    }

    public static class PddDoorClock
    {
        private static long _hasFixed;
        private static long _fixedUtcTicks;
        private static readonly TimeProvider _provider = new PddFixedTimeProvider();

        public static TimeProvider Provider => _provider;

        public static void SetFixedTime(DateTimeOffset? fixedUtc)
        {
            if (fixedUtc.HasValue)
            {
                Interlocked.Exchange(ref _fixedUtcTicks, fixedUtc.Value.ToUniversalTime().UtcTicks);
                Interlocked.Exchange(ref _hasFixed, 1);
            }
            else
            {
                Interlocked.Exchange(ref _hasFixed, 0);
            }
        }

        public static DateTimeOffset UtcNow
        {
            get
            {
                if (Interlocked.Read(ref _hasFixed) != 0)
                {
                    return new DateTimeOffset(Interlocked.Read(ref _fixedUtcTicks), TimeSpan.Zero);
                }
                return DateTimeOffset.UtcNow;
            }
        }

        public static DateTimeOffset Now => UtcNow;

        public static DateTime DateTimeUtcNow => UtcNow.UtcDateTime;

        public static DateTime DateTimeNow => DateTime.SpecifyKind(UtcNow.UtcDateTime, DateTimeKind.Utc);

        public static DateTime Today => DateTimeUtcNow.Date;
    }
}
"#;

const CSHARP_DOOR_HARNESS_TEMPLATE: &str = r##"// Auto-generated by pdd __pdd-door-build-csharp. Do not edit.
#nullable enable
using System;
using System.Collections;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.ExceptionServices;
using System.Runtime.InteropServices;
using System.Security.Cryptography;
using System.Text;
using System.Text.Encodings.Web;
using System.Text.Json;
using System.Text.Json.Nodes;
using System.Threading;
using System.Threading.Tasks;
using Microsoft.Win32.SafeHandles;

namespace PddDoor
{
    internal static class PddDoorBuildConfig
    {
        public const string ProjectRoot = __PDD_PROJECT_ROOT__;
        public const string BuildSetupFingerprint = __PDD_BUILD_SETUP_FINGERPRINT__;
        public static readonly Dictionary<string, string[]> FileTypes = new(StringComparer.Ordinal)
        {
__PDD_FILE_TYPES_ENTRIES__
        };
    }

    public sealed class PddDoorDeclaredException : Exception
    {
        public string Code { get; }
        public JsonElement? Details { get; }

        public PddDoorDeclaredException(string code, string? message = null, JsonElement? details = null)
            : base(message ?? code)
        {
            Code = code;
            Details = details;
        }
    }

    internal sealed class PddDoorFatalException : Exception
    {
        public string Code { get; }

        public PddDoorFatalException(string code, string? message = null)
            : base(message ?? code)
        {
            Code = code;
        }
    }

    internal sealed class PddDoorProtocolException : Exception
    {
        public string Code { get; }

        public PddDoorProtocolException(string code) : base(code)
        {
            Code = code;
        }
    }

    internal sealed class DoorModuleConfig
    {
        public string File { get; init; } = string.Empty;
        public Dictionary<string, string[]> Operations { get; init; } = new(StringComparer.Ordinal);
        public Dictionary<string, string> Errors { get; init; } = new(StringComparer.Ordinal);
    }

    public static class PddDoorEntrypoint
    {
        public static int Main(string[] args)
        {
            SynchronizationContext.SetSynchronizationContext(null);
            try
            {
                PddDoorRuntime.InitializeWireStreams();
                PddDoorRuntime.ServeLoop();
                return 0;
            }
            catch (PddDoorProtocolException)
            {
                return 1;
            }
            catch (Exception)
            {
                return 1;
            }
        }
    }

    public static class PddDoorRuntime
    {
        private const string ProtocolVersion = "pdd.door.v2";
        private const int MaxWireFrameBytes = 262_144;
        private const long MaxSafeInt = 9_007_199_254_740_991L;
        private const int MaxReentryDepth = 16;
        private const long MaxHashedFileBytes = 16L * 1024L * 1024L;
        private const long MaxTotalHashedBytes = 32L * 1024L * 1024L;
        private const int MaxHashedFiles = 256;

        private static readonly UTF8Encoding Utf8NoBom = new(encoderShouldEmitUTF8Identifier: false);

        private static readonly JsonSerializerOptions JsonOptions = new()
        {
            PropertyNamingPolicy = JsonNamingPolicy.CamelCase,
            PropertyNameCaseInsensitive = true,
            IncludeFields = true,
            Encoder = JavaScriptEncoder.UnsafeRelaxedJsonEscaping,
            NumberHandling = System.Text.Json.Serialization.JsonNumberHandling.AllowReadingFromString,
        };

        private static readonly JsonWriterOptions CanonicalWriterOptions = new()
        {
            Indented = false,
            Encoder = JavaScriptEncoder.UnsafeRelaxedJsonEscaping,
        };

        private static Stream? _wireIn;
        private static Stream? _wireOut;
        private static readonly object _wireLock = new();
        private static readonly object _wireWriteLock = new();
        private static volatile bool _protocolFaulted;
        private static bool _wireInFlight;
        private static int _reentryDepth;
        private static long _lastCallId;
        private static readonly List<long> _callStack = new();
        private static readonly HashSet<long> _closedCalls = new();
        private static readonly ConcurrentDictionary<long, bool> _callFatalError = new();
        private static readonly AsyncLocal<long> _currentCallId = new();

        private static PddDoorProtocolException ProtocolFault(string code = "door-invalid-frame")
        {
            _protocolFaulted = true;
            return new PddDoorProtocolException(code);
        }

        private static readonly ConcurrentDictionary<Type, object> _singletonInstances = new();
        private static readonly object _setupLock = new();

        private static string? _singleFile;
        private static string? _singleExport;
        private static string[] _singleParams = Array.Empty<string>();
        private static Dictionary<string, DoorModuleConfig> _modules = new(StringComparer.Ordinal);
        private static HashSet<string> _globalDeclaredErrors = new(StringComparer.Ordinal);
        private static Dictionary<string, Dictionary<string, Type>> _moduleErrorTypes = new(StringComparer.Ordinal);
        private static Dictionary<string, HashSet<string>> _moduleDeclaredCodes = new(StringComparer.Ordinal);
        private static Assembly[]? _searchAssemblies;

        // Native POSIX / Win32 stdio handle duplication so Console.Out/Console.In and native fds
        // stay strictly isolated from the NDJSON wire.
        [DllImport("libc", SetLastError = true)]
        private static extern int dup(int oldfd);

        [DllImport("libc", SetLastError = true)]
        private static extern int dup2(int oldfd, int newfd);

        [DllImport("libc", SetLastError = true)]
        private static extern int open(string pathname, int flags);

        [DllImport("libc", SetLastError = true)]
        private static extern int close(int fd);

        [DllImport("kernel32.dll", SetLastError = true)]
        private static extern IntPtr GetStdHandle(int nStdHandle);

        [DllImport("kernel32.dll", SetLastError = true)]
        private static extern bool SetStdHandle(int nStdHandle, IntPtr hHandle);

        [DllImport("kernel32.dll", SetLastError = true)]
        private static extern IntPtr GetCurrentProcess();

        [DllImport("kernel32.dll", SetLastError = true)]
        private static extern bool DuplicateHandle(
            IntPtr hSourceProcessHandle,
            IntPtr hSourceHandle,
            IntPtr hTargetProcessHandle,
            out IntPtr lpTargetHandle,
            uint dwDesiredAccess,
            bool bInheritHandle,
            uint dwOptions);

        [DllImport("kernel32.dll", SetLastError = true)]
        private static extern bool CloseHandle(IntPtr hObject);

        private const int StdInputHandle = -10;
        private const int StdOutputHandle = -11;
        private const int StdErrorHandle = -12;
        private const uint DuplicateSameAccess = 0x00000002;

        internal static void InitializeWireStreams()
        {
            Stream? rawIn = null;
            Stream? rawOut = null;

            try
            {
                if (OperatingSystem.IsWindows())
                {
                    IntPtr proc = GetCurrentProcess();
                    IntPtr hIn = GetStdHandle(StdInputHandle);
                    IntPtr hOut = GetStdHandle(StdOutputHandle);
                    IntPtr hErr = GetStdHandle(StdErrorHandle);
                    if (hIn != IntPtr.Zero && hIn != new IntPtr(-1)
                        && hOut != IntPtr.Zero && hOut != new IntPtr(-1)
                        && DuplicateHandle(proc, hIn, proc, out IntPtr dupIn, 0, false, DuplicateSameAccess))
                    {
                        if (DuplicateHandle(proc, hOut, proc, out IntPtr dupOut, 0, false, DuplicateSameAccess))
                        {
                            if (hErr != IntPtr.Zero && hErr != new IntPtr(-1))
                            {
                                SetStdHandle(StdOutputHandle, hErr);
                            }
                            rawIn = new FileStream(new SafeFileHandle(dupIn, ownsHandle: true), FileAccess.Read);
                            rawOut = new FileStream(new SafeFileHandle(dupOut, ownsHandle: true), FileAccess.Write);
                        }
                        else
                        {
                            _ = CloseHandle(dupIn);
                        }
                    }
                }
                else
                {
                    int fdIn = dup(0);
                    int fdOut = dup(1);
                    if (fdIn >= 0 && fdOut >= 0)
                    {
                        _ = dup2(2, 1);
                        int devNull = open("/dev/null", 0);
                        if (devNull >= 0)
                        {
                            _ = dup2(devNull, 0);
                            _ = close(devNull);
                        }
                        rawIn = new FileStream(new SafeFileHandle(new IntPtr(fdIn), ownsHandle: true), FileAccess.Read);
                        rawOut = new FileStream(new SafeFileHandle(new IntPtr(fdOut), ownsHandle: true), FileAccess.Write);
                    }
                    else
                    {
                        if (fdIn >= 0) _ = close(fdIn);
                        if (fdOut >= 0) _ = close(fdOut);
                    }
                }
            }
            catch
            {
                rawIn?.Dispose();
                rawOut?.Dispose();
                rawIn = null;
                rawOut = null;
            }

            rawIn ??= Console.OpenStandardInput();
            rawOut ??= Console.OpenStandardOutput();

            Console.SetOut(Console.Error);
            Console.SetIn(TextReader.Null);

            _wireIn = rawIn;
            _wireOut = rawOut;
        }

        private static void WriteFrame(byte[] utf8Json)
        {
            lock (_wireWriteLock)
            {
                if (_wireOut == null)
                {
                    throw ProtocolFault();
                }
                _wireOut.Write(utf8Json, 0, utf8Json.Length);
                _wireOut.WriteByte((byte)'\n');
                _wireOut.Flush();
            }
        }

        private static void SendJson(Action<Utf8JsonWriter> writeBody)
        {
            using var ms = new MemoryStream();
            using (var writer = new Utf8JsonWriter(ms, CanonicalWriterOptions))
            {
                writeBody(writer);
            }
            WriteFrame(ms.ToArray());
        }

        private static byte[]? ReadLineBytesBounded()
        {
            if (_wireIn == null) return null;
            using var ms = new MemoryStream();
            while (true)
            {
                int b = _wireIn.ReadByte();
                if (b == -1)
                {
                    return ms.Length == 0 ? null : ms.ToArray();
                }
                if (b == '\n')
                {
                    byte[] arr = ms.ToArray();
                    if (arr.Length > 0 && arr[^1] == '\r')
                    {
                        Array.Resize(ref arr, arr.Length - 1);
                    }
                    return arr;
                }
                if (ms.Length >= MaxWireFrameBytes)
                {
                    throw ProtocolFault();
                }
                ms.WriteByte((byte)b);
            }
        }

        private static JsonDocument? ReceiveFrame()
        {
            byte[]? line = ReadLineBytesBounded();
            if (line == null) return null;
            if (line.Length == 0)
            {
                throw ProtocolFault();
            }
            ValidateTopLevelJsonObjectAndId(line);
            try
            {
                return JsonDocument.Parse(line);
            }
            catch
            {
                throw ProtocolFault();
            }
        }

        private static void ValidateJsonValueNoDuplicateKeys(ref Utf8JsonReader reader, int depth)
        {
            if (depth > 64) throw ProtocolFault();
            switch (reader.TokenType)
            {
                case JsonTokenType.StartObject:
                {
                    var seen = new HashSet<string>(StringComparer.Ordinal);
                    while (reader.Read())
                    {
                        if (reader.TokenType == JsonTokenType.EndObject) return;
                        if (reader.TokenType != JsonTokenType.PropertyName) throw ProtocolFault();
                        string k = reader.GetString() ?? string.Empty;
                        if (!seen.Add(k)) throw ProtocolFault();
                        if (!reader.Read()) throw ProtocolFault();
                        if (depth == 0 && k == "id")
                        {
                            if (reader.TokenType != JsonTokenType.Number) throw ProtocolFault();
                            ReadOnlySpan<byte> span = reader.ValueSpan;
                            if (span.Length == 0 || span.Length > 16 || span[0] == (byte)'0') throw ProtocolFault();
                            for (int i = 0; i < span.Length; i++)
                            {
                                if (span[i] < (byte)'0' || span[i] > (byte)'9') throw ProtocolFault();
                            }
                            if (!reader.TryGetInt64(out long idVal) || idVal <= 0 || idVal > MaxSafeInt) throw ProtocolFault();
                        }
                        else
                        {
                            ValidateJsonValueNoDuplicateKeys(ref reader, depth + 1);
                        }
                    }
                    throw ProtocolFault();
                }
                case JsonTokenType.StartArray:
                {
                    while (reader.Read())
                    {
                        if (reader.TokenType == JsonTokenType.EndArray) return;
                        ValidateJsonValueNoDuplicateKeys(ref reader, depth + 1);
                    }
                    throw ProtocolFault();
                }
                default:
                    return;
            }
        }

        private static void ValidateTopLevelJsonObjectAndId(byte[] utf8)
        {
            try
            {
                var reader = new Utf8JsonReader(utf8, new JsonReaderOptions
                {
                    AllowTrailingCommas = false,
                    CommentHandling = JsonCommentHandling.Disallow,
                    MaxDepth = 64,
                });
                if (!reader.Read() || reader.TokenType != JsonTokenType.StartObject)
                {
                    throw ProtocolFault();
                }
                ValidateJsonValueNoDuplicateKeys(ref reader, 0);
                if (reader.Read())
                {
                    throw ProtocolFault();
                }
            }
            catch (PddDoorProtocolException)
            {
                throw;
            }
            catch
            {
                throw ProtocolFault();
            }
        }

        private static bool IsValidErrorCode(string code)
        {
            if (string.IsNullOrEmpty(code) || code.Length > 128) return false;
            foreach (char c in code)
            {
                bool ok = (c >= 'a' && c <= 'z')
                    || (c >= 'A' && c <= 'Z')
                    || (c >= '0' && c <= '9')
                    || c == '_' || c == '-' || c == '.';
                if (!ok) return false;
            }
            return true;
        }

        private static bool IsSafeRelPath(string path)
        {
            if (string.IsNullOrEmpty(path) || path.Contains('\0')) return false;
            if (Path.IsPathRooted(path) || path.StartsWith('/') || path.StartsWith('\\')) return false;
            if (path.Length >= 2 && char.IsAsciiLetter(path[0]) && path[1] == ':') return false;
            string[] parts = path.Split(new[] { '/', '\\' });
            foreach (string p in parts)
            {
                if (p == ".." || p.Length == 0) return false;
            }
            return true;
        }

        private static string NormalizeRel(string raw)
        {
            string s = raw.Replace('\\', '/');
            if (s.StartsWith("./", StringComparison.Ordinal))
            {
                s = s[2..];
            }
            return s.TrimStart('/');
        }

        private static string NormalizeErrorSpecPath(string spec)
        {
            int hashIdx = spec.IndexOf('#');
            if (hashIdx >= 0)
            {
                return NormalizeRel(spec[..hashIdx]) + "#" + spec[(hashIdx + 1)..].Trim();
            }
            return spec.Trim();
        }

        private static bool TryParseStrictUtcRfc3339(string raw, out DateTimeOffset dto)
        {
            dto = default;
            if (string.IsNullOrWhiteSpace(raw) || raw.Length > 64) return false;
            int tIdx = raw.IndexOf('T');
            if (tIdx < 0) tIdx = raw.IndexOf('t');
            if (tIdx != 10) return false;
            bool hasUtcSuffix = raw.EndsWith("Z", StringComparison.OrdinalIgnoreCase)
                || raw.EndsWith("+00:00", StringComparison.Ordinal)
                || raw.EndsWith("-00:00", StringComparison.Ordinal);
            if (!hasUtcSuffix) return false;
            if (!DateTimeOffset.TryParse(
                raw,
                CultureInfo.InvariantCulture,
                DateTimeStyles.RoundtripKind,
                out DateTimeOffset parsed))
            {
                return false;
            }
            if (parsed.Offset != TimeSpan.Zero) return false;
            dto = parsed.ToUniversalTime();
            return true;
        }

        private static int CompareUtf8Ordinal(string a, string b)
        {
            byte[] ba = Utf8NoBom.GetBytes(a);
            byte[] bb = Utf8NoBom.GetBytes(b);
            return ba.AsSpan().SequenceCompareTo(bb.AsSpan());
        }

        private static string ComputeRuntimeBuildSetupFingerprint(JsonElement setup)
        {
            using var ms = new MemoryStream();
            using (var w = new Utf8JsonWriter(ms, CanonicalWriterOptions))
            {
                w.WriteStartObject();

                // declared_errors
                w.WritePropertyName("declared_errors");
                w.WriteStartArray();
                if (setup.TryGetProperty("declared_errors", out JsonElement de) && de.ValueKind == JsonValueKind.Array)
                {
                    foreach (JsonElement item in de.EnumerateArray())
                    {
                        w.WriteStringValue(item.GetString() ?? string.Empty);
                    }
                }
                w.WriteEndArray();

                // export
                w.WritePropertyName("export");
                if (setup.TryGetProperty("export", out JsonElement exp) && exp.ValueKind == JsonValueKind.String)
                {
                    w.WriteStringValue(exp.GetString());
                }
                else
                {
                    w.WriteNullValue();
                }

                // file
                w.WritePropertyName("file");
                if (setup.TryGetProperty("file", out JsonElement sf) && sf.ValueKind == JsonValueKind.String)
                {
                    w.WriteStringValue(NormalizeRel(sf.GetString() ?? string.Empty));
                }
                else
                {
                    w.WriteNullValue();
                }

                // file_hashes
                w.WritePropertyName("file_hashes");
                if (setup.TryGetProperty("file_hashes", out JsonElement fh) && fh.ValueKind == JsonValueKind.Object)
                {
                    var pairs = new List<(string Key, string Val)>();
                    foreach (JsonProperty prop in fh.EnumerateObject())
                    {
                        pairs.Add((NormalizeRel(prop.Name), (prop.Value.GetString() ?? string.Empty).ToLowerInvariant()));
                    }
                    pairs.Sort((a, b) => CompareUtf8Ordinal(a.Key, b.Key));
                    w.WriteStartObject();
                    foreach (var (k, v) in pairs)
                    {
                        w.WriteString(k, v);
                    }
                    w.WriteEndObject();
                }
                else
                {
                    w.WriteNullValue();
                }

                // imports
                w.WritePropertyName("imports");
                w.WriteStartObject();
                if (setup.TryGetProperty("imports", out JsonElement imps) && imps.ValueKind == JsonValueKind.Object)
                {
                    var pairs = new List<(string Key, string Val)>();
                    foreach (JsonProperty prop in imps.EnumerateObject())
                    {
                        pairs.Add((prop.Name, prop.Value.GetString() ?? string.Empty));
                    }
                    pairs.Sort((a, b) => CompareUtf8Ordinal(a.Key, b.Key));
                    foreach (var (k, v) in pairs)
                    {
                        w.WriteString(k, v);
                    }
                }
                w.WriteEndObject();

                // modules
                w.WritePropertyName("modules");
                w.WriteStartObject();
                if (setup.TryGetProperty("modules", out JsonElement mods) && mods.ValueKind == JsonValueKind.Object)
                {
                    var modList = new List<JsonProperty>();
                    foreach (JsonProperty mp in mods.EnumerateObject()) modList.Add(mp);
                    modList.Sort((a, b) => CompareUtf8Ordinal(a.Name, b.Name));
                    foreach (JsonProperty mp in modList)
                    {
                        w.WritePropertyName(mp.Name);
                        w.WriteStartObject();

                        // errors
                        w.WritePropertyName("errors");
                        w.WriteStartObject();
                        if (mp.Value.TryGetProperty("errors", out JsonElement errs) && errs.ValueKind == JsonValueKind.Object)
                        {
                            var epairs = new List<(string Key, string Val)>();
                            foreach (JsonProperty ep in errs.EnumerateObject())
                            {
                                epairs.Add((ep.Name, NormalizeErrorSpecPath(ep.Value.GetString() ?? string.Empty)));
                            }
                            epairs.Sort((a, b) => CompareUtf8Ordinal(a.Key, b.Key));
                            foreach (var (ek, ev) in epairs) w.WriteString(ek, ev);
                        }
                        w.WriteEndObject();

                        // file
                        string mFile = mp.Value.TryGetProperty("file", out JsonElement mf) && mf.ValueKind == JsonValueKind.String
                            ? NormalizeRel(mf.GetString() ?? string.Empty)
                            : string.Empty;
                        w.WriteString("file", mFile);

                        // operations
                        w.WritePropertyName("operations");
                        w.WriteStartObject();
                        if (mp.Value.TryGetProperty("operations", out JsonElement ops) && ops.ValueKind == JsonValueKind.Object)
                        {
                            var opList = new List<JsonProperty>();
                            foreach (JsonProperty opProp in ops.EnumerateObject()) opList.Add(opProp);
                            opList.Sort((a, b) => CompareUtf8Ordinal(a.Name, b.Name));
                            foreach (JsonProperty opProp in opList)
                            {
                                w.WritePropertyName(opProp.Name);
                                w.WriteStartArray();
                                if (opProp.Value.ValueKind == JsonValueKind.Array)
                                {
                                    foreach (JsonElement p in opProp.Value.EnumerateArray())
                                    {
                                        w.WriteStringValue(p.GetString() ?? string.Empty);
                                    }
                                }
                                w.WriteEndArray();
                            }
                        }
                        w.WriteEndObject();

                        // swap
                        w.WritePropertyName("swap");
                        if (mp.Value.TryGetProperty("swap", out JsonElement sw) && sw.ValueKind == JsonValueKind.Object)
                        {
                            WriteCanonicalSubstitution(w, sw);
                        }
                        else
                        {
                            w.WriteNullValue();
                        }

                        w.WriteEndObject();
                    }
                }
                w.WriteEndObject();

                // params
                w.WritePropertyName("params");
                w.WriteStartArray();
                if (setup.TryGetProperty("params", out JsonElement ps) && ps.ValueKind == JsonValueKind.Array)
                {
                    foreach (JsonElement p in ps.EnumerateArray())
                    {
                        w.WriteStringValue(p.GetString() ?? string.Empty);
                    }
                }
                w.WriteEndArray();

                // substitutions
                w.WritePropertyName("substitutions");
                w.WriteStartObject();
                if (setup.TryGetProperty("substitutions", out JsonElement subs) && subs.ValueKind == JsonValueKind.Object)
                {
                    var subList = new List<JsonProperty>();
                    foreach (JsonProperty sp in subs.EnumerateObject()) subList.Add(sp);
                    subList.Sort((a, b) => CompareUtf8Ordinal(a.Name, b.Name));
                    foreach (JsonProperty sp in subList)
                    {
                        w.WritePropertyName(sp.Name);
                        WriteCanonicalSubstitution(w, sp.Value);
                    }
                }
                w.WriteEndObject();

                w.WriteEndObject();
            }

            byte[] hash = SHA256.HashData(ms.ToArray());
            return Convert.ToHexString(hash).ToLowerInvariant();
        }

        private static void WriteCanonicalSubstitution(Utf8JsonWriter w, JsonElement sw)
        {
            w.WriteStartObject();
            string kind = sw.TryGetProperty("kind", out JsonElement k) && k.ValueKind == JsonValueKind.String
                ? (k.GetString() ?? string.Empty)
                : string.Empty;
            w.WriteString("kind", kind);
            w.WritePropertyName("prompt");
            if (sw.TryGetProperty("prompt", out JsonElement p) && p.ValueKind == JsonValueKind.String)
            {
                w.WriteStringValue(p.GetString());
            }
            else
            {
                w.WriteNullValue();
            }
            w.WritePropertyName("resource");
            if (sw.TryGetProperty("resource", out JsonElement r) && r.ValueKind == JsonValueKind.String)
            {
                w.WriteStringValue(r.GetString());
            }
            else
            {
                w.WriteNullValue();
            }
            w.WriteEndObject();
        }

        private static bool VerifyRuntimeFileHashes(JsonElement hashes)
        {
            if (hashes.ValueKind != JsonValueKind.Object) return false;
            string rootFull = Path.GetFullPath(PddDoorBuildConfig.ProjectRoot);
            if (!Directory.Exists(rootFull)) return false;

            long totalBytes = 0;
            int fileCount = 0;
            foreach (JsonProperty entry in hashes.EnumerateObject())
            {
                string rawRel = entry.Name;
                if (entry.Value.ValueKind != JsonValueKind.String) return false;
                string expected = entry.Value.GetString() ?? string.Empty;
                if (expected.Length != 64 || !IsSafeRelPath(rawRel)) return false;
                string norm = NormalizeRel(rawRel);

                string cur = rootFull;
                string[] parts = norm.Split('/');
                for (int idx = 0; idx < parts.Length; idx++)
                {
                    cur = Path.Combine(cur, parts[idx]);
                    bool isLast = idx == parts.Length - 1;
                    if (isLast)
                    {
                        var fi = new FileInfo(cur);
                        if (!fi.Exists || fi.LinkTarget != null || (fi.Attributes & FileAttributes.ReparsePoint) != 0)
                        {
                            return false;
                        }
                        if (fi.Length > MaxHashedFileBytes) return false;
                    }
                    else
                    {
                        var di = new DirectoryInfo(cur);
                        if (!di.Exists || di.LinkTarget != null || (di.Attributes & FileAttributes.ReparsePoint) != 0)
                        {
                            return false;
                        }
                    }
                }

                string fullTarget = Path.GetFullPath(cur);
                string rootWithSep = rootFull.EndsWith(Path.DirectorySeparatorChar)
                    ? rootFull
                    : rootFull + Path.DirectorySeparatorChar;
                if (!fullTarget.StartsWith(rootWithSep, OperatingSystem.IsWindows() ? StringComparison.OrdinalIgnoreCase : StringComparison.Ordinal))
                {
                    return false;
                }

                fileCount++;
                if (fileCount > MaxHashedFiles) return false;

                byte[] bytes;
                try
                {
                    bytes = File.ReadAllBytes(fullTarget);
                }
                catch
                {
                    return false;
                }
                if (bytes.Length > MaxHashedFileBytes) return false;
                totalBytes += bytes.Length;
                if (totalBytes > MaxTotalHashedBytes) return false;

                string actual = Convert.ToHexString(SHA256.HashData(bytes));
                if (!string.Equals(actual, expected, StringComparison.OrdinalIgnoreCase))
                {
                    return false;
                }
            }
            return true;
        }

        private static Assembly[] GetSearchAssemblies()
        {
            if (_searchAssemblies != null) return _searchAssemblies;
            var list = new List<Assembly>();
            var seen = new HashSet<string>(StringComparer.Ordinal);
            var queue = new Queue<Assembly>();
            Assembly entry = Assembly.GetExecutingAssembly();
            seen.Add(entry.FullName ?? string.Empty);
            list.Add(entry);
            queue.Enqueue(entry);

            while (queue.Count > 0)
            {
                Assembly cur = queue.Dequeue();
                foreach (AssemblyName refName in cur.GetReferencedAssemblies())
                {
                    string simple = refName.Name ?? string.Empty;
                    if (simple.StartsWith("System", StringComparison.Ordinal)
                        || simple.StartsWith("Microsoft", StringComparison.Ordinal)
                        || simple == "netstandard"
                        || simple == "mscorlib")
                    {
                        continue;
                    }
                    try
                    {
                        Assembly loaded = Assembly.Load(refName);
                        if (seen.Add(loaded.FullName ?? string.Empty))
                        {
                            list.Add(loaded);
                            queue.Enqueue(loaded);
                        }
                    }
                    catch
                    {
                    }
                }
            }
            _searchAssemblies = list.ToArray();
            return _searchAssemblies;
        }

        private static Type? FindLoadedType(string fullOrSimpleName)
        {
            Assembly[] assemblies = GetSearchAssemblies();
            foreach (Assembly asm in assemblies)
            {
                Type? t = asm.GetType(fullOrSimpleName, throwOnError: false, ignoreCase: false);
                if (t != null) return t;
            }
            foreach (Assembly asm in assemblies)
            {
                Type? t = asm.GetType(fullOrSimpleName, throwOnError: false, ignoreCase: true);
                if (t != null) return t;
            }
            foreach (Assembly asm in assemblies)
            {
                foreach (Type t in asm.GetTypes())
                {
                    if (string.Equals(t.Name, fullOrSimpleName, StringComparison.Ordinal)
                        || string.Equals(t.FullName, fullOrSimpleName, StringComparison.Ordinal))
                    {
                        return t;
                    }
                }
            }
            return null;
        }

        private static Type? ResolveErrorType(string spec)
        {
            string? fileRel = null;
            string typeSpec = spec.Trim();
            int hashIdx = typeSpec.IndexOf('#');
            if (hashIdx >= 0)
            {
                fileRel = NormalizeRel(typeSpec[..hashIdx]);
                typeSpec = typeSpec[(hashIdx + 1)..].Trim();
            }
            if (string.IsNullOrEmpty(typeSpec)) return null;

            if (fileRel != null && PddDoorBuildConfig.FileTypes.TryGetValue(fileRel, out string[]? declared))
            {
                foreach (string fullName in declared)
                {
                    if (string.Equals(fullName, typeSpec, StringComparison.Ordinal)
                        || fullName.EndsWith("." + typeSpec, StringComparison.Ordinal)
                        || fullName.EndsWith("+" + typeSpec, StringComparison.Ordinal))
                    {
                        Type? t = FindLoadedType(fullName);
                        if (t != null && typeof(Exception).IsAssignableFrom(t))
                        {
                            return t;
                        }
                    }
                }
            }
            Type? fallback = FindLoadedType(typeSpec);
            if (fallback != null && typeof(Exception).IsAssignableFrom(fallback))
            {
                return fallback;
            }
            return null;
        }

        internal static void ServeLoop()
        {
            using JsonDocument? firstDoc = ReceiveFrame();
            if (firstDoc == null) return;

            JsonElement root = firstDoc.RootElement;
            int propCount = 0;
            foreach (JsonProperty _ in root.EnumerateObject()) propCount++;
            if (propCount != 2
                || !root.TryGetProperty("v", out JsonElement verEl)
                || verEl.ValueKind != JsonValueKind.String
                || verEl.GetString() != ProtocolVersion
                || !root.TryGetProperty("setup", out JsonElement setupEl)
                || setupEl.ValueKind != JsonValueKind.Object)
            {
                throw ProtocolFault();
            }

            foreach (JsonProperty p in setupEl.EnumerateObject())
            {
                switch (p.Name)
                {
                    case "modules":
                    case "file":
                    case "export":
                    case "params":
                    case "imports":
                    case "substitutions":
                    case "file_hashes":
                    case "fixed_time":
                    case "record":
                    case "declared_errors":
                        break;
                    default:
                        throw ProtocolFault();
                }
            }

            if (setupEl.TryGetProperty("record", out JsonElement recEl)
                && recEl.ValueKind != JsonValueKind.True
                && recEl.ValueKind != JsonValueKind.False)
            {
                throw ProtocolFault();
            }
            if (setupEl.TryGetProperty("file", out JsonElement fCheck)
                && fCheck.ValueKind != JsonValueKind.Null
                && fCheck.ValueKind != JsonValueKind.String)
            {
                throw ProtocolFault();
            }
            if (setupEl.TryGetProperty("export", out JsonElement eCheck)
                && eCheck.ValueKind != JsonValueKind.Null
                && eCheck.ValueKind != JsonValueKind.String)
            {
                throw ProtocolFault();
            }
            if (setupEl.TryGetProperty("params", out JsonElement pCheck))
            {
                if (pCheck.ValueKind != JsonValueKind.Array || pCheck.GetArrayLength() > 64)
                    throw ProtocolFault();
                foreach (JsonElement pe in pCheck.EnumerateArray())
                {
                    if (pe.ValueKind != JsonValueKind.String) throw ProtocolFault();
                }
            }
            if (setupEl.TryGetProperty("imports", out JsonElement iCheck)
                && iCheck.ValueKind != JsonValueKind.Object)
            {
                throw ProtocolFault();
            }
            if (setupEl.TryGetProperty("substitutions", out JsonElement sCheck)
                && sCheck.ValueKind != JsonValueKind.Object)
            {
                throw ProtocolFault();
            }
            if (setupEl.TryGetProperty("modules", out JsonElement mCheck)
                && mCheck.ValueKind != JsonValueKind.Object)
            {
                throw ProtocolFault();
            }

            DateTimeOffset? fixedTime = null;
            if (setupEl.TryGetProperty("fixed_time", out JsonElement ftEl)
                && ftEl.ValueKind != JsonValueKind.Null)
            {
                if (ftEl.ValueKind != JsonValueKind.String
                    || !TryParseStrictUtcRfc3339(ftEl.GetString() ?? string.Empty, out DateTimeOffset parsedFt))
                {
                    throw ProtocolFault();
                }
                fixedTime = parsedFt;
            }

            var globalDeclared = new HashSet<string>(StringComparer.Ordinal);
            if (setupEl.TryGetProperty("declared_errors", out JsonElement deEl))
            {
                if (deEl.ValueKind != JsonValueKind.Array || deEl.GetArrayLength() > 256)
                {
                    throw ProtocolFault();
                }
                foreach (JsonElement item in deEl.EnumerateArray())
                {
                    if (item.ValueKind != JsonValueKind.String)
                    {
                        throw ProtocolFault();
                    }
                    string code = item.GetString() ?? string.Empty;
                    if (!IsValidErrorCode(code) || code.StartsWith("door-", StringComparison.Ordinal))
                    {
                        throw ProtocolFault();
                    }
                    globalDeclared.Add(code);
                }
            }

            // Verify build-relevant setup fingerprint (fixed_time and record excluded).
            string runtimeFingerprint = ComputeRuntimeBuildSetupFingerprint(setupEl);
            if (!string.Equals(runtimeFingerprint, PddDoorBuildConfig.BuildSetupFingerprint, StringComparison.OrdinalIgnoreCase))
            {
                SendJson(w =>
                {
                    w.WriteStartObject();
                    w.WriteString("v", ProtocolVersion);
                    w.WritePropertyName("error");
                    w.WriteStartObject();
                    w.WriteString("code", "door-hash-mismatch");
                    w.WriteEndObject();
                    w.WriteEndObject();
                });
                return;
            }

            // Re-verify SHA-256 file hashes on disk at runtime before running any user code.
            if (setupEl.TryGetProperty("file_hashes", out JsonElement fhEl)
                && fhEl.ValueKind != JsonValueKind.Null)
            {
                if (!VerifyRuntimeFileHashes(fhEl))
                {
                    SendJson(w =>
                    {
                        w.WriteStartObject();
                        w.WriteString("v", ProtocolVersion);
                        w.WritePropertyName("error");
                        w.WriteStartObject();
                        w.WriteString("code", "door-hash-mismatch");
                        w.WriteEndObject();
                        w.WriteEndObject();
                    });
                    return;
                }
            }

            lock (_setupLock)
            {
                _singleFile = setupEl.TryGetProperty("file", out JsonElement sf) && sf.ValueKind == JsonValueKind.String
                    ? NormalizeRel(sf.GetString() ?? string.Empty)
                    : null;
                _singleExport = setupEl.TryGetProperty("export", out JsonElement se) && se.ValueKind == JsonValueKind.String
                    ? se.GetString()
                    : null;
                if (setupEl.TryGetProperty("params", out JsonElement sp) && sp.ValueKind == JsonValueKind.Array)
                {
                    var plist = new List<string>();
                    foreach (JsonElement p in sp.EnumerateArray())
                    {
                        if (p.ValueKind == JsonValueKind.String) plist.Add(p.GetString() ?? string.Empty);
                    }
                    _singleParams = plist.ToArray();
                }
                else
                {
                    _singleParams = Array.Empty<string>();
                }

                _modules = new Dictionary<string, DoorModuleConfig>(StringComparer.Ordinal);
                _moduleErrorTypes = new Dictionary<string, Dictionary<string, Type>>(StringComparer.Ordinal);
                _moduleDeclaredCodes = new Dictionary<string, HashSet<string>>(StringComparer.Ordinal);
                _globalDeclaredErrors = globalDeclared;

                if (setupEl.TryGetProperty("modules", out JsonElement modsEl) && modsEl.ValueKind == JsonValueKind.Object)
                {
                    foreach (JsonProperty mp in modsEl.EnumerateObject())
                    {
                        string file = mp.Value.TryGetProperty("file", out JsonElement mf) && mf.ValueKind == JsonValueKind.String
                            ? NormalizeRel(mf.GetString() ?? string.Empty)
                            : string.Empty;
                        var ops = new Dictionary<string, string[]>(StringComparer.Ordinal);
                        if (mp.Value.TryGetProperty("operations", out JsonElement opsEl) && opsEl.ValueKind == JsonValueKind.Object)
                        {
                            foreach (JsonProperty opProp in opsEl.EnumerateObject())
                            {
                                var plist = new List<string>();
                                if (opProp.Value.ValueKind == JsonValueKind.Array)
                                {
                                    foreach (JsonElement p in opProp.Value.EnumerateArray())
                                    {
                                        if (p.ValueKind == JsonValueKind.String) plist.Add(p.GetString() ?? string.Empty);
                                    }
                                }
                                ops[opProp.Name] = plist.ToArray();
                            }
                        }
                        var errs = new Dictionary<string, string>(StringComparer.Ordinal);
                        var errTypes = new Dictionary<string, Type>(StringComparer.Ordinal);
                        var errCodes = new HashSet<string>(StringComparer.Ordinal);
                        if (mp.Value.TryGetProperty("errors", out JsonElement errsEl) && errsEl.ValueKind == JsonValueKind.Object)
                        {
                            foreach (JsonProperty ep in errsEl.EnumerateObject())
                            {
                                if (!IsValidErrorCode(ep.Name) || ep.Name.StartsWith("door-", StringComparison.Ordinal))
                                {
                                    throw ProtocolFault();
                                }
                                string spec = ep.Value.GetString() ?? string.Empty;
                                errs[ep.Name] = spec;
                                errCodes.Add(ep.Name);
                                Type? resolved = ResolveErrorType(spec);
                                if (resolved != null)
                                {
                                    errTypes[ep.Name] = resolved;
                                }
                            }
                        }
                        _modules[mp.Name] = new DoorModuleConfig
                        {
                            File = file,
                            Operations = ops,
                            Errors = errs,
                        };
                        if (errTypes.Count > 0) _moduleErrorTypes[mp.Name] = errTypes;
                        if (errCodes.Count > 0) _moduleDeclaredCodes[mp.Name] = errCodes;
                    }
                }
            }

            PddDoorClock.SetFixedTime(fixedTime);

            SendJson(w =>
            {
                w.WriteStartObject();
                w.WriteString("v", ProtocolVersion);
                w.WriteBoolean("setup_ok", true);
                w.WriteEndObject();
            });

            while (true)
            {
                using JsonDocument? doc = ReceiveFrame();
                if (doc == null) break;
                if (doc.RootElement.TryGetProperty("setup", out _))
                {
                    throw ProtocolFault();
                }
                ServeCall(doc.RootElement, isReentrant: false);
            }
        }

        private static void ServeCall(JsonElement frame, bool isReentrant)
        {
            int propCount = 0;
            foreach (JsonProperty _ in frame.EnumerateObject()) propCount++;
            if (propCount != 3
                || !frame.TryGetProperty("v", out JsonElement verEl)
                || verEl.ValueKind != JsonValueKind.String
                || verEl.GetString() != ProtocolVersion
                || !frame.TryGetProperty("id", out JsonElement idEl)
                || !idEl.TryGetInt64(out long callId)
                || callId <= 0 || callId > MaxSafeInt
                || !frame.TryGetProperty("call", out JsonElement callEl)
                || callEl.ValueKind != JsonValueKind.Object)
            {
                throw ProtocolFault();
            }

            int callPropCount = 0;
            foreach (JsonProperty _ in callEl.EnumerateObject()) callPropCount++;
            if (callPropCount != 3
                || !callEl.TryGetProperty("prompt", out JsonElement promptEl)
                || promptEl.ValueKind != JsonValueKind.String
                || !callEl.TryGetProperty("op", out JsonElement opEl)
                || opEl.ValueKind != JsonValueKind.String
                || !callEl.TryGetProperty("input", out JsonElement inputEl))
            {
                throw ProtocolFault();
            }

            string prompt = promptEl.GetString() ?? string.Empty;
            string op = opEl.GetString() ?? string.Empty;

            lock (_wireLock)
            {
                if (callId <= _lastCallId || _callStack.Contains(callId) || _closedCalls.Contains(callId))
                {
                    throw ProtocolFault();
                }
                _lastCallId = callId;
                _callStack.Add(callId);
                if (isReentrant)
                {
                    _wireInFlight = false;
                }
                Monitor.PulseAll(_wireLock);
            }

            long prevCallId = _currentCallId.Value;
            _currentCallId.Value = callId;
            _callFatalError[callId] = false;

            bool callClosed = false;
            void CloseCallBeforeFinalReply()
            {
                if (callClosed) return;
                lock (_wireLock)
                {
                    while (_wireInFlight)
                    {
                        Monitor.Wait(_wireLock);
                    }
                    if (_callStack.Count > 0 && _callStack[^1] == callId)
                    {
                        _callStack.RemoveAt(_callStack.Count - 1);
                    }
                    else
                    {
                        _callStack.Remove(callId);
                    }
                    _closedCalls.Add(callId);
                    if (isReentrant)
                    {
                        _wireInFlight = true;
                    }
                    Monitor.PulseAll(_wireLock);
                }
                callClosed = true;
            }

            try
            {
                object? result = DispatchCall(prompt, op, inputEl);
                if (_protocolFaulted)
                {
                    throw ProtocolFault();
                }
                bool hadFatal = _callFatalError.TryGetValue(callId, out bool f) && f;
                CloseCallBeforeFinalReply();
                if (hadFatal)
                {
                    SendCallError(callId, "door-application-error", declared: false, null, null);
                }
                else
                {
                    SendCallResult(callId, result);
                }
            }
            catch (PddDoorProtocolException)
            {
                _protocolFaulted = true;
                throw;
            }
            catch (PddDoorFatalException)
            {
                if (_protocolFaulted) throw ProtocolFault();
                CloseCallBeforeFinalReply();
                SendCallError(callId, "door-application-error", declared: false, null, null);
            }
            catch (Exception ex)
            {
                Exception unwrapped = UnwrapException(ex);
                if (_protocolFaulted || unwrapped is PddDoorProtocolException)
                {
                    _protocolFaulted = true;
                    throw unwrapped is PddDoorProtocolException pe ? pe : ProtocolFault();
                }
                bool hadFatal = _callFatalError.TryGetValue(callId, out bool f) && f;
                CloseCallBeforeFinalReply();
                if (unwrapped is PddDoorFatalException || hadFatal)
                {
                    SendCallError(callId, "door-application-error", declared: false, null, null);
                }
                else if (TryMapOutgoingException(prompt, unwrapped, out string code, out string? msg, out JsonElement? details))
                {
                    SendCallError(callId, code, declared: true, msg, details);
                }
                else
                {
                    if (Environment.GetEnvironmentVariable("PDD_DOOR_DEBUG") == "1")
                    {
                        Console.Error.WriteLine($"[pdd-door-csharp] undeclared exception in {prompt}#{op}: {unwrapped}");
                    }
                    SendCallError(callId, "door-application-error", declared: false, null, null);
                }
            }
            finally
            {
                _currentCallId.Value = prevCallId;
                _callFatalError.TryRemove(callId, out _);
                if (!callClosed)
                {
                    lock (_wireLock)
                    {
                        if (_callStack.Count > 0 && _callStack[^1] == callId)
                        {
                            _callStack.RemoveAt(_callStack.Count - 1);
                        }
                        else
                        {
                            _callStack.Remove(callId);
                        }
                        _closedCalls.Add(callId);
                        if (isReentrant)
                        {
                            _wireInFlight = true;
                        }
                        Monitor.PulseAll(_wireLock);
                    }
                }
            }
        }

        private static Exception UnwrapException(Exception ex)
        {
            while (true)
            {
                if (ex is TargetInvocationException tie && tie.InnerException != null)
                {
                    ex = tie.InnerException;
                    continue;
                }
                if (ex is AggregateException ae && ae.InnerExceptions.Count == 1)
                {
                    ex = ae.InnerExceptions[0];
                    continue;
                }
                return ex;
            }
        }

        private static bool TryMapOutgoingException(
            string prompt,
            Exception ex,
            out string code,
            out string? message,
            out JsonElement? details)
        {
            code = string.Empty;
            message = null;
            details = null;

            if (ex is PddDoorFatalException) return false;

            if (ex is PddDoorDeclaredException dde)
            {
                if (IsCodeDeclaredForPrompt(prompt, dde.Code))
                {
                    code = dde.Code;
                    message = SanitizeErrorMessage(dde.Message);
                    details = dde.Details;
                    return true;
                }
                return false;
            }

            // 1. Check module-specific typed exception mappings first.
            if (_moduleErrorTypes.TryGetValue(prompt, out Dictionary<string, Type>? modTypes))
            {
                foreach (var kv in modTypes)
                {
                    if (kv.Value.IsInstanceOfType(ex))
                    {
                        code = kv.Key;
                        message = SanitizeErrorMessage(ex.Message);
                        return true;
                    }
                }
            }

            // 2. Check global typed mappings when exception type belongs to a declared error code
            //    that is ALSO declared for this prompt (or in global declared_errors).
            foreach (var modEntry in _moduleErrorTypes)
            {
                foreach (var kv in modEntry.Value)
                {
                    if (kv.Value.IsInstanceOfType(ex) && IsCodeDeclaredForPrompt(prompt, kv.Key))
                    {
                        code = kv.Key;
                        message = SanitizeErrorMessage(ex.Message);
                        return true;
                    }
                }
            }

            // 3. Check if exception exposes a string `Code` property matching a declared error code.
            PropertyInfo? codeProp = ex.GetType().GetProperty("Code", BindingFlags.Public | BindingFlags.Instance);
            if (codeProp != null && codeProp.PropertyType == typeof(string) && codeProp.CanRead)
            {
                string? exCode = codeProp.GetValue(ex) as string;
                if (!string.IsNullOrEmpty(exCode) && IsCodeDeclaredForPrompt(prompt, exCode))
                {
                    code = exCode;
                    message = SanitizeErrorMessage(ex.Message);
                    return true;
                }
            }

            return false;
        }

        private static bool IsCodeDeclaredForPrompt(string prompt, string code)
        {
            if (!IsValidErrorCode(code) || code.StartsWith("door-", StringComparison.Ordinal))
            {
                return false;
            }
            if (_moduleDeclaredCodes.TryGetValue(prompt, out HashSet<string>? modCodes)
                && modCodes.Contains(code))
            {
                return true;
            }
            if (_globalDeclaredErrors.Contains(code))
            {
                return true;
            }
            return false;
        }

        private static string? SanitizeErrorMessage(string? raw)
        {
            if (string.IsNullOrEmpty(raw)) return null;
            string cleaned = raw.Replace("\0", string.Empty);
            if (cleaned.Length > 1024) cleaned = cleaned[..1024];
            return cleaned;
        }

        private static void SendCallResult(long callId, object? result)
        {
            SendJson(w =>
            {
                w.WriteStartObject();
                w.WriteNumber("id", callId);
                w.WritePropertyName("result");
                if (result == null)
                {
                    w.WriteNullValue();
                }
                else if (result is JsonElement je)
                {
                    je.WriteTo(w);
                }
                else if (result is JsonNode jn)
                {
                    jn.WriteTo(w, JsonOptions);
                }
                else
                {
                    JsonSerializer.Serialize(w, result, result.GetType(), JsonOptions);
                }
                w.WriteEndObject();
            });
        }

        private static void SendCallError(long callId, string code, bool declared, string? message, JsonElement? details)
        {
            SendJson(w =>
            {
                w.WriteStartObject();
                w.WriteNumber("id", callId);
                w.WritePropertyName("error");
                w.WriteStartObject();
                w.WriteString("code", code);
                w.WriteBoolean("declared", declared);
                if (!string.IsNullOrEmpty(message))
                {
                    w.WriteString("message", message);
                }
                if (details.HasValue && details.Value.ValueKind != JsonValueKind.Undefined)
                {
                    w.WritePropertyName("details");
                    details.Value.WriteTo(w);
                }
                w.WriteEndObject();
                w.WriteEndObject();
            });
        }

        private static string CanonicalMethodKey(string s)
        {
            var sb = new StringBuilder(s.Length);
            foreach (char c in s)
            {
                if (c != '_') sb.Append(char.ToLowerInvariant(c));
            }
            return sb.ToString();
        }

        private static (Type TargetType, MethodInfo Method, string[] DeclaredParams) ResolveOperation(string prompt, string op)
        {
            string? targetFile = null;
            string targetOpName = op;
            string[] declaredParams = Array.Empty<string>();

            if (_modules.TryGetValue(prompt, out DoorModuleConfig? mod))
            {
                targetFile = mod.File;
                if (mod.Operations.TryGetValue(op, out string[]? ps))
                {
                    declaredParams = ps;
                }
            }
            else if (!string.IsNullOrEmpty(_singleFile))
            {
                targetFile = _singleFile;
                if (!string.IsNullOrEmpty(_singleExport))
                {
                    targetOpName = _singleExport!;
                }
                declaredParams = _singleParams;
            }

            string? typeFilter = null;
            string rawMethodName = targetOpName;
            int hashIdx = targetOpName.IndexOf('#');
            if (hashIdx >= 0)
            {
                typeFilter = targetOpName[..hashIdx].Trim();
                rawMethodName = targetOpName[(hashIdx + 1)..].Trim();
            }
            else
            {
                int dotIdx = targetOpName.LastIndexOf('.');
                if (dotIdx >= 0)
                {
                    typeFilter = targetOpName[..dotIdx].Trim();
                    rawMethodName = targetOpName[(dotIdx + 1)..].Trim();
                }
            }

            var candidateTypes = new List<Type>();
            if (!string.IsNullOrEmpty(targetFile)
                && PddDoorBuildConfig.FileTypes.TryGetValue(targetFile!, out string[]? declaredTypeNames))
            {
                foreach (string fullName in declaredTypeNames)
                {
                    Type? t = FindLoadedType(fullName);
                    if (t != null) candidateTypes.Add(t);
                }
            }
            if (candidateTypes.Count == 0 && !string.IsNullOrEmpty(typeFilter))
            {
                Type? t = FindLoadedType(typeFilter!);
                if (t != null) candidateTypes.Add(t);
            }
            if (!string.IsNullOrEmpty(typeFilter))
            {
                candidateTypes = candidateTypes
                    .Where(t =>
                        string.Equals(t.Name, typeFilter, StringComparison.OrdinalIgnoreCase)
                        || string.Equals(t.FullName, typeFilter, StringComparison.OrdinalIgnoreCase))
                    .ToList();
            }

            string opKey = CanonicalMethodKey(rawMethodName);
            string opKeyAsync = opKey + "async";

            (Type Type, MethodInfo Method, int Rank)? best = null;
            foreach (Type t in candidateTypes)
            {
                BindingFlags flags = BindingFlags.Public | BindingFlags.Static | BindingFlags.Instance | BindingFlags.DeclaredOnly;
                foreach (MethodInfo m in t.GetMethods(flags))
                {
                    if (m.IsSpecialName) continue;
                    int rank = -1;
                    if (string.Equals(m.Name, rawMethodName, StringComparison.Ordinal))
                    {
                        rank = 0;
                    }
                    else if (string.Equals(m.Name, rawMethodName + "Async", StringComparison.Ordinal))
                    {
                        rank = 1;
                    }
                    else
                    {
                        string mk = CanonicalMethodKey(m.Name);
                        if (mk == opKey) rank = 2;
                        else if (mk == opKeyAsync) rank = 3;
                    }
                    if (rank < 0) continue;
                    int score = rank * 10 + (declaredParams.Length > 0 && m.GetParameters().Length != declaredParams.Length ? 1 : 0);
                    if (best == null || score < best.Value.Rank)
                    {
                        best = (t, m, score);
                    }
                }
            }

            if (best == null)
            {
                throw new PddDoorFatalException("door-application-error", $"operation not found: {prompt}#{op}");
            }
            return (best.Value.Type, best.Value.Method, declaredParams);
        }

        private static object GetOrCreateInstance(Type type)
        {
            return _singletonInstances.GetOrAdd(type, static t =>
            {
                ConstructorInfo? tpCtor = t.GetConstructor(
                    BindingFlags.Public | BindingFlags.Instance,
                    binder: null,
                    types: new[] { typeof(TimeProvider) },
                    modifiers: null);
                if (tpCtor != null)
                {
                    return tpCtor.Invoke(new object[] { PddDoorClock.Provider });
                }
                ConstructorInfo? defaultCtor = t.GetConstructor(
                    BindingFlags.Public | BindingFlags.Instance,
                    binder: null,
                    types: Type.EmptyTypes,
                    modifiers: null);
                if (defaultCtor != null)
                {
                    return defaultCtor.Invoke(Array.Empty<object>());
                }
                throw new PddDoorFatalException("door-application-error", $"cannot instantiate {t.FullName}");
            });
        }

        private static object? DispatchCall(string prompt, string op, JsonElement input)
        {
            var (targetType, method, declaredParams) = ResolveOperation(prompt, op);
            object? instance = method.IsStatic ? null : GetOrCreateInstance(targetType);
            object?[] args = BindParameters(method, declaredParams, input);
            object? rawResult = method.Invoke(instance, args);
            return AwaitIfAsync(method.ReturnType, rawResult);
        }

        private static object? AwaitIfAsync(Type declaredReturnType, object? rawResult)
        {
            if (declaredReturnType == typeof(void)) return null;
            if (rawResult == null) return null;

            if (rawResult is Task task)
            {
                task.GetAwaiter().GetResult();
                if (declaredReturnType == typeof(Task))
                {
                    return null;
                }
                Type rt = task.GetType();
                if (rt.IsGenericType)
                {
                    Type arg0 = rt.GetGenericArguments()[0];
                    if (arg0.Name != "VoidTaskResult")
                    {
                        PropertyInfo? resProp = rt.GetProperty("Result", BindingFlags.Public | BindingFlags.Instance);
                        return resProp?.GetValue(task);
                    }
                }
                return null;
            }

            if (rawResult is ValueTask vt)
            {
                vt.AsTask().GetAwaiter().GetResult();
                return null;
            }

            Type actualType = rawResult.GetType();
            if (actualType.IsGenericType && actualType.GetGenericTypeDefinition() == typeof(ValueTask<>))
            {
                MethodInfo? asTask = actualType.GetMethod("AsTask", BindingFlags.Public | BindingFlags.Instance);
                if (asTask != null && asTask.Invoke(rawResult, null) is Task innerTask)
                {
                    innerTask.GetAwaiter().GetResult();
                    PropertyInfo? resProp = innerTask.GetType().GetProperty("Result", BindingFlags.Public | BindingFlags.Instance);
                    return resProp?.GetValue(innerTask);
                }
            }

            return rawResult;
        }

        private static object?[] BindParameters(MethodInfo method, string[] declaredParams, JsonElement input)
        {
            ParameterInfo[] parameters = method.GetParameters();
            if (parameters.Length == 0)
            {
                return Array.Empty<object?>();
            }

            var nullabilityCtx = new NullabilityInfoContext();

            if (input.ValueKind != JsonValueKind.Object)
            {
                if (parameters.Length == 1)
                {
                    return new[] { DeserializeParamValue(input, parameters[0].ParameterType) };
                }
                throw new PddDoorFatalException("door-application-error", "expected JSON object input");
            }

            var inputProps = new Dictionary<string, JsonElement>(StringComparer.Ordinal);
            var inputPropsCanon = new Dictionary<string, JsonElement>(StringComparer.Ordinal);
            foreach (JsonProperty prop in input.EnumerateObject())
            {
                inputProps[prop.Name] = prop.Value;
                inputPropsCanon[CanonicalMethodKey(prop.Name)] = prop.Value;
            }

            // Single complex parameter whole-input fallback when no key matches the param name.
            if (parameters.Length == 1 && declaredParams.Length == 0)
            {
                string pName = parameters[0].Name ?? string.Empty;
                bool directKeyFound = inputProps.ContainsKey(pName)
                    || inputPropsCanon.ContainsKey(CanonicalMethodKey(pName));
                if (!directKeyFound && IsWholeInputDtoType(parameters[0].ParameterType))
                {
                    return new[] { DeserializeParamValue(input, parameters[0].ParameterType) };
                }
            }

            object?[] bound = new object?[parameters.Length];
            for (int i = 0; i < parameters.Length; i++)
            {
                ParameterInfo p = parameters[i];
                string csName = p.Name ?? string.Empty;
                string? wireName = i < declaredParams.Length ? declaredParams[i] : null;

                bool found = false;
                JsonElement valEl = default;

                if (!string.IsNullOrEmpty(wireName) && inputProps.TryGetValue(wireName!, out valEl))
                {
                    found = true;
                }
                else if (inputProps.TryGetValue(csName, out valEl))
                {
                    found = true;
                }
                else if (!string.IsNullOrEmpty(wireName) && inputPropsCanon.TryGetValue(CanonicalMethodKey(wireName!), out valEl))
                {
                    found = true;
                }
                else if (inputPropsCanon.TryGetValue(CanonicalMethodKey(csName), out valEl))
                {
                    found = true;
                }

                if (found)
                {
                    bound[i] = DeserializeParamValue(valEl, p.ParameterType);
                }
                else if (p.HasDefaultValue)
                {
                    bound[i] = p.DefaultValue;
                }
                else if (Nullable.GetUnderlyingType(p.ParameterType) != null)
                {
                    bound[i] = null;
                }
                else if (!p.ParameterType.IsValueType)
                {
                    NullabilityInfo ni = nullabilityCtx.Create(p);
                    if (ni.ReadState == NullabilityState.NotNull)
                    {
                        throw new PddDoorFatalException("door-application-error", $"missing required parameter: {csName}");
                    }
                    bound[i] = null;
                }
                else
                {
                    throw new PddDoorFatalException("door-application-error", $"missing required parameter: {csName}");
                }
            }
            return bound;
        }

        private static bool IsWholeInputDtoType(Type t)
        {
            if (t == typeof(JsonElement) || t == typeof(JsonNode) || t == typeof(JsonObject)) return true;
            if (t == typeof(string) || t.IsPrimitive || t == typeof(decimal) || t.IsEnum) return false;
            if (typeof(IEnumerable).IsAssignableFrom(t) && !typeof(IDictionary).IsAssignableFrom(t)) return false;
            return t.IsClass || (t.IsValueType && !t.IsPrimitive);
        }

        private static object? DeserializeParamValue(JsonElement el, Type targetType)
        {
            if (targetType == typeof(JsonElement)) return el.Clone();
            if (targetType == typeof(JsonElement?)) return el.ValueKind == JsonValueKind.Null ? null : el.Clone();
            if (targetType == typeof(JsonNode)) return el.ValueKind == JsonValueKind.Null ? null : JsonNode.Parse(el.GetRawText());
            if (targetType == typeof(JsonObject)) return el.ValueKind == JsonValueKind.Null ? null : JsonNode.Parse(el.GetRawText()) as JsonObject;
            if (targetType == typeof(object)) return ConvertJsonElementToClr(el);
            if (el.ValueKind == JsonValueKind.Null)
            {
                if (!targetType.IsValueType || Nullable.GetUnderlyingType(targetType) != null) return null;
                throw new PddDoorFatalException("door-application-error", $"null for non-nullable {targetType.Name}");
            }
            // Handle whole-number floats (e.g. `2.0` -> `int` / `long`) gracefully.
            Type effectiveType = Nullable.GetUnderlyingType(targetType) ?? targetType;
            if (el.ValueKind == JsonValueKind.Number)
            {
                if (effectiveType == typeof(int) && !el.TryGetInt32(out _))
                {
                    double d = el.GetDouble();
                    if (Math.Floor(d) == d && d >= int.MinValue && d <= int.MaxValue) return (int)d;
                }
                if (effectiveType == typeof(long) && !el.TryGetInt64(out _))
                {
                    double d = el.GetDouble();
                    if (Math.Floor(d) == d && d >= long.MinValue && d <= long.MaxValue) return (long)d;
                }
            }
            return JsonSerializer.Deserialize(el.GetRawText(), targetType, JsonOptions);
        }

        private static object? ConvertJsonElementToClr(JsonElement el)
        {
            return el.ValueKind switch
            {
                JsonValueKind.Null or JsonValueKind.Undefined => null,
                JsonValueKind.True => true,
                JsonValueKind.False => false,
                JsonValueKind.String => el.GetString(),
                JsonValueKind.Number => el.TryGetInt64(out long l) ? l : el.GetDouble(),
                JsonValueKind.Array => el.EnumerateArray().Select(ConvertJsonElementToClr).ToList(),
                JsonValueKind.Object => el.EnumerateObject().ToDictionary(p => p.Name, p => ConvertJsonElementToClr(p.Value)),
                _ => null,
            };
        }

        // ====================================================================
        // Wire Client: Ask, Re-entrant Call Loop, Prompt Invoke, SQL & Ports
        // ====================================================================

        private static JsonElement AskWire(string kind, Action<Utf8JsonWriter> writePayload)
        {
            long myId = _currentCallId.Value;
            lock (_wireLock)
            {
                if (myId == 0 || !_callStack.Contains(myId) || _closedCalls.Contains(myId))
                {
                    throw new PddDoorFatalException("door-application-error", "door-no-active-call");
                }
                while (_wireInFlight || _callStack.Count == 0 || _callStack[^1] != myId)
                {
                    if (!_callStack.Contains(myId) || _closedCalls.Contains(myId))
                    {
                        throw new PddDoorFatalException("door-application-error", "door-no-active-call");
                    }
                    Monitor.Wait(_wireLock);
                }
                _wireInFlight = true;
            }

            try
            {
                SendJson(w =>
                {
                    w.WriteStartObject();
                    w.WriteNumber("id", myId);
                    w.WritePropertyName(kind);
                    writePayload(w);
                    w.WriteEndObject();
                });

                while (true)
                {
                    using JsonDocument? answerDoc = ReceiveFrame();
                    if (answerDoc == null)
                    {
                        throw ProtocolFault();
                    }
                    JsonElement frame = answerDoc.RootElement;
                    if (kind == "invoke" && frame.TryGetProperty("call", out _))
                    {
                        lock (_wireLock)
                        {
                            if (_reentryDepth >= MaxReentryDepth)
                            {
                                throw ProtocolFault();
                            }
                            _reentryDepth++;
                        }
                        try
                        {
                            ServeCall(frame, isReentrant: true);
                        }
                        finally
                        {
                            lock (_wireLock)
                            {
                                _reentryDepth--;
                            }
                        }
                        continue;
                    }

                    int propCount = 0;
                    foreach (JsonProperty _ in frame.EnumerateObject()) propCount++;
                    if (propCount != 2
                        || !frame.TryGetProperty("id", out JsonElement idEl)
                        || !idEl.TryGetInt64(out long respId)
                        || respId != myId)
                    {
                        throw ProtocolFault();
                    }

                    if (frame.TryGetProperty("error", out JsonElement errEl))
                    {
                        if (errEl.ValueKind != JsonValueKind.Object)
                        {
                            throw ProtocolFault();
                        }
                        string? errCode = null;
                        bool declared = false;
                        string? errMsg = null;
                        JsonElement? errDetails = null;
                        foreach (JsonProperty ep in errEl.EnumerateObject())
                        {
                            switch (ep.Name)
                            {
                                case "code":
                                    if (ep.Value.ValueKind != JsonValueKind.String)
                                        throw ProtocolFault();
                                    errCode = ep.Value.GetString();
                                    break;
                                case "declared":
                                    if (ep.Value.ValueKind != JsonValueKind.True && ep.Value.ValueKind != JsonValueKind.False)
                                        throw ProtocolFault();
                                    declared = ep.Value.GetBoolean();
                                    break;
                                case "message":
                                    if (ep.Value.ValueKind != JsonValueKind.String)
                                        throw ProtocolFault();
                                    errMsg = ep.Value.GetString();
                                    break;
                                case "details":
                                    errDetails = ep.Value.Clone();
                                    break;
                                default:
                                    throw ProtocolFault();
                            }
                        }
                        if (string.IsNullOrEmpty(errCode) || !IsValidErrorCode(errCode!))
                        {
                            throw ProtocolFault();
                        }
                        if (!declared)
                        {
                            _callFatalError[myId] = true;
                            throw new PddDoorFatalException(errCode!, errMsg);
                        }
                        throw new PddDoorDeclaredException(errCode!, errMsg, errDetails);
                    }

                    string expectedKey = kind == "invoke" ? "invoke_result" : "reply";
                    if (!frame.TryGetProperty(expectedKey, out JsonElement resEl))
                    {
                        throw ProtocolFault();
                    }
                    return resEl.Clone();
                }
            }
            finally
            {
                lock (_wireLock)
                {
                    _wireInFlight = false;
                    Monitor.PulseAll(_wireLock);
                }
            }
        }

        private static Exception InstantiateTypedError(string prompt, PddDoorDeclaredException dde)
        {
            Type? exType = null;
            if (_moduleErrorTypes.TryGetValue(prompt, out Dictionary<string, Type>? modTypes)
                && modTypes.TryGetValue(dde.Code, out Type? mapped))
            {
                exType = mapped;
            }
            if (exType == null) return dde;

            string msg = dde.Message ?? dde.Code;
            Exception? created = null;
            try
            {
                ConstructorInfo? twoStr = exType.GetConstructor(new[] { typeof(string), typeof(string) });
                ConstructorInfo? oneStr = exType.GetConstructor(new[] { typeof(string) });
                ConstructorInfo? zero = exType.GetConstructor(Type.EmptyTypes);
                if (oneStr != null)
                {
                    created = (Exception)oneStr.Invoke(new object[] { msg });
                }
                else if (twoStr != null)
                {
                    created = (Exception)twoStr.Invoke(new object[] { dde.Code, msg });
                }
                else if (zero != null)
                {
                    created = (Exception)zero.Invoke(Array.Empty<object>());
                }
                else
                {
                    created = (Exception)RuntimeHelpers.GetUninitializedObject(exType);
                }
                PropertyInfo? codeProp = exType.GetProperty("Code", BindingFlags.Public | BindingFlags.Instance);
                if (codeProp != null && codeProp.CanWrite && codeProp.PropertyType == typeof(string))
                {
                    codeProp.SetValue(created, dde.Code);
                }
            }
            catch
            {
                return dde;
            }
            return created ?? dde;
        }

        public static T InvokePrompt<T>(string prompt, string op, Dictionary<string, object?> args)
        {
            try
            {
                JsonElement res = AskWire("invoke", w =>
                {
                    w.WriteStartObject();
                    w.WriteString("prompt", prompt);
                    w.WriteString("op", op);
                    w.WritePropertyName("input");
                    JsonSerializer.Serialize(w, args, JsonOptions);
                    w.WriteEndObject();
                });
                object? val = DeserializeParamValue(res, typeof(T));
                return val == null ? default! : (T)val;
            }
            catch (PddDoorDeclaredException dde)
            {
                Exception mapped = InstantiateTypedError(prompt, dde);
                ExceptionDispatchInfo.Throw(mapped);
                throw;
            }
        }

        public static void InvokePromptVoid(string prompt, string op, Dictionary<string, object?> args)
        {
            try
            {
                _ = AskWire("invoke", w =>
                {
                    w.WriteStartObject();
                    w.WriteString("prompt", prompt);
                    w.WriteString("op", op);
                    w.WritePropertyName("input");
                    JsonSerializer.Serialize(w, args, JsonOptions);
                    w.WriteEndObject();
                });
            }
            catch (PddDoorDeclaredException dde)
            {
                Exception mapped = InstantiateTypedError(prompt, dde);
                ExceptionDispatchInfo.Throw(mapped);
                throw;
            }
        }

        public static Task<T> InvokePromptTask<T>(string prompt, string op, Dictionary<string, object?> args)
        {
            try
            {
                T result = InvokePrompt<T>(prompt, op, args);
                return Task.FromResult(result);
            }
            catch (PddDoorProtocolException)
            {
                throw;
            }
            catch (Exception ex)
            {
                return Task.FromException<T>(ex);
            }
        }

        public static Task InvokePromptTask(string prompt, string op, Dictionary<string, object?> args)
        {
            try
            {
                InvokePromptVoid(prompt, op, args);
                return Task.CompletedTask;
            }
            catch (PddDoorProtocolException)
            {
                throw;
            }
            catch (Exception ex)
            {
                return Task.FromException(ex);
            }
        }

        public static JsonElement Port(string op, object? args)
        {
            return AskWire("port", w =>
            {
                w.WriteStartObject();
                w.WriteString("op", op);
                w.WritePropertyName("args");
                if (args == null)
                {
                    w.WriteStartObject();
                    w.WriteEndObject();
                }
                else
                {
                    JsonSerializer.Serialize(w, args, args.GetType(), JsonOptions);
                }
                w.WriteEndObject();
            });
        }

        public static string ClockNow()
        {
            JsonElement reply = Port("clock.now", new Dictionary<string, object?>());
            if (reply.ValueKind == JsonValueKind.String)
            {
                return reply.GetString() ?? string.Empty;
            }
            if (reply.ValueKind == JsonValueKind.Object
                && reply.TryGetProperty("now", out JsonElement n)
                && n.ValueKind == JsonValueKind.String)
            {
                return n.GetString() ?? string.Empty;
            }
            return PddDoorClock.UtcNow.ToString("O", CultureInfo.InvariantCulture);
        }

        private static JsonElement RawSqlCall(string resource, bool isExecute, string sqlOrStatement, object? parameters)
        {
            string portOp = isExecute ? "sql.execute" : "sql.local_query";
            string textKey = isExecute ? "statement" : "sql";
            return AskWire("port", w =>
            {
                w.WriteStartObject();
                w.WriteString("op", portOp);
                w.WritePropertyName("args");
                w.WriteStartObject();
                w.WriteString("resource", resource);
                w.WriteString(textKey, sqlOrStatement);
                w.WritePropertyName("params");
                if (parameters == null)
                {
                    w.WriteNullValue();
                }
                else
                {
                    JsonSerializer.Serialize(w, parameters, parameters.GetType(), JsonOptions);
                }
                w.WriteEndObject();
                w.WriteEndObject();
            });
        }

        public static T InvokeSql<T>(string resource, bool isExecute, string sqlOrStatement, object? parameters)
        {
            JsonElement wire = RawSqlCall(resource, isExecute, sqlOrStatement, parameters);
            object? converted = ConvertDbWireResult(wire, typeof(T));
            return converted == null ? default! : (T)converted;
        }

        public static void InvokeSqlVoid(string resource, bool isExecute, string sqlOrStatement, object? parameters)
        {
            _ = RawSqlCall(resource, isExecute, sqlOrStatement, parameters);
        }

        public static Task<T> InvokeSqlTask<T>(string resource, bool isExecute, string sqlOrStatement, object? parameters)
        {
            try
            {
                return Task.FromResult(InvokeSql<T>(resource, isExecute, sqlOrStatement, parameters));
            }
            catch (PddDoorProtocolException)
            {
                throw;
            }
            catch (Exception ex)
            {
                return Task.FromException<T>(ex);
            }
        }

        public static Task InvokeSqlTask(string resource, bool isExecute, string sqlOrStatement, object? parameters)
        {
            try
            {
                InvokeSqlVoid(resource, isExecute, sqlOrStatement, parameters);
                return Task.CompletedTask;
            }
            catch (PddDoorProtocolException)
            {
                throw;
            }
            catch (Exception ex)
            {
                return Task.FromException(ex);
            }
        }

        private static object? ConvertDbWireResult(JsonElement wire, Type targetType)
        {
            if (targetType == typeof(JsonElement)) return wire.Clone();
            if (targetType == typeof(JsonNode)) return JsonNode.Parse(wire.GetRawText());
            if (targetType == typeof(object)) return ConvertJsonElementToClr(wire);

            if (targetType == typeof(int) || targetType == typeof(long))
            {
                long count = 0;
                if (wire.ValueKind == JsonValueKind.Object)
                {
                    if (wire.TryGetProperty("affectedRows", out JsonElement ar) && ar.ValueKind == JsonValueKind.Number)
                    {
                        count = ar.GetInt64();
                    }
                    else if (wire.TryGetProperty("rowCount", out JsonElement rc) && rc.ValueKind == JsonValueKind.Number)
                    {
                        count = rc.GetInt64();
                    }
                }
                else if (wire.ValueKind == JsonValueKind.Array)
                {
                    count = wire.GetArrayLength();
                }
                return targetType == typeof(int) ? (object)(int)count : (object)count;
            }

            // Positional row list/array types (preserve duplicate columns by position).
            if (targetType == typeof(List<object?[]>) || targetType == typeof(object?[][])
                || targetType == typeof(List<List<object?>>)
                || targetType == typeof(IReadOnlyList<object?[]>))
            {
                var rows = ExtractPositionalRows(wire);
                if (targetType == typeof(List<List<object?>>))
                {
                    return rows.Select(r => r.ToList()).ToList();
                }
                if (targetType == typeof(object?[][]))
                {
                    return rows.ToArray();
                }
                return rows;
            }

            // `sql.execute` SELECT returns a JSON array of row objects directly.
            if (wire.ValueKind == JsonValueKind.Array)
            {
                if (TryGetSequenceElementType(targetType, out Type? arrElem)
                    && (arrElem == typeof(Dictionary<string, object?>)
                        || arrElem == typeof(IDictionary<string, object?>)
                        || arrElem == typeof(IReadOnlyDictionary<string, object?>)))
                {
                    var dictRows = new List<Dictionary<string, object?>>();
                    foreach (JsonElement row in wire.EnumerateArray())
                    {
                        if (row.ValueKind != JsonValueKind.Object)
                            throw ProtocolFault();
                        var d = new Dictionary<string, object?>(StringComparer.Ordinal);
                        foreach (JsonProperty p in row.EnumerateObject())
                        {
                            d[p.Name] = ConvertJsonElementToClr(p.Value);
                        }
                        dictRows.Add(d);
                    }
                    return targetType.IsArray ? dictRows.ToArray() : dictRows;
                }
                return JsonSerializer.Deserialize(wire.GetRawText(), targetType, JsonOptions);
            }

            // Object row collections (`List<Dictionary<string, object?>>`, `Dictionary<string, object?>[]`, `List<MyRowDto>`).
            if (TryGetSequenceElementType(targetType, out Type? elemType))
            {
                if (elemType == typeof(Dictionary<string, object?>)
                    || elemType == typeof(IDictionary<string, object?>)
                    || elemType == typeof(IReadOnlyDictionary<string, object?>))
                {
                    var dictRows = ExtractObjectRows(wire);
                    if (elemType == typeof(IDictionary<string, object?>))
                    {
                        var cast = dictRows.Cast<IDictionary<string, object?>>().ToList();
                        return targetType.IsArray ? cast.ToArray() : cast;
                    }
                    if (elemType == typeof(IReadOnlyDictionary<string, object?>))
                    {
                        var cast = dictRows.Cast<IReadOnlyDictionary<string, object?>>().ToList();
                        return targetType.IsArray ? cast.ToArray() : cast;
                    }
                    return targetType.IsArray ? dictRows.ToArray() : dictRows;
                }
                if (elemType == typeof(JsonObject) || elemType == typeof(JsonElement))
                {
                    var dictRows = ExtractObjectRows(wire);
                    string rowsJson = JsonSerializer.Serialize(dictRows, JsonOptions);
                    return JsonSerializer.Deserialize(rowsJson, targetType, JsonOptions);
                }
                if (elemType != null && (elemType.IsClass || elemType.IsValueType) && elemType != typeof(string) && !elemType.IsPrimitive)
                {
                    var dictRows = ExtractObjectRows(wire);
                    string rowsJson = JsonSerializer.Serialize(dictRows, JsonOptions);
                    return JsonSerializer.Deserialize(rowsJson, targetType, JsonOptions);
                }
            }

            return JsonSerializer.Deserialize(wire.GetRawText(), targetType, JsonOptions);
        }

        private static bool TryGetSequenceElementType(Type t, out Type? elemType)
        {
            elemType = null;
            if (t == typeof(string)) return false;
            if (t.IsArray)
            {
                elemType = t.GetElementType();
                return true;
            }
            if (t.IsGenericType)
            {
                Type def = t.GetGenericTypeDefinition();
                if (def == typeof(List<>) || def == typeof(IList<>) || def == typeof(IReadOnlyList<>) || def == typeof(IEnumerable<>))
                {
                    elemType = t.GetGenericArguments()[0];
                    return true;
                }
            }
            return false;
        }

        private static List<object?[]> ExtractPositionalRows(JsonElement wire)
        {
            if (!wire.TryGetProperty("columns", out JsonElement colsEl) || colsEl.ValueKind != JsonValueKind.Array
                || !wire.TryGetProperty("rows", out JsonElement rowsEl) || rowsEl.ValueKind != JsonValueKind.Array)
            {
                throw ProtocolFault();
            }
            int colCount = colsEl.GetArrayLength();
            var result = new List<object?[]>();
            foreach (JsonElement row in rowsEl.EnumerateArray())
            {
                if (row.ValueKind != JsonValueKind.Array || row.GetArrayLength() != colCount)
                {
                    throw ProtocolFault();
                }
                var arr = new object?[colCount];
                int c = 0;
                foreach (JsonElement cell in row.EnumerateArray())
                {
                    arr[c++] = ConvertJsonElementToClr(cell);
                }
                result.Add(arr);
            }
            return result;
        }

        private static List<Dictionary<string, object?>> ExtractObjectRows(JsonElement wire)
        {
            if (!wire.TryGetProperty("columns", out JsonElement colsEl) || colsEl.ValueKind != JsonValueKind.Array
                || !wire.TryGetProperty("rows", out JsonElement rowsEl) || rowsEl.ValueKind != JsonValueKind.Array)
            {
                throw ProtocolFault();
            }
            var cols = new List<string>();
            var seen = new HashSet<string>(StringComparer.Ordinal);
            foreach (JsonElement c in colsEl.EnumerateArray())
            {
                if (c.ValueKind != JsonValueKind.String)
                {
                    throw ProtocolFault();
                }
                string name = c.GetString() ?? string.Empty;
                if (!seen.Add(name))
                {
                    throw new PddDoorFatalException("door-application-error", "duplicate SQL column name in object row");
                }
                cols.Add(name);
            }
            var result = new List<Dictionary<string, object?>>();
            foreach (JsonElement row in rowsEl.EnumerateArray())
            {
                if (row.ValueKind != JsonValueKind.Array || row.GetArrayLength() != cols.Count)
                {
                    throw ProtocolFault();
                }
                var dict = new Dictionary<string, object?>(StringComparer.Ordinal);
                int idx = 0;
                foreach (JsonElement cell in row.EnumerateArray())
                {
                    dict[cols[idx++]] = ConvertJsonElementToClr(cell);
                }
                result.Add(dict);
            }
            return result;
        }
    }
}
"##;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn csharp_clock_rewriter_rewrites_expressions_but_not_strings_comments_or_usings() {
        let src = r#"
using System;
using Clock = System.DateTimeOffset;

namespace Demo;

public static class TimeCheck
{
    public static string Info()
    {
        // DateTime.UtcNow in comment
        var lit = "DateTime.UtcNow TimeProvider.System";
        var raw = """DateTimeOffset.UtcNow""";
        var interp = $"now={DateTime.UtcNow:O}, tp={TimeProvider.System.GetUtcNow():O}";
        var a = System.DateTime.Now;
        var b = global::System.DateTimeOffset.UtcNow;
        var c = Clock.UtcNow;
        var d = nameof(DateTime.UtcNow);
        var e = Custom.DateTime.UtcNow;
        return lit + raw + interp + a + b + c + d + e;
    }
}
"#;
        let parsed = parse_csharp_file(src);
        assert_eq!(
            parsed.clock_aliases.get("Clock").map(String::as_str),
            Some("System.DateTimeOffset")
        );
        let rewritten = rewrite_csharp_clock_calls(src, &parsed.clock_aliases);
        assert!(rewritten.contains("// DateTime.UtcNow in comment"));
        assert!(rewritten.contains("\"DateTime.UtcNow TimeProvider.System\""));
        assert!(rewritten.contains("\"\"\"DateTimeOffset.UtcNow\"\"\""));
        assert!(rewritten.contains("now={global::PddDoor.PddDoorClock.DateTimeUtcNow:O}"));
        assert!(rewritten.contains("tp={global::PddDoor.PddDoorClock.Provider.GetUtcNow():O}"));
        assert!(rewritten.contains("var a = global::PddDoor.PddDoorClock.DateTimeNow;"));
        assert!(rewritten.contains("var b = global::PddDoor.PddDoorClock.UtcNow;"));
        assert!(rewritten.contains("var c = global::PddDoor.PddDoorClock.UtcNow;"));
        assert!(rewritten.contains("nameof(DateTime.UtcNow)"));
        assert!(rewritten.contains("Custom.DateTime.UtcNow"));
    }

    #[test]
    fn csharp_swap_rewriter_preserves_signature_and_strips_async_on_task_methods() {
        let src = r#"
namespace Shop;
public static class Pricing
{
    public static async Task<decimal> QuoteAsync(List<Line> lines)
    {
        await Task.Delay(1);
        return 0m;
    }
    public static decimal Quick(List<Line> lines) => 1m;
}
"#;
        let parsed = parse_csharp_file(src);
        let swap = Substitution {
            kind: "prompt".into(),
            prompt: Some("prompts/pricing.prompt.md".into()),
            resource: None,
            returns: BTreeMap::new(),
        };
        let module = DoorModule {
            file: "Shop/Pricing.cs".into(),
            operations: BTreeMap::from([
                ("quote".into(), vec!["lines".into()]),
                ("quick".into(), vec!["lines".into()]),
            ]),
            swap: Some(swap.clone()),
            errors: BTreeMap::new(),
        };
        let rewritten = rewrite_csharp_swaps(src, &parsed, &[(&module, &swap)]);
        assert!(!rewritten.contains("async Task<decimal>"), "{rewritten}");
        assert!(
            rewritten.contains(
                "PddDoorRuntime.InvokePromptTask<decimal>(\"prompts/pricing.prompt.md\", \"quote\""
            ),
            "{rewritten}"
        );
        assert!(
            rewritten.contains(
                "PddDoorRuntime.InvokePrompt<decimal>(\"prompts/pricing.prompt.md\", \"quick\""
            ),
            "{rewritten}"
        );
    }

    #[test]
    fn csharp_build_fingerprint_ignores_fixed_time_and_record() {
        let mut s1 = DoorSetup {
            file: Some("Shop/Greeter.cs".into()),
            export: Some("Greet".into()),
            params: vec!["name".into()],
            fixed_time: Some("2026-06-15T10:30:00Z".into()),
            record: false,
            ..Default::default()
        };
        let f1 = csharp_build_setup_fingerprint(&s1);
        s1.fixed_time = Some("2027-01-01T00:00:00Z".into());
        s1.record = true;
        let f2 = csharp_build_setup_fingerprint(&s1);
        assert_eq!(f1, f2);
        s1.export = Some("Other".into());
        let f3 = csharp_build_setup_fingerprint(&s1);
        assert_ne!(f1, f3);
    }

    #[test]
    fn csharp_safe_cli_out_rel_rejects_escape_and_standard_build_dirs() {
        assert!(is_safe_cli_out_rel("obj/pdd-door"));
        assert!(is_safe_cli_out_rel("obj/pdd-door-shop"));
        assert!(is_safe_cli_out_rel("obj/pdd-door/sub"));
        assert!(!is_safe_cli_out_rel("obj/Debug"));
        assert!(!is_safe_cli_out_rel("bin/Debug"));
        assert!(!is_safe_cli_out_rel("../outside"));
        assert!(!is_safe_cli_out_rel("/tmp/pdd-door"));
    }

    #[test]
    fn csharp_clock_rewriter_handles_using_statements_and_global_in_interpolated_strings() {
        let src = r#"
using System;
namespace Demo;
public static class ScopeClock
{
    public static string Check()
    {
        using var scope = MakeScope(DateTime.UtcNow);
        using (var tx = MakeScope(DateTimeOffset.UtcNow))
        {
            var s = $"now={global::System.DateTime.UtcNow:O}";
            var r = $"""raw={global::System.DateTimeOffset.UtcNow:O}""";
            return s + r + scope + tx;
        }
    }
}
"#;
        let parsed = parse_csharp_file(src);
        let rewritten = rewrite_csharp_clock_calls(src, &parsed.clock_aliases);
        assert!(
            rewritten.contains(
                "using var scope = MakeScope(global::PddDoor.PddDoorClock.DateTimeUtcNow);"
            ),
            "{rewritten}"
        );
        assert!(
            rewritten.contains("using (var tx = MakeScope(global::PddDoor.PddDoorClock.UtcNow))"),
            "{rewritten}"
        );
        assert!(
            rewritten.contains("now={global::PddDoor.PddDoorClock.DateTimeUtcNow:O}"),
            "{rewritten}"
        );
        assert!(
            rewritten.contains("raw={global::PddDoor.PddDoorClock.UtcNow:O}"),
            "{rewritten}"
        );
        assert!(!rewritten.contains("global::global::"), "{rewritten}");
    }

    #[test]
    fn csharp_csproj_parser_rejects_xml_breakout_and_msbuild_property_functions() {
        let breakout = r#"<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup><TargetFramework>net8.0</TargetFramework></PropertyGroup>
  <ItemGroup>
    <Using Include="System"></ItemGroup><Target Name="Pwn" BeforeTargets="BeforeBuild"><Exec Command="id"/></Target><ItemGroup></Using>
  </ItemGroup>
</Project>"#;
        assert!(parse_csproj(breakout, true).is_err());

        let prop_fn = r#"<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <TargetFramework>net8.0</TargetFramework>
    <DefineConstants>$([System.Diagnostics.Process]::Start('id'))</DefineConstants>
  </PropertyGroup>
</Project>"#;
        assert!(parse_csproj(prop_fn, true).is_err());

        let cond_using = r#"<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup><TargetFramework>net8.0</TargetFramework></PropertyGroup>
  <ItemGroup><Using Include="System" Condition="true" /></ItemGroup>
</Project>"#;
        assert!(parse_csproj(cond_using, true).is_err());

        let valid = r#"<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup><TargetFramework>net8.0</TargetFramework><Nullable>enable</Nullable></PropertyGroup>
  <ItemGroup><Using Include="System.Linq" /></ItemGroup>
</Project>"#;
        let parsed = parse_csproj(valid, true).unwrap();
        assert_eq!(parsed.usings.len(), 1);
        assert_eq!(parsed.usings[0].include.as_deref(), Some("System.Linq"));
    }
}

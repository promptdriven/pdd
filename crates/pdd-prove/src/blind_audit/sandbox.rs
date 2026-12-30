// Prompt: prompts/cli/blind-audit.prompt.md

//! OS-enforced clean sandbox (`mkdtemp`), symlink-safe repo surface collection,
//! anti-laundering `--base REF` git-tree reading, `--export-bundle`, and
//! cached receipt verification for `pdd prove`.

use super::{
    is_safe_blind_rel_path, select_blind_surface, verify_blind_audit_receipt, BlindSurfaceEntry,
    BlindSurfaceManifest, BlindSurfaceSelection, ReceiptVerification, BLIND_AUDIT_CACHE_REL_PATH,
    BLIND_SURFACE_MANIFEST_SCHEMA,
};
use pdd_infra::fs_safe::{
    open_options_nofollow, read_safe_utf8, write_atomic_private, DEFAULT_MAX_FILE_BYTES,
};
use pdd_infra::git::{git_exec, resolve_commit};
use pdd_infra::glob_regex::sha256_hex;
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs::{self, OpenOptions};
use std::io::Read;
use std::path::{Component, Path, PathBuf};
use tempfile::TempDir;

pub const MAX_BLIND_FILE_BYTES: usize = 4 * 1024 * 1024;
const MAX_WALK_DEPTH: usize = 16;

/// Directories whose interiors are always mechanically excluded at ANY depth;
/// record a single representative marker entry without walking giant build/git/worktree trees.
const PRUNE_ANY_DEPTH_DIRS: &[&str] = &[
    ".git",
    ".pdd",
    ".worktrees",
    "node_modules",
    "target",
    ".venv",
    "venv",
    "vendor",
    "dist",
    "build",
    "__pycache__",
    ".next",
    "prompts",
    "src",
];

fn is_allowlisted_root_dir(name: &str, include_stories: bool) -> bool {
    let low = name.to_ascii_lowercase();
    matches!(low.as_str(), "docs" | "contracts" | "product" | "landing")
        || (include_stories && name == "user_stories")
}

#[derive(Debug, Clone)]
pub struct BlindAuditError {
    pub code: &'static str,
    pub exit_code: i32,
    pub message: String,
}

impl BlindAuditError {
    pub fn usage(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            exit_code: 2,
            message: message.into(),
        }
    }
    pub fn io(message: impl Into<String>) -> Self {
        Self {
            code: "io_error",
            exit_code: 1,
            message: message.into(),
        }
    }
}

/// Collected public deliverables and their verified file bytes.
pub struct CollectedBlindSurface {
    pub selection: BlindSurfaceSelection,
    pub file_bytes: BTreeMap<String, Vec<u8>>,
    pub head_sha: Option<String>,
}

/// Collects candidate entries from the working tree (symlink-safe, never following symlinks)
/// or from a pinned Git commit (`--base REF`) for anti-laundering grounding.
pub fn collect_repo_blind_surface(
    repo_root: &Path,
    base_ref: Option<&str>,
    include_stories: bool,
) -> Result<CollectedBlindSurface, BlindAuditError> {
    let head_sha = resolve_commit(repo_root, "HEAD");
    if let Some(git_ref) = base_ref.map(str::trim).filter(|s| !s.is_empty()) {
        return collect_from_git_ref(repo_root, git_ref, include_stories, head_sha);
    }
    collect_from_working_tree(repo_root, include_stories, head_sha)
}

fn collect_from_git_ref(
    repo_root: &Path,
    git_ref: &str,
    include_stories: bool,
    head_sha: Option<String>,
) -> Result<CollectedBlindSurface, BlindAuditError> {
    let resolved = resolve_commit(repo_root, git_ref).ok_or_else(|| {
        BlindAuditError::usage(
            "invalid_base_ref",
            format!("Could not resolve --base ref \"{git_ref}\" in this Git repository."),
        )
    })?;

    let tree = git_exec(repo_root, &["ls-tree", "-r", "-l", "-z", &resolved]);
    if !tree.ok() {
        return Err(BlindAuditError::usage(
            "invalid_base_ref",
            format!("git ls-tree failed for --base \"{git_ref}\"."),
        ));
    }

    let mut raw_entries: Vec<BlindSurfaceEntry> = Vec::new();
    for rec in tree.stdout_utf8().split('\0') {
        if rec.is_empty() {
            continue;
        }
        let Some((meta_part, path_part)) = rec.split_once('\t') else {
            continue;
        };
        let fields: Vec<&str> = meta_part.split_whitespace().collect();
        let mode = fields.first().copied().unwrap_or("");
        let obj_type = fields.get(1).copied().unwrap_or("");
        let size_bytes = fields
            .get(3)
            .and_then(|s| s.parse::<u64>().ok())
            .unwrap_or(0);
        if obj_type != "blob" {
            continue;
        }
        let is_symlink = mode == "120000";
        raw_entries.push(BlindSurfaceEntry {
            path: path_part.to_string(),
            is_symlink,
            size_bytes,
            sha256: String::new(),
        });
    }

    // First pass selects admitted paths before reading blob bytes via `git show`.
    let pre = select_blind_surface(&raw_entries, include_stories);
    let mut file_bytes = BTreeMap::new();
    let mut enriched_entries: Vec<BlindSurfaceEntry> = Vec::with_capacity(raw_entries.len());

    let admitted_set: std::collections::BTreeSet<&str> =
        pre.included_paths.iter().map(String::as_str).collect();
    for mut entry in raw_entries {
        if admitted_set.contains(entry.path.as_str()) {
            let spec = format!("{resolved}:{}", entry.path);
            let show = git_exec(repo_root, &["show", &spec]);
            if !show.ok() {
                return Err(BlindAuditError::io(format!(
                    "git show failed for \"{spec}\"."
                )));
            }
            let bytes = show.stdout_utf8().into_bytes();
            if bytes.len() > MAX_BLIND_FILE_BYTES {
                return Err(BlindAuditError::io(format!(
                    "Public deliverable \"{}\" exceeds {} byte limit.",
                    entry.path, MAX_BLIND_FILE_BYTES
                )));
            }
            entry.size_bytes = bytes.len() as u64;
            entry.sha256 = sha256_hex(&bytes);
            file_bytes.insert(entry.path.clone(), bytes);
        }
        enriched_entries.push(entry);
    }

    let selection = select_blind_surface(&enriched_entries, include_stories);
    Ok(CollectedBlindSurface {
        selection,
        file_bytes,
        head_sha,
    })
}

fn read_regular_nofollow_bytes(path: &Path) -> Result<Option<Vec<u8>>, BlindAuditError> {
    let meta = match fs::symlink_metadata(path) {
        Ok(m) => m,
        Err(_) => return Ok(None),
    };
    if meta.file_type().is_symlink() || !meta.file_type().is_file() {
        return Ok(None);
    }
    let mut opts = OpenOptions::new();
    opts.read(true);
    open_options_nofollow(&mut opts);
    let mut file = match opts.open(path) {
        Ok(f) => f,
        Err(_) => return Ok(None),
    };
    let fmeta = file
        .metadata()
        .map_err(|e| BlindAuditError::io(e.to_string()))?;
    if !fmeta.is_file() {
        return Ok(None);
    }
    let mut buf = Vec::new();
    let mut limited = (&mut file).take((MAX_BLIND_FILE_BYTES + 1) as u64);
    limited
        .read_to_end(&mut buf)
        .map_err(|e| BlindAuditError::io(e.to_string()))?;
    if buf.len() > MAX_BLIND_FILE_BYTES {
        buf.truncate(MAX_BLIND_FILE_BYTES);
    }
    Ok(Some(buf))
}

fn collect_from_working_tree(
    repo_root: &Path,
    include_stories: bool,
    head_sha: Option<String>,
) -> Result<CollectedBlindSurface, BlindAuditError> {
    let canonical_root = fs::canonicalize(repo_root).unwrap_or_else(|_| repo_root.to_path_buf());
    let mut raw_entries: Vec<BlindSurfaceEntry> = Vec::new();
    let mut file_bytes: BTreeMap<String, Vec<u8>> = BTreeMap::new();

    let mut stack: Vec<(String, usize)> = vec![(String::new(), 0)];
    while let Some((rel_dir, depth)) = stack.pop() {
        if depth > MAX_WALK_DEPTH {
            continue;
        }
        let abs_dir = if rel_dir.is_empty() {
            repo_root.to_path_buf()
        } else {
            repo_root.join(&rel_dir)
        };
        let Ok(read_dir) = fs::read_dir(&abs_dir) else {
            continue;
        };
        let mut children: Vec<_> = read_dir.flatten().collect();
        children.sort_by_key(|e| e.file_name());

        for child in children {
            let name = child.file_name().to_string_lossy().into_owned();
            let rel = if rel_dir.is_empty() {
                name.clone()
            } else {
                format!("{rel_dir}/{name}")
            };
            let abs = child.path();
            let Ok(meta) = fs::symlink_metadata(&abs) else {
                continue;
            };
            if meta.file_type().is_symlink() {
                raw_entries.push(BlindSurfaceEntry {
                    path: rel,
                    is_symlink: true,
                    size_bytes: 0,
                    sha256: String::new(),
                });
                continue;
            }
            if meta.file_type().is_dir() {
                // Prune heavy/excluded directories at EVERY depth, and at depth 0 skip any
                // top-level directory that can never match the blind-surface allowlist so
                // large monorepos never crawl `node_modules`, `.venv`, `.worktrees`, etc.
                let prune_here = PRUNE_ANY_DEPTH_DIRS
                    .iter()
                    .any(|d| name.eq_ignore_ascii_case(d))
                    || (depth == 0 && !is_allowlisted_root_dir(&name, include_stories))
                    || (depth == 1 && rel_dir.eq_ignore_ascii_case("product"));
                if prune_here {
                    raw_entries.push(BlindSurfaceEntry {
                        path: format!("{rel}/__dir__"),
                        is_symlink: false,
                        size_bytes: 0,
                        sha256: String::new(),
                    });
                    continue;
                }
                stack.push((rel, depth + 1));
                continue;
            }
            if !meta.file_type().is_file() {
                continue;
            }

            // Double-check candidate classification before reading file bytes so we never even
            // read internal code, secrets, or tests into memory.
            let probe_entry = BlindSurfaceEntry {
                path: rel.clone(),
                is_symlink: false,
                size_bytes: meta.len(),
                sha256: String::new(),
            };
            let probe_sel =
                select_blind_surface(std::slice::from_ref(&probe_entry), include_stories);
            if probe_sel.included_paths.is_empty() {
                raw_entries.push(probe_entry);
                continue;
            }

            // Verify canonical path remains strictly inside repo_root (defense-in-depth).
            if let Ok(real_file) = fs::canonicalize(&abs) {
                if !real_file.starts_with(&canonical_root) {
                    raw_entries.push(BlindSurfaceEntry {
                        path: rel,
                        is_symlink: true,
                        size_bytes: 0,
                        sha256: String::new(),
                    });
                    continue;
                }
            }

            match read_regular_nofollow_bytes(&abs)? {
                Some(bytes) => {
                    let digest = sha256_hex(&bytes);
                    let len = bytes.len() as u64;
                    file_bytes.insert(rel.clone(), bytes);
                    raw_entries.push(BlindSurfaceEntry {
                        path: rel,
                        is_symlink: false,
                        size_bytes: len,
                        sha256: digest,
                    });
                }
                None => {
                    raw_entries.push(BlindSurfaceEntry {
                        path: rel,
                        is_symlink: true,
                        size_bytes: 0,
                        sha256: String::new(),
                    });
                }
            }
        }
    }

    let selection = select_blind_surface(&raw_entries, include_stories);
    Ok(CollectedBlindSurface {
        selection,
        file_bytes,
        head_sha,
    })
}

/// Sets read-only permissions on every file and directory inside `dir` (deepest first).
fn lock_dir_readonly(dir: &Path) -> std::io::Result<()> {
    let mut dirs = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(cur) = stack.pop() {
        dirs.push(cur.clone());
        if let Ok(rd) = fs::read_dir(&cur) {
            for entry in rd.flatten() {
                let p = entry.path();
                if let Ok(meta) = fs::symlink_metadata(&p) {
                    if meta.file_type().is_symlink() {
                        continue;
                    }
                    if meta.is_dir() {
                        stack.push(p);
                    } else if meta.is_file() {
                        set_readonly_file(&p)?;
                    }
                }
            }
        }
    }
    // Lock subdirectories deepest-first, then the root sandbox directory.
    dirs.sort_by_key(|a| std::cmp::Reverse(a.components().count()));
    for d in dirs {
        set_readonly_dir(&d)?;
    }
    Ok(())
}

fn set_readonly_file(path: &Path) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(path, fs::Permissions::from_mode(0o444))
    }
    #[cfg(not(unix))]
    {
        let mut perms = fs::metadata(path)?.permissions();
        perms.set_readonly(true);
        fs::set_permissions(path, perms)
    }
}

fn set_readonly_dir(path: &Path) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(path, fs::Permissions::from_mode(0o555))
    }
    #[cfg(not(unix))]
    {
        let _ = path;
        Ok(())
    }
}

/// Recursively restores writable permissions so read-only temp sandboxes delete cleanly
/// on Linux, macOS, and Windows.
pub fn make_tree_writable(dir: &Path) {
    let mut stack = vec![dir.to_path_buf()];
    while let Some(cur) = stack.pop() {
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let _ = fs::set_permissions(&cur, fs::Permissions::from_mode(0o700));
        }
        #[cfg(not(unix))]
        {
            if let Ok(meta) = fs::metadata(&cur) {
                let mut perms = meta.permissions();
                perms.set_readonly(false);
                let _ = fs::set_permissions(&cur, perms);
            }
        }
        if let Ok(rd) = fs::read_dir(&cur) {
            for entry in rd.flatten() {
                let p = entry.path();
                if let Ok(meta) = fs::symlink_metadata(&p) {
                    if meta.file_type().is_symlink() {
                        continue;
                    }
                    if meta.is_dir() {
                        stack.push(p);
                    } else {
                        #[cfg(unix)]
                        {
                            use std::os::unix::fs::PermissionsExt;
                            let _ = fs::set_permissions(&p, fs::Permissions::from_mode(0o600));
                        }
                        #[cfg(not(unix))]
                        {
                            let mut perms = meta.permissions();
                            perms.set_readonly(false);
                            let _ = fs::set_permissions(&p, perms);
                        }
                    }
                }
            }
        }
    }
}

/// OS-enforced read-only temporary workspace holding ONLY public consumer deliverables
/// and live `_discovered/` black-box outputs. Restores permissions before deletion on drop.
pub struct ReadonlyBlindSandbox {
    temp_dir: Option<TempDir>,
    root_path: PathBuf,
}

impl ReadonlyBlindSandbox {
    pub fn materialize(
        manifest: &BlindSurfaceManifest,
        file_bytes: &BTreeMap<String, Vec<u8>>,
        discovered_files: &BTreeMap<String, Vec<u8>>,
    ) -> Result<Self, BlindAuditError> {
        let temp_dir = tempfile::Builder::new()
            .prefix("pdd-blind-audit-")
            .tempdir()
            .map_err(|e| BlindAuditError::io(format!("Failed to create blind sandbox: {e}")))?;
        let root_path = temp_dir.path().to_path_buf();

        for f in &manifest.files {
            if !is_safe_blind_rel_path(&f.path) {
                return Err(BlindAuditError::io(format!(
                    "Refused unsafe path \"{}\" while materializing blind sandbox.",
                    f.path
                )));
            }
            let Some(bytes) = file_bytes.get(&f.path) else {
                continue;
            };
            let dest = root_path.join(&f.path);
            if let Some(parent) = dest.parent() {
                fs::create_dir_all(parent).map_err(|e| BlindAuditError::io(e.to_string()))?;
            }
            fs::write(&dest, bytes).map_err(|e| BlindAuditError::io(e.to_string()))?;
        }

        if !discovered_files.is_empty() {
            let disc_root = root_path.join("_discovered");
            fs::create_dir_all(&disc_root).map_err(|e| BlindAuditError::io(e.to_string()))?;
            for (name, bytes) in discovered_files {
                if !is_safe_blind_rel_path(name) {
                    continue;
                }
                let dest = disc_root.join(name);
                if let Some(parent) = dest.parent() {
                    fs::create_dir_all(parent).map_err(|e| BlindAuditError::io(e.to_string()))?;
                }
                fs::write(&dest, bytes).map_err(|e| BlindAuditError::io(e.to_string()))?;
            }
        }

        verify_materialized_isolation(&root_path, manifest)?;
        lock_dir_readonly(&root_path).map_err(|e| {
            make_tree_writable(&root_path);
            BlindAuditError::io(format!("Failed to lock blind sandbox read-only: {e}"))
        })?;

        Ok(Self {
            temp_dir: Some(temp_dir),
            root_path,
        })
    }

    pub fn path(&self) -> &Path {
        &self.root_path
    }
}

impl Drop for ReadonlyBlindSandbox {
    fn drop(&mut self) {
        make_tree_writable(&self.root_path);
        let _ = self.temp_dir.take();
    }
}

/// Independent post-materialization audit walk proving ZERO excluded files, ZERO symlinks,
/// and ZERO `.git` / `src` / `tests` / `prompts` entries exist on disk inside the blind sandbox.
pub fn verify_materialized_isolation(
    sandbox_root: &Path,
    manifest: &BlindSurfaceManifest,
) -> Result<(), BlindAuditError> {
    let expected: std::collections::BTreeSet<&str> =
        manifest.files.iter().map(|f| f.path.as_str()).collect();
    let mut stack = vec![String::new()];
    while let Some(rel_dir) = stack.pop() {
        let abs = if rel_dir.is_empty() {
            sandbox_root.to_path_buf()
        } else {
            sandbox_root.join(&rel_dir)
        };
        let rd = fs::read_dir(&abs).map_err(|e| BlindAuditError::io(e.to_string()))?;
        for entry in rd.flatten() {
            let name = entry.file_name().to_string_lossy().into_owned();
            let rel = if rel_dir.is_empty() {
                name.clone()
            } else {
                format!("{rel_dir}/{name}")
            };
            let meta = fs::symlink_metadata(entry.path())
                .map_err(|e| BlindAuditError::io(e.to_string()))?;
            if meta.file_type().is_symlink() {
                return Err(BlindAuditError::io(format!(
                    "Isolation violation: symlink \"{rel}\" detected inside blind sandbox."
                )));
            }
            if meta.is_dir() {
                if name.eq_ignore_ascii_case(".git")
                    || name.eq_ignore_ascii_case(".pdd")
                    || name.eq_ignore_ascii_case("src")
                    || name.eq_ignore_ascii_case("prompts")
                {
                    return Err(BlindAuditError::io(format!(
                        "Isolation violation: forbidden directory \"{rel}\" detected inside blind sandbox."
                    )));
                }
                stack.push(rel);
                continue;
            }
            if rel.starts_with("_discovered/") || rel == "blind_surface_manifest.json" {
                continue;
            }
            if !expected.contains(rel.as_str()) {
                return Err(BlindAuditError::io(format!(
                    "Isolation violation: unexpected file \"{rel}\" detected inside blind sandbox."
                )));
            }
        }
    }
    Ok(())
}

#[cfg(target_os = "macos")]
fn is_macos_system_temp_symlink(probe: &Path) -> bool {
    let expected_target = match probe.to_str() {
        Some("/tmp") => Some(Path::new("/private/tmp")),
        Some("/var") => Some(Path::new("/private/var")),
        _ => None,
    };
    expected_target
        .is_some_and(|expected| fs::canonicalize(probe).is_ok_and(|canon| canon == expected))
}

#[cfg(not(target_os = "macos"))]
fn is_macos_system_temp_symlink(_probe: &Path) -> bool {
    false
}

/// Returns true ONLY for well-known OS-managed canonical system temp prefixes
/// (such as macOS `/tmp -> /private/tmp` and `/var -> /private/var`, or strict
/// top-level prefixes of `std::env::temp_dir()`). Any user-created symlink
/// beneath `/tmp/...`, `TMPDIR`, or the workspace is still rejected.
fn is_allowed_os_temp_symlink_prefix(probe: &Path, resolved: &Path) -> bool {
    if probe == resolved {
        return false;
    }
    let os_tmp = std::env::temp_dir();
    (os_tmp.starts_with(probe) && probe != os_tmp && probe.components().count() <= 2)
        || is_macos_system_temp_symlink(probe)
}

/// Validates a user-supplied output path (`--export-bundle` or `--receipt-out`) against NUL,
/// `..` traversal, `.git` segments, and symlink ancestors/targets.
pub fn validate_safe_output_path(cwd: &Path, raw: &str) -> Result<PathBuf, BlindAuditError> {
    let trimmed = raw.trim();
    if trimmed.is_empty()
        || trimmed
            .chars()
            .any(|c| (c as u32) <= 0x1f || (c as u32) == 0x7f)
    {
        return Err(BlindAuditError::usage(
            "unsafe_export_path",
            "Output path must be non-empty without control characters.",
        ));
    }
    let p = Path::new(trimmed);
    for comp in p.components() {
        match comp {
            Component::ParentDir => {
                return Err(BlindAuditError::usage(
                    "unsafe_export_path",
                    format!("Refusing path containing parent traversal (`..`): \"{trimmed}\"."),
                ));
            }
            Component::Normal(seg) if seg == ".git" => {
                return Err(BlindAuditError::usage(
                    "unsafe_export_path",
                    format!("Refusing output path inside `.git`: \"{trimmed}\"."),
                ));
            }
            _ => {}
        }
    }
    let resolved = if p.is_absolute() {
        p.to_path_buf()
    } else {
        cwd.join(p)
    };
    // Verify no existing ancestor or target component is a symlink (allowing only
    // well-known OS system temp prefixes like macOS `/tmp -> /private/tmp` and
    // `/var -> /private/var`, never any symlink beneath them).
    let mut probe = PathBuf::new();
    for comp in resolved.components() {
        probe.push(comp);
        if let Ok(meta) = fs::symlink_metadata(&probe) {
            if meta.file_type().is_symlink()
                && !is_allowed_os_temp_symlink_prefix(&probe, &resolved)
            {
                return Err(BlindAuditError::usage(
                    "unsafe_export_path",
                    format!(
                        "Refusing symlink component in output path: \"{}\".",
                        probe.display()
                    ),
                ));
            }
        }
    }
    Ok(resolved)
}

/// Exports the mechanically isolated blind bundle + `blind_surface_manifest.json` for inspection.
pub fn export_blind_bundle(
    manifest: &BlindSurfaceManifest,
    file_bytes: &BTreeMap<String, Vec<u8>>,
    discovered_files: &BTreeMap<String, Vec<u8>>,
    cwd: &Path,
    raw_export_path: &str,
) -> Result<PathBuf, BlindAuditError> {
    let dest_root = validate_safe_output_path(cwd, raw_export_path)?;
    if dest_root.exists() {
        let meta =
            fs::symlink_metadata(&dest_root).map_err(|e| BlindAuditError::io(e.to_string()))?;
        if meta.file_type().is_symlink() || !meta.is_dir() {
            return Err(BlindAuditError::usage(
                "unsafe_export_path",
                format!(
                    "--export-bundle target \"{}\" exists and is not a regular directory.",
                    dest_root.display()
                ),
            ));
        }
        let non_empty = fs::read_dir(&dest_root)
            .map_err(|e| BlindAuditError::io(e.to_string()))?
            .next()
            .is_some();
        if non_empty {
            return Err(BlindAuditError::usage(
                "unsafe_export_path",
                format!(
                    "--export-bundle target \"{}\" must be a new or empty directory.",
                    dest_root.display()
                ),
            ));
        }
    } else {
        fs::create_dir_all(&dest_root).map_err(|e| BlindAuditError::io(e.to_string()))?;
    }

    for f in &manifest.files {
        let Some(bytes) = file_bytes.get(&f.path) else {
            continue;
        };
        let dest = dest_root.join(&f.path);
        if let Some(parent) = dest.parent() {
            fs::create_dir_all(parent).map_err(|e| BlindAuditError::io(e.to_string()))?;
        }
        fs::write(&dest, bytes).map_err(|e| BlindAuditError::io(e.to_string()))?;
    }
    if !discovered_files.is_empty() {
        let disc_root = dest_root.join("_discovered");
        fs::create_dir_all(&disc_root).map_err(|e| BlindAuditError::io(e.to_string()))?;
        for (name, bytes) in discovered_files {
            if !is_safe_blind_rel_path(name) {
                continue;
            }
            let dest = disc_root.join(name);
            if let Some(parent) = dest.parent() {
                fs::create_dir_all(parent).map_err(|e| BlindAuditError::io(e.to_string()))?;
            }
            fs::write(&dest, bytes).map_err(|e| BlindAuditError::io(e.to_string()))?;
        }
    }
    let manifest_json =
        serde_json::to_string_pretty(manifest).map_err(|e| BlindAuditError::io(e.to_string()))?;
    fs::write(
        dest_root.join("blind_surface_manifest.json"),
        format!("{manifest_json}\n"),
    )
    .map_err(|e| BlindAuditError::io(e.to_string()))?;

    verify_materialized_isolation(&dest_root, manifest)?;
    Ok(dest_root)
}

/// Atomically writes the cached blind-audit receipt to `.pdd/cache/blind-audit.json`.
pub fn persist_cached_receipt(
    repo_root: &Path,
    report_json: &str,
) -> Result<PathBuf, BlindAuditError> {
    let path = repo_root.join(BLIND_AUDIT_CACHE_REL_PATH);
    write_atomic_private(&path, report_json.as_bytes(), 0o700, 0o600)
        .map_err(|e| BlindAuditError::io(format!("Failed to write blind-audit receipt: {e}")))?;
    Ok(path)
}

#[derive(Debug, Clone)]
pub struct CachedBlindAuditStatus {
    pub verification: ReceiptVerification,
    pub file_count: Option<u64>,
    pub head_sha: Option<String>,
    pub outcome: Option<String>,
}

/// Loads `.pdd/cache/blind-audit.json` (if present) and verifies it against the current HEAD
/// and freshly recomputed working-tree `blind_surface_manifest.sha256` for `pdd prove`.
pub fn load_and_verify_cached_receipt(
    repo_root: &Path,
    current_head_sha: &str,
) -> Option<CachedBlindAuditStatus> {
    let raw = read_safe_utf8(
        repo_root,
        BLIND_AUDIT_CACHE_REL_PATH,
        DEFAULT_MAX_FILE_BYTES,
    )?;
    let parsed: Option<Value> = serde_json::from_str(&raw).ok();
    let include_stories = parsed
        .as_ref()
        .and_then(|v| v.get("include_stories"))
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let live = collect_repo_blind_surface(repo_root, None, include_stories).ok()?;
    let verification = verify_blind_audit_receipt(
        parsed.as_ref(),
        current_head_sha,
        &live.selection.manifest.sha256,
    );
    let obj = parsed.as_ref().and_then(Value::as_object);
    let file_count = obj
        .and_then(|o| o.get("blind_surface_manifest"))
        .and_then(Value::as_object)
        .filter(|m| {
            m.get("schema_version").and_then(Value::as_str) == Some(BLIND_SURFACE_MANIFEST_SCHEMA)
        })
        .and_then(|m| m.get("file_count"))
        .and_then(Value::as_u64);
    let head_sha = obj
        .and_then(|o| o.get("head_sha"))
        .and_then(Value::as_str)
        .map(String::from);
    let outcome = obj
        .and_then(|o| o.get("summary"))
        .and_then(Value::as_object)
        .and_then(|s| s.get("outcome"))
        .and_then(Value::as_str)
        .map(String::from);
    Some(CachedBlindAuditStatus {
        verification,
        file_count,
        head_sha,
        outcome,
    })
}

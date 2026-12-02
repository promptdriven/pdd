use crate::path::{is_canonical_repo_path, sanitize_one_line};
use std::fs::{self, DirBuilder, File, OpenOptions};
use std::io::Read;
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt, PermissionsExt};

pub fn set_unix_mode(path: &Path, mode: u32) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        fs::set_permissions(path, fs::Permissions::from_mode(mode))
    }
    #[cfg(not(unix))]
    {
        let _ = (path, mode);
        Ok(())
    }
}

fn set_file_unix_mode(file: &File, mode: u32) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        file.set_permissions(fs::Permissions::from_mode(mode))
    }
    #[cfg(not(unix))]
    {
        let _ = (file, mode);
        Ok(())
    }
}

fn open_options_nofollow_nonblock(opts: &mut OpenOptions) -> &mut OpenOptions {
    #[cfg(unix)]
    {
        opts.custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
    }
    #[cfg(not(unix))]
    {
        opts
    }
}

pub fn open_options_mode(opts: &mut OpenOptions, mode: u32) -> &mut OpenOptions {
    #[cfg(unix)]
    {
        opts.mode(mode)
    }
    #[cfg(not(unix))]
    {
        let _ = mode;
        opts
    }
}

pub fn open_options_nofollow(opts: &mut OpenOptions) -> &mut OpenOptions {
    #[cfg(unix)]
    {
        opts.custom_flags(libc::O_NOFOLLOW)
    }
    #[cfg(not(unix))]
    {
        opts
    }
}

fn metadata_dev_ino(meta: &fs::Metadata) -> (u64, u64) {
    #[cfg(unix)]
    {
        (meta.dev(), meta.ino())
    }
    #[cfg(not(unix))]
    {
        let _ = meta;
        (0, 0)
    }
}

pub fn metadata_uid(meta: &fs::Metadata) -> u32 {
    #[cfg(unix)]
    {
        meta.uid()
    }
    #[cfg(not(unix))]
    {
        let _ = meta;
        0
    }
}

pub fn metadata_mode(meta: &fs::Metadata) -> u32 {
    #[cfg(unix)]
    {
        meta.permissions().mode() & 0o777
    }
    #[cfg(not(unix))]
    {
        let _ = meta;
        0o644
    }
}

pub fn is_executable_metadata(meta: &fs::Metadata) -> bool {
    #[cfg(unix)]
    {
        meta.is_file() && (meta.permissions().mode() & 0o111) != 0
    }
    #[cfg(not(unix))]
    {
        meta.is_file()
    }
}

#[allow(dead_code)]
pub(crate) fn is_eloop(err: &std::io::Error) -> bool {
    #[cfg(unix)]
    {
        err.raw_os_error() == Some(libc::ELOOP)
    }
    #[cfg(not(unix))]
    {
        let _ = err;
        false
    }
}

pub fn symlink_path(src: &Path, dst: &Path) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(src, dst)
    }
    #[cfg(windows)]
    {
        if src.is_dir() {
            std::os::windows::fs::symlink_dir(src, dst)
        } else {
            std::os::windows::fs::symlink_file(src, dst)
        }
    }
}
use std::path::{Path, PathBuf};

pub const DEFAULT_MAX_FILE_BYTES: usize = 2 * 1024 * 1024;
pub const HEAD_BYTES: usize = 4096;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReadStatus {
    Ok(Vec<u8>),
    Missing,
    Symlink,
    NonFile,
    TooLarge,
    IoError(String),
}

fn verify_repo_path_segments(
    root: &Path,
    rel_path: &str,
) -> Result<(PathBuf, Option<(u64, u64)>), ReadStatus> {
    let mut cur = root.to_path_buf();
    let parts: Vec<&str> = rel_path.split('/').collect();
    let mut observed: Option<(u64, u64)> = None;
    for (idx, part) in parts.iter().enumerate() {
        cur.push(part);
        let meta = match fs::symlink_metadata(&cur) {
            Ok(m) => m,
            Err(err) => {
                if matches!(
                    err.kind(),
                    std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory
                ) {
                    return Err(ReadStatus::Missing);
                }
                return Err(ReadStatus::IoError(sanitize_one_line(
                    &err.to_string(),
                    200,
                )));
            }
        };
        if meta.file_type().is_symlink() {
            return Err(ReadStatus::Symlink);
        }
        let is_last = idx + 1 == parts.len();
        if is_last {
            if !meta.file_type().is_file() {
                return Err(ReadStatus::NonFile);
            }
            observed = Some(metadata_dev_ino(&meta));
        } else if !meta.file_type().is_dir() {
            return Err(ReadStatus::NonFile);
        }
    }
    Ok((cur, observed))
}

fn open_nofollow_regular(path: &Path) -> Result<File, ReadStatus> {
    let mut opts = OpenOptions::new();
    opts.read(true);
    open_options_nofollow_nonblock(&mut opts);
    opts.open(path).map_err(|err| {
        if is_eloop(&err) {
            ReadStatus::Symlink
        } else if matches!(
            err.kind(),
            std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory
        ) {
            ReadStatus::Missing
        } else {
            ReadStatus::IoError(sanitize_one_line(&err.to_string(), 200))
        }
    })
}

fn read_bounded_file(
    mut file: File,
    observed: Option<(u64, u64)>,
    limit: usize,
    truncate: bool,
) -> ReadStatus {
    let meta = match file.metadata() {
        Ok(m) => m,
        Err(err) => return ReadStatus::IoError(sanitize_one_line(&err.to_string(), 200)),
    };
    if !meta.file_type().is_file() {
        return ReadStatus::NonFile;
    }
    if let Some((dev, ino)) = observed {
        if metadata_dev_ino(&meta) != (dev, ino) {
            return ReadStatus::Symlink;
        }
    }
    let file_size = meta.len() as usize;
    if !truncate && file_size > limit {
        return ReadStatus::TooLarge;
    }
    let cap = if truncate {
        file_size.min(limit)
    } else {
        file_size.min(limit.saturating_add(1))
    };
    let mut buf = Vec::with_capacity(cap);
    let read_limit = if truncate {
        limit as u64
    } else {
        (limit as u64).saturating_add(1)
    };
    if let Err(err) = file.by_ref().take(read_limit).read_to_end(&mut buf) {
        return ReadStatus::IoError(sanitize_one_line(&err.to_string(), 200));
    }
    if !truncate && buf.len() > limit {
        return ReadStatus::TooLarge;
    }
    ReadStatus::Ok(buf)
}

pub fn read_regular_bytes(root: &Path, rel_path: &str, limit: usize, truncate: bool) -> ReadStatus {
    if !is_canonical_repo_path(rel_path) {
        return ReadStatus::Missing;
    }
    let (cur, observed) = match verify_repo_path_segments(root, rel_path) {
        Ok(v) => v,
        Err(status) => return status,
    };
    let file = match open_nofollow_regular(&cur) {
        Ok(f) => f,
        Err(status) => return status,
    };
    read_bounded_file(file, observed, limit, truncate)
}

pub fn read_safe_utf8(root: &Path, rel_path: &str, max_bytes: usize) -> Option<String> {
    match read_regular_bytes(root, rel_path, max_bytes, false) {
        ReadStatus::Ok(bytes) => {
            if bytes.contains(&0) {
                return None;
            }
            Some(String::from_utf8_lossy(&bytes).into_owned())
        }
        _ => None,
    }
}

pub fn read_safe_head_utf8(root: &Path, rel_path: &str, limit: usize) -> Option<String> {
    match read_regular_bytes(root, rel_path, limit, true) {
        ReadStatus::Ok(bytes) => {
            if bytes.contains(&0) {
                return None;
            }
            Some(String::from_utf8_lossy(&bytes).into_owned())
        }
        _ => None,
    }
}

pub fn read_bounded_utf8(
    file_path: &Path,
    max_bytes: usize,
    no_follow: bool,
) -> Result<String, String> {
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        let mut flags = libc::O_NONBLOCK;
        if no_follow {
            flags |= libc::O_NOFOLLOW;
        }
        opts.custom_flags(flags);
    }
    #[cfg(not(unix))]
    let _ = no_follow;
    let file = opts
        .open(file_path)
        .map_err(|err| format!("{}: {err}", file_path.display()))?;
    let meta = file
        .metadata()
        .map_err(|err| format!("{}: {err}", file_path.display()))?;
    if !meta.file_type().is_file() {
        return Err(format!("{}: expected a regular file.", file_path.display()));
    }
    if meta.len() as usize > max_bytes {
        return Err(format!(
            "{}: exceeds {max_bytes} byte read limit.",
            file_path.display()
        ));
    }
    let mut buf = Vec::new();
    file.take((max_bytes as u64).saturating_add(1))
        .read_to_end(&mut buf)
        .map_err(|err| format!("{}: {err}", file_path.display()))?;
    if buf.len() > max_bytes {
        return Err(format!(
            "{}: exceeds {max_bytes} byte read limit.",
            file_path.display()
        ));
    }
    String::from_utf8(buf).map_err(|err| format!("{}: invalid UTF-8: {err}", file_path.display()))
}

pub fn write_atomic(path: &Path, content: &[u8]) -> Result<(), String> {
    let parent = path
        .parent()
        .ok_or_else(|| format!("missing parent directory for {}", path.display()))?;
    fs::create_dir_all(parent).map_err(|e| format!("create_dir_all {}: {e}", parent.display()))?;
    let name = path
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("pdd-tmp");
    let tmp = parent.join(format!(".{name}.pdd-tmp-{}", std::process::id()));
    let mut opts = OpenOptions::new();
    opts.write(true).create(true).truncate(true);
    open_options_nofollow(&mut opts);
    let mut file = opts
        .open(&tmp)
        .map_err(|e| format!("open temp {}: {e}", tmp.display()))?;
    std::io::Write::write_all(&mut file, content)
        .map_err(|e| format!("write temp {}: {e}", tmp.display()))?;
    drop(file);
    fs::rename(&tmp, path).map_err(|e| {
        let _ = fs::remove_file(&tmp);
        format!("rename {} -> {}: {e}", tmp.display(), path.display())
    })
}

fn assert_dir_within(base_real: &Path, full_path: &Path, rel_path: &str) -> Result<(), String> {
    let parent = full_path
        .parent()
        .ok_or_else(|| format!("Refused escaping parent directory for overlay path: {rel_path}"))?;
    let dir_real = fs::canonicalize(parent)
        .map_err(|_| format!("Refused escaping parent directory for overlay path: {rel_path}"))?;
    if dir_real != base_real && !dir_real.starts_with(base_real) {
        return Err(format!(
            "Refused escaping parent directory for overlay path: {rel_path}"
        ));
    }
    Ok(())
}

fn walk_checked_segments(
    base_real: &Path,
    rel_path: &str,
    create_dirs: bool,
) -> Result<(PathBuf, Option<fs::Metadata>), String> {
    let parts: Vec<&str> = rel_path.split('/').collect();
    let mut cur = base_real.to_path_buf();
    for i in 0..parts.len().saturating_sub(1) {
        cur.push(parts[i]);
        let st = match fs::symlink_metadata(&cur) {
            Ok(m) => m,
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
                if !create_dirs {
                    return Ok((base_real.join(rel_path), None));
                }
                fs::create_dir(&cur).map_err(|e| format!("mkdir {}: {e}", cur.display()))?;
                fs::symlink_metadata(&cur).map_err(|e| format!("lstat {}: {e}", cur.display()))?
            }
            Err(err) => return Err(format!("lstat {}: {err}", cur.display())),
        };
        if st.file_type().is_symlink() || !st.file_type().is_dir() {
            return Err(format!(
                "Refused symlink or non-directory path segment: {}",
                parts[..=i].join("/")
            ));
        }
    }
    let full_path = cur.join(parts.last().copied().unwrap_or(""));
    assert_dir_within(base_real, &full_path, rel_path)?;
    let leaf = match fs::symlink_metadata(&full_path) {
        Ok(m) => {
            if m.file_type().is_symlink() {
                return Err(format!("Refused symlinked overlay path: {rel_path}"));
            }
            Some(m)
        }
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => None,
        Err(err) => return Err(format!("lstat {}: {err}", full_path.display())),
    };
    Ok((full_path, leaf))
}

pub fn copy_working_tree_overlay(
    root: &Path,
    worktree: &Path,
    rel_paths: &[String],
    delete_missing: bool,
) -> Result<Vec<String>, String> {
    let root_real = fs::canonicalize(root).map_err(|e| format!("canonicalize root: {e}"))?;
    let wt_real = fs::canonicalize(worktree).map_err(|e| format!("canonicalize worktree: {e}"))?;
    let mut mirrored = Vec::new();
    for rel in rel_paths {
        if !is_canonical_repo_path(rel) {
            return Err(format!("Unsafe overlay path: {rel}"));
        }
        let (src_full, src_leaf) = walk_checked_segments(&root_real, rel, false)?;
        let Some(src_meta) = src_leaf else {
            if delete_missing {
                let (dst_full, dst_leaf) = walk_checked_segments(&wt_real, rel, false)?;
                if let Some(dm) = dst_leaf {
                    if !dm.file_type().is_file() {
                        return Err(format!(
                            "Refused non-regular deletion target in worktree: {rel}"
                        ));
                    }
                    assert_dir_within(&wt_real, &dst_full, rel)?;
                    fs::remove_file(&dst_full)
                        .map_err(|e| format!("remove {}: {e}", dst_full.display()))?;
                    mirrored.push(rel.clone());
                }
            }
            continue;
        };
        if !src_meta.file_type().is_file() {
            return Err(format!("Refused non-regular overlay file: {rel}"));
        }
        assert_dir_within(&root_real, &src_full, rel)?;
        let mut ropts = OpenOptions::new();
        ropts.read(true);
        open_options_nofollow(&mut ropts);
        let mut rfile = ropts
            .open(&src_full)
            .map_err(|e| format!("open {rel}: {e}"))?;
        let rmeta = rfile.metadata().map_err(|e| format!("fstat {rel}: {e}"))?;
        if !rmeta.file_type().is_file() {
            return Err(format!("Overlay path changed to non-regular file: {rel}"));
        }
        let mode = metadata_mode(&rmeta);
        let mut bytes = Vec::new();
        rfile
            .read_to_end(&mut bytes)
            .map_err(|e| format!("read {rel}: {e}"))?;

        let (dst_full, dst_leaf) = walk_checked_segments(&wt_real, rel, true)?;
        if let Some(dm) = dst_leaf {
            if !dm.file_type().is_file() {
                return Err(format!(
                    "Refused non-regular destination in worktree: {rel}"
                ));
            }
        }
        assert_dir_within(&wt_real, &dst_full, rel)?;
        let mut wopts = OpenOptions::new();
        wopts.write(true).create(true).truncate(true);
        open_options_mode(&mut wopts, mode);
        open_options_nofollow(&mut wopts);
        let mut wfile: File = wopts
            .open(&dst_full)
            .map_err(|e| format!("open dest {rel}: {e}"))?;
        std::io::Write::write_all(&mut wfile, &bytes)
            .map_err(|e| format!("write dest {rel}: {e}"))?;
        let _ = set_file_unix_mode(&wfile, mode);
        assert_dir_within(&wt_real, &dst_full, rel)?;
        mirrored.push(rel.clone());
    }
    Ok(mirrored)
}

pub fn write_atomic_private(
    target_path: &Path,
    content: &[u8],
    dir_mode: u32,
    file_mode: u32,
) -> Result<(), String> {
    let parent = target_path
        .parent()
        .ok_or_else(|| format!("missing parent directory for {}", target_path.display()))?;
    ensure_dir_with_mode(parent, dir_mode)?;
    let tmp = sibling_temp_path(target_path);
    let write_res = (|| -> Result<(), String> {
        let mut fopts = OpenOptions::new();
        fopts.write(true).create_new(true);
        open_options_mode(&mut fopts, file_mode);
        open_options_nofollow(&mut fopts);
        let mut f = fopts
            .open(&tmp)
            .map_err(|e| format!("open {}: {e}", tmp.display()))?;
        std::io::Write::write_all(&mut f, content)
            .map_err(|e| format!("write {}: {e}", tmp.display()))?;
        let _ = set_file_unix_mode(&f, file_mode);
        drop(f);
        fs::rename(&tmp, target_path)
            .map_err(|e| format!("rename {} -> {}: {e}", tmp.display(), target_path.display()))?;
        let _ = set_unix_mode(target_path, file_mode);
        Ok(())
    })();
    if write_res.is_err() {
        let _ = fs::remove_file(&tmp);
    }
    write_res
}

/// Atomically create a directory with `0o700` mode bits at creation time (no `0755 -> 0700` window).
pub fn create_private_dir_atomic(dir: &Path, recursive: bool) -> std::io::Result<()> {
    let mut b = DirBuilder::new();
    b.recursive(recursive);
    #[cfg(unix)]
    b.mode(0o700);
    b.create(dir)
}

fn ensure_dir_with_mode(dir: &Path, mode: u32) -> Result<(), String> {
    if dir.exists() {
        return Ok(());
    }
    let mut b = DirBuilder::new();
    b.recursive(true);
    #[cfg(unix)]
    b.mode(mode);
    #[cfg(not(unix))]
    let _ = mode;
    b.create(dir)
        .map_err(|e| format!("mkdir {}: {e}", dir.display()))?;
    Ok(())
}

fn sibling_temp_path(target_path: &Path) -> PathBuf {
    let name = target_path
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("pdd");
    let unique = uuid::Uuid::new_v4();
    target_path.with_file_name(format!("{name}.{}.{unique}.tmp", std::process::id()))
}

pub fn resolve_pdd_state_base(env: &std::collections::BTreeMap<String, String>) -> PathBuf {
    if let Some(v) = env
        .get("PDD_STATE_DIR")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        return PathBuf::from(v);
    }
    if let Some(v) = env
        .get("XDG_STATE_HOME")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        return PathBuf::from(v).join("pdd");
    }
    let home = env
        .get("HOME")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .or_else(dirs::home_dir)
        .unwrap_or_else(|| PathBuf::from("."));
    home.join(".local").join("state").join("pdd")
}

pub fn short_hash(value: &str) -> String {
    crate::glob_regex::sha256_hex(value.as_bytes())[..20].to_string()
}

pub fn expand_home(value: &str, home: Option<&str>, require_home: bool) -> Result<String, String> {
    if value != "~" && !value.starts_with("~/") && !value.starts_with("~\\") {
        return Ok(value.to_string());
    }
    let resolved = home
        .filter(|h| !h.is_empty())
        .map(String::from)
        .or_else(|| {
            if require_home {
                None
            } else {
                dirs::home_dir().map(|p| p.to_string_lossy().into_owned())
            }
        });
    let Some(h) = resolved else {
        if require_home {
            return Err(format!(
                "expandHome({value:?}): HOME is required to expand tilde paths. Set HOME in the environment or pass an absolute path, then rerun the command."
            ));
        }
        return Ok(value.to_string());
    };
    if value == "~" {
        Ok(h)
    } else {
        Ok(PathBuf::from(h)
            .join(&value[2..])
            .to_string_lossy()
            .into_owned())
    }
}

pub fn is_path_at_or_inside(candidate: &Path, root: &Path) -> bool {
    if candidate == root || candidate.starts_with(root) {
        return true;
    }
    match (fs::canonicalize(candidate), fs::canonicalize(root)) {
        (Ok(rc), Ok(rr)) => rc == rr || rc.starts_with(&rr),
        _ => false,
    }
}

pub fn read_json_object_quiet(path: &Path) -> Option<serde_json::Map<String, serde_json::Value>> {
    let raw = fs::read_to_string(path).ok()?;
    let parsed: serde_json::Value = serde_json::from_str(&raw).ok()?;
    parsed.as_object().cloned()
}

pub fn current_uid() -> u32 {
    #[cfg(unix)]
    {
        unsafe { libc::geteuid() }
    }
    #[cfg(not(unix))]
    {
        0
    }
}

pub fn unlink_quiet(path: &Path) {
    let _ = fs::remove_file(path);
}

fn normalize_lexical(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir => {
                out.pop();
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}

pub fn resolve_absolute(path: &Path) -> PathBuf {
    if path.is_absolute() {
        normalize_lexical(path)
    } else {
        let base = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
        normalize_lexical(&base.join(path))
    }
}

/// Ensure `dir_path` is a private `0700` real directory owned by `expected_uid` (or current uid).
/// Checks existing ancestors for untrusted symlinks (non-root, non-self), verifies target
/// pre-mkdir and post-mkdir (eliminating TOCTOU races), and enforces `0700`.
pub fn assert_safe_private_dir(
    dir_path: &Path,
    check_ancestors: bool,
    expected_uid: Option<u32>,
    label: &str,
) -> Result<PathBuf, String> {
    let target = resolve_absolute(dir_path);
    let uid = expected_uid.or_else(|| Some(current_uid()));
    let fail = |reason: &str, fix: &str| {
        format!(
            "Refusing unsafe {label} path \"{}\": {reason} {fix}",
            dir_path.display()
        )
    };

    if check_ancestors {
        let mut chain = Vec::new();
        let mut cursor = target.parent().map(Path::to_path_buf);
        while let Some(c) = cursor {
            if c.parent().is_none() || c.parent() == Some(c.as_path()) {
                break;
            }
            let next = c.parent().map(Path::to_path_buf);
            chain.push(c);
            cursor = next;
        }
        for ancestor in chain {
            match fs::symlink_metadata(&ancestor) {
                Ok(a_stat) => {
                    if a_stat.file_type().is_symlink() {
                        if let Some(exp) = uid {
                            let a_uid = metadata_uid(&a_stat);
                            if a_uid != 0 && a_uid != exp {
                                return Err(fail(
                                    &format!(
                                        "refusing untrusted symlink ancestor \"{}\" (owned by uid {a_uid}).",
                                        ancestor.display()
                                    ),
                                    "Remove the untrusted symlink or point PDD_STATE_DIR to a user-owned directory, then rerun.",
                                ));
                            }
                        }
                    }
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
                Err(e) => return Err(format!("lstat {}: {e}", ancestor.display())),
            }
        }
    }

    match fs::symlink_metadata(&target) {
        Ok(pre) => {
            if pre.file_type().is_symlink() || !pre.file_type().is_dir() {
                return Err(fail(
                    "target must be a real directory (not a symlink or file).",
                    &format!(
                        "Remove \"{}\" or set a clean PDD state directory, then rerun.",
                        dir_path.display()
                    ),
                ));
            }
            if let Some(exp) = uid {
                if metadata_uid(&pre) != exp {
                    return Err(fail(
                        &format!(
                            "directory is owned by another user (uid {}, expected {exp}).",
                            metadata_uid(&pre)
                        ),
                        &format!("Use a directory owned by uid {exp}, then rerun."),
                    ));
                }
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            create_private_dir_atomic(&target, true)
                .map_err(|err| format!("mkdir {}: {err}", target.display()))?;
        }
        Err(e) => return Err(format!("lstat {}: {e}", target.display())),
    }

    let post = fs::symlink_metadata(&target)
        .map_err(|err| format!("lstat {}: {err}", target.display()))?;
    if post.file_type().is_symlink() || !post.file_type().is_dir() {
        return Err(fail(
            "target must remain a real directory after creation (not a symlink or file).",
            &format!(
                "Remove \"{}\" or set a clean PDD state directory, then rerun.",
                dir_path.display()
            ),
        ));
    }
    if let Some(exp) = uid {
        if metadata_uid(&post) != exp {
            return Err(fail(
                &format!(
                    "directory is owned by another user after creation (uid {}, expected {exp}).",
                    metadata_uid(&post)
                ),
                &format!("Use a directory owned by uid {exp}, then rerun."),
            ));
        }
    }
    let _ = set_unix_mode(&target, 0o700);
    Ok(target)
}

/// Atomically update a user shell profile file while preserving dotfiles symlinks
/// (Stow/chezmoi) by resolving the symlink target before atomic write+rename, and
/// preserving existing file mode bits (defaulting to `default_mode` for new files).
pub fn write_atomic_preserving_symlink_and_mode(
    target_path: &Path,
    content: &[u8],
    default_mode: u32,
) -> Result<(PathBuf, u32), String> {
    let mut write_path = target_path.to_path_buf();
    let mut mode = default_mode;
    if let Ok(lstat) = fs::symlink_metadata(target_path) {
        if lstat.file_type().is_symlink() {
            if let Ok(real) = fs::canonicalize(target_path) {
                write_path = real;
            }
        }
        if let Ok(st) = fs::metadata(&write_path) {
            let m = metadata_mode(&st);
            if m != 0 {
                mode = m;
            }
        }
    }
    if let Some(parent) = write_path.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("mkdir {}: {e}", parent.display()))?;
    }
    let tmp_path = sibling_temp_path(&write_path);
    let write_res = (|| -> Result<(), String> {
        let mut fopts = OpenOptions::new();
        fopts.write(true).create_new(true);
        open_options_mode(&mut fopts, mode);
        open_options_nofollow(&mut fopts);
        let mut f = fopts
            .open(&tmp_path)
            .map_err(|e| format!("open {}: {e}", tmp_path.display()))?;
        std::io::Write::write_all(&mut f, content)
            .map_err(|e| format!("write {}: {e}", tmp_path.display()))?;
        let _ = set_file_unix_mode(&f, mode);
        drop(f);
        fs::rename(&tmp_path, &write_path).map_err(|e| {
            format!(
                "rename {} -> {}: {e}",
                tmp_path.display(),
                write_path.display()
            )
        })?;
        let _ = set_unix_mode(&write_path, mode);
        Ok(())
    })();
    if write_res.is_err() {
        let _ = fs::remove_file(&tmp_path);
    }
    write_res?;
    Ok((write_path, mode))
}

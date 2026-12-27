// Prompt: prompts/cli/code-space-jit-promote.prompt.md

use super::{
    cache::{directory, hash, lock, read, save},
    language::{extension_language, manifest_language},
};
use pdd_core::code_jit::{Binding, Origin, Snapshot, Unit, Workspace};
use pdd_infra::path::is_canonical_repo_path;
use serde::{Deserialize, Serialize};
use std::{
    collections::BTreeMap,
    fs,
    io::{self, Write},
    path::{Path, PathBuf},
    process::Command,
};
use tempfile::NamedTempFile;

pub type Files = BTreeMap<String, String>;

fn artifact_dir(part: &str) -> bool {
    matches!(
        part,
        ".venv" | "venv" | "__pycache__" | ".pytest_cache" | "dist" | "build"
    )
}

pub(super) fn safe(path: &str) -> bool {
    is_canonical_repo_path(path)
        && !path.contains(':')
        && !path
            .split('/')
            .any(|part| matches!(part, ".git" | ".pdd" | "target" | "node_modules"))
}

/// Returns true for secret, credential, and private-key files/directories that must
/// never be copied into the throwaway workspace or written by a candidate.
pub(super) fn is_secret_path(path: &str) -> bool {
    let lower_full = path.to_ascii_lowercase();
    if lower_full.contains(".git/credentials")
        || lower_full.ends_with(".cargo/credentials")
        || lower_full.ends_with(".cargo/credentials.toml")
        || lower_full.ends_with(".docker/config.json")
    {
        return true;
    }
    for part in path.split('/') {
        let lower = part.to_ascii_lowercase();
        if lower == ".env"
            || lower.starts_with(".env.")
            || matches!(
                lower.as_str(),
                ".npmrc"
                    | ".yarnrc"
                    | ".yarnrc.yml"
                    | ".netrc"
                    | ".pypirc"
                    | ".gemrc"
                    | ".git-credentials"
                    | ".htpasswd"
                    | ".pgpass"
                    | ".my.cnf"
                    | ".dockercfg"
                    | ".secrets"
                    | ".ssh"
                    | ".aws"
                    | ".gnupg"
                    | ".kube"
                    | ".docker"
                    | ".azure"
                    | ".gcloud"
                    | ".gcp"
                    | "credentials"
                    | "credentials.json"
                    | "credentials.toml"
                    | "credentials.yaml"
                    | "credentials.yml"
                    | "service-account.json"
                    | "service_account.json"
                    | "kubeconfig"
                    | "secrets.json"
                    | "secrets.yaml"
                    | "secrets.yml"
                    | "secrets.toml"
                    | "master.key"
                    | "secret.key"
                    | "private.key"
            )
            || lower.starts_with("id_rsa")
            || lower.starts_with("id_ed25519")
            || lower.starts_with("id_ecdsa")
            || lower.starts_with("id_dsa")
            || lower.ends_with(".pem")
            || lower.ends_with(".key")
            || lower.ends_with(".p12")
            || lower.ends_with(".pfx")
            || lower.ends_with(".jks")
            || lower.ends_with(".keystore")
            || lower.ends_with(".pkcs12")
            || lower.ends_with(".p8")
            || lower.ends_with(".ppk")
            || lower.ends_with(".kdbx")
            || lower.ends_with(".ovpn")
            || lower.ends_with(".age")
            || lower.ends_with(".gpg")
        {
            return true;
        }
    }
    false
}

/// Returns true for candidate-relevant source, build-config, manifest, lockfile,
/// prompt, contract, Story, or scenario files whose drift must invalidate publication.
/// Leaves unrelated documentation/notes files (e.g. `README.md`, `notes.txt`) untouched.
pub(super) fn is_workspace_input(path: &str) -> bool {
    if extension_language(path).is_some() {
        return true;
    }
    let lower = path.to_ascii_lowercase();
    if lower.starts_with("prompts/")
        || lower.starts_with("contracts/")
        || lower.starts_with("user_stories/")
        || lower.starts_with("stories/")
        || lower.starts_with("tests/")
        || lower.starts_with("test/")
        || lower.ends_with(".prompt.md")
        || lower.ends_with(".story.md")
        || lower.ends_with(".scenario.json")
    {
        return true;
    }
    if let Some(ext) = Path::new(path).extension().and_then(|s| s.to_str()) {
        if matches!(
            ext.to_ascii_lowercase().as_str(),
            "c" | "hh"
                | "hxx"
                | "m"
                | "mm"
                | "rb"
                | "php"
                | "sh"
                | "bash"
                | "zsh"
                | "sql"
                | "proto"
                | "graphql"
                | "wasm"
        ) {
            return true;
        }
    }
    let Some(filename) = Path::new(path).file_name().and_then(|s| s.to_str()) else {
        return false;
    };
    if manifest_language(filename).is_some() {
        return true;
    }
    let name_lower = filename.to_ascii_lowercase();
    matches!(
        name_lower.as_str(),
        "cargo.lock"
            | "package-lock.json"
            | "pnpm-lock.yaml"
            | "yarn.lock"
            | "uv.lock"
            | "pipfile.lock"
            | "go.sum"
            | "build.gradle.kts"
            | "settings.gradle.kts"
            | "gradle.properties"
            | "makefile"
            | "gnumakefile"
            | "rust-toolchain"
            | "rust-toolchain.toml"
            | "pdd.json"
            | "pdd.yaml"
            | "pdd.yml"
            | "jsconfig.json"
            | "tox.ini"
            | "mypy.ini"
            | "pytest.ini"
            | "conftest.py"
    ) || name_lower.starts_with("babel.config.")
        || name_lower.starts_with("vite.config.")
        || name_lower.starts_with("webpack.config.")
        || name_lower.starts_with("rollup.config.")
        || name_lower.starts_with("tsconfig.")
        || name_lower.starts_with("eslint.config.")
        || name_lower.starts_with("jest.config.")
        || name_lower.starts_with("vitest.config.")
}

fn is_story_or_scenario_path(path: &str) -> bool {
    let lower = path.to_ascii_lowercase();
    lower.starts_with("user_stories/")
        || lower.starts_with("stories/")
        || lower.starts_with("tests/")
        || lower.starts_with("test/")
        || lower.ends_with(".story.md")
        || lower.ends_with(".scenario.json")
}

fn paths(unit: &Unit) -> impl Iterator<Item = &str> {
    unit.has_owner()
        .then_some(unit.owner())
        .into_iter()
        .chain(
            unit.contracts()
                .iter()
                .chain(unit.owned())
                .chain(unit.inputs())
                .map(String::as_str),
        )
        .chain(["pdd.json"])
}

/// Copy project context without secret files or VCS/artifact directories.
pub(super) fn copy_workspace(root: &Path, copy: &Path, unit: &Unit) -> io::Result<()> {
    let mut dirs = vec![PathBuf::new()];
    while let Some(dir) = dirs.pop() {
        // Logs and other unrelated files may rotate while the copy is made.
        let entries = match fs::read_dir(root.join(&dir)) {
            Err(e) if e.kind() == io::ErrorKind::NotFound && !dir.as_os_str().is_empty() => {
                continue
            }
            result => result?,
        };
        for entry in entries {
            let entry = entry?;
            let rel = dir.join(entry.file_name());
            let Some(name) = rel.to_str() else { continue };
            let rel_slash = name.replace(std::path::MAIN_SEPARATOR, "/");
            if !safe(&rel_slash) || is_secret_path(&rel_slash) {
                continue;
            }
            let ty = entry.file_type()?;
            if ty.is_dir() {
                if entry.file_name().to_str().is_some_and(artifact_dir) {
                    continue;
                }
                fs::create_dir(copy.join(&rel))?;
                dirs.push(rel);
            } else if ty.is_file() {
                if let Err(e) = fs::copy(entry.path(), copy.join(rel)) {
                    if e.kind() != io::ErrorKind::NotFound {
                        return Err(e);
                    }
                }
            }
        }
    }
    // A declared helper such as tools/build/version.py is still an input.
    // Copy it directly without walking the rest of the excluded directory.
    for path in paths(unit) {
        copy_declared(root, copy, path)?;
    }
    Ok(())
}

pub(super) fn copy_declared(root: &Path, copy: &Path, path: &str) -> io::Result<()> {
    if is_secret_path(path) {
        return Err(io::Error::other("unsafe target"));
    }
    if Path::new(path)
        .parent()
        .is_some_and(|p| p.iter().any(|s| s.to_str().is_some_and(artifact_dir)))
        && file_hash(copy, path)?.is_none()
        && file_hash(root, path)?.is_some()
    {
        let dst = copy.join(path);
        fs::create_dir_all(dst.parent().unwrap())?;
        fs::copy(root.join(path), dst)?;
    }
    Ok(())
}

/// Absence is distinct from a dangling link, including at a missing file's parent.
pub(super) fn file_hash(root: &Path, path: &str) -> io::Result<Option<String>> {
    if !safe(path) {
        return Err(io::Error::other("unsafe target"));
    }
    let mut file = root.to_path_buf();
    let mut parts = path.split('/').peekable();
    while let Some(part) = parts.next() {
        file.push(part);
        let meta = match file.symlink_metadata() {
            Ok(meta) => meta,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e),
        };
        if parts.peek().is_some() {
            if !meta.is_dir() {
                return Err(io::Error::other("conflict"));
            }
        } else if !meta.is_file() {
            return Err(io::Error::other("conflict"));
        }
    }
    Ok(Some(hash(fs::read(file)?)))
}

pub(super) fn scoped(root: &Path, unit: &Unit) -> io::Result<Files> {
    let mut files = Files::new();
    for path in paths(unit) {
        if files.contains_key(path) {
            continue;
        }
        if let Some(digest) = file_hash(root, path)? {
            files.insert(path.to_owned(), digest);
        }
    }
    Ok(files)
}

/// Snapshot SHA-256 digests of all candidate-relevant workspace inputs (declared unit
/// paths plus every non-secret source, manifest, build config, lockfile, prompt,
/// contract, Story, and scenario file).
pub(super) fn snapshot_workspace_inputs(root: &Path, unit: &Unit) -> io::Result<Files> {
    snapshot_workspace_inputs_inner(root, unit, false)
}

/// Snapshot workspace inputs for content-addressed cache key lookup: excludes files that
/// carry this prompt's ownership header and are not yet in `unit.owned()`, so followers
/// and warm-hit callers with a pre-publication `Snapshot` hit the same cache entry while
/// still validating exact installed bytes via `snapshot_workspace_inputs`.
pub(super) fn snapshot_workspace_inputs_for_cache(root: &Path, unit: &Unit) -> io::Result<Files> {
    snapshot_workspace_inputs_inner(root, unit, true)
}

fn snapshot_workspace_inputs_inner(
    root: &Path,
    unit: &Unit,
    exclude_newly_owned: bool,
) -> io::Result<Files> {
    let mut files = scoped(root, unit)?;
    let owner = unit.has_owner().then(|| unit.owner());
    let mut dirs = vec![PathBuf::new()];
    while let Some(dir) = dirs.pop() {
        let entries = match fs::read_dir(root.join(&dir)) {
            Err(e) if e.kind() == io::ErrorKind::NotFound && !dir.as_os_str().is_empty() => {
                continue
            }
            result => result?,
        };
        for entry in entries {
            let entry = entry?;
            let rel = dir.join(entry.file_name());
            let Some(name) = rel.to_str() else { continue };
            let rel_slash = name.replace(std::path::MAIN_SEPARATOR, "/");
            if !safe(&rel_slash) || is_secret_path(&rel_slash) {
                continue;
            }
            let ty = entry.file_type()?;
            if ty.is_dir() {
                if entry.file_name().to_str().is_some_and(artifact_dir) {
                    continue;
                }
                dirs.push(rel);
            } else if ty.is_file()
                && !files.contains_key(&rel_slash)
                && is_workspace_input(&rel_slash)
            {
                if exclude_newly_owned
                    && owner.is_some_and(|o| {
                        !unit.owned().contains(&rel_slash)
                            && super::language::has_owner_header(&entry.path(), o)
                    })
                {
                    continue;
                }
                match fs::read(entry.path()) {
                    Ok(bytes) => {
                        files.insert(rel_slash, hash(bytes));
                    }
                    Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                    Err(e) => return Err(e),
                }
            }
        }
    }
    Ok(files)
}

/// Snapshot SHA-256 digests of all Story and test scenario files in `root`
/// (covering both conventional directories and `discover_project` results).
pub(super) fn snapshot_stories(root: &Path, _owner: &str) -> io::Result<Files> {
    let mut files = Files::new();
    let mut dirs = vec![PathBuf::new()];
    while let Some(dir) = dirs.pop() {
        let entries = match fs::read_dir(root.join(&dir)) {
            Err(e) if e.kind() == io::ErrorKind::NotFound && !dir.as_os_str().is_empty() => {
                continue
            }
            result => result?,
        };
        for entry in entries {
            let entry = entry?;
            let rel = dir.join(entry.file_name());
            let Some(name) = rel.to_str() else { continue };
            let rel_slash = name.replace(std::path::MAIN_SEPARATOR, "/");
            if !safe(&rel_slash) || is_secret_path(&rel_slash) {
                continue;
            }
            let ty = entry.file_type()?;
            if ty.is_dir() {
                if entry.file_name().to_str().is_some_and(artifact_dir) {
                    continue;
                }
                dirs.push(rel);
            } else if ty.is_file() && is_story_or_scenario_path(&rel_slash) {
                match fs::read(entry.path()) {
                    Ok(bytes) => {
                        files.insert(rel_slash, hash(bytes));
                    }
                    Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                    Err(e) => return Err(e),
                }
            }
        }
    }
    if let Ok(found) = pdd_core::discovery::discover_project(root, true) {
        for story in found.stories() {
            let rel = story.path();
            if safe(rel) && !is_secret_path(rel) && !files.contains_key(rel) {
                if let Some(digest) = file_hash(root, rel)? {
                    files.insert(rel.to_owned(), digest);
                }
            }
        }
        for case in found.tests() {
            let rel = case.path();
            if safe(rel) && !is_secret_path(rel) && !files.contains_key(rel) {
                if let Some(digest) = file_hash(root, rel)? {
                    files.insert(rel.to_owned(), digest);
                }
            }
        }
    }
    Ok(files)
}

pub(super) fn diff(path: &str, before: &str, after: &str) -> io::Result<String> {
    let mut a = NamedTempFile::new()?;
    let mut b = NamedTempFile::new()?;
    a.write_all(before.as_bytes())?;
    b.write_all(after.as_bytes())?;
    let output = Command::new("diff")
        .args(["-u", "-L", &format!("a/{path}"), "-L", &format!("b/{path}")])
        .arg(a.path())
        .arg(b.path())
        .output()?;
    if !matches!(output.status.code(), Some(0 | 1)) {
        return Err(io::Error::other("diff failed"));
    }
    String::from_utf8(output.stdout).map_err(io::Error::other)
}

#[derive(Debug, Serialize, Deserialize)]
pub struct Candidate {
    pub(super) before: Files,
    pub(super) outputs: Files,
    pub(super) pin: Snapshot,
    pub(super) binding: Binding,
    pub(super) prompt: String,
    pub(super) prior_prompt: Option<String>,
    #[serde(default)]
    pub(super) workspace_inputs: Files,
    #[serde(default)]
    pub(super) story_hashes: Files,
    #[serde(default)]
    pub(super) source_workspace: String,
}

#[derive(Serialize, Deserialize)]
pub(super) struct Pending {
    pub live: Snapshot,
    pub candidate: Candidate,
}

#[derive(Debug, Serialize)]
pub struct ResultInfo {
    pub action: &'static str,
    pub written: Vec<String>,
    pub saved: Vec<String>,
    pub patch: Option<PathBuf>,
}

impl ResultInfo {
    pub(super) fn new(action: &'static str) -> Self {
        Self {
            action,
            written: vec![],
            saved: vec![],
            patch: None,
        }
    }
}

pub fn patch_dir(ws: &Workspace, owner: &str) -> io::Result<PathBuf> {
    directory(
        ws.state_dir()
            .join("patches")
            .join(ws.id())
            .join(hash(owner)),
    )
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
mod atomic_fs {
    use super::hash;
    use std::{
        ffi::{CStr, CString},
        fs::File,
        io::{self, Read},
        os::{
            fd::{AsRawFd, FromRawFd, OwnedFd, RawFd},
            unix::ffi::OsStrExt,
        },
        path::Path,
        sync::atomic::{AtomicU64, Ordering},
    };

    static ROLLBACK_SEQ: AtomicU64 = AtomicU64::new(0);

    #[cfg(target_os = "macos")]
    extern "C" {
        fn renameatx_np(
            fromfd: libc::c_int,
            from: *const libc::c_char,
            tofd: libc::c_int,
            to: *const libc::c_char,
            flags: libc::c_uint,
        ) -> libc::c_int;
    }

    pub(super) fn open_verified_parent(root: &Path, rel: &str) -> io::Result<(OwnedFd, CString)> {
        let root_c = CString::new(root.as_os_str().as_bytes())
            .map_err(|_| io::Error::other("unsafe target"))?;
        let raw_root = unsafe {
            libc::open(
                root_c.as_ptr(),
                libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC,
            )
        };
        if raw_root < 0 {
            return Err(io::Error::last_os_error());
        }
        let mut dir_fd = unsafe { OwnedFd::from_raw_fd(raw_root) };
        let parts: Vec<&str> = rel.split('/').collect();
        let Some((file_name, parent_parts)) = parts.split_last() else {
            return Err(io::Error::other("unsafe target"));
        };
        for comp in parent_parts {
            let comp_c = CString::new(*comp).map_err(|_| io::Error::other("unsafe target"))?;
            let next_raw = unsafe {
                libc::openat(
                    dir_fd.as_raw_fd(),
                    comp_c.as_ptr(),
                    libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
                )
            };
            if next_raw < 0 {
                let err = io::Error::last_os_error();
                if matches!(err.raw_os_error(), Some(libc::ELOOP | libc::ENOTDIR)) {
                    return Err(io::Error::other("conflict"));
                }
                return Err(err);
            }
            dir_fd = unsafe { OwnedFd::from_raw_fd(next_raw) };
        }
        let target_c = CString::new(*file_name).map_err(|_| io::Error::other("unsafe target"))?;
        Ok((dir_fd, target_c))
    }

    pub(super) type FdStatHash = (String, (u64, u64), u32);

    pub(super) fn read_fd_hash_and_stat(
        parent_fd: RawFd,
        name: &CStr,
    ) -> io::Result<Option<FdStatHash>> {
        let fd = unsafe {
            libc::openat(
                parent_fd,
                name.as_ptr(),
                libc::O_RDONLY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
            )
        };
        if fd < 0 {
            let err = io::Error::last_os_error();
            if err.kind() == io::ErrorKind::NotFound {
                return Ok(None);
            }
            if err.raw_os_error() == Some(libc::ELOOP) {
                return Err(io::Error::other("conflict"));
            }
            return Err(err);
        }
        let mut file = unsafe { File::from_raw_fd(fd) };
        let mut st: libc::stat = unsafe { std::mem::zeroed() };
        if unsafe { libc::fstat(file.as_raw_fd(), &mut st) } != 0 {
            return Err(io::Error::last_os_error());
        }
        if (st.st_mode & libc::S_IFMT) != libc::S_IFREG {
            return Err(io::Error::other("conflict"));
        }
        let mut bytes = Vec::new();
        file.read_to_end(&mut bytes)?;
        #[allow(clippy::unnecessary_cast)]
        Ok(Some((
            hash(bytes),
            (st.st_dev as u64, st.st_ino as u64),
            (st.st_mode & 0o7777) as u32,
        )))
    }

    pub(super) fn stat_fd(fd: RawFd) -> io::Result<(u64, u64)> {
        let mut st: libc::stat = unsafe { std::mem::zeroed() };
        if unsafe { libc::fstat(fd, &mut st) } != 0 {
            return Err(io::Error::last_os_error());
        }
        #[allow(clippy::unnecessary_cast)]
        Ok((st.st_dev as u64, st.st_ino as u64))
    }

    pub(super) fn atomic_exchange_at(parent_fd: RawFd, a: &CStr, b: &CStr) -> io::Result<()> {
        #[cfg(target_os = "linux")]
        let rc = {
            // Static musl builds lack the renameat2 wrapper; invoke the syscall directly.
            const RENAME_EXCHANGE: libc::c_uint = 2;
            unsafe {
                libc::syscall(
                    libc::SYS_renameat2,
                    parent_fd,
                    a.as_ptr(),
                    parent_fd,
                    b.as_ptr(),
                    RENAME_EXCHANGE,
                )
            }
        };
        #[cfg(target_os = "macos")]
        let rc = {
            const RENAME_SWAP: libc::c_uint = 0x0000_0002;
            unsafe { renameatx_np(parent_fd, a.as_ptr(), parent_fd, b.as_ptr(), RENAME_SWAP) }
        };
        if rc == 0 {
            Ok(())
        } else {
            Err(io::Error::last_os_error())
        }
    }

    pub(super) fn atomic_rename_noreplace_at(
        parent_fd: RawFd,
        from: &CStr,
        to: &CStr,
    ) -> io::Result<()> {
        #[cfg(target_os = "linux")]
        let rc = {
            const RENAME_NOREPLACE: libc::c_uint = 1;
            unsafe {
                libc::syscall(
                    libc::SYS_renameat2,
                    parent_fd,
                    from.as_ptr(),
                    parent_fd,
                    to.as_ptr(),
                    RENAME_NOREPLACE,
                )
            }
        };
        #[cfg(target_os = "macos")]
        let rc = {
            const RENAME_EXCL: libc::c_uint = 0x0000_0004;
            unsafe {
                renameatx_np(
                    parent_fd,
                    from.as_ptr(),
                    parent_fd,
                    to.as_ptr(),
                    RENAME_EXCL,
                )
            }
        };
        if rc == 0 {
            Ok(())
        } else {
            Err(io::Error::last_os_error())
        }
    }

    /// Safely roll back a newly installed file without racing a concurrent developer save.
    ///
    /// Instead of checking the hash and then calling `remove_file(target)` directly (which
    /// could delete a save written in the gap), atomically moves `target` to a private
    /// staging name in the same verified directory fd, re-verifies BOTH its inode and SHA-256
    /// digest at the isolated staging path, and only calls `unlinkat` if both still match.
    /// If a concurrent save occurred before the rename, restores the staged file back to
    /// `target` with `RENAME_NOREPLACE` / `RENAME_EXCL` so zero developer bytes are lost.
    pub(super) fn rollback_new_file(
        root: &Path,
        rel: &str,
        ours_hash: &str,
        expected_inode: Option<(u64, u64)>,
    ) -> io::Result<()> {
        let (parent_fd, target_c) = open_verified_parent(root, rel)?;
        let Some((current_hash, current_inode, _)) =
            read_fd_hash_and_stat(parent_fd.as_raw_fd(), &target_c)?
        else {
            return Ok(());
        };
        if current_hash != ours_hash || expected_inode.is_some_and(|ino| ino != current_inode) {
            return Ok(());
        }
        let seq = ROLLBACK_SEQ.fetch_add(1, Ordering::Relaxed);
        let staging_name = format!(".pdd-rb-{}-{seq}", std::process::id());
        let staging_c = CString::new(staging_name).map_err(|_| io::Error::other("rollback"))?;
        if atomic_rename_noreplace_at(parent_fd.as_raw_fd(), &target_c, &staging_c).is_err() {
            return Ok(());
        }
        let matches = match read_fd_hash_and_stat(parent_fd.as_raw_fd(), &staging_c) {
            Ok(Some((staged_hash, staged_inode, _))) => {
                staged_hash == ours_hash && expected_inode.is_none_or(|ino| ino == staged_inode)
            }
            _ => false,
        };
        if matches {
            let rc = unsafe { libc::unlinkat(parent_fd.as_raw_fd(), staging_c.as_ptr(), 0) };
            if rc != 0 {
                return Err(io::Error::last_os_error());
            }
        } else {
            // A concurrent developer save raced into `target` right before our rename.
            // Atomically restore it to `target` without clobbering any even-newer save.
            let _ = atomic_rename_noreplace_at(parent_fd.as_raw_fd(), &staging_c, &target_c);
        }
        Ok(())
    }
}

fn install(
    root: &Path,
    path: &str,
    content: &str,
    old: Option<&String>,
) -> io::Result<Option<(u64, u64)>> {
    if file_hash(root, path)?.as_ref() != old {
        return Err(io::Error::other("conflict"));
    }
    let target = root.join(path);
    let parent = target.parent().unwrap();
    fs::create_dir_all(parent)?;
    if parent.canonicalize()? != parent {
        return Err(io::Error::other("conflict"));
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        use std::{
            ffi::CString,
            os::{
                fd::AsRawFd,
                unix::{ffi::OsStrExt, fs::PermissionsExt},
            },
        };
        let (parent_fd, target_c) = atomic_fs::open_verified_parent(root, path)?;
        let mut tmp = NamedTempFile::new_in(parent)?;
        tmp.write_all(content.as_bytes())?;
        let tmp_name_os = tmp
            .path()
            .file_name()
            .ok_or_else(|| io::Error::other("conflict"))?;
        let tmp_c = CString::new(tmp_name_os.as_bytes())?;

        if let Some(expected) = old {
            let Some((current_hash, _, mode)) =
                atomic_fs::read_fd_hash_and_stat(parent_fd.as_raw_fd(), &target_c)?
            else {
                return Err(io::Error::other("conflict"));
            };
            if &current_hash != expected {
                return Err(io::Error::other("conflict"));
            }
            tmp.as_file()
                .set_permissions(fs::Permissions::from_mode(mode))?;
            tmp.as_file().sync_all()?;

            // Atomically exchange `tmp` and `target` on both Linux (`renameat2(RENAME_EXCHANGE)`)
            // and macOS (`renameatx_np(RENAME_SWAP)`). The displaced inode remains intact at
            // `tmp_c` so we can verify no developer save landed in the race window.
            atomic_fs::atomic_exchange_at(parent_fd.as_raw_fd(), &tmp_c, &target_c)?;
            let displaced_matches =
                match atomic_fs::read_fd_hash_and_stat(parent_fd.as_raw_fd(), &tmp_c) {
                    Ok(Some((displaced_hash, _, _))) => &displaced_hash == expected,
                    _ => false,
                };
            if !displaced_matches {
                let ours = hash(content);
                let target_still_ours =
                    match atomic_fs::read_fd_hash_and_stat(parent_fd.as_raw_fd(), &target_c) {
                        Ok(Some((cur, _, _))) => cur == ours,
                        _ => false,
                    };
                if !target_still_ours
                    || atomic_fs::atomic_exchange_at(parent_fd.as_raw_fd(), &tmp_c, &target_c)
                        .is_err()
                {
                    // Preserve the displaced user file rather than dropping it.
                    let _ = tmp.keep();
                }
                return Err(io::Error::other("conflict"));
            }
            Ok(None)
        } else {
            tmp.as_file().sync_all()?;
            let inode = atomic_fs::stat_fd(tmp.as_file().as_raw_fd())?;
            atomic_fs::atomic_rename_noreplace_at(parent_fd.as_raw_fd(), &tmp_c, &target_c)
                .map_err(|_| io::Error::other("conflict"))?;
            // File has been atomically moved to `target_c`; prevent Drop from unlinking `tmp_c`.
            let _ = tmp.into_temp_path().keep();
            Ok(Some(inode))
        }
    }

    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    {
        let mut tmp = NamedTempFile::new_in(parent)?;
        tmp.write_all(content.as_bytes())?;
        if let Some(expected) = old {
            tmp.as_file()
                .set_permissions(target.metadata()?.permissions())?;
            if raw_hash(root, path).as_ref() != Some(expected) {
                return Err(io::Error::other("conflict"));
            }
            tmp.persist(target)?;
            Ok(None)
        } else {
            tmp.persist_noclobber(target)
                .map_err(|_| io::Error::other("conflict"))?;
            Ok(None)
        }
    }
}

impl Candidate {
    pub(super) fn live(&self, root: &Path) -> io::Result<Files> {
        let unit = self.pin.unit();
        if self.outputs.keys().any(|p| {
            p != "pdd.json"
                && !unit.owned().contains(p)
                && !(self.before.contains_key(p) && unit.inputs().contains(p))
        }) {
            return Err(io::Error::other("unsafe target"));
        }
        scoped(root, unit)
    }

    // Older pending patches included unrelated project files in their baseline.
    pub(super) fn narrow(&mut self) {
        let scope: std::collections::BTreeSet<_> = paths(self.pin.unit()).collect();
        self.before.retain(|p, _| scope.contains(p.as_str()));
    }

    pub(super) fn expected(&self, accepted: bool) -> Files {
        let mut files = self.before.clone();
        for (path, content) in &self.outputs {
            if accepted || !files.contains_key(path) {
                files.insert(path.clone(), hash(content));
            }
        }
        files
    }

    pub(super) fn expected_workspace_inputs(&self, accepted: bool) -> Files {
        let mut files = self.workspace_inputs.clone();
        for (path, content) in &self.outputs {
            if accepted || !self.before.contains_key(path) {
                files.insert(path.clone(), hash(content));
            }
        }
        files
    }

    pub(super) fn workspace_inputs_match(&self, root: &Path, accepted: bool) -> io::Result<bool> {
        let current = snapshot_workspace_inputs(root, self.pin.unit())?;
        Ok(current == self.expected_workspace_inputs(accepted))
    }

    pub(super) fn publish(&self, ws: &Workspace, accept: bool) -> io::Result<ResultInfo> {
        let owner = self.pin.unit().owner();
        let root = ws.root();
        let dir = patch_dir(ws, owner)?;
        let pending = dir.join("candidate.json");
        let patch = dir.join("verified.diff");
        let _guard = lock(&ws.state_dir().join(format!("{}.lock", ws.id())))?;
        if snapshot_stories(root, owner)? != self.story_hashes {
            return Err(io::Error::other("conflict"));
        }
        let live = self.live(root)?;
        let live_ws = snapshot_workspace_inputs(root, self.pin.unit())?;
        let (existing, new): (Vec<_>, Vec<_>) = self
            .outputs
            .keys()
            .cloned()
            .partition(|p| self.before.contains_key(p));
        let mut info = ResultInfo::new("publish");
        let review = !accept && !existing.is_empty();
        if accept {
            if live != self.expected(false)
                || live_ws != self.expected_workspace_inputs(false)
                || read::<Pending>(&pending)?.is_none_or(|c| {
                    c.candidate.pin != self.pin || c.candidate.outputs != self.outputs
                })
            {
                return Err(io::Error::other("conflict"));
            }
        } else if live != self.before || live_ws != self.workspace_inputs {
            if live == self.expected(true)
                && live_ws == self.expected_workspace_inputs(true)
                && self.pin.current(root)
            {
                return Ok(ResultInfo::new("reuse"));
            }
            if review
                && live == self.expected(false)
                && live_ws == self.expected_workspace_inputs(false)
                && pending.exists()
            {
                return Ok(ResultInfo::new("review"));
            }
            return Err(io::Error::other("conflict"));
        }
        if !ws.is_approved()? {
            return Err(io::Error::other("workspace approval required"));
        }
        let mut originals = Files::new();
        let mut unified = String::new();
        for path in &existing {
            let old = fs::read_to_string(root.join(path))?;
            if self.before[path] != hash(&old) {
                return Err(io::Error::other("conflict"));
            }
            unified.push_str(&diff(path, &old, &self.outputs[path])?);
            originals.insert(path.clone(), old);
        }
        if review {
            info.action = "review";
            info.patch = Some(patch.clone());
            info.saved = existing.clone();
            fs::write(&patch, unified)?;
        }
        let mut installed: Vec<(String, Option<(u64, u64)>)> = vec![];
        let result = (|| {
            if self.live(root)? != live
                || snapshot_workspace_inputs(root, self.pin.unit())? != live_ws
                || snapshot_stories(root, owner)? != self.story_hashes
            {
                return Err(io::Error::other("conflict"));
            }
            for path in if accept { &existing } else { &new } {
                let inode = install(root, path, &self.outputs[path], self.before.get(path))?;
                installed.push((path.clone(), inode));
            }
            if self.live(root)? != self.expected(!review)
                || snapshot_workspace_inputs(root, self.pin.unit())?
                    != self.expected_workspace_inputs(!review)
                || snapshot_stories(root, owner)? != self.story_hashes
            {
                return Err(io::Error::other("conflict"));
            }
            if review {
                let live = self
                    .pin
                    .unit()
                    .capture(root)
                    .map_err(|_| io::Error::other("conflict"))?;
                save(&pending, &serde_json::json!({"live":live,"candidate":self}))?;
                ws.invalidate(&[owner.into()])?;
            } else {
                let bound = ws.rebound(owner, self.binding.clone())?;
                bound.record_pass(owner, &self.pin, Origin::LocalPddBuild)?;
                if pending.exists() {
                    let _ = fs::remove_file(&pending);
                    let _ = fs::remove_file(patch);
                }
            }
            Ok::<_, io::Error>(())
        })();
        if let Err(e) = result {
            for (path, inode) in installed.iter().rev() {
                let ours = hash(&self.outputs[path]);
                if let Some(old) = originals.get(path) {
                    if raw_hash(root, path) == Some(ours.clone()) {
                        let _ = install(root, path, old, Some(&ours));
                    }
                } else {
                    #[cfg(any(target_os = "linux", target_os = "macos"))]
                    let _ = atomic_fs::rollback_new_file(root, path, &ours, *inode);
                    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
                    {
                        let _ = inode;
                        if raw_hash(root, path) == Some(ours) {
                            let _ = fs::remove_file(root.join(path));
                        }
                    }
                }
            }
            return Err(e);
        }
        info.written = new;
        if accept {
            info.written.extend(existing);
        }
        Ok(info)
    }
}

pub fn accept_pending_patch(ws: &Workspace, owner: &str) -> io::Result<ResultInfo> {
    let mut candidate = read::<Pending>(&patch_dir(ws, owner)?.join("candidate.json"))?
        .ok_or_else(|| io::Error::other("no pending patch"))?
        .candidate;
    if !candidate.pin.unit().has_owner() || candidate.pin.unit().owner() != owner {
        return Err(io::Error::other("wrong patch"));
    }
    candidate.narrow();
    candidate.publish(ws, true)
}

fn raw_hash(root: &Path, path: &str) -> Option<String> {
    file_hash(root, path).ok().flatten()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn secret_files_are_excluded_from_workspace_copy() {
        let tmp = tempfile::tempdir().unwrap();
        let src = tmp.path().join("src");
        let dst = tmp.path().join("dst");
        fs::create_dir_all(src.join("prompts")).unwrap();
        fs::create_dir_all(src.join("nested")).unwrap();
        fs::create_dir_all(src.join(".ssh")).unwrap();
        fs::create_dir_all(&dst).unwrap();

        fs::write(src.join("prompts/a.prompt.md"), "# A\n").unwrap();
        fs::write(src.join("ok.rs"), "pub fn ok() {}\n").unwrap();
        for secret in [
            ".env",
            ".env.local",
            ".env.production",
            ".npmrc",
            ".netrc",
            ".pypirc",
            "server.pem",
            "private.key",
            "id_rsa",
            "id_ed25519",
            "id_ed25519.pub",
            ".ssh/id_rsa",
            "nested/.env",
            "nested/credentials.json",
        ] {
            fs::write(src.join(secret), "TOP_SECRET").unwrap();
        }
        let unit = Unit::new(
            Some("prompts/a.prompt.md".into()),
            Default::default(),
            Default::default(),
            Default::default(),
        );
        copy_workspace(&src, &dst, &unit).unwrap();
        assert!(dst.join("prompts/a.prompt.md").is_file());
        assert!(dst.join("ok.rs").is_file());
        for secret in [
            ".env",
            ".env.local",
            ".env.production",
            ".npmrc",
            ".netrc",
            ".pypirc",
            "server.pem",
            "private.key",
            "id_rsa",
            "id_ed25519",
            "id_ed25519.pub",
            ".ssh/id_rsa",
            "nested/.env",
            "nested/credentials.json",
        ] {
            assert!(
                !dst.join(secret).exists(),
                "secret leaked into copy: {secret}"
            );
        }
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn atomic_install_and_staged_rollback_preserve_concurrent_developer_saves() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        fs::create_dir_all(root.join("src")).unwrap();

        // New file install returns inode; unmodified file rolls back cleanly.
        let inode = install(root, "src/new.rs", "generated", None)
            .unwrap()
            .expect("inode");
        assert_eq!(
            fs::read_to_string(root.join("src/new.rs")).unwrap(),
            "generated"
        );
        atomic_fs::rollback_new_file(root, "src/new.rs", &hash("generated"), Some(inode)).unwrap();
        assert!(!root.join("src/new.rs").exists());

        // If developer overwrites the newly installed file before rollback, rollback preserves it!
        let inode2 = install(root, "src/edited.rs", "generated", None)
            .unwrap()
            .expect("inode");
        fs::write(root.join("src/edited.rs"), "developer save").unwrap();
        atomic_fs::rollback_new_file(root, "src/edited.rs", &hash("generated"), Some(inode2))
            .unwrap();
        assert_eq!(
            fs::read_to_string(root.join("src/edited.rs")).unwrap(),
            "developer save"
        );

        // Existing file atomic exchange succeeds when unchanged and rejects stale hash.
        let old_hash = hash("developer save");
        assert!(install(root, "src/edited.rs", "v2", Some(&hash("stale"))).is_err());
        assert_eq!(
            fs::read_to_string(root.join("src/edited.rs")).unwrap(),
            "developer save"
        );
        install(root, "src/edited.rs", "v2", Some(&old_hash)).unwrap();
        assert_eq!(
            fs::read_to_string(root.join("src/edited.rs")).unwrap(),
            "v2"
        );
    }
}

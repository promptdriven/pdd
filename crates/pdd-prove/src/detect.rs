// Prompt: prompts/cli/prove.prompt.md

//! Local dependencies for temporary Git worktrees.

pub use pdd_core::test_runner::{
    detect_repo_test_command, detect_repo_test_command_with_env,
    detect_repo_test_command_with_probe, resolve_local_venv_pytest,
};
use pdd_infra::git::git_exec;
use regex::Regex;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

const LOCAL_DEP_DIRS: &[&str] = &["node_modules", ".venv", "venv"];

fn dep_manifest_or_lockfile_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?:^|/)(?:package\.json|package-lock\.json|npm-shrinkwrap\.json|pnpm-lock\.yaml|yarn\.lock|bun\.lockb?|pyproject\.toml|poetry\.lock|uv\.lock|Pipfile(?:\.lock)?|setup\.(?:py|cfg)|requirements(?:[-_.][^/]*)?\.txt)$").expect("re")
    })
}

fn reusable_dependency_dirs<'a>(
    root: &Path,
    names: &'a [&str],
    changed_from_base: &[String],
) -> Vec<(&'a str, PathBuf)> {
    if changed_from_base
        .iter()
        .any(|f| dep_manifest_or_lockfile_re().is_match(f))
    {
        return Vec::new();
    }
    let Ok(root_real) = fs::canonicalize(root) else {
        return Vec::new();
    };
    names
        .iter()
        .filter_map(|&name| {
            let src = root_real.join(name);
            let meta = fs::symlink_metadata(&src).ok()?;
            if !meta.file_type().is_dir() {
                return None;
            }
            let tracked = git_exec(&root_real, &["ls-files", "--error-unmatch", "--", name]);
            (tracked.status_code() == Some(1)).then_some((name, src))
        })
        .collect()
}

pub(crate) fn symlink_local_dependency_dirs(
    root: &Path,
    worktrees: &[&Path],
    changed_from_base: &[String],
) -> (Vec<PathBuf>, Vec<String>) {
    let mut links = Vec::new();
    let mut dirs = Vec::new();
    for (dir_name, src_path) in reusable_dependency_dirs(root, LOCAL_DEP_DIRS, changed_from_base) {
        let mut linked_any = false;
        for wt in worktrees {
            let dst_path = wt.join(dir_name);
            if fs::symlink_metadata(&dst_path).is_ok() {
                continue;
            }
            if symlink_dir(&src_path, &dst_path).is_ok() {
                links.push(dst_path);
                linked_any = true;
            }
        }
        if linked_any {
            dirs.push(dir_name.to_string());
        }
    }
    (links, dirs)
}

fn symlink_dir(src: &Path, dst: &Path) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(src, dst)
    }
    #[cfg(windows)]
    {
        std::os::windows::fs::symlink_dir(src, dst)
    }
}

// A venv may retain absolute paths to the live checkout in its launchers and
// editable installs. Use a normal test-runner fallback for detached branches.
pub(crate) fn copy_local_dependency_dirs(
    root: &Path,
    worktree: &Path,
    changed_from_base: &[String],
) -> Result<(), String> {
    let root = root.canonicalize().map_err(|err| err.to_string())?;
    let worktree = worktree.canonicalize().map_err(|err| err.to_string())?;
    for (name, src) in reusable_dependency_dirs(&root, &["node_modules"], changed_from_base) {
        let dst = worktree.join(name);
        if fs::symlink_metadata(&dst).is_ok() {
            continue;
        }
        match copy_private_tree(&root, &worktree, &src, &src, &dst) {
            Ok(()) => (),
            Err(err) if err.kind() == io::ErrorKind::Unsupported => {
                // An optional installation with a link that cannot be recreated
                // cannot be safely reused. Discard the partial copy.
                fs::remove_dir_all(&dst).map_err(|err| err.to_string())?;
            }
            Err(err) => {
                return Err(format!(
                    "Could not copy {name} into the proof worktree: {err}"
                ))
            }
        }
    }
    Ok(())
}

fn copy_private_tree(
    root: &Path,
    worktree: &Path,
    dep_root: &Path,
    src: &Path,
    dst: &Path,
) -> io::Result<()> {
    let meta = fs::symlink_metadata(src)?;
    if meta.file_type().is_dir() {
        fs::create_dir(dst)?;
        for entry in fs::read_dir(src)? {
            let entry = entry?;
            copy_private_tree(
                root,
                worktree,
                dep_root,
                &entry.path(),
                &dst.join(entry.file_name()),
            )?;
        }
        return Ok(());
    }
    if meta.file_type().is_file() {
        fs::copy(src, dst)?;
        return Ok(());
    }
    if meta.file_type().is_symlink() {
        return copy_private_link(root, worktree, dep_root, src, dst);
    }
    Err(io::ErrorKind::Unsupported.into())
}

fn copy_private_link(
    root: &Path,
    worktree: &Path,
    dep_root: &Path,
    src: &Path,
    dst: &Path,
) -> io::Result<()> {
    let target = src.canonicalize().map_err(|_| io::ErrorKind::Unsupported)?;
    let relative = target
        .strip_prefix(root)
        .map_err(|_| io::ErrorKind::Unsupported)?;
    let mut relocated = worktree.join(relative);
    if !target.starts_with(dep_root) {
        relocated = relocated
            .canonicalize()
            .map_err(|_| io::ErrorKind::Unsupported)?;
        if !relocated.starts_with(worktree) {
            return Err(io::ErrorKind::Unsupported.into());
        }
    }
    let result = if target.is_dir() {
        symlink_dir(&relocated, dst)
    } else {
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(&relocated, dst)
        }
        #[cfg(windows)]
        {
            std::os::windows::fs::symlink_file(&relocated, dst)
        }
    };
    result.map_err(|error| optional_symlink_error(error, cfg!(windows)))
}

fn optional_symlink_error(error: io::Error, windows: bool) -> io::Error {
    const ERROR_PRIVILEGE_NOT_HELD: i32 = 1314;
    if windows
        && (error.kind() == io::ErrorKind::PermissionDenied
            || error.raw_os_error() == Some(ERROR_PRIVILEGE_NOT_HELD))
    {
        return io::Error::new(io::ErrorKind::Unsupported, error);
    }
    error
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn windows_symlink_permission_errors_allow_skipping_optional_dependencies() {
        for error in [
            io::Error::from_raw_os_error(1314),
            io::Error::from(io::ErrorKind::PermissionDenied),
        ] {
            assert_eq!(
                optional_symlink_error(error, true).kind(),
                io::ErrorKind::Unsupported
            );
        }
        let denied = io::ErrorKind::PermissionDenied;
        assert_eq!(optional_symlink_error(denied.into(), false).kind(), denied);
        let not_found = io::ErrorKind::NotFound;
        assert_eq!(
            optional_symlink_error(not_found.into(), true).kind(),
            not_found
        );
    }
}

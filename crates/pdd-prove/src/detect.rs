// Prompt: prompts/cli/prove.prompt.md

//! Local dependencies for temporary Git worktrees.

pub use pdd_core::test_runner::{
    detect_repo_test_command, detect_repo_test_command_with_env,
    detect_repo_test_command_with_probe, resolve_local_venv_pytest,
};
use pdd_infra::git::git_exec;
use regex::Regex;
use std::fs;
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

/// Only use a caller launcher when the command sees that same file in its checkout.
pub(crate) fn discover(
    snapshot: &Path,
    execution: &Path,
    caller: &Path,
    env: &std::collections::BTreeMap<String, String>,
) -> Option<String> {
    let local = resolve_local_venv_pytest(caller).is_some_and(|rel| {
        caller
            .join(&rel)
            .canonicalize()
            .is_ok_and(|src| execution.join(rel).canonicalize().as_ref().ok() == Some(&src))
    });
    pdd_core::test_runner::detect_with_local_pytest(
        snapshot,
        env,
        None,
        if local { caller } else { execution },
    )
}

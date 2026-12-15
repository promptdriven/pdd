// Prompt: prompts/cli/prove.prompt.md

use crate::detect::symlink_local_dependency_dirs;
use crate::types::{list_tracked_diff_files, untracked_overlay_files};
use pdd_infra::fs_safe::remove_symlink_cross_platform;
use pdd_infra::git::git_exec;
use pdd_infra::path::is_canonical_repo_path;
use pdd_infra::redact::{cause_text, redact_secrets};
use pdd_infra::subprocess::write_stderr_safe;
use std::collections::BTreeMap;
use std::env::{join_paths, split_paths};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use tempfile::TempDir;

pub(crate) struct ProofWorktrees {
    root: PathBuf,
    parent: TempDir,
    paths: Vec<PathBuf>,
    linked_deps: Vec<PathBuf>,
    #[cfg(unix)]
    _signals: crate::termination::Guard,
}

impl ProofWorktrees {
    pub(crate) fn new(root: &Path) -> Result<Self, String> {
        #[cfg(unix)]
        let signals = crate::termination::Guard::install().map_err(|err| err.to_string())?;
        let parent = tempfile::Builder::new()
            .prefix("pdd-prove-")
            .tempdir()
            .map_err(|err| format!("Could not create a temporary proof directory: {err}"))?;
        Ok(Self {
            root: root.to_path_buf(),
            parent,
            paths: Vec::new(),
            linked_deps: Vec::new(),
            #[cfg(unix)]
            _signals: signals,
        })
    }

    pub(crate) fn add(&mut self, name: &str, sha: &str) -> Result<PathBuf, String> {
        let path = self.parent.path().join(name);
        let hooks_dir = self.parent.path().join("hooks-disabled");
        let hooks_option = format!("core.hooksPath={}", hooks_dir.display());
        let worktree_path = path
            .to_str()
            .ok_or("The temporary proof directory path is not UTF-8")?;
        // Suppress checkout hooks for these temporary snapshots.
        let output = git_exec(
            &self.root,
            &[
                "-c",
                &hooks_option,
                "worktree",
                "add",
                "--detach",
                worktree_path,
                sha,
            ],
        );
        if !output.ok() {
            return Err(git_error(
                "Could not create a detached proof worktree",
                &output.stderr_utf8(),
            ));
        }
        self.paths.push(path.clone());
        Ok(path)
    }

    pub(crate) fn isolated_head(
        &mut self,
        head_sha: &str,
        base_sha: &str,
        include_untracked: bool,
    ) -> Result<PathBuf, String> {
        let mut changed = list_tracked_diff_files(&self.root, base_sha)?;
        changed.extend(list_tracked_diff_files(&self.root, head_sha)?);
        // A local install can reflect untracked manifests even when the proof omits them.
        let untracked = untracked_overlay_files(&self.root)?;
        let worktree = self.add("head", head_sha)?;
        self.apply_tracked_edits(&worktree, head_sha)?;
        if include_untracked && !untracked.is_empty() {
            copy_working_tree_overlay(&self.root, &worktree, &untracked, false)?;
        }
        changed.extend(untracked);
        let (links, _) = symlink_local_dependency_dirs(&self.root, &[&worktree], &changed);
        self.linked_deps.extend(links);
        Ok(worktree)
    }

    fn apply_tracked_edits(&self, worktree: &Path, head_sha: &str) -> Result<(), String> {
        let patch_path = self.parent.path().join("tracked.patch");
        let patch = fs::File::create(&patch_path).map_err(|err| err.to_string())?;
        // Git's binary patch preserves tracked changes, including additions, deletions,
        // executable bits, symlinks and file/directory transitions.
        let output = Command::new("git")
            .args([
                "diff",
                "--binary",
                "--ignore-submodules=dirty",
                "--no-color",
                "--no-ext-diff",
                "--no-textconv",
                "--src-prefix=a/",
                "--dst-prefix=b/",
                head_sha,
                "--",
            ])
            .current_dir(&self.root)
            .stdin(Stdio::null())
            .stdout(patch)
            .output()
            .map_err(|err| format!("Could not capture tracked proof edits: {err}"))?;
        if !output.status.success() {
            return Err(git_error(
                "Could not capture tracked proof edits",
                &String::from_utf8_lossy(&output.stderr),
            ));
        }
        if fs::metadata(&patch_path)
            .map_err(|err| err.to_string())?
            .len()
            == 0
        {
            return Ok(());
        }
        let patch_path = patch_path
            .to_str()
            .ok_or("The temporary patch path is not UTF-8")?;
        let applied = git_exec(
            worktree,
            &["apply", "--whitespace=nowarn", "--", patch_path],
        );
        if !applied.ok() {
            return Err(git_error(
                "Could not apply tracked edits to the detached worktree",
                &applied.stderr_utf8(),
            ));
        }
        Ok(())
    }
}

impl Drop for ProofWorktrees {
    fn drop(&mut self) {
        for link_path in self.linked_deps.drain(..) {
            let _ = remove_symlink_cross_platform(&link_path);
        }
        for path in self.paths.iter().rev() {
            let path = path.to_string_lossy();
            let output = git_exec(
                &self.root,
                &["worktree", "remove", "--force", "--force", &path],
            );
            if !output.ok() {
                write_stderr_safe(&format!(
                    "{}\n",
                    git_error(
                        "Could not unregister a detached proof worktree",
                        &output.stderr_utf8(),
                    )
                ));
            }
        }
    }
}

fn git_error(action: &str, stderr: &str) -> String {
    let reason = cause_text(&redact_secrets(stderr, &[]), &[]);
    if reason.is_empty() {
        action.to_string()
    } else {
        format!("{action}: {reason}")
    }
}

pub(crate) fn execution_env(
    root: &Path,
    path: &Path,
    env: &BTreeMap<String, String>,
) -> BTreeMap<String, String> {
    #[cfg(windows)]
    let mut env: BTreeMap<String, String> = env
        .iter()
        .map(|(key, value)| (key.to_ascii_uppercase(), value.clone()))
        .collect();
    #[cfg(not(windows))]
    let mut env = env.clone();
    for key in [
        "GIT_DIR",
        "GIT_WORK_TREE",
        "GIT_INDEX_FILE",
        "GIT_COMMON_DIR",
        "GIT_PREFIX",
        "GIT_OBJECT_DIRECTORY",
        "GIT_ALTERNATE_OBJECT_DIRECTORIES",
        "GIT_QUARANTINE_PATH",
    ] {
        env.remove(key);
    }
    // Preserve missing suffixes (for example a build directory that does not exist yet).
    let canonical_root = root.canonicalize().ok();
    let relocate = |entry: &Path| {
        if let Ok(relative) = entry.strip_prefix(root) {
            return Some(path.join(relative));
        }
        if !entry.is_absolute() {
            return None;
        }
        let base = canonical_root.as_ref()?;
        for ancestor in entry.ancestors() {
            if ancestor.canonicalize().ok().as_ref() == Some(base) {
                return Some(path.join(entry.strip_prefix(ancestor).ok()?));
            }
        }
        None
    };
    // Absolute search paths into the source checkout should select the detached
    // files or fall through to the user's next search directory.
    for key in ["PATH", "NODE_PATH", "PYTHONPATH"] {
        if let Some(value) = env.get(key) {
            let relocated = split_paths(value).map(|entry| relocate(&entry).unwrap_or(entry));
            if let Ok(value) = join_paths(relocated) {
                env.insert(key.to_string(), value.to_string_lossy().into_owned());
            }
        }
    }
    for key in ["VIRTUAL_ENV", "UV_PROJECT_ENVIRONMENT", "PYTHONHOME"] {
        if let Some(relocated) = env.get(key).and_then(|value| relocate(Path::new(value))) {
            if relocated.exists() {
                env.insert(key.to_string(), relocated.to_string_lossy().into_owned());
            } else {
                env.remove(key);
            }
        }
    }
    env.insert("PWD".to_string(), path.to_string_lossy().into_owned());
    let cargo_target = path.join("target").to_string_lossy().into_owned();
    env.insert("CARGO_TARGET_DIR".to_string(), cargo_target);
    env.insert(
        "CARGO_BUILD_BUILD_DIR".to_string(),
        path.join("target")
            .join("build")
            .to_string_lossy()
            .into_owned(),
    );
    env
}

fn assert_dir_within(base_real: &Path, full_path: &Path, rel_path: &str) -> Result<(), String> {
    let parent = full_path
        .parent()
        .ok_or_else(|| format!("Refused escaping parent directory for overlay path: {rel_path}"))?;
    let dir_real = fs::canonicalize(parent).map_err(|e| e.to_string())?;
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
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                if !create_dirs {
                    return Ok((base_real.join(rel_path), None));
                }
                fs::create_dir(&cur).map_err(|e| e.to_string())?;
                fs::symlink_metadata(&cur).map_err(|e| e.to_string())?
            }
            Err(e) => return Err(e.to_string()),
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
    let leaf_meta = match fs::symlink_metadata(&full_path) {
        Ok(m) => Some(m),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
        Err(e) => return Err(e.to_string()),
    };
    if leaf_meta
        .as_ref()
        .is_some_and(|m| m.file_type().is_symlink())
    {
        return Err(format!("Refused symlinked overlay path: {rel_path}"));
    }
    Ok((full_path, leaf_meta))
}

pub(crate) fn copy_working_tree_overlay(
    root: &Path,
    worktree: &Path,
    rel_paths: &[String],
    delete_missing: bool,
) -> Result<Vec<String>, String> {
    let root_real = fs::canonicalize(root).map_err(|e| e.to_string())?;
    let wt_real = fs::canonicalize(worktree).map_err(|e| e.to_string())?;
    let mut mirrored = Vec::new();
    for rel in rel_paths {
        if !is_canonical_repo_path(rel) {
            return Err(format!("Unsafe overlay path: {rel}"));
        }
        let (src_full, src_meta) = walk_checked_segments(&root_real, rel, false)?;
        let Some(src_m) = src_meta else {
            if delete_missing {
                let (dst_full, dst_meta) = walk_checked_segments(&wt_real, rel, false)?;
                if let Some(dm) = dst_meta {
                    if !dm.file_type().is_file() {
                        return Err(format!(
                            "Refused non-regular deletion target in worktree: {rel}"
                        ));
                    }
                    assert_dir_within(&wt_real, &dst_full, rel)?;
                    fs::remove_file(&dst_full).map_err(|err| err.to_string())?;
                    mirrored.push(rel.clone());
                }
            }
            continue;
        };
        if src_m.is_dir() && src_full.join(".git").exists() {
            continue; // A dirty submodule is a Git link, not an overlay file.
        }
        if !src_m.file_type().is_file() {
            return Err(format!("Refused non-regular overlay file: {rel}"));
        }
        assert_dir_within(&root_real, &src_full, rel)?;
        let (dst_full, dst_meta) = walk_checked_segments(&wt_real, rel, true)?;
        if dst_meta.as_ref().is_some_and(|m| !m.file_type().is_file()) {
            return Err(format!(
                "Refused non-regular destination in worktree: {rel}"
            ));
        }
        assert_dir_within(&wt_real, &dst_full, rel)?;
        fs::copy(&src_full, &dst_full).map_err(|err| err.to_string())?;
        mirrored.push(rel.clone());
    }
    Ok(mirrored)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lock::WorktreeLock;
    use pdd_infra::git::resolve_commit;

    fn git(cwd: &Path, args: &[&str]) {
        let result = git_exec(cwd, args);
        assert!(result.ok(), "git {args:?}: {}", result.stderr_utf8());
    }

    #[test]
    fn isolated_snapshot_mirrors_edits_reuses_dependencies_and_relocates_builds() {
        let repo = tempfile::tempdir().unwrap();
        let root = repo.path();
        git(root, &["init", "--quiet"]);
        fs::write(root.join(".gitignore"), "node_modules/\ntarget/\n").unwrap();
        fs::write(root.join("edited"), "original").unwrap();
        fs::write(root.join("deleted"), "original").unwrap();
        git(root, &["add", "."]);
        git(
            root,
            &[
                "-c",
                "user.email=test@example.com",
                "-c",
                "user.name=Test",
                "-c",
                "commit.gpgsign=false",
                "commit",
                "--quiet",
                "-m",
                "Base",
            ],
        );
        let head = resolve_commit(root, "HEAD").unwrap();
        fs::write(root.join("edited"), [0, 1, 2, 3]).unwrap();
        fs::remove_file(root.join("deleted")).unwrap();
        fs::write(root.join("staged"), "new").unwrap();
        git(root, &["add", "staged"]);
        fs::write(root.join("new"), "untracked").unwrap();
        let dependency = root.join("node_modules/pkg");
        fs::create_dir_all(&dependency).unwrap();
        fs::write(dependency.join("helper"), "caller copy").unwrap();
        #[cfg(unix)]
        std::os::unix::fs::symlink(dependency.join("helper"), root.join("node_modules/helper"))
            .unwrap();

        let mut worktrees = ProofWorktrees::new(root).unwrap();
        let isolated = worktrees.isolated_head(&head, &head, true).unwrap();
        assert_eq!(fs::read(isolated.join("edited")).unwrap(), [0, 1, 2, 3]);
        assert!(!isolated.join("deleted").exists());
        assert_eq!(fs::read_to_string(isolated.join("staged")).unwrap(), "new");
        assert_eq!(
            fs::read_to_string(isolated.join("new")).unwrap(),
            "untracked"
        );
        #[cfg(unix)]
        {
            assert!(isolated.join("node_modules").is_symlink());
            assert_eq!(
                fs::read_to_string(isolated.join("node_modules/helper")).unwrap(),
                "caller copy"
            );
        }
        let original_env = BTreeMap::from([
            (
                "CARGO_TARGET_DIR".to_string(),
                root.join("target").to_string_lossy().into_owned(),
            ),
            (
                "NODE_PATH".to_string(),
                root.join("node_modules").to_string_lossy().into_owned(),
            ),
            (
                "VIRTUAL_ENV".to_string(),
                root.join(".venv").to_string_lossy().into_owned(),
            ),
        ]);
        let isolated_env = execution_env(root, &isolated, &original_env);
        assert_eq!(
            Path::new(&isolated_env["CARGO_TARGET_DIR"]),
            isolated.join("target")
        );
        assert_eq!(
            Path::new(&isolated_env["NODE_PATH"]),
            isolated.join("node_modules")
        );
        assert!(!isolated_env.contains_key("VIRTUAL_ENV"));
        let _caller_lock = WorktreeLock::acquire(root).unwrap();
        drop(WorktreeLock::acquire(&isolated).unwrap());

        let base = worktrees.add("base", &head).unwrap();
        assert_eq!(fs::read_to_string(base.join("edited")).unwrap(), "original");
        assert!(!base.join("new").exists());
        drop(worktrees);
        assert!(!isolated.exists());
        assert!(!base.exists());
        assert_eq!(
            git_exec(root, &["worktree", "list", "--porcelain"])
                .stdout_utf8()
                .lines()
                .filter(|line| line.starts_with("worktree "))
                .count(),
            1
        );

        fs::write(root.join("package-lock.json"), "{}").unwrap();
        let mut trees = ProofWorktrees::new(root).unwrap();
        let snapshot = trees.isolated_head(&head, &head, false).unwrap();
        assert!(!snapshot.join("package-lock.json").exists());
        assert!(!snapshot.join("node_modules").exists());
        drop(trees);
        fs::remove_file(root.join("package-lock.json")).unwrap();
        fs::write(root.join("package.json"), "{}").unwrap();
        git(root, &["add", "package.json"]);
        let mut worktrees = ProofWorktrees::new(root).unwrap();
        let isolated = worktrees.isolated_head(&head, &head, false).unwrap();
        assert!(isolated.join("package.json").exists());
        assert!(!isolated.join("node_modules").exists());
        assert!(!isolated.join("new").exists());
    }

    #[cfg(unix)]
    #[test]
    fn environment_relocates_aliases_and_missing_suffixes() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("source");
        let alias = tmp.path().join("alias");
        let detached = tmp.path().join("detached");
        fs::create_dir(&root).unwrap();
        fs::create_dir_all(detached.join(".venv")).unwrap();
        std::os::unix::fs::symlink(&root, &alias).unwrap();
        for (from, entry) in [(&root, &alias), (&alias, &root)] {
            let env = BTreeMap::from([
                (
                    "PATH".into(),
                    entry.join("missing/bin").display().to_string(),
                ),
                (
                    "VIRTUAL_ENV".into(),
                    entry.join(".venv").display().to_string(),
                ),
            ]);
            let relocated = execution_env(from, &detached, &env);
            assert_eq!(Path::new(&relocated["PATH"]), detached.join("missing/bin"));
            assert_eq!(Path::new(&relocated["VIRTUAL_ENV"]), detached.join(".venv"));
        }
    }

    #[test]
    fn dirty_submodules_do_not_become_overlay_files() {
        let repo = tempfile::tempdir().unwrap();
        let root = repo.path();
        git(root, &["init", "-q"]);
        let sub = root.join("child");
        fs::create_dir(&sub).unwrap();
        git(&sub, &["init", "-q"]);
        let commit = [
            "-c",
            "user.email=test@example.com",
            "-c",
            "user.name=Test",
            "commit",
            "-qm",
            "base",
        ];
        fs::write(sub.join("file"), "base").unwrap();
        git(&sub, &["add", "."]);
        git(&sub, &commit);
        git(root, &["add", "child"]);
        git(root, &commit);
        fs::write(sub.join("file"), "dirty").unwrap();
        let mut trees = ProofWorktrees::new(root).unwrap();
        let checkout = trees.isolated_head("HEAD", "HEAD", false).unwrap();
        assert!(
            copy_working_tree_overlay(root, &checkout, &["child".into()], true)
                .unwrap()
                .is_empty()
        );
        assert_eq!(fs::read_to_string(sub.join("file")).unwrap(), "dirty");
    }
}

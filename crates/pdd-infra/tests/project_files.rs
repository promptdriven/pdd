//! Project root resolution and file enumeration for Git and non-Git projects:
//! deterministic ordering, existing exclusions, symlink boundaries, and clear errors.

use pdd_infra::git::{
    list_project_files, resolve_project_directory_root, resolve_project_root, ProjectKind,
};
use std::fs;
use std::path::Path;
use std::process::Command;

fn git(root: &Path, args: &[&str]) {
    let out = Command::new("git")
        .args(args)
        .current_dir(root)
        .env("GIT_AUTHOR_NAME", "t")
        .env("GIT_AUTHOR_EMAIL", "t@example.com")
        .env("GIT_COMMITTER_NAME", "t")
        .env("GIT_COMMITTER_EMAIL", "t@example.com")
        .output()
        .expect("git");
    assert!(
        out.status.success(),
        "git {args:?}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

fn write(root: &Path, rel: &str, text: &str) {
    let full = root.join(rel);
    fs::create_dir_all(full.parent().unwrap()).unwrap();
    fs::write(full, text).unwrap();
}

fn canonical(root: &Path) -> std::path::PathBuf {
    fs::canonicalize(root).unwrap()
}

#[test]
fn git_project_keeps_git_visible_semantics_and_ignored_files_stay_out() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    git(root, &["init", "-q"]);
    write(root, ".gitignore", "ignored.txt\nbuild/\nnode_modules/\n");
    write(root, "tracked.txt", "t");
    write(root, "ignored.txt", "i");
    write(root, "build/out.o", "b");
    write(root, "node_modules/pkg/index.js", "n");
    write(root, "untracked.txt", "u");
    git(root, &["add", "tracked.txt", ".gitignore"]);
    git(root, &["commit", "-qm", "init"]);

    let project = resolve_project_root(root);
    assert_eq!(project.kind(), ProjectKind::Git);
    assert!(project.is_git());
    assert_eq!(project.path(), canonical(root));
    let files = list_project_files(&project).unwrap();
    assert!(files.contains(&"tracked.txt".to_string()));
    assert!(files.contains(&"untracked.txt".to_string()));
    assert!(files.contains(&".gitignore".to_string()));
    assert!(!files.contains(&"ignored.txt".to_string()), "{files:?}");
    assert!(!files.iter().any(|f| f.starts_with("build/")), "{files:?}");
    assert!(
        !files.iter().any(|f| f.starts_with("node_modules/")),
        "{files:?}"
    );
    assert!(!files.iter().any(|f| f.starts_with(".git/")), "{files:?}");
    let mut sorted = files.clone();
    sorted.sort();
    assert_eq!(files, sorted, "deterministic order");
}

#[test]
fn git_kind_never_falls_back_to_the_walk_and_directory_kind_never_calls_git() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    git(root, &["init", "-q"]);
    write(root, ".gitignore", "ignored.txt\n");
    write(root, "a.txt", "a");
    write(root, "ignored.txt", "i");
    git(root, &["add", "a.txt", ".gitignore"]);
    git(root, &["commit", "-qm", "init"]);

    // Corrupt the index: `git rev-parse` still proves this is a Git worktree, but
    // `git ls-files` fails. A Git root reports that error instead of quietly widening to
    // a filesystem walk that could include ignored files.
    fs::write(root.join(".git/index"), b"not an index").unwrap();
    let project = resolve_project_root(root);
    assert_eq!(project.kind(), ProjectKind::Git);
    let err = list_project_files(&project).unwrap_err();
    assert_eq!(err.code(), "git-files-unavailable");

    // The same folder as a plain directory does not consult Git at all.
    let plain = resolve_project_directory_root(root);
    assert_eq!(plain.kind(), ProjectKind::Directory);
    let files = list_project_files(&plain).unwrap();
    assert!(files.contains(&"a.txt".to_string()));
    assert!(!files.contains(&"ignored.txt".to_string()), "{files:?}");
}

#[test]
fn corrupt_git_marker_keeps_git_semantics_instead_of_walking() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(root, ".gitignore", "ignored.txt\n");
    write(root, "ignored.txt", "i");
    fs::write(root.join(".git"), "not a gitdir\n").unwrap();

    // A `.git` marker that Git rejects must not degrade to the filesystem walk:
    // that walk could include files `.git/info/exclude` or global excludes hide.
    let project = resolve_project_root(root);
    assert_eq!(project.kind(), ProjectKind::Git);
    let err = list_project_files(&project).unwrap_err();
    assert_eq!(err.code(), "git-files-unavailable");
}

#[test]
fn non_git_project_walks_nested_dirs_with_existing_exclusions() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(root, ".gitignore", "generated/\n*.log\n");
    write(root, "src/app.rs", "a");
    write(root, "src/nested/deep/util.rs", "u");
    write(root, "docs/readme.md", "r");
    write(root, "generated/out.rs", "g");
    write(root, "debug.log", "l");
    for ignored in [
        "node_modules/pkg/index.js",
        "build/out.o",
        "dist/bundle.js",
        "target/debug/x",
        "__pycache__/m.pyc",
        ".venv/lib.py",
        "venv/lib.py",
        ".pytest_cache/x",
        ".git/config",
    ] {
        write(root, ignored, "x");
    }

    let project = resolve_project_root(root);
    assert_eq!(project.kind(), ProjectKind::Directory);
    assert_eq!(project.path(), canonical(root));
    let files = list_project_files(&project).unwrap();
    assert_eq!(
        files,
        vec![
            ".gitignore".to_string(),
            "docs/readme.md".to_string(),
            "src/app.rs".to_string(),
            "src/nested/deep/util.rs".to_string(),
        ]
    );
}

#[test]
fn explicit_root_and_nested_start_resolve_as_documented() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(root, "top.txt", "t");
    write(root, "nested/child.txt", "c");

    // Explicit root: pass the project folder itself.
    let explicit = resolve_project_root(root);
    assert_eq!(explicit.path(), canonical(root));
    assert_eq!(
        list_project_files(&explicit).unwrap(),
        vec!["nested/child.txt".to_string(), "top.txt".to_string()]
    );

    // Nested start outside Git stays the caller's folder unless the root is passed.
    let nested = resolve_project_root(&root.join("nested"));
    assert_eq!(nested.path(), canonical(&root.join("nested")));
    assert_eq!(
        list_project_files(&nested).unwrap(),
        vec!["child.txt".to_string()]
    );
}

#[test]
fn empty_directory_lists_nothing() {
    let dir = tempfile::tempdir().unwrap();
    let project = resolve_project_root(dir.path());
    assert_eq!(project.kind(), ProjectKind::Directory);
    assert!(list_project_files(&project).unwrap().is_empty());
}

#[test]
fn missing_or_non_directory_root_reports_a_clear_error() {
    let dir = tempfile::tempdir().unwrap();
    let missing = dir.path().join("does-not-exist");
    let project = resolve_project_root(&missing);
    let err = list_project_files(&project).unwrap_err();
    assert_eq!(err.code(), "project-files-unavailable");
    assert_eq!(err.path(), project.path());
    let msg = err.to_string();
    assert!(
        msg.contains("could not open the project directory"),
        "{msg}"
    );
    assert!(msg.contains("does-not-exist"), "{msg}");

    write(dir.path(), "plain.txt", "p");
    let file_root = resolve_project_root(&dir.path().join("plain.txt"));
    let err = list_project_files(&file_root).unwrap_err();
    assert!(err
        .to_string()
        .contains("could not read the project directory"));
}

#[test]
fn symlink_boundaries_are_not_crossed() {
    let outside = tempfile::tempdir().unwrap();
    write(outside.path(), "secret.txt", "s");
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(root, "real.txt", "r");

    let link_dir = root.join("link-dir");
    let link_file = root.join("link-file.txt");
    let made = make_symlink(outside.path(), &link_dir)
        && make_symlink(&outside.path().join("secret.txt"), &link_file);
    if !made {
        // Not exercised on this run: Windows without symlink privilege.
        eprintln!("skipping symlink boundary assertions: symlinks are unavailable here");
        return;
    }
    let files = list_project_files(&resolve_project_root(root)).unwrap();
    assert_eq!(files, vec!["real.txt".to_string()], "{files:?}");
    assert!(!files.iter().any(|f| f.contains("secret")), "{files:?}");
}

#[cfg(unix)]
fn make_symlink(target: &Path, link: &Path) -> bool {
    std::os::unix::fs::symlink(target, link).is_ok()
}

#[cfg(windows)]
fn make_symlink(target: &Path, link: &Path) -> bool {
    if link.extension().is_some() {
        std::os::windows::fs::symlink_file(target, link).is_ok()
    } else {
        std::os::windows::fs::symlink_dir(target, link).is_ok()
    }
}

#[cfg(not(any(unix, windows)))]
fn make_symlink(_target: &Path, _link: &Path) -> bool {
    false
}

#[cfg(unix)]
#[test]
fn unreadable_directory_root_reports_an_error() {
    use std::os::unix::fs::PermissionsExt;
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().join("locked");
    fs::create_dir_all(&root).unwrap();
    fs::set_permissions(&root, fs::Permissions::from_mode(0o000)).unwrap();
    let result = list_project_files(&resolve_project_root(&root));
    fs::set_permissions(&root, fs::Permissions::from_mode(0o755)).unwrap();
    // A privileged test runner can read the directory anyway. Say so instead of
    // passing silently as if the failure path had been exercised.
    match result {
        Ok(_) => {
            eprintln!("skipping unreadable-root assertions: this runner can read a 0o000 directory")
        }
        Err(err) => {
            assert_eq!(err.code(), "project-files-unavailable");
            assert!(err.to_string().contains("project directory"), "{err}");
        }
    }
}

#[test]
fn linked_worktree_metadata_resolves_to_the_worktree_root() {
    let main = tempfile::tempdir().unwrap();
    let wt_parent = tempfile::tempdir().unwrap();
    let wt = wt_parent.path().join("wt");
    git(main.path(), &["init", "-q"]);
    write(main.path(), "tracked.txt", "t");
    git(main.path(), &["add", "tracked.txt"]);
    git(main.path(), &["commit", "-qm", "init"]);
    let out = Command::new("git")
        .args([
            "worktree",
            "add",
            "-q",
            wt.to_str().unwrap(),
            "-b",
            "wt-branch",
        ])
        .current_dir(main.path())
        .output()
        .expect("git worktree");
    if !out.status.success() {
        // Not exercised on this run.
        eprintln!("skipping linked-worktree assertions: git worktree add is unavailable here");
        return;
    }
    assert!(
        wt.join(".git").is_file(),
        "linked worktree uses a .git file"
    );

    let project = resolve_project_root(&wt);
    assert_eq!(project.kind(), ProjectKind::Git);
    assert_eq!(project.path(), canonical(&wt));
    assert_eq!(
        list_project_files(&project).unwrap(),
        vec!["tracked.txt".to_string()]
    );

    // A subfolder of the worktree still resolves to the worktree top level.
    fs::create_dir_all(wt.join("sub")).unwrap();
    assert_eq!(resolve_project_root(&wt.join("sub")).path(), canonical(&wt));
}

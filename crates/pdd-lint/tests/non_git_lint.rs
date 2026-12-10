//! Offline lint outside Git, and `--no-git` inside Git, use the shared project
//! root/file helper: the walk keeps its exclusions and `--no-git` keeps the caller's folder.

use pdd_lint::runner::{
    run_local_lint_buffered, run_local_lint_buffered_with_no_git, LocalLintRequest,
};
use std::fs;
use std::path::Path;

fn write(root: &Path, rel: &str, text: &str) {
    let full = root.join(rel);
    fs::create_dir_all(full.parent().unwrap()).unwrap();
    fs::write(full, text).unwrap();
}

fn git(root: &Path, args: &[&str]) {
    let out = std::process::Command::new("git")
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

const BAD_PROMPT: &str = "# Bad\n\n<<<<<<< HEAD\nmine\n=======\ntheirs\n>>>>>>> other\n";

#[test]
fn non_git_directory_is_linted_from_the_walk_with_existing_exclusions() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(root, "node_modules/pkg/bad.prompt.md", BAD_PROMPT);

    let mut out = String::new();
    let mut err = String::new();
    let code = run_local_lint_buffered(&LocalLintRequest::new(root, &[]), &mut out, &mut err);
    assert_eq!(code, 0, "{out}{err}");
    assert!(
        out.contains("Note: no Git file list; linted the files found on disk."),
        "{out}"
    );

    write(root, "prompts/bad.prompt.md", BAD_PROMPT);
    let mut out = String::new();
    let mut err = String::new();
    let code = run_local_lint_buffered(&LocalLintRequest::new(root, &[]), &mut out, &mut err);
    assert_eq!(code, 1, "{out}{err}");
    assert!(out.contains("conflict-marker") || err.contains("conflict-marker"));
}

#[test]
fn diff_without_git_is_refused_while_plain_lint_runs() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(
        root,
        "prompts/clean.prompt.md",
        "# Clean\n\nNothing wrong.\n",
    );

    let mut diff_req = LocalLintRequest::new(root, &[]);
    diff_req.diff = Some(None);
    let mut out = String::new();
    let mut err = String::new();
    let code = run_local_lint_buffered(&diff_req, &mut out, &mut err);
    assert_eq!(code, 2, "{out}{err}");
    assert!(err.contains("--diff requires a Git repository"), "{err}");
}

#[test]
fn no_git_inside_git_keeps_the_callers_folder_as_root() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    git(root, &["init", "-q"]);
    write(root, "root.prompt.md", BAD_PROMPT);
    write(root, "sub/clean.prompt.md", "# Clean\n\nNothing wrong.\n");

    let sub = root.join("sub");
    let mut out = String::new();
    let mut err = String::new();
    let code = run_local_lint_buffered_with_no_git(
        &LocalLintRequest::new(&sub, &[]),
        false,
        false,
        true,
        &mut out,
        &mut err,
    );
    assert_eq!(code, 0, "{out}{err}");

    let mut out = String::new();
    let mut err = String::new();
    let code = run_local_lint_buffered(&LocalLintRequest::new(&sub, &[]), &mut out, &mut err);
    assert_eq!(code, 1, "{out}{err}");
}

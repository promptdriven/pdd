//! #3941: `pdd prove --exact-base` runs base with its own committed tests, so a PR that fixes
//! the tests themselves can be proved. The receipt records the overlay mode.

use pdd_prove::runner::{
    run_prove_with_options, ProveOptions, ProveRequest, EXIT_FAILED, EXIT_PROVED, EXIT_USAGE,
};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::Command;

fn git(root: &Path, args: &[&str]) {
    let out = Command::new("git")
        .args(args)
        .current_dir(root)
        .env("GIT_AUTHOR_NAME", "Test")
        .env("GIT_AUTHOR_EMAIL", "test@example.com")
        .env("GIT_COMMITTER_NAME", "Test")
        .env("GIT_COMMITTER_EMAIL", "test@example.com")
        .output()
        .expect("git");
    assert!(out.status.success(), "git {args:?}");
}

/// Base has a broken test that fails with `BROKEN_FIXTURE`. The branch only fixes that test.
fn test_fix_repo() -> tempfile::TempDir {
    let dir = tempfile::tempdir().expect("tempdir");
    let root = dir.path();
    git(root, &["init", "-q", "-b", "main"]);
    fs::create_dir_all(root.join("tests")).expect("mkdir");
    fs::write(root.join("tests/check.sh"), "echo BROKEN_FIXTURE\nexit 1\n").expect("write");
    git(root, &["add", "."]);
    git(root, &["commit", "-q", "-m", "base"]);
    git(root, &["checkout", "-q", "-b", "fix"]);
    fs::write(root.join("tests/check.sh"), "echo ok\nexit 0\n").expect("write");
    git(root, &["commit", "-q", "-am", "fix the test"]);
    dir
}

fn prove(
    root: &Path,
    test: Option<&str>,
    overlay: Option<&str>,
    exact_base: bool,
) -> (i32, serde_json::Value) {
    let env: BTreeMap<String, String> = std::env::vars().collect();
    let out = run_prove_with_options(
        &ProveRequest {
            cwd: root,
            base: Some("main"),
            test,
            expect: test.map(|_| "BROKEN_FIXTURE"),
            overlay,
            setup: None,
            timeout_minutes: 1,
            json: true,
            env: &env,
        },
        &ProveOptions {
            explicit_timeout_minutes: Some(1),
            exact_base,
            ..ProveOptions::default()
        },
    );
    (out.exit_code, out.receipt.unwrap_or_default())
}

#[test]
fn test_only_fix_fails_with_overlay_and_hints_at_exact_base() {
    let dir = test_fix_repo();
    let (code, receipt) = prove(dir.path(), Some("sh tests/check.sh"), None, false);
    assert_eq!(code, EXIT_FAILED, "{receipt}");
    assert_eq!(receipt["reason"], "base-passes");
    assert_eq!(receipt["overlayMode"], "changed-tests");
    assert_eq!(
        receipt["overlayPaths"],
        serde_json::json!(["tests/check.sh"])
    );
    assert!(
        receipt["hint"]
            .as_str()
            .unwrap_or("")
            .contains("--exact-base"),
        "{receipt}"
    );
}

#[test]
fn exact_base_keeps_base_tests_and_proves_the_test_fix() {
    let dir = test_fix_repo();
    let (code, receipt) = prove(dir.path(), Some("sh tests/check.sh"), None, true);
    assert_eq!(code, EXIT_PROVED, "{receipt}");
    assert_eq!(receipt["overlayMode"], "none");
    assert_eq!(receipt["overlayPaths"], serde_json::json!([]));
    assert!(receipt.get("hint").is_none(), "{receipt}");
}

#[test]
fn exact_base_is_refused_outside_bug_fix_mode_and_with_overlay() {
    let dir = test_fix_repo();
    let (code, _) = prove(dir.path(), None, None, true);
    assert_eq!(code, EXIT_USAGE);
    let (code, _) = prove(
        dir.path(),
        Some("sh tests/check.sh"),
        Some("tests/**"),
        true,
    );
    assert_eq!(code, EXIT_USAGE);
}

//! #3948: untracked scratch folders (dot-named, such as `.receiver-chain-1/`) are not changed
//! production surfaces, `--tracked-only` leaves every untracked file out, and the merge-base
//! `pdd.json` can list `verify.ignore_surfaces` globs.

use pdd_core::verify_paths::parse_verify_config;
use pdd_prove::runner::{
    run_prove_with_options, ProveOptions, ProveRequest, EXIT_NOT_PROVED, EXIT_PROVED,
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

/// A committed repo whose test command passes and that has no `verify.paths`, so any changed
/// production surface makes the proof `Not proved`.
fn repo() -> tempfile::TempDir {
    repo_with_config(r#"{"verify":{"test":"true"}}"#)
}

fn repo_with_config(pdd_json: &str) -> tempfile::TempDir {
    let dir = tempfile::tempdir().expect("tempdir");
    let root = dir.path();
    git(root, &["init", "-q", "-b", "main"]);
    fs::write(root.join("pdd.json"), pdd_json).expect("pdd.json");
    fs::create_dir_all(root.join("src")).expect("mkdir");
    fs::write(root.join("src/app.js"), "export const app = 1;\n").expect("code");
    git(root, &["add", "."]);
    git(root, &["commit", "-q", "-m", "base"]);
    dir
}

fn write(root: &Path, rel: &str) {
    let path = root.join(rel);
    fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
    fs::write(path, "export const scratch = 1;\n").expect("write");
}

fn prove(root: &Path, tracked_only: bool) -> (i32, String) {
    let env: BTreeMap<String, String> = std::env::vars().collect();
    let out = run_prove_with_options(
        &ProveRequest {
            cwd: root,
            base: Some("main"),
            test: None,
            expect: None,
            overlay: None,
            setup: None,
            timeout_minutes: 1,
            json: true,
            env: &env,
        },
        &ProveOptions {
            explicit_timeout_minutes: Some(1),
            tracked_only,
            ..ProveOptions::default()
        },
    );
    (out.exit_code, format!("{:?}", out.receipt))
}

#[test]
fn untracked_dot_folder_files_are_not_changed_surfaces() {
    let dir = repo();
    write(dir.path(), ".receiver-chain-1/out.js");
    write(dir.path(), "src/.cache/run/out.js");
    let (code, receipt) = prove(dir.path(), false);
    assert_eq!(code, EXIT_PROVED, "{receipt}");
}

#[test]
fn other_untracked_files_are_still_surfaces_unless_tracked_only() {
    let dir = repo();
    write(dir.path(), "lib/new.js");
    let (code, receipt) = prove(dir.path(), false);
    assert_eq!(code, EXIT_NOT_PROVED, "{receipt}");
    assert!(receipt.contains("lib/new.js"), "{receipt}");

    let (code, receipt) = prove(dir.path(), true);
    assert_eq!(code, EXIT_PROVED, "{receipt}");
}

#[test]
fn tracked_files_in_dot_folders_stay_surfaces() {
    let dir = repo();
    write(dir.path(), ".github/workflows/ci.js");
    git(dir.path(), &["add", "."]);
    let (code, receipt) = prove(dir.path(), true);
    assert_eq!(code, EXIT_NOT_PROVED, "{receipt}");
    assert!(receipt.contains(".github/workflows/ci.js"), "{receipt}");
}

#[test]
fn base_ignore_surfaces_globs_are_not_changed_surfaces() {
    let dir = repo_with_config(
        r#"{"verify":{"test":"true","ignore_surfaces":["generated/**","*.snap"]}}"#,
    );
    write(dir.path(), "generated/client.js");
    write(dir.path(), "ui.snap");
    let (code, receipt) = prove(dir.path(), false);
    assert_eq!(code, EXIT_PROVED, "{receipt}");

    write(dir.path(), "lib/new.js");
    let (code, receipt) = prove(dir.path(), false);
    assert_eq!(code, EXIT_NOT_PROVED, "{receipt}");
    let unmapped = unmapped_reason(&receipt);
    assert!(unmapped.contains("lib/new.js"), "{receipt}");
    assert!(!unmapped.contains("generated/client.js"), "{unmapped}");
    assert!(!unmapped.contains("ui.snap"), "{unmapped}");
}

/// The "No verify.paths recipe covers changed production surface(s): ..." reason.
fn unmapped_reason(receipt: &str) -> &str {
    let start = receipt
        .find("No verify.paths recipe covers")
        .expect("unmapped reason");
    let rest = &receipt[start..];
    &rest[..rest.find('"').unwrap_or(rest.len())]
}

#[test]
fn a_branch_cannot_ignore_its_own_surfaces() {
    let dir = repo();
    fs::write(
        dir.path().join("pdd.json"),
        r#"{"verify":{"test":"true","ignore_surfaces":["generated/**"]}}"#,
    )
    .expect("pdd.json");
    write(dir.path(), "generated/client.js");
    let (code, receipt) = prove(dir.path(), false);
    assert_eq!(code, EXIT_NOT_PROVED, "{receipt}");
    assert!(receipt.contains("generated/client.js"), "{receipt}");
}

#[test]
fn ignore_surfaces_must_be_an_array_of_globs() {
    let ok = parse_verify_config(
        Some(&serde_json::json!({"verify": {"ignore_surfaces": ["generated/**"]}})),
        "pdd.json",
    );
    assert!(ok.errors().is_empty(), "{:?}", ok.errors());
    assert_eq!(ok.ignore_surfaces(), ["generated/**"]);

    for bad in [
        serde_json::json!("generated/**"),
        serde_json::json!(["generated/**", " "]),
        serde_json::json!([1]),
    ] {
        let cfg = parse_verify_config(
            Some(&serde_json::json!({"verify": {"ignore_surfaces": bad}})),
            "pdd.json",
        );
        assert!(
            cfg.errors()
                .iter()
                .any(|e| e.contains("verify.ignore_surfaces")),
            "{bad}"
        );
    }
}

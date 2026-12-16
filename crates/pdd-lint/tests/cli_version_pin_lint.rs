use pdd_core::cli_version::current_cli_version;
use pdd_lint::rules::{lint_repo_project, ProjectLintRequest};
use pdd_lint::runner::{run_local_lint_buffered, LocalLintRequest};
use serde_json::Value;
use std::fs;
use std::path::Path;
use std::process::Command;
use tempfile::TempDir;

fn init_git_repo(root: &Path, pdd_json: &str) {
    assert!(Command::new("git")
        .args(["init", "-q"])
        .current_dir(root)
        .status()
        .unwrap()
        .success());
    fs::write(root.join("pdd.json"), pdd_json).unwrap();
    assert!(Command::new("git")
        .args(["add", "pdd.json"])
        .current_dir(root)
        .status()
        .unwrap()
        .success());
}

#[test]
fn lint_accepts_matching_cli_version_constraints_cleanly() {
    let dir = TempDir::new().unwrap();
    let ver = current_cli_version();
    init_git_repo(
        dir.path(),
        &format!(r#"{{"cli_version":">={ver} <1.0.0","min_cli_version":"0.1.0"}}"#),
    );
    let res = lint_repo_project(ProjectLintRequest {
        root: dir.path(),
        files: None,
        prompt_paths: None,
        test_paths: None,
        scope: None,
        config: None,
        workspace_policy: None,
        trust_base_ref: None,
        enforce_base_trust: false,
    });
    assert!(res.ok());
    assert!(res.findings().is_empty(), "{:?}", res.findings());
}

#[test]
fn lint_does_not_apply_cli_version_pins() {
    let dir = TempDir::new().unwrap();
    init_git_repo(dir.path(), r#"{"min_cli_version":"99.0.0"}"#);
    let mut req = LocalLintRequest::new(dir.path(), &[]);
    req.json = true;
    let mut out = String::new();
    let mut err = String::new();
    assert_eq!(
        run_local_lint_buffered(&req, &mut out, &mut err),
        0,
        "{out} {err}"
    );
    let receipt: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(receipt["findings"], serde_json::json!([]));
}

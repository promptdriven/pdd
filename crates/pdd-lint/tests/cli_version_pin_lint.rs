use pdd_core::cli_version::current_cli_version;
use pdd_lint::rules::config::load_project_lint_config_with_version;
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
        require_full_story_criteria: false,
    });
    assert!(res.ok());
    assert!(res.findings().is_empty(), "{:?}", res.findings());
}

#[test]
fn lint_emits_structured_warnings_on_drift_and_malformed_constraints() {
    let dir = TempDir::new().unwrap();
    init_git_repo(dir.path(), r#"{"min_cli_version":"99.0.0"}"#);

    let mut req = LocalLintRequest::new(dir.path(), &[]);
    req.json = true;
    let mut out = String::new();
    let mut err = String::new();
    let code = run_local_lint_buffered(&req, &mut out, &mut err);
    assert_eq!(code, 0, "drift is warning by default: out={out} err={err}");
    let payload: Value = serde_json::from_str(&out).unwrap();
    let findings = payload["findings"].as_array().unwrap();
    assert!(
        findings.iter().any(|f| {
            f["code"] == "cli-version-drift" && f["severity"] == "warn" && f["path"] == "pdd.json"
        }),
        "expected cli-version-drift finding: {payload}"
    );

    // Malformed constraint
    fs::write(dir.path().join("pdd.json"), r#"{"cli_version":">=bad"}"#).unwrap();
    out.clear();
    err.clear();
    let code2 = run_local_lint_buffered(&req, &mut out, &mut err);
    assert_eq!(code2, 0);
    let payload2: Value = serde_json::from_str(&out).unwrap();
    let findings2 = payload2["findings"].as_array().unwrap();
    assert!(
        findings2.iter().any(|f| {
            f["code"] == "invalid-cli-version-constraint"
                && f["severity"] == "warn"
                && f["path"] == "pdd.json"
        }),
        "expected invalid-cli-version-constraint finding: {payload2}"
    );
}

#[test]
fn lint_supports_strict_deny_ignore_paths_visibility_and_injected_version() {
    let dir = TempDir::new().unwrap();
    init_git_repo(
        dir.path(),
        r#"{"min_cli_version":"99.0.0","lint":{"ignore_paths":["pdd.json"],"deny":["cli-version-drift"]}}"#,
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
        require_full_story_criteria: false,
    });
    assert!(
        !res.ok(),
        "lint.deny should promote cli-version-drift to error"
    );
    assert!(res
        .findings()
        .iter()
        .any(|f| f.code() == "cli-version-drift" && f.severity() == "error"));

    // Direct injectable version helper works with arbitrary simulated CLI versions
    let cfg_ok = load_project_lint_config_with_version(dir.path(), "99.0.0");
    assert!(cfg_ok.version_findings().is_empty());
    let cfg_drift = load_project_lint_config_with_version(dir.path(), "0.1.60");
    assert_eq!(cfg_drift.version_findings().len(), 1);
    assert_eq!(cfg_drift.version_findings()[0].code(), "cli-version-drift");
}

use pdd_core::cli_version::{
    check_repo_cli_version, current_cli_version, evaluate_cli_version_from_value, parse_semver,
    parse_version_constraint,
};
use serde_json::json;
use std::fs;
use std::process::Command;
use tempfile::TempDir;

#[test]
fn semver_parser_supports_prereleases_build_metadata_and_all_operators() {
    let v = parse_semver("0.1.67").unwrap();
    assert!(parse_version_constraint("0.1.67").unwrap().matches(&v));
    assert!(parse_version_constraint("=0.1.67").unwrap().matches(&v));
    assert!(parse_version_constraint(">=0.1.67").unwrap().matches(&v));
    assert!(parse_version_constraint("<=0.1.67").unwrap().matches(&v));
    assert!(parse_version_constraint(">0.1.66").unwrap().matches(&v));
    assert!(parse_version_constraint("<0.1.68").unwrap().matches(&v));
    assert!(!parse_version_constraint(">0.1.67").unwrap().matches(&v));
    assert!(!parse_version_constraint("<0.1.67").unwrap().matches(&v));
    assert!(parse_version_constraint("^0.1.65").unwrap().matches(&v));
    assert!(parse_version_constraint("~0.1.65").unwrap().matches(&v));
    assert!(parse_version_constraint(">=0.1.65 <0.2.0")
        .unwrap()
        .matches(&v));
    assert!(parse_version_constraint(">=0.1.65, <=0.1.67")
        .unwrap()
        .matches(&v));

    let pre = parse_semver("0.1.67-alpha.1").unwrap();
    assert!(pre < v);
    assert!(!parse_version_constraint(">=0.1.67").unwrap().matches(&pre));
    assert!(parse_version_constraint(">=0.1.67-alpha.1")
        .unwrap()
        .matches(&pre));
    assert!(parse_version_constraint(">=0.1.67-alpha.1")
        .unwrap()
        .matches(&v));
    assert_eq!(parse_semver("0.1.67+build.42").unwrap(), v);
}

#[test]
fn evaluate_combined_cli_version_and_min_cli_version() {
    let doc = json!({
        "cli_version": ">=0.1.65 <0.2.0",
        "min_cli_version": "0.1.66"
    });
    assert_eq!(evaluate_cli_version_from_value(&doc, "0.1.67").status, "ok");

    let too_old = evaluate_cli_version_from_value(&doc, "0.1.65");
    assert_eq!(too_old.status, "drift");
    assert!(too_old.drifted);
    assert!(too_old
        .message
        .as_deref()
        .unwrap()
        .contains("min_cli_version"));

    let too_new = evaluate_cli_version_from_value(&doc, "0.2.0");
    assert_eq!(too_new.status, "drift");
    assert!(too_new.drifted);
    assert!(too_new.message.as_deref().unwrap().contains("cli_version"));
}

#[test]
fn check_repo_cli_version_resolves_from_git_subdirectory_and_refuses_symlinks() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    let status = Command::new("git")
        .args(["init", "-q"])
        .current_dir(root)
        .status()
        .unwrap();
    assert!(status.success());

    let sub = root.join("packages/app");
    fs::create_dir_all(&sub).unwrap();
    fs::write(
        root.join("pdd.json"),
        format!(r#"{{"cli_version":"^{}"}}"#, current_cli_version()),
    )
    .unwrap();

    let from_sub = check_repo_cli_version(&sub, current_cli_version());
    assert_eq!(from_sub.status, "ok");
    assert!(!from_sub.drifted);
    assert_eq!(
        from_sub.cli_version.as_deref(),
        Some(format!("^{}", current_cli_version()).as_str())
    );

    // Symlink pdd.json is refused safely (returns unconstrained rather than following outside repo)
    #[cfg(unix)]
    {
        let sym_dir = TempDir::new().unwrap();
        let outside = TempDir::new().unwrap();
        let outside_file = outside.path().join("pdd.json");
        fs::write(&outside_file, r#"{"min_cli_version":"99.0.0"}"#).unwrap();
        std::os::unix::fs::symlink(&outside_file, sym_dir.path().join("pdd.json")).unwrap();
        let res = check_repo_cli_version(sym_dir.path(), current_cli_version());
        assert_eq!(res.status, "unconstrained");
        assert!(!res.drifted);
    }
}

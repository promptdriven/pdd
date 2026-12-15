use pdd_infra::git::git_exec;
use pdd_prove::{run_prove_with_options, ProveOptions, ProveRequest, EXIT_NOT_PROVED, EXIT_PROVED};
use std::fs;

#[test]
fn strict_trust_blocks_commands_when_lint_overrides_change() {
    let repo = tempfile::tempdir().unwrap();
    let root = repo.path();
    assert!(git_exec(root, &["init", "-qb", "main"]).ok());
    fs::write(
        root.join("pdd.json"),
        r#"{"verify":{"test":"echo executed > ran.txt"}}"#,
    )
    .unwrap();
    fs::write(root.join("app.sh"), "echo base\n").unwrap();
    assert!(git_exec(root, &["add", "pdd.json", "app.sh"]).ok());
    assert!(git_exec(
        root,
        &[
            "-c",
            "user.name=Tester",
            "-c",
            "user.email=test@example.com",
            "commit",
            "-qm",
            "Base",
        ],
    )
    .ok());
    fs::write(
        root.join("pdd.json"),
        r#"{"verify":{"test":"echo executed > ran.txt"},"lint":{"disable":["broken-relative-link"]}}"#,
    )
    .unwrap();
    fs::write(root.join("app.sh"), "echo changed\n").unwrap();

    let env = std::env::vars().collect();
    let request = ProveRequest {
        cwd: root,
        base: Some("main"),
        test: None,
        expect: None,
        overlay: None,
        setup: None,
        timeout_minutes: 2,
        json: true,
        env: &env,
    };
    let strict = run_prove_with_options(
        &request,
        &ProveOptions {
            trust_base: true,
            ..ProveOptions::default()
        },
    );
    assert_eq!(strict.exit_code, EXIT_NOT_PROVED, "{strict:?}");
    let receipt = strict.receipt.unwrap();
    assert!(receipt["test"].is_null(), "{receipt}");
    assert!(receipt["notProvedReasons"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|reason| reason.as_str())
        .any(|reason| reason.contains("[lint-config-untrusted]")));
    assert!(!root.join("ran.txt").exists());

    let local = run_prove_with_options(
        &request,
        &ProveOptions {
            trust_worktree: true,
            ..Default::default()
        },
    );
    assert_eq!(local.exit_code, EXIT_PROVED, "{local:?}");
    assert_eq!(
        fs::read_to_string(root.join("ran.txt")).unwrap().trim(),
        "executed"
    );
}

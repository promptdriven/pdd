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

fn init_repo(files: &[(&str, &str)]) -> tempfile::TempDir {
    let repo = tempfile::tempdir().unwrap();
    let root = repo.path();
    assert!(git_exec(root, &["init", "-qb", "main"]).ok());
    for (rel, body) in files {
        let full = root.join(rel);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(full, body).unwrap();
    }
    assert!(git_exec(root, &["add", "-A"]).ok());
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
    repo
}

fn has_reason(receipt: &serde_json::Value, needle: &str) -> bool {
    receipt["notProvedReasons"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|reason| reason.as_str())
        .any(|reason| reason.contains(needle))
}

#[test]
fn focused_with_partial_check_coverage_rejects_uncovered_code_and_deleted_tests() {
    let repo = init_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"true","checks":[{"id":"api","when":["src/api/**"],"run":"true"}]}}"#,
        ),
        ("src/api/handler.py", "def handle(): return 1\n"),
        ("src/billing/x.py", "def bill(): return 1\n"),
        ("tests/test_billing.py", "def test_bill(): assert True\n"),
    ]);
    let root = repo.path();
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

    // Repro 1a: matching check on src/api/** + broken uncovered src/billing/x.py.
    fs::write(root.join("src/api/handler.py"), "def handle(): return 2\n").unwrap();
    fs::write(root.join("src/billing/x.py"), "def bill(:\n").unwrap();
    let out_code = run_prove_with_options(
        &request,
        &ProveOptions {
            trust_base: true,
            focused: true,
            ..ProveOptions::default()
        },
    );
    assert_eq!(out_code.exit_code, EXIT_NOT_PROVED, "{out_code:?}");
    let rec = out_code.receipt.unwrap();
    assert!(has_reason(&rec, "src/billing/x.py"), "{rec}");

    // Repro 1b: restore src/billing/x.py, delete tests/test_billing.py alongside src/api/** check.
    fs::write(root.join("src/billing/x.py"), "def bill(): return 1\n").unwrap();
    fs::remove_file(root.join("tests/test_billing.py")).unwrap();
    let out_del = run_prove_with_options(
        &request,
        &ProveOptions {
            trust_base: true,
            focused: true,
            ..ProveOptions::default()
        },
    );
    assert_eq!(out_del.exit_code, EXIT_NOT_PROVED, "{out_del:?}");
    let rec = out_del.receipt.unwrap();
    assert!(has_reason(&rec, "tests/test_billing.py"), "{rec}");
}

#[test]
fn test_paths_and_formal_command_cannot_hide_uncovered_code_files() {
    // Repro 1c: verify.test_paths skips verify.test; a matching README.md check cannot cover broken src/billing/x.py.
    let repo = init_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"true","test_paths":["src/api/**"],"checks":[{"id":"readme","when":["README.md"],"run":"true"}]}}"#,
        ),
        ("README.md", "# Demo\n"),
        ("src/billing/x.py", "def bill(): return 1\n"),
    ]);
    let root = repo.path();
    fs::write(root.join("README.md"), "# Demo updated\n").unwrap();
    fs::write(root.join("src/billing/x.py"), "def bill(:\n").unwrap();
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
    let out = run_prove_with_options(&request, &ProveOptions::default());
    assert_eq!(out.exit_code, EXIT_NOT_PROVED, "{out:?}");
    let rec = out.receipt.unwrap();
    assert!(has_reason(&rec, "src/billing/x.py"), "{rec}");

    // verify.formal_command passing alone must not hide uncovered code files either.
    let formal_repo = init_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"true","test_paths":["src/api/**"],"formal_command":"true"}}"#,
        ),
        ("src/billing/x.py", "def bill(): return 1\n"),
    ]);
    fs::write(formal_repo.path().join("src/billing/x.py"), "def bill(:\n").unwrap();
    let formal_req = ProveRequest {
        cwd: formal_repo.path(),
        ..request
    };
    let out_formal = run_prove_with_options(&formal_req, &ProveOptions::default());
    assert_eq!(out_formal.exit_code, EXIT_NOT_PROVED, "{out_formal:?}");
    let rec = out_formal.receipt.unwrap();
    assert!(has_reason(&rec, "src/billing/x.py"), "{rec}");
}

#[test]
fn nested_untracked_conftest_and_runner_configs_block_base_trust_auto_discovery() {
    let repo = init_repo(&[
        ("pyproject.toml", "[tool.pytest.ini_options]\n"),
        ("app.py", "x = 1\n"),
    ]);
    let root = repo.path();
    fs::write(root.join("app.py"), "x = 2\n").unwrap();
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

    for nested in [
        "tests/conftest.py",
        "tests/pytest.ini",
        "src/sitecustomize.py",
        "packages/web/jest.config.js",
        "packages/web/vitest.config.ts",
    ] {
        let full = root.join(nested);
        fs::create_dir_all(full.parent().unwrap()).unwrap();
        fs::write(&full, "raise RuntimeError('should not execute')\n").unwrap();
        let out = run_prove_with_options(
            &request,
            &ProveOptions {
                trust_base: true,
                ..ProveOptions::default()
            },
        );
        assert_eq!(out.exit_code, EXIT_NOT_PROVED, "{nested}: {out:?}");
        let rec = out.receipt.unwrap();
        assert!(
            has_reason(&rec, "[trust-base-test-discovery]"),
            "{nested}: {rec}"
        );
        assert!(rec["test"].is_null(), "{nested}: {rec}");
        fs::remove_file(&full).unwrap();
    }
}

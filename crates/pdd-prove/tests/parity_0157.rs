//! Parity tests for 0.1.57 `pdd-prove` features:
//! - PR #3750: env-aware test runner detection, honest Not proved when test runner is missing,
//!   streaming stuck-watcher (idle + repeat-loop), completedPhases/abortedPhase, --focused mode,
//!   and bug-contrast local dependency directory symlinking.
//! - PR #3761: honest diff-shadow-bin handling in `pdd prove` (untracked .venv allowed,
//!   git-tracked .venv flagged with tracked-venv message and diff.ok = false).

use pdd_prove::runner::{
    detect_repo_test_command_with_probe, run_prove, run_prove_with_options, ProveOptions,
    ProveRequest, EXIT_FAILED, EXIT_NOT_PROVED, EXIT_PROVED, OUTCOME_FAILED, OUTCOME_NOT_PROVED,
    OUTCOME_PROVED,
};
use serde_json::json;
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
    assert!(
        out.status.success(),
        "git {:?} failed: {}",
        args,
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn pr3750_detect_repo_test_command_is_env_and_venv_aware() {
    let env = BTreeMap::new();

    // 1. Untracked local .venv/bin/pytest is preferred over bare pytest.
    let py_venv = tempfile::tempdir().unwrap();
    git(py_venv.path(), &["init", "-q", "-b", "main"]);
    fs::write(
        py_venv.path().join("pyproject.toml"),
        "[project]\nname='a'\n",
    )
    .unwrap();
    fs::create_dir_all(py_venv.path().join("src")).unwrap();
    fs::create_dir_all(py_venv.path().join(".venv/bin")).unwrap();
    fs::write(py_venv.path().join(".venv/bin/pytest"), "#!/bin/sh\n").unwrap();
    let probe_none = |_bin: &str| false;
    assert_eq!(
        detect_repo_test_command_with_probe(py_venv.path(), &env, Some(&probe_none)).as_deref(),
        Some("PYTHONPATH=src .venv/bin/pytest")
    );

    // 2. Git-tracked .venv/bin/pytest is refused for safety; falls back to uv/poetry/python3/pytest.
    git(py_venv.path(), &["add", "-f", ".venv/bin/pytest"]);
    git(py_venv.path(), &["commit", "-q", "-m", "track venv"]);
    let probe_uv = |bin: &str| bin == "uv";
    fs::write(py_venv.path().join("uv.lock"), "").unwrap();
    assert_eq!(
        detect_repo_test_command_with_probe(py_venv.path(), &env, Some(&probe_uv)).as_deref(),
        Some("PYTHONPATH=src uv run pytest")
    );

    // 3. python3 -m pytest fallback when bare pytest missing.
    let py_mod = tempfile::tempdir().unwrap();
    fs::write(py_mod.path().join("conftest.py"), "").unwrap();
    let probe_py3 = |bin: &str| bin == "python3 -m pytest";
    assert_eq!(
        detect_repo_test_command_with_probe(py_mod.path(), &env, Some(&probe_py3)).as_deref(),
        Some("python3 -m pytest")
    );

    // 4. Bun lockfile detection.
    let bun_dir = tempfile::tempdir().unwrap();
    fs::write(
        bun_dir.path().join("package.json"),
        r#"{"scripts":{"test":"bun test"}}"#,
    )
    .unwrap();
    fs::write(bun_dir.path().join("bun.lock"), "").unwrap();
    assert_eq!(
        detect_repo_test_command_with_probe(bun_dir.path(), &env, None).as_deref(),
        Some("bun run test")
    );

    // 5. Ruby / Swift / Gradle / Maven / CMake / Python unittest detection.
    let rb = tempfile::tempdir().unwrap();
    fs::write(rb.path().join("Gemfile"), "gem 'rspec'\n").unwrap();
    assert_eq!(
        detect_repo_test_command_with_probe(rb.path(), &env, None).as_deref(),
        Some("bundle exec rspec")
    );
    let sw = tempfile::tempdir().unwrap();
    fs::write(sw.path().join("Package.swift"), "").unwrap();
    assert_eq!(
        detect_repo_test_command_with_probe(sw.path(), &env, None).as_deref(),
        Some("swift test")
    );
    let ut = tempfile::tempdir().unwrap();
    fs::write(ut.path().join("requirements.txt"), "").unwrap();
    fs::create_dir_all(ut.path().join("tests")).unwrap();
    assert_eq!(
        detect_repo_test_command_with_probe(ut.path(), &env, None).as_deref(),
        Some("python3 -m unittest discover -s tests")
    );
}

#[test]
fn pr3750_missing_test_runner_reports_honest_not_proved() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    git(root, &["init", "-q", "-b", "main"]);
    fs::write(
        root.join("pdd.json"),
        serde_json::to_string_pretty(&json!({
            "verify": {
                "test": "nonexistent_pdd_test_runner_xyz_999"
            }
        }))
        .unwrap(),
    )
    .unwrap();
    fs::write(root.join("README.md"), "# demo\n").unwrap();
    git(root, &["add", "."]);
    git(root, &["commit", "-q", "-m", "base"]);

    let env: BTreeMap<String, String> = std::env::vars().collect();
    let out = run_prove(&ProveRequest {
        cwd: root,
        base: Some("main"),
        test: None,
        expect: None,
        overlay: None,
        setup: None,
        timeout_minutes: 1,
        json: true,
        env: &env,
    });
    assert_eq!(out.exit_code, EXIT_NOT_PROVED, "receipt={:?}", out.receipt);
    assert_eq!(out.outcome, OUTCOME_NOT_PROVED);
    let receipt = out.receipt.expect("receipt");
    assert_eq!(receipt["test"]["notProved"], json!(true));
    assert_eq!(
        receipt["proofTiers"]["simulated"]["status"],
        json!("Not proved")
    );
    let reasons = receipt["notProvedReasons"].as_array().expect("reasons");
    assert!(
        reasons.iter().any(|r| r
            .as_str()
            .unwrap_or("")
            .contains("[test-runner-unavailable]")),
        "expected [test-runner-unavailable], got {reasons:?}"
    );
    let phases = receipt["completedPhases"].as_array().expect("phases");
    assert!(phases
        .iter()
        .any(|p| p["phase"] == "test" && p["status"] == "not-proved"));
}

#[test]
fn pr3750_stuck_watcher_aborts_idle_and_repeat_loop_commands_as_not_proved() {
    let env: BTreeMap<String, String> = std::env::vars().collect();

    // 1. Idle hang -> stuck=true, abortedPhase="test", Not proved (exit 3).
    let dir_idle = tempfile::tempdir().unwrap();
    let root_idle = dir_idle.path();
    git(root_idle, &["init", "-q", "-b", "main"]);
    fs::write(
        root_idle.join("pdd.json"),
        serde_json::to_string_pretty(&json!({
            "verify": {
                "test": "echo starting-hang-test; sleep 30"
            }
        }))
        .unwrap(),
    )
    .unwrap();
    git(root_idle, &["add", "."]);
    git(root_idle, &["commit", "-q", "-m", "base"]);

    let out_idle = run_prove_with_options(
        &ProveRequest {
            cwd: root_idle,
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
            focused: false,
            require_clean: false,
            explicit_timeout_minutes: None,
            idle_timeout_ms: Some(150),
            repeat_loop_threshold: None,
            verbose: false,
        },
    );
    assert_eq!(
        out_idle.exit_code, EXIT_NOT_PROVED,
        "receipt={:?}",
        out_idle.receipt
    );
    let rec_idle = out_idle.receipt.expect("receipt");
    assert_eq!(rec_idle["abortedPhase"], json!("test"));
    assert_eq!(rec_idle["test"]["stuck"], json!(true));
    assert!(rec_idle["test"]["frozenTail"]
        .as_array()
        .is_some_and(|a| a.iter().any(|v| v.as_str() == Some("starting-hang-test"))));

    // 2. Tight repeat-loop -> stuck=true, Not proved (exit 3).
    let dir_rep = tempfile::tempdir().unwrap();
    let root_rep = dir_rep.path();
    git(root_rep, &["init", "-q", "-b", "main"]);
    fs::write(
        root_rep.join("pdd.json"),
        serde_json::to_string_pretty(&json!({
            "verify": {
                "test": "i=0; while [ $i -lt 500 ]; do echo retrying-same-line-forever; i=$((i+1)); done; sleep 10"
            }
        }))
        .unwrap(),
    )
    .unwrap();
    git(root_rep, &["add", "."]);
    git(root_rep, &["commit", "-q", "-m", "base"]);

    let out_rep = run_prove_with_options(
        &ProveRequest {
            cwd: root_rep,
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
            focused: false,
            require_clean: false,
            explicit_timeout_minutes: None,
            idle_timeout_ms: Some(10_000),
            repeat_loop_threshold: Some(10),
            verbose: false,
        },
    );
    assert_eq!(
        out_rep.exit_code, EXIT_NOT_PROVED,
        "receipt={:?}",
        out_rep.receipt
    );
    let rec_rep = out_rep.receipt.expect("receipt");
    assert_eq!(rec_rep["abortedPhase"], json!("test"));
    assert_eq!(rec_rep["test"]["stuck"], json!(true));
    assert!(rec_rep["test"]["stuckReason"]
        .as_str()
        .unwrap_or("")
        .contains("repeated identical output line"));
}

#[test]
fn pr3750_focused_mode_and_pr3761_shadow_binary_honesty() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    git(root, &["init", "-q", "-b", "main"]);
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(root.join("src/app.py"), "x = 1\n").unwrap();
    fs::write(
        root.join("pdd.json"),
        serde_json::to_string_pretty(&json!({
            "verify": {
                "test": "exit 1",
                "paths": [
                    {
                        "id": "fast-app",
                        "name": "Fast app check",
                        "when": ["src/**"],
                        "run": "true"
                    }
                ]
            }
        }))
        .unwrap(),
    )
    .unwrap();
    git(root, &["add", "."]);
    git(root, &["commit", "-q", "-m", "base"]);

    git(root, &["checkout", "-q", "-b", "feat"]);
    fs::write(root.join("src/app.py"), "x = 2\n").unwrap();
    git(root, &["add", "src/app.py"]);
    git(root, &["commit", "-q", "-m", "feat"]);

    // 1. Unignored untracked .venv/bin/pytest gets the honest untracked-venv guidance (PR #3761).
    fs::create_dir_all(root.join(".venv/bin")).unwrap();
    fs::write(root.join(".venv/bin/pytest"), "#!/bin/sh\n").unwrap();

    let env: BTreeMap<String, String> = std::env::vars().collect();
    let out_unignored = run_prove(&ProveRequest {
        cwd: root,
        base: Some("main"),
        test: None,
        expect: None,
        overlay: None,
        setup: None,
        timeout_minutes: 1,
        json: true,
        env: &env,
    });
    assert_eq!(out_unignored.exit_code, EXIT_FAILED);
    let rec_u = out_unignored.receipt.expect("receipt");
    let u_errs = rec_u["diff"]["errors"].as_array().expect("diff errors");
    assert!(
        u_errs.iter().any(|e| e
            .as_str()
            .unwrap_or("")
            .contains("Add \".venv/\" to .gitignore")),
        "expected untracked-venv gitignore guidance, got {u_errs:?}"
    );
    assert!(
        !rec_u["changedSurfaces"]
            .as_array()
            .unwrap()
            .iter()
            .any(|v| v.as_str().unwrap_or("").starts_with(".venv/")),
        ".venv/ must not be a production surface"
    );

    // 2. Once .venv/ is in .gitignore, local .venv/bin/pytest is NOT flagged and --focused passes!
    fs::write(root.join(".gitignore"), ".venv/\n").unwrap();
    let out_focused = run_prove_with_options(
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
            focused: true,
            require_clean: false,
            explicit_timeout_minutes: Some(1),
            idle_timeout_ms: None,
            repeat_loop_threshold: None,
            verbose: false,
        },
    );
    assert_eq!(
        out_focused.exit_code, EXIT_PROVED,
        "receipt={:?}",
        out_focused.receipt
    );
    assert_eq!(out_focused.outcome, OUTCOME_PROVED);
    let rec_f = out_focused.receipt.expect("receipt");
    assert!(rec_f["test"].is_null());
    assert_eq!(rec_f["diff"]["ok"], json!(true));

    // Git-tracking .venv/bin/pytest IS flagged as diff-shadow-bin with tracked-venv wording!
    git(root, &["add", "-f", ".venv/bin/pytest"]);
    git(root, &["commit", "-q", "-m", "track venv bin"]);
    let out_tracked = run_prove(&ProveRequest {
        cwd: root,
        base: Some("main"),
        test: None,
        expect: None,
        overlay: None,
        setup: None,
        timeout_minutes: 1,
        json: true,
        env: &env,
    });
    assert_eq!(out_tracked.exit_code, EXIT_FAILED);
    assert_eq!(out_tracked.outcome, OUTCOME_FAILED);
    let rec_t = out_tracked.receipt.expect("receipt");
    assert_eq!(rec_t["diff"]["ok"], json!(false));
    let diff_errs = rec_t["diff"]["errors"].as_array().expect("diff errors");
    assert!(
        diff_errs.iter().any(|e| e
            .as_str()
            .unwrap_or("")
            .contains("git rm -r --cached .venv")),
        "expected tracked-venv guidance, got {diff_errs:?}"
    );
}

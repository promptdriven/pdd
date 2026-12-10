//! Regression tests for promptdriven/pdd #3958:
//! 1. Untiered `verify.paths[]` recipes default to `"simulated"` (never `"real-host"`).
//! 2. `pdd prove --focused` fails closed (`Not proved`, exit 3) with `unrunModifiedTests`
//!    when modified runnable test files are not covered by any executed `verify.paths`
//!    recipe or formal check.
//! 3. `pdd prove --require-clean` fails closed (`Not proved`, exit 3) on dirty worktrees.
#![cfg(unix)]

use pdd_prove::runner::{
    run_prove_with_options, ProveOptions, ProveOutput, ProveRequest, EXIT_NOT_PROVED, EXIT_PROVED,
    OUTCOME_NOT_PROVED, OUTCOME_PROVED,
};
use serde_json::{json, Value};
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

fn write(root: &Path, rel: &str, body: &str) {
    let path = root.join(rel);
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, body).unwrap();
}

fn commit_all(root: &Path, msg: &str) {
    git(root, &["add", "-A"]);
    git(root, &["commit", "-q", "-m", msg]);
}

fn run_with(root: &Path, opts: ProveOptions) -> ProveOutput {
    let env: BTreeMap<String, String> = std::env::vars().collect();
    run_prove_with_options(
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
        &opts,
    )
}

fn reasons(rec: &Value) -> Vec<String> {
    rec["notProvedReasons"]
        .as_array()
        .expect("notProvedReasons")
        .iter()
        .map(|v| v.as_str().unwrap_or("").to_string())
        .collect()
}

#[test]
fn issue_3958_untiered_recipe_defaults_to_simulated_not_real_host() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    git(root, &["init", "-q", "-b", "main"]);
    write(root, "src/outbound.py", "def send(): return 1\n");
    write(
        root,
        "pdd.json",
        &serde_json::to_string_pretty(&json!({
            "verify": {
                "test": "true",
                "paths": [
                    {
                        "id": "cli-smoke",
                        "when": ["src/**"],
                        "run": "echo 49 passed",
                        "needs": []
                    }
                ]
            }
        }))
        .unwrap(),
    );
    commit_all(root, "base");

    git(root, &["checkout", "-q", "-b", "feat"]);
    write(root, "src/outbound.py", "def send(): return 2\n");
    commit_all(root, "edit outbound");

    let out = run_with(
        root,
        ProveOptions {
            focused: true,
            ..ProveOptions::default()
        },
    );
    assert_eq!(out.exit_code, EXIT_PROVED, "{:#?}", out.receipt);
    let rec = out.receipt.expect("receipt");
    assert_eq!(rec["paths"][0]["tier"], json!("simulated"), "{rec:#}");
    assert_eq!(
        rec["proofTiers"]["simulated"]["status"],
        json!("Proved"),
        "{rec:#}"
    );
    assert_eq!(
        rec["proofTiers"]["simulated"]["runs"],
        json!(["cli-smoke"]),
        "{rec:#}"
    );
    assert_eq!(
        rec["proofTiers"]["realHost"]["status"],
        json!("Not proved"),
        "{rec:#}"
    );
    assert_eq!(rec["proofTiers"]["realHost"]["runs"], json!([]), "{rec:#}");
}

#[test]
fn issue_3958_focused_fails_closed_on_unrun_modified_tests_and_passes_when_covered() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    git(root, &["init", "-q", "-b", "main"]);
    write(root, "src/outbound.py", "def send(): return 1\n");
    write(root, "tests/test_other.py", "def test_ok(): pass\n");
    write(root, "tests/test_outbound.py", "def test_send(): pass\n");
    write(root, "tests/ruff_baseline.json", "{}\n");
    write(
        root,
        "pdd.json",
        &serde_json::to_string_pretty(&json!({
            "verify": {
                "test": "echo full-suite-ok",
                "paths": [
                    {
                        "id": "cli-smoke",
                        "when": ["src/**"],
                        "run": "echo running tests/test_other.py"
                    }
                ]
            }
        }))
        .unwrap(),
    );
    commit_all(root, "base");

    git(root, &["checkout", "-q", "-b", "feat"]);
    write(root, "src/outbound.py", "def send(): return 2\n");
    write(root, "tests/ruff_baseline.json", "{\"count\": 0}\n");
    write(
        root,
        "tests/test_outbound.py",
        "def test_send(): assert True\n",
    );
    commit_all(root, "edit outbound and unit test");

    // 1. --focused skips verify.test and cli-smoke does not cover tests/test_outbound.py -> exit 3.
    let focused_out = run_with(
        root,
        ProveOptions {
            focused: true,
            ..ProveOptions::default()
        },
    );
    assert_eq!(
        focused_out.exit_code, EXIT_NOT_PROVED,
        "{:#?}",
        focused_out.receipt
    );
    assert_eq!(focused_out.outcome, OUTCOME_NOT_PROVED);
    let rec = focused_out.receipt.expect("receipt");
    assert_eq!(
        rec["unrunModifiedTests"],
        json!(["tests/test_outbound.py"]),
        "must report only runnable test files, not JSON baselines: {rec:#}"
    );
    let rs = reasons(&rec);
    assert!(
        rs.iter().any(|r| r.contains("[focused-unrun-tests]")
            && r.contains("tests/test_outbound.py")
            && r.contains("without --focused")),
        "{rs:?}"
    );

    // 2. Without --focused, full verify.test runs -> exit 0, no unrunModifiedTests.
    let full_out = run_with(root, ProveOptions::default());
    assert_eq!(full_out.exit_code, EXIT_PROVED, "{:#?}", full_out.receipt);
    let full_rec = full_out.receipt.expect("receipt");
    assert!(full_rec.get("unrunModifiedTests").is_none(), "{full_rec:#}");

    // 3. When a trusted verify.paths recipe references tests/test_outbound.py in `run`, --focused proves (exit 0).
    let dir2 = tempfile::tempdir().unwrap();
    let root2 = dir2.path();
    git(root2, &["init", "-q", "-b", "main"]);
    write(root2, "src/outbound.py", "def send(): return 1\n");
    write(root2, "tests/test_outbound.py", "def test_send(): pass\n");
    write(
        root2,
        "pdd.json",
        &serde_json::to_string_pretty(&json!({
            "verify": {
                "test": "exit 1",
                "paths": [
                    {
                        "id": "outbound-unit",
                        "when": ["src/outbound.py"],
                        "run": "echo pytest tests/test_outbound.py"
                    }
                ]
            }
        }))
        .unwrap(),
    );
    commit_all(root2, "base");
    git(root2, &["checkout", "-q", "-b", "feat"]);
    write(root2, "src/outbound.py", "def send(): return 2\n");
    write(
        root2,
        "tests/test_outbound.py",
        "def test_send(): assert True\n",
    );
    commit_all(root2, "edit outbound and covered test");

    let covered_out = run_with(
        root2,
        ProveOptions {
            focused: true,
            ..ProveOptions::default()
        },
    );
    assert_eq!(
        covered_out.exit_code, EXIT_PROVED,
        "{:#?}",
        covered_out.receipt
    );
    let covered_rec = covered_out.receipt.expect("receipt");
    assert!(
        covered_rec.get("unrunModifiedTests").is_none(),
        "{covered_rec:#}"
    );
}

#[test]
fn issue_3958_require_clean_fails_closed_on_dirty_worktree_and_passes_when_clean() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    git(root, &["init", "-q", "-b", "main"]);
    write(root, "src/app.py", "x = 1\n");
    write(
        root,
        "pdd.json",
        &serde_json::to_string_pretty(&json!({
            "verify": {
                "test": "true",
                "paths": [
                    { "id": "app", "when": ["src/**"], "run": "true" }
                ]
            }
        }))
        .unwrap(),
    );
    commit_all(root, "base");

    git(root, &["checkout", "-q", "-b", "feat"]);
    write(root, "src/app.py", "x = 2\n");

    // Dirty worktree with --require-clean -> Not proved (exit 3) listing src/app.py.
    let dirty_out = run_with(
        root,
        ProveOptions {
            require_clean: true,
            ..ProveOptions::default()
        },
    );
    assert_eq!(
        dirty_out.exit_code, EXIT_NOT_PROVED,
        "{:#?}",
        dirty_out.receipt
    );
    assert_eq!(dirty_out.outcome, OUTCOME_NOT_PROVED);
    let rec = dirty_out.receipt.expect("receipt");
    assert_eq!(rec["dirty"], json!(true));
    assert_eq!(rec["proofScope"], json!("working-tree"));
    assert_eq!(rec["dirtyFiles"], json!(["src/app.py"]));
    let rs = reasons(&rec);
    assert!(
        rs.iter().any(|r| r.contains("[dirty-worktree]")
            && r.contains("src/app.py")
            && r.contains("--require-clean")),
        "{rs:?}"
    );

    // Bug-contrast mode with --require-clean on dirty worktree also fails closed (exit 3).
    let env: BTreeMap<String, String> = std::env::vars().collect();
    let bc_out = run_prove_with_options(
        &ProveRequest {
            cwd: root,
            base: Some("main"),
            test: Some("true"),
            expect: Some("ERR"),
            overlay: None,
            setup: None,
            timeout_minutes: 1,
            json: true,
            env: &env,
        },
        &ProveOptions {
            require_clean: true,
            ..ProveOptions::default()
        },
    );
    assert_eq!(bc_out.exit_code, EXIT_NOT_PROVED, "{:#?}", bc_out.receipt);
    let bc_rec = bc_out.receipt.expect("receipt");
    assert_eq!(bc_rec["reason"], json!("dirty-worktree"));

    // Once committed, --require-clean exits 0 (Proved) with proofScope: "commit".
    commit_all(root, "commit app edit");
    let clean_out = run_with(
        root,
        ProveOptions {
            require_clean: true,
            ..ProveOptions::default()
        },
    );
    assert_eq!(clean_out.exit_code, EXIT_PROVED, "{:#?}", clean_out.receipt);
    assert_eq!(clean_out.outcome, OUTCOME_PROVED);
    let clean_rec = clean_out.receipt.expect("receipt");
    assert_eq!(clean_rec["dirty"], json!(false));
    assert_eq!(clean_rec["proofScope"], json!("commit"));
}

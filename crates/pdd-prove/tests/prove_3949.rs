//! Regression tests for promptdriven/pdd #3949:
//! 1. Path-scoped `verify.test` (`verify.test_paths`) and `--focused` skip reporting.
//! 2. Base-vs-candidate unchanged-failure isolation for `verify.test` under `--base <sha>`,
//!    strictly fail-closed on new failures, unparseable crashes, and compile/syntax/collection errors.
//!
//! Unix only: fixtures use POSIX `sh` commands.
#![cfg(unix)]

use pdd_prove::runner::{
    run_prove_with_options, ProveOptions, ProveOutput, ProveRequest, EXIT_FAILED, EXIT_NOT_PROVED,
    EXIT_PROVED, OUTCOME_FAILED, OUTCOME_NOT_PROVED, OUTCOME_PROVED,
};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::Command;

fn git(root: &Path, args: &[&str]) -> String {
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
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn write(root: &Path, rel: &str, body: &str) {
    let path = root.join(rel);
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, body).unwrap();
}

fn commit_all(root: &Path, msg: &str) -> String {
    git(root, &["add", "-A"]);
    git(root, &["commit", "-q", "-m", msg]);
    git(root, &["rev-parse", "HEAD"])
}

fn prove_json(root: &Path, base: &str, focused: bool) -> ProveOutput {
    let env: BTreeMap<String, String> = std::env::vars().collect();
    run_prove_with_options(
        &ProveRequest {
            cwd: root,
            base: Some(base),
            test: None,
            expect: None,
            overlay: None,
            setup: None,
            timeout_minutes: 1,
            json: true,
            env: &env,
        },
        &ProveOptions {
            focused,
            require_clean: false,
            verbose: false,
            explicit_timeout_minutes: Some(1),
            idle_timeout_ms: None,
            repeat_loop_threshold: None,
        },
    )
}

#[test]
fn issue_3949_focused_skips_unrelated_verify_test_and_records_skip_metadata() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let marker = root.join(".host-suite-ran");
    git(root, &["init", "-q", "-b", "main"]);
    write(root, "infra/main.tf", "resource \"null\" \"a\" {}\n");
    write(root, "host/server.py", "def ok(): return True\n");
    write(
        root,
        "pdd.json",
        &serde_json::to_string_pretty(&json!({
            "verify": {
                "test": format!("echo ran > '{}'; exit 1", marker.display()),
                "paths": [
                    {
                        "id": "infra-check",
                        "name": "Infra check",
                        "when": ["infra/**"],
                        "run": "echo infra-ok"
                    }
                ]
            }
        }))
        .unwrap(),
    );
    let base_sha = commit_all(root, "base");

    // 1. 100% covered production surface under --focused -> skips verify.test and proves.
    git(root, &["checkout", "-q", "-b", "infra-pr"]);
    write(root, "infra/main.tf", "resource \"null\" \"b\" {}\n");
    commit_all(root, "infra change");

    let out = prove_json(root, &base_sha, true);
    assert_eq!(out.exit_code, EXIT_PROVED, "{:#?}", out.receipt);
    assert_eq!(out.outcome, OUTCOME_PROVED);
    assert!(
        !marker.exists(),
        "--focused must not execute unrelated verify.test"
    );
    let rec = out.receipt.expect("receipt");
    assert!(rec["test"].is_null());
    assert_eq!(
        rec["testSkippedReason"],
        json!("--focused skipped repo-wide verify.test")
    );
    assert!(
        rec["completedPhases"]
            .as_array()
            .unwrap()
            .iter()
            .any(|p| p["phase"] == "test" && p["status"] == "skipped" && p["reason"] == "focused"),
        "{rec:#}"
    );

    // 2. Unmapped production surface under --focused -> still fails closed as Not proved.
    write(root, "app/new_service.kt", "fun main() {}\n");
    commit_all(root, "add unmapped surface");
    let unmapped = prove_json(root, &base_sha, true);
    assert_eq!(
        unmapped.exit_code, EXIT_NOT_PROVED,
        "{:#?}",
        unmapped.receipt
    );
    assert_eq!(unmapped.outcome, OUTCOME_NOT_PROVED);
    assert!(!marker.exists());
}

#[test]
fn issue_3949_verify_test_paths_skips_unrelated_prs_and_runs_when_matching_or_unmapped() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let marker = root.join(".host-suite-ran");
    git(root, &["init", "-q", "-b", "main"]);
    write(root, "host/server.py", "def status(): return 'ok'\n");
    write(root, "infra/main.tf", "variable \"env\" {}\n");
    write(root, "app/Main.kt", "fun main() = Unit\n");
    write(root, "README.md", "# Demo\n");
    write(
        root,
        "pdd.json",
        &serde_json::to_string_pretty(&json!({
            "verify": {
                "test": format!("echo ran >> '{}'; echo host-ok", marker.display()),
                "test_paths": ["host/**"],
                "paths": [
                    {
                        "id": "infra-check",
                        "name": "Infra check",
                        "when": ["infra/**"],
                        "run": "echo infra-ok"
                    },
                    {
                        "id": "host-check",
                        "name": "Host check",
                        "when": ["host/**"],
                        "run": "echo host-path-ok"
                    }
                ]
            }
        }))
        .unwrap(),
    );
    let base_sha = commit_all(root, "base");

    // 1. Non-host PR touching infra/ (100% covered by verify.paths) skips verify.test even WITHOUT --focused.
    git(root, &["checkout", "-q", "-b", "infra-only"]);
    write(
        root,
        "infra/main.tf",
        "variable \"env\" { default = \"dev\" }\n",
    );
    commit_all(root, "infra change");

    let out_infra = prove_json(root, &base_sha, false);
    assert_eq!(out_infra.exit_code, EXIT_PROVED, "{:#?}", out_infra.receipt);
    assert!(
        !marker.exists(),
        "verify.test must be skipped when zero touched files match verify.test_paths"
    );
    let rec = out_infra.receipt.expect("receipt");
    assert!(rec["test"].is_null());
    assert_eq!(
        rec["testSkippedReason"],
        json!("no touched files matched verify.test_paths")
    );
    assert!(
        rec["completedPhases"].as_array().unwrap().iter().any(|p| {
            p["phase"] == "test" && p["status"] == "skipped" && p["reason"] == "test_paths"
        }),
        "{rec:#}"
    );

    // 2. Docs-only PR (zero production surfaces changed, zero test_paths matched) also skips verify.test.
    git(root, &["checkout", "-q", "-b", "docs-only", "main"]);
    write(root, "README.md", "# Demo v2\n");
    commit_all(root, "docs change");
    let out_docs = prove_json(root, &base_sha, false);
    assert_eq!(out_docs.exit_code, EXIT_PROVED, "{:#?}", out_docs.receipt);
    assert!(!marker.exists());

    // 3. Unmapped production surface (app/Main.kt not covered by verify.paths) WITHOUT --focused:
    //    must NOT skip verify.test, and stays Not proved for unmapped surface.
    git(root, &["checkout", "-q", "-b", "unmapped-app", "main"]);
    write(root, "app/Main.kt", "fun main() { println(1) }\n");
    commit_all(root, "app change");
    let out_unmapped = prove_json(root, &base_sha, false);
    assert_eq!(
        out_unmapped.exit_code, EXIT_NOT_PROVED,
        "{:#?}",
        out_unmapped.receipt
    );
    assert!(
        marker.exists(),
        "verify.test must still run when an unmapped surface exists without --focused"
    );
    fs::remove_file(&marker).unwrap();

    // 4. Touching a file matching verify.test_paths (host/server.py) DOES run verify.test.
    git(root, &["checkout", "-q", "-b", "host-pr", "main"]);
    write(root, "host/server.py", "def status(): return 'ready'\n");
    commit_all(root, "host change");
    let out_host = prove_json(root, &base_sha, false);
    assert_eq!(out_host.exit_code, EXIT_PROVED, "{:#?}", out_host.receipt);
    assert!(
        marker.exists(),
        "verify.test must run when a touched file matches verify.test_paths"
    );
    let host_rec = out_host.receipt.expect("receipt");
    assert_eq!(host_rec["test"]["ok"], json!(true));
    assert!(host_rec.get("testSkippedReason").is_none());

    // 5. Branch-only edit adding/widening verify.test_paths is untrusted (merge-base wins -> Not proved).
    git(root, &["checkout", "-q", "-b", "tamper-test-paths", "main"]);
    write(root, "host/server.py", "def status(): return 'edited'\n");
    write(
        root,
        "pdd.json",
        &serde_json::to_string_pretty(&json!({
            "verify": {
                "test": format!("echo ran >> '{}'; echo host-ok", marker.display()),
                "test_paths": ["only-docs/**"],
                "paths": [
                    {
                        "id": "infra-check",
                        "name": "Infra check",
                        "when": ["infra/**"],
                        "run": "echo infra-ok"
                    },
                    {
                        "id": "host-check",
                        "name": "Host check",
                        "when": ["host/**"],
                        "run": "echo host-path-ok"
                    }
                ]
            }
        }))
        .unwrap(),
    );
    commit_all(root, "attempt to weaken test_paths on branch");
    fs::remove_file(&marker).unwrap();
    let out_tamper = prove_json(root, &base_sha, false);
    assert_eq!(
        out_tamper.exit_code, EXIT_NOT_PROVED,
        "{:#?}",
        out_tamper.receipt
    );
    assert!(
        marker.exists(),
        "merge-base verify.test_paths must govern execution, not branch-only edits"
    );
}

#[test]
fn issue_3949_base_vs_candidate_isolation_passes_unchanged_and_fails_closed_on_new_or_crash() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    git(root, &["init", "-q", "-b", "main"]);

    // Repo with Python unittest discovery where 2 tests are ALREADY failing on base (main).
    write(root, ".gitignore", "__pycache__/\n*.pyc\n");
    write(
        root,
        "host/tests/test_suite.py",
        "\
import unittest

class TestHost(unittest.TestCase):
    def test_preexisting_one(self):
        self.assertEqual(1, 2)

    def test_preexisting_two(self):
        raise RuntimeError('preexisting boom')

    def test_healthy(self):
        self.assertEqual(2 + 2, 4)
",
    );
    write(root, "infra/config.json", "{\"replicas\": 1}\n");
    write(
        root,
        "pdd.json",
        &serde_json::to_string_pretty(&json!({
            "verify": {
                "test": "python3 -B -m unittest discover -s host/tests",
                "paths": [
                    {
                        "id": "infra-check",
                        "name": "Infra check",
                        "when": ["infra/**"],
                        "run": "echo infra-ok"
                    },
                    {
                        "id": "host-check",
                        "name": "Host check",
                        "when": ["host/**"],
                        "run": "echo host-ok"
                    }
                ]
            }
        }))
        .unwrap(),
    );
    let base_sha = commit_all(root, "base with 2 preexisting host failures");

    // (a) Unrelated infra PR: same 2 pre-existing failing test IDs in base & HEAD -> isolated + Proved!
    git(root, &["checkout", "-q", "-b", "pr-unchanged"]);
    write(root, "infra/config.json", "{\"replicas\": 2}\n");
    commit_all(root, "infra update");

    let isolated = prove_json(root, &base_sha, false);
    assert_eq!(isolated.exit_code, EXIT_PROVED, "{:#?}", isolated.receipt);
    assert_eq!(isolated.outcome, OUTCOME_PROVED);
    let rec = isolated.receipt.expect("receipt");
    assert_eq!(rec["test"]["isolatedPreexistingBaseFailures"], json!(true));
    assert_eq!(rec["test"]["status"], json!("preexisting-base-failures"));
    let pre: Vec<String> = rec["preexistingBaseFailures"]
        .as_array()
        .expect("preexistingBaseFailures")
        .iter()
        .map(|v| v.as_str().unwrap().to_string())
        .collect();
    assert_eq!(pre.len(), 2, "{pre:?}");
    assert!(
        pre.iter().any(|id| id.contains("test_preexisting_one")),
        "{pre:?}"
    );
    assert!(
        pre.iter().any(|id| id.contains("test_preexisting_two")),
        "{pre:?}"
    );
    assert_eq!(
        rec["test"]["preexistingBaseFailures"],
        rec["preexistingBaseFailures"]
    );

    // (b) Candidate fixes 1 of 2 pre-existing failures (strict subset) -> still isolated + Proved!
    git(root, &["checkout", "-q", "-b", "pr-subset", "main"]);
    write(
        root,
        "host/tests/test_suite.py",
        "\
import unittest

class TestHost(unittest.TestCase):
    def test_preexisting_one(self):
        self.assertEqual(1, 1)

    def test_preexisting_two(self):
        raise RuntimeError('preexisting boom')

    def test_healthy(self):
        self.assertEqual(2 + 2, 4)
",
    );
    commit_all(root, "fix one preexisting test");
    let subset = prove_json(root, &base_sha, false);
    assert_eq!(subset.exit_code, EXIT_PROVED, "{:#?}", subset.receipt);
    let sub_rec = subset.receipt.expect("receipt");
    let sub_pre = sub_rec["preexistingBaseFailures"].as_array().unwrap();
    assert_eq!(sub_pre.len(), 1, "{sub_pre:?}");
    assert!(sub_pre[0]
        .as_str()
        .unwrap()
        .contains("test_preexisting_two"));

    // (c) Candidate introduces 1 NEW failing test ID -> fails closed with exit 1 naming the new failure!
    git(root, &["checkout", "-q", "-b", "pr-new-failure", "main"]);
    write(
        root,
        "host/tests/test_suite.py",
        "\
import unittest

class TestHost(unittest.TestCase):
    def test_preexisting_one(self):
        self.assertEqual(1, 2)

    def test_preexisting_two(self):
        raise RuntimeError('preexisting boom')

    def test_healthy(self):
        self.assertEqual(2 + 2, 5)
",
    );
    commit_all(root, "break healthy test");
    let regressed = prove_json(root, &base_sha, false);
    assert_eq!(regressed.exit_code, EXIT_FAILED, "{:#?}", regressed.receipt);
    assert_eq!(regressed.outcome, OUTCOME_FAILED);
    let reg_rec = regressed.receipt.expect("receipt");
    let new_fails = reg_rec["test"]["newFailures"]
        .as_array()
        .expect("newFailures must list new candidate regressions");
    assert_eq!(new_fails.len(), 1, "{new_fails:?}");
    assert!(new_fails[0].as_str().unwrap().contains("test_healthy"));
    assert!(reg_rec.get("preexistingBaseFailures").is_none());

    // (d) Candidate introduces a syntax/collection crash -> fails closed with exit 1!
    git(root, &["checkout", "-q", "-b", "pr-syntax-error", "main"]);
    write(
        root,
        "host/tests/test_broken.py",
        "def broken(:\n    pass\n",
    );
    commit_all(root, "introduce syntax error");
    let crashed = prove_json(root, &base_sha, false);
    assert_eq!(crashed.exit_code, EXIT_FAILED, "{:#?}", crashed.receipt);
    assert_eq!(crashed.outcome, OUTCOME_FAILED);
    let crash_rec = crashed.receipt.expect("receipt");
    assert!(
        crash_rec["test"]
            .get("isolatedPreexistingBaseFailures")
            .is_none(),
        "syntax/collection crash must never be isolated: {crash_rec:#}"
    );
}

#[test]
fn issue_3949_unparseable_crash_never_isolated_and_green_run_skips_base_worktree() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let counter = root.join(".run-count");
    git(root, &["init", "-q", "-b", "main"]);
    write(root, "src/val.txt", "1\n");
    write(
        root,
        "pdd.json",
        &serde_json::to_string_pretty(&json!({
            "verify": {
                "test": format!("echo x >> '{}'; test -f src/val.txt", counter.display()),
                "paths": [
                    { "id": "src", "when": ["src/**"], "run": "echo path-ok" }
                ]
            }
        }))
        .unwrap(),
    );
    let base_sha = commit_all(root, "base");

    // Green candidate run executes verify.test exactly ONCE (zero base worktree overhead).
    git(root, &["checkout", "-q", "-b", "green-pr"]);
    write(root, "src/val.txt", "2\n");
    commit_all(root, "green change");
    let green = prove_json(root, &base_sha, false);
    assert_eq!(green.exit_code, EXIT_PROVED, "{:#?}", green.receipt);
    let runs = fs::read_to_string(&counter).unwrap().lines().count();
    assert_eq!(runs, 1, "green run must not invoke base worktree");

    // Unparseable non-zero crash on BOTH base and candidate -> fails closed (exit 1).
    let dir2 = tempfile::tempdir().unwrap();
    let root2 = dir2.path();
    git(root2, &["init", "-q", "-b", "main"]);
    write(root2, "README.md", "# Demo\n");
    write(
        root2,
        "pdd.json",
        &serde_json::to_string_pretty(&json!({
            "verify": {
                "test": "echo 'fatal crash without structured test ids' >&2; exit 1",
                "paths": []
            }
        }))
        .unwrap(),
    );
    let base2 = commit_all(root2, "base crash");
    git(root2, &["checkout", "-q", "-b", "feat"]);
    write(root2, "README.md", "# Demo 2\n");
    commit_all(root2, "doc edit");
    let out2 = prove_json(root2, &base2, false);
    assert_eq!(out2.exit_code, EXIT_FAILED, "{:#?}", out2.receipt);
    assert_eq!(out2.outcome, OUTCOME_FAILED);
    let rec2: Value = out2.receipt.expect("receipt");
    assert!(rec2.get("preexistingBaseFailures").is_none());
}

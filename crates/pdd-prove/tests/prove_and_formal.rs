//! Native integration & formal verification tests for `pdd-prove`:
//! Feature Map verification, isolated worktree bug-contrast proof,
//! code-bound formal verification (rejecting commented/disconnected spec models),
//! and polyglot test runner output parsers.

use pdd_prove::{
    inspect_formal_file_binding, parse_cargo_report, parse_go_json_report, parse_junit_xml,
    parse_pytest_verbose_report, parse_tap_report, run_formal_verification, run_prove,
    FormalVerificationRequest, ProveRequest, EXIT_NOT_PROVED, EXIT_PROVED, OUTCOME_NOT_PROVED,
    OUTCOME_PROVED,
};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::Command;
use tempfile::tempdir;

fn init_git_repo(dir: &Path) {
    for args in [
        &["init", "-q", "-b", "main"][..],
        &["config", "user.email", "test@example.com"][..],
        &["config", "user.name", "Test User"][..],
    ] {
        assert!(Command::new("git")
            .args(args)
            .current_dir(dir)
            .status()
            .unwrap()
            .success());
    }
}

fn commit_all(dir: &Path, msg: &str) {
    for args in [&["add", "-A"][..], &["commit", "-q", "-m", msg][..]] {
        assert!(Command::new("git")
            .args(args)
            .current_dir(dir)
            .status()
            .unwrap()
            .success());
    }
}

#[test]
fn formal_verification_rejects_disconnected_spec_model_and_commented_imports() {
    let tmp = tempdir().unwrap();
    init_git_repo(tmp.path());
    fs::create_dir_all(tmp.path().join("src")).unwrap();
    fs::create_dir_all(tmp.path().join("test")).unwrap();

    fs::write(
        tmp.path().join("src/ledger.mjs"),
        "export const credit = (bal, amt) => (amt < 0 ? bal : bal + amt);\n",
    )
    .unwrap();
    fs::write(
        tmp.path().join("test/ledger.formal.test.mjs"),
        r#"
import test from 'node:test';
import assert from 'node:assert/strict';
// import { credit } from '../src/ledger.mjs';
/* import '../src/ledger.mjs'; */
test('disconnected spec model only', () => {
  for (let x = 0; x < 50; x++) {
    assert.ok(x + 1 > x);
  }
});
"#,
    )
    .unwrap();
    commit_all(tmp.path(), "init");

    let binding = inspect_formal_file_binding(
        tmp.path(),
        "test/ledger.formal.test.mjs",
        &["src/ledger.mjs".to_string()],
        None,
    );
    assert!(!binding.code_bound);
    assert!(binding.imported_production_modules.is_empty());
    assert_eq!(binding.tier, "proved_spec_model");
    assert!(!binding.satisfies_code_verification);

    let env: BTreeMap<String, String> = std::env::vars().collect();
    let refused = run_formal_verification(&FormalVerificationRequest {
        root: tmp.path(),
        touched_files: &[
            "src/ledger.mjs".to_string(),
            "test/ledger.formal.test.mjs".to_string(),
        ],
        all_files: None,
        base_verify: None,
        claimed_tier: Some("proved_solver_code"),
        mutation_control: None,
        target_modules: None,
        timeout_ms: 30_000,
        env: &env,
    });
    assert!(!refused.ok);
    assert_eq!(refused.state, "failed");
    assert!(refused
        .errors
        .iter()
        .any(|e| e.contains("formal-spec-model-refused")));

    // Real import binds to production code!
    fs::write(
        tmp.path().join("test/ledger.formal.test.mjs"),
        "import { credit } from '../src/ledger.mjs';\nfor (let x = 0; x < 10; x++) credit(x, 1);\n",
    )
    .unwrap();
    let bound = inspect_formal_file_binding(
        tmp.path(),
        "test/ledger.formal.test.mjs",
        &["src/ledger.mjs".to_string()],
        None,
    );
    assert!(bound.code_bound);
    assert!(bound.covers_targets);
}

#[test]
fn prove_feature_map_zero_flag_and_isolated_bug_contrast() {
    let tmp = tempdir().unwrap();
    init_git_repo(tmp.path());
    fs::create_dir_all(tmp.path().join("src/billing")).unwrap();
    fs::create_dir_all(tmp.path().join("src/other")).unwrap();
    fs::create_dir_all(tmp.path().join("test")).unwrap();

    fs::write(
        tmp.path().join("pdd.json"),
        r#"{
  "verify": {
    "test": "sh test/run.sh",
    "paths": [
      { "id": "billing", "name": "Billing recipe", "when": ["src/billing/**"], "run": "sh test/run.sh" }
    ]
  }
}
"#,
    )
    .unwrap();
    fs::write(tmp.path().join("src/billing/calc.sh"), "echo 4\n").unwrap();
    fs::write(tmp.path().join("src/other/worker.sh"), "echo 1\n").unwrap();
    fs::write(
        tmp.path().join("test/run.sh"),
        "out=$(sh src/billing/calc.sh); [ \"$out\" = \"4\" ] || { echo \"EXPECTED_FIVE_GOT_$out\"; exit 1; }\n",
    )
    .unwrap();
    commit_all(tmp.path(), "base");

    assert!(Command::new("git")
        .args(["checkout", "-q", "-b", "feat"])
        .current_dir(tmp.path())
        .status()
        .unwrap()
        .success());

    let env: BTreeMap<String, String> = std::env::vars().collect();

    // 1. Mapped surface change -> Proved (exit 0)
    fs::write(tmp.path().join("src/billing/calc.sh"), "echo 4 # v2\n").unwrap();
    let proved = run_prove(&ProveRequest {
        cwd: tmp.path(),
        base: Some("main"),
        test: None,
        expect: None,
        overlay: None,
        setup: None,
        timeout_minutes: 2,
        json: true,
        env: &env,
    });
    assert_eq!(proved.exit_code, EXIT_PROVED);
    assert_eq!(proved.outcome, OUTCOME_PROVED);

    // 2. Unmapped production surface -> Not proved (exit 3)
    fs::write(tmp.path().join("src/other/worker.sh"), "echo 2\n").unwrap();
    let unmapped = run_prove(&ProveRequest {
        cwd: tmp.path(),
        base: Some("main"),
        test: None,
        expect: None,
        overlay: None,
        setup: None,
        timeout_minutes: 2,
        json: true,
        env: &env,
    });
    assert_eq!(unmapped.exit_code, EXIT_NOT_PROVED);
    assert_eq!(unmapped.outcome, OUTCOME_NOT_PROVED);

    // 3. Bug-contrast proof in isolated temporary worktrees: base fails with EXPECTED_FIVE, head passes!
    assert!(Command::new("git")
        .args(["checkout", "--", "src/other/worker.sh"])
        .current_dir(tmp.path())
        .status()
        .unwrap()
        .success());
    fs::write(tmp.path().join("src/billing/calc.sh"), "echo 5\n").unwrap();
    fs::write(
        tmp.path().join("test/run.sh"),
        "out=$(sh src/billing/calc.sh); [ \"$out\" = \"5\" ] || { echo \"EXPECTED_FIVE_GOT_$out\"; exit 1; }\n",
    )
    .unwrap();
    commit_all(tmp.path(), "fix calc to 5");

    let contrast = run_prove(&ProveRequest {
        cwd: tmp.path(),
        base: Some("main"),
        test: Some("sh test/run.sh"),
        expect: Some("EXPECTED_FIVE_GOT_4"),
        overlay: None,
        setup: None,
        timeout_minutes: 2,
        json: true,
        env: &env,
    });
    assert_eq!(contrast.exit_code, EXIT_PROVED);
    assert_eq!(contrast.outcome, OUTCOME_PROVED);
}

#[test]
fn polyglot_test_report_parsers_extract_exact_counts() {
    let junit = r#"<testsuite tests="3" failures="1" errors="0" skipped="0">
        <testcase classname="a" name="ok1"/>
        <testcase classname="a" name="ok2"/>
        <testcase classname="a" name="bad"><failure message="boom"/></testcase>
    </testsuite>"#;
    let jr = parse_junit_xml(junit).counts.unwrap();
    assert_eq!(jr.passed, 2);
    assert_eq!(jr.failed, 1);

    let tap = "TAP version 13\nok 1 - alpha\nnot ok 2 - beta\n1..2\n";
    let tr = parse_tap_report(tap).counts.unwrap();
    assert_eq!(tr.passed, 1);
    assert_eq!(tr.failed, 1);

    let pytest = "test_a.py::test_one PASSED\ntest_a.py::test_two FAILED\n=== 1 failed, 1 passed in 0.02s ===\n";
    let pr = parse_pytest_verbose_report(pytest).counts.unwrap();
    assert_eq!(pr.passed, 1);
    assert_eq!(pr.failed, 1);

    let go_json = "{\"Action\":\"pass\",\"Package\":\"p\",\"Test\":\"TestA\"}\n{\"Action\":\"fail\",\"Package\":\"p\",\"Test\":\"TestB\"}\n{\"Action\":\"fail\",\"Package\":\"p\",\"Elapsed\":0.01}\n";
    let gr = parse_go_json_report(go_json).counts.unwrap();
    assert_eq!(gr.passed, 1);
    assert_eq!(gr.failed, 1);
    let incomplete_go =
        parse_go_json_report("{\"Action\":\"pass\",\"Package\":\"p\",\"Test\":\"TestA\"}\n");
    assert!(!incomplete_go.ok);
    assert_eq!(
        incomplete_go.reason.as_deref(),
        Some("incomplete_go_package_run")
    );

    let cargo = "running 2 tests\ntest mod::one ... ok\ntest mod::two ... FAILED\ntest result: FAILED. 1 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s\n";
    let cr = parse_cargo_report(cargo, true).counts.unwrap();
    assert_eq!(cr.passed, 1);
    assert_eq!(cr.failed, 1);
    let incomplete_cargo = "running 2 tests\ntest mod::one ... ok\n";
    assert!(!parse_cargo_report(incomplete_cargo, true).ok);
}

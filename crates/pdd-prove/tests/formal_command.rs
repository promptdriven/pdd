use pdd_prove::runner::{run_prove_with_options, ProveOptions, ProveRequest};
use serde_json::{json, Value};
use std::{fs, path::Path, process::Command};

const PY_TEST: &str = "tests/test_formal_billing.py";
const JS_TEST: &str = "tests/checkout.formal.test.mjs";
const PY_COMMAND: &str =
    "PYTHONPATH=src PYTHONDONTWRITEBYTECODE=1 python3 -m unittest ./tests/test_formal_billing.py";
const JS_COMMAND: &str = "node --test 'tests/checkout.formal.test.mjs'";
const PY_TEST_SOURCE: &str = "import unittest\nfrom billing import total\n\nclass BillingTest(unittest.TestCase):\n    def test_total(self):\n        self.assertEqual(total(3, 4), 7)\n";
const JS_TEST_SOURCE: &str = "import test from 'node:test';\nimport assert from 'node:assert/strict';\nimport { total } from '../src/checkout.mjs';\ntest('checkout total', () => assert.equal(total(3, 4), 7));\n";

fn put(root: &Path, file: &str, text: &str) {
    let path = root.join(file);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

fn git(root: &Path, args: &[&str]) {
    let output = Command::new("git")
        .args(args)
        .current_dir(root)
        .env("GIT_AUTHOR_NAME", "Fixture")
        .env("GIT_AUTHOR_EMAIL", "fixture@example.com")
        .env("GIT_COMMITTER_NAME", "Fixture")
        .env("GIT_COMMITTER_EMAIL", "fixture@example.com")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

fn commit(root: &Path, message: &str) {
    git(root, &["add", "-A"]);
    git(root, &["commit", "-qm", message]);
}

fn fixture(root: &Path, command: &str, python: &str) {
    git(root, &["init", "-q", "-b", "main"]);
    put(root, "pdd.json", &json!({
        "verify": {"formal_command": command, "paths": [{"id": "billing", "when": ["src/**"], "run": "true"}]}
    }).to_string());
    put(
        root,
        "src/billing.py",
        "def total(a, b):\n    return a + b\n",
    );
    put(
        root,
        "src/checkout.mjs",
        "export const total = (a, b) => a + b;\n",
    );
    put(root, "tests/__init__.py", "");
    put(root, PY_TEST, python);
    put(root, JS_TEST, JS_TEST_SOURCE);
    commit(root, "Base");
}

fn prove(root: &Path) -> (i32, Value) {
    if let Some(bin) = std::env::var_os("PDD_FORMAL_TEST_CLI") {
        let output = Command::new(bin)
            .args(["prove", "--base", "HEAD~1", "--focused", "--json"])
            .current_dir(root)
            .output()
            .unwrap();
        let receipt = serde_json::from_slice(&output.stdout)
            .unwrap_or_else(|err| panic!("{err}: {}", String::from_utf8_lossy(&output.stderr)));
        return (output.status.code().unwrap(), receipt);
    }
    let out = run_prove_with_options(
        &ProveRequest {
            cwd: root,
            base: Some("HEAD~1"),
            test: None,
            expect: None,
            overlay: None,
            setup: None,
            timeout_minutes: 1,
            json: true,
            env: &std::env::vars().collect(),
        },
        &ProveOptions {
            focused: true,
            ..ProveOptions::default()
        },
    );
    (out.exit_code, out.receipt.unwrap())
}

fn assert_compound_bound(receipt: &Value) {
    let formal = &receipt["formal"];
    assert_eq!(formal["tier"], "bounded", "{receipt}");
    assert_eq!(formal["satisfiesCodeVerification"], true, "{receipt}");
    let files = formal["files"].as_array().unwrap();
    assert_eq!(files.len(), 2, "{receipt}");
    for (file, production, language) in [
        (PY_TEST, "src/billing.py", "python"),
        (JS_TEST, "src/checkout.mjs", "javascript"),
    ] {
        let proof = files.iter().find(|p| p["file"] == file).unwrap();
        assert_eq!(proof["codeBound"], true);
        assert_eq!(proof["language"], language);
        assert_eq!(proof["importedProductionModules"], json!([production]));
        assert_eq!(proof["tier"], "bounded");
    }
    assert!(!receipt.to_string().contains("[formal-spec-model-only]"));
}

#[test]
fn compound_command_binds_both_runners() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    fixture(
        root,
        &format!("{PY_COMMAND} && {JS_COMMAND}"),
        PY_TEST_SOURCE,
    );
    put(
        root,
        "src/billing.py",
        "def total(a, b):\n    return b + a\n",
    );
    commit(root, "Update billing");
    let (code, receipt) = prove(root);
    assert_eq!(code, 0, "{receipt}");
    assert_compound_bound(&receipt);
}

#[test]
fn compound_command_identifies_standalone_model_by_file() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let model = "import unittest\n\nclass BillingTest(unittest.TestCase):\n    def test_total(self):\n        self.assertEqual(3 + 4, 7)\n";
    fixture(root, &format!("{PY_COMMAND} && {JS_COMMAND}"), model);
    put(
        root,
        "src/billing.py",
        "def total(a, b):\n    return b + a\n",
    );
    commit(root, "Update billing");
    let (code, receipt) = prove(root);
    assert_eq!(code, 3, "{receipt}");
    assert_eq!(receipt["formal"]["tier"], "proved_spec_model", "{receipt}");
    assert_eq!(receipt["formal"]["files"][0]["file"], PY_TEST, "{receipt}");
    assert_eq!(receipt["formal"]["files"][0]["codeBound"], false);
    assert_eq!(receipt["formal"]["files"][1]["codeBound"], true);
    let reasons = receipt["formal"]["notProvedReasons"].to_string();
    assert!(
        reasons.contains(&format!("{PY_TEST}:1 [formal-spec-model-only]")),
        "{reasons}"
    );
}

#[test]
fn unmappable_command_cannot_borrow_a_touched_files_binding() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    fixture(
        root,
        "printf '%s\\n' 'node --test tests/checkout.formal.test.mjs'",
        PY_TEST_SOURCE,
    );
    put(root, JS_TEST, &format!("{JS_TEST_SOURCE}\n"));
    commit(root, "Update checkout test");
    let (code, receipt) = prove(root);
    assert_eq!(code, 3, "{receipt}");
    let reasons = receipt["formal"]["notProvedReasons"].as_array().unwrap();
    let reason = reasons[0].as_str().unwrap();
    assert!(
        reason.contains("pdd.json:1 [formal-spec-model-only]"),
        "{reason}"
    );
    assert!(reason.contains("verify.formal_command"), "{reason}");
    assert!(!reason.contains("inside \"<formal_command>\""), "{reason}");
}

#[test]
fn compound_command_proves_test_only_follow_up() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    fixture(root, &format!("{PY_COMMAND}; {JS_COMMAND}"), PY_TEST_SOURCE);
    put(root, JS_TEST, &format!("{JS_TEST_SOURCE}\n"));
    commit(root, "Update checkout test");
    let (code, receipt) = prove(root);
    assert_eq!(receipt["changedSurfaces"], json!([]), "{receipt}");
    assert_eq!(receipt["formal"]["targetModules"], json!([]), "{receipt}");
    assert_eq!(code, 0, "{receipt}");
    assert_compound_bound(&receipt);
}

#[test]
fn semicolon_does_not_hide_a_failed_earlier_stage() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    fixture(
        root,
        &format!("{PY_COMMAND}; {JS_COMMAND}"),
        &PY_TEST_SOURCE.replace(", 7)", ", 8)"),
    );
    put(
        root,
        "tests/test_checkout_notes.py",
        "# Checkout test notes.\n",
    );
    commit(root, "Add checkout test notes");
    let (code, receipt) = prove(root);
    assert_eq!(code, 1, "{receipt}");
    assert_eq!(receipt["formal"]["files"][0]["ok"], false, "{receipt}");
    assert_eq!(receipt["formal"]["files"][1]["ok"], true, "{receipt}");
}

#[test]
fn compound_command_does_not_borrow_binding_from_symlink_or_escaping_operand() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    for operand in [
        "tests/linked.formal.test.mjs",
        "tests/../tests/checkout.formal.test.mjs",
    ] {
        let repo = root.join(operand.contains("..").to_string());
        fs::create_dir(&repo).unwrap();
        fixture(
            &repo,
            &format!("{PY_COMMAND} && node --test {operand}"),
            PY_TEST_SOURCE,
        );
        std::os::unix::fs::symlink(
            "checkout.formal.test.mjs",
            repo.join("tests/linked.formal.test.mjs"),
        )
        .unwrap();
        commit(&repo, "Add test alias");
        let (code, receipt) = prove(&repo);
        assert_eq!(code, 3, "{receipt}");
        assert_eq!(
            receipt["formal"]["satisfiesCodeVerification"], false,
            "{receipt}"
        );
        assert_eq!(
            receipt["formal"]["files"][0]["codeBound"], false,
            "{receipt}"
        );
    }
}

#[test]
fn compound_command_resolves_unittest_class_and_cargo_integration_test() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    fixture(
        root,
        "PYTHONPATH=src PYTHONDONTWRITEBYTECODE=1 python3 -m unittest tests.test_formal_billing.BillingTest && cargo test --offline --test billing_formal",
        PY_TEST_SOURCE,
    );
    put(
        root,
        "Cargo.toml",
        "[package]\nname = \"billing\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[workspace]\n",
    );
    put(
        root,
        "src/lib.rs",
        "pub fn total(a: u32, b: u32) -> u32 { a + b }\n",
    );
    put(
        root,
        "tests/billing_formal.rs",
        "use billing::total;\n\n#[test]\nfn total_adds() { assert_eq!(total(3, 4), 7); }\n",
    );
    put(root, ".gitignore", "/target/\n/Cargo.lock\n");
    commit(root, "Add Cargo fixture");
    put(
        root,
        "tests/billing_formal.rs",
        "use billing::total;\n\n#[test]\nfn total_adds() { assert_eq!(total(3, 4), 7); }\n\n",
    );
    commit(root, "Update cargo formal test");
    let (code, receipt) = prove(root);
    assert_eq!(code, 0, "{receipt}");
    let files = receipt["formal"]["files"].as_array().unwrap();
    assert_eq!(files.len(), 2, "{receipt}");
    assert_eq!(files[0]["file"], PY_TEST);
    assert_eq!(files[1]["file"], "tests/billing_formal.rs");
    assert_eq!(files[1]["importedProductionModules"], json!(["src/lib.rs"]));
}

#[test]
fn compound_command_refuses_skipped_tests() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    fixture(
        root,
        &format!("{PY_COMMAND}; {JS_COMMAND}"),
        &PY_TEST_SOURCE.replace(
            "    def test_total",
            "    @unittest.skip('control')\n    def test_total",
        ),
    );
    put(root, JS_TEST, &format!("{JS_TEST_SOURCE}\n"));
    commit(root, "Update checkout test");
    let (code, receipt) = prove(root);
    assert_eq!(code, 1, "{receipt}");
    assert!(
        receipt["formal"]["errors"]
            .to_string()
            .contains("[formal-skipped-tests]"),
        "{receipt}"
    );
}

#[test]
fn gradle_class_selector_uses_source_binding_and_fresh_test_report() {
    use std::os::unix::fs::PermissionsExt;

    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    fixture(
        root,
        &format!("{PY_COMMAND} && ./gradlew --offline :checkout:test --tests '*FormalTest*'"),
        PY_TEST_SOURCE,
    );
    // A synthetic Gradle boundary exercises selector resolution without a JDK.
    put(
        root,
        "gradlew",
        r#"#!/bin/sh
set -eu
test "$*" = "--offline :checkout:test --tests *FormalTest*"
mkdir -p checkout/build/test-results/test
printf '%s\n' '<testsuite name="shop.CheckoutFormalTest" tests="1" failures="0" errors="0" skipped="0"><testcase name="total" classname="shop.CheckoutFormalTest"/></testsuite>' > checkout/build/test-results/test/TEST-shop.CheckoutFormalTest.xml
"#,
    );
    fs::set_permissions(root.join("gradlew"), fs::Permissions::from_mode(0o755)).unwrap();
    put(root, ".gitignore", "/checkout/build/\n");
    let production = "checkout/src/main/java/shop/Checkout.java";
    let test = "checkout/src/test/java/shop/CheckoutFormalTest.java";
    put(
        root,
        production,
        "package shop;\npublic class Checkout { static int total() { return 7; } }\n",
    );
    put(root, test, "package shop;\npublic class CheckoutFormalTest { void total() { assert Checkout.total() == 7; } }\n");
    commit(root, "Add Gradle fixture");
    put(root, PY_TEST, &format!("{PY_TEST_SOURCE}\n"));
    commit(root, "Update python formal test");
    let (code, receipt) = prove(root);
    assert_eq!(code, 0, "{receipt}");
    assert_eq!(receipt["formal"]["files"][1]["file"], test);
    assert_eq!(receipt["formal"]["files"][1]["language"], "java");
    assert_eq!(
        receipt["formal"]["files"][1]["importedProductionModules"],
        json!([production])
    );

    put(root, test, "package shop;\npublic class CheckoutFormalTest { void total() { /* Checkout.total(); */ assert 3 + 4 == 7; } }\n");
    commit(root, "Check standalone checkout model");
    let (code, receipt) = prove(root);
    assert_eq!(code, 3, "{receipt}");
    assert!(receipt["formal"]["notProvedReasons"]
        .to_string()
        .contains(&format!("{test}:1 [formal-spec-model-only]")));
}

#[test]
fn node_script_arguments_cannot_supply_test_runner_flags() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    fixture(
        root,
        "node tests/checkout.formal.test.mjs --test",
        PY_TEST_SOURCE,
    );
    // Ordinary script mode can print TAP. A flag after the script name is only
    // an argument to the script and cannot put Node into test-runner mode.
    put(
        root,
        JS_TEST,
        "import '../src/checkout.mjs';\nconsole.log('TAP version 13\\nok 1 - total\\n1..1');\n",
    );
    commit(root, "Set script mode fixture");
    put(
        root,
        "tests/test_checkout_notes.py",
        "# Checkout test notes.\n",
    );
    commit(root, "Add checkout test notes");
    let (code, receipt) = prove(root);
    assert_eq!(code, 3, "{receipt}");
    assert!(receipt["formal"]["notProvedReasons"]
        .to_string()
        .contains("verify.formal_command"));
}

#[test]
fn passing_unittest_operand_does_not_credit_an_import_only_file() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let empty = "tests/test_formal_empty.py";
    fixture(
        root,
        &format!("{PY_COMMAND} {empty} && {JS_COMMAND}"),
        PY_TEST_SOURCE,
    );
    put(root, empty, "from billing import total\n");
    commit(root, "Add import-only test file");
    put(root, JS_TEST, &format!("{JS_TEST_SOURCE}\n"));
    commit(root, "Update checkout test");
    let (code, receipt) = prove(root);
    assert_eq!(code, 1, "{receipt}");
    assert!(
        receipt["formal"]["errors"]
            .to_string()
            .contains(&format!("{empty}:1 [formal-zero-tests]")),
        "{receipt}"
    );
}

#[test]
fn node_file_wrapper_does_not_count_as_a_test() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    fixture(
        root,
        &format!("{PY_COMMAND} && {JS_COMMAND}"),
        PY_TEST_SOURCE,
    );
    put(root, JS_TEST, "import '../src/checkout.mjs';\n");
    commit(root, "Set import-only checkout fixture");
    put(
        root,
        "tests/test_checkout_notes.py",
        "# Checkout test notes.\n",
    );
    commit(root, "Add checkout test notes");
    let (code, receipt) = prove(root);
    assert_eq!(code, 1, "{receipt}");
    assert!(
        receipt["formal"]["errors"]
            .to_string()
            .contains(&format!("{JS_TEST}:1 [formal-zero-tests]")),
        "{receipt}"
    );
}

#[test]
fn node_spec_reporter_parses_counts_and_rejects_empty_file_wrapper() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let spec_cmd = "node --test --test-reporter=spec 'tests/checkout.formal.test.mjs'";
    fixture(root, &format!("{PY_COMMAND} && {spec_cmd}"), PY_TEST_SOURCE);
    put(
        root,
        "src/billing.py",
        "def total(a, b):\n    return b + a\n",
    );
    commit(root, "Update billing");
    let (code, receipt) = prove(root);
    assert_eq!(code, 0, "{receipt}");
    assert_compound_bound(&receipt);

    // An import-only Node file under spec reporter must still fail with [formal-zero-tests].
    put(root, JS_TEST, "import '../src/checkout.mjs';\n");
    commit(root, "Make checkout test import-only");
    let (code, receipt) = prove(root);
    assert_eq!(code, 1, "{receipt}");
    assert!(
        receipt["formal"]["errors"]
            .to_string()
            .contains(&format!("{JS_TEST}:1 [formal-zero-tests]")),
        "{receipt}"
    );

    // A skipped Node test under spec reporter must fail with [formal-skipped-tests].
    put(
        root,
        JS_TEST,
        "import test from 'node:test';\nimport '../src/checkout.mjs';\ntest('skip', { skip: true }, () => {});\n",
    );
    commit(root, "Skip checkout test");
    let (code, receipt) = prove(root);
    assert_eq!(code, 1, "{receipt}");
    assert!(
        receipt["formal"]["errors"]
            .to_string()
            .contains("[formal-skipped-tests]"),
        "{receipt}"
    );

    // A failing Node test under spec reporter must parse failed=1 even when diagnostics follow the summary.
    put(root, JS_TEST, &JS_TEST_SOURCE.replace(", 7)", ", 8)"));
    commit(root, "Fail checkout test");
    let (code, receipt) = prove(root);
    assert_eq!(code, 1, "{receipt}");
    assert_eq!(
        receipt["formal"]["files"][1]["failed"],
        json!(1),
        "{receipt}"
    );
    assert!(
        receipt["formal"]["errors"]
            .to_string()
            .contains("[formal-test-failed]"),
        "{receipt}"
    );
}

#[test]
fn node_command_without_reporter_injects_tap_for_single_and_isolated_files() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let second_js = "tests/checkout_extra.formal.test.mjs";
    fixture(
        root,
        &format!("node --test '{JS_TEST}' '{second_js}'"),
        PY_TEST_SOURCE,
    );
    put(root, second_js, JS_TEST_SOURCE);
    commit(root, "Add second js formal test");
    put(
        root,
        "src/checkout.mjs",
        "export const total = (a, b) => b + a;\n",
    );
    commit(root, "Update checkout");
    let (code, receipt) = prove(root);
    assert_eq!(code, 0, "{receipt}");
    let files = receipt["formal"]["files"].as_array().unwrap();
    assert_eq!(files.len(), 2, "{receipt}");
    for file in files {
        assert!(
            file["command"]
                .as_str()
                .unwrap_or("")
                .contains("--test-reporter=tap"),
            "expected injected --test-reporter=tap in command: {file}"
        );
        assert_eq!(file["passed"], json!(1), "{file}");
    }
}

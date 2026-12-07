//! Native integration & formal verification tests for `pdd-prove`:
//! Feature Map verification, isolated worktree bug-contrast proof,
//! code-bound formal verification (rejecting commented/disconnected spec models),
//! and polyglot test runner output parsers.

use pdd_prove::{
    discover_formal_scope, inspect_formal_file_binding, parse_cargo_report, parse_go_json_report,
    parse_junit_xml, parse_pytest_verbose_report, parse_tap_report, run_formal_verification,
    run_prove, FormalVerificationRequest, ProveRequest, EXIT_FAILED, EXIT_NOT_PROVED, EXIT_PROVED,
    OUTCOME_FAILED, OUTCOME_NOT_PROVED, OUTCOME_PROVED,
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

fn write_repo_files(root: &Path, files: &[(&str, &str)]) -> Vec<String> {
    for (rel, body) in files {
        let path = root.join(rel);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, body).unwrap();
    }
    files.iter().map(|(rel, _)| (*rel).to_string()).collect()
}

#[test]
fn formal_subprocess_binding_reads_only_the_command_passed_to_the_call() {
    let tmp = tempdir().unwrap();
    let all_files = write_repo_files(
        tmp.path(),
        &[
            ("src/calc/core.py", "def add(a, b):\n    return a + b\n"),
            (
                "tests/test_formal_echo.py",
                "import subprocess\n\nUNUSED = \"src/calc/core.py\"\n\ndef test_echo():\n    subprocess.run(['echo', 'ok'], check=True)\n    assert True, \"see src/calc/core.py\"\n",
            ),
            (
                "tests/test_formal_cli.py",
                "import subprocess\nimport sys\n\nCMD = [\n    sys.executable,\n    \"src/calc/core.py\",\n]\n\ndef test_cli():\n    subprocess.run(CMD, check=True)\n",
            ),
            (
                "tests/core_formal_test.rs",
                "use std::process::Command;\n#[test]\nfn runs() {\n    let ok = Command::new(\"python3\").arg(\"src/calc/core.py\").status().unwrap();\n    assert!(ok.success());\n}\n",
            ),
        ],
    );

    let echo = inspect_formal_file_binding(
        tmp.path(),
        "tests/test_formal_echo.py",
        &[],
        Some(&all_files),
    );
    assert!(!echo.code_bound, "{echo:?}");
    assert!(echo.imported_production_modules.is_empty());

    for file in ["tests/test_formal_cli.py", "tests/core_formal_test.rs"] {
        let bound = inspect_formal_file_binding(tmp.path(), file, &[], Some(&all_files));
        assert_eq!(
            bound.imported_production_modules,
            ["src/calc/core.py"],
            "{file}: {bound:?}"
        );
    }
}

#[test]
fn formal_targets_config_never_binds_or_links_a_spec_only_test() {
    let tmp = tempdir().unwrap();
    let all_files = write_repo_files(
        tmp.path(),
        &[
            (
                "pdd.json",
                r#"{ "verify": { "formal_targets": ["src/ledger.mjs"] }, "formal": { "target_files": ["src/ledger.mjs"] } }"#,
            ),
            (
                "src/ledger.mjs",
                "export const credit = (bal, amt) => bal + amt;\n",
            ),
            (
                "test/model.formal.test.mjs",
                "import test from 'node:test';\ntest('spec model', () => {});\n",
            ),
        ],
    );

    let binding = inspect_formal_file_binding(
        tmp.path(),
        "test/model.formal.test.mjs",
        &["src/ledger.mjs".to_string()],
        Some(&all_files),
    );
    assert!(!binding.code_bound, "{binding:?}");
    assert!(!binding.satisfies_code_verification);
    assert!(binding.imported_production_modules.is_empty());

    let scope = discover_formal_scope(
        tmp.path(),
        &["src/ledger.mjs".to_string()],
        Some(&all_files),
        None,
    );
    assert!(scope.linked_formal_files.is_empty(), "{scope:?}");
}

#[test]
fn rust_formal_imports_resolve_across_cargo_workspace_members() {
    let tmp = tempdir().unwrap();
    let all_files = write_repo_files(
        tmp.path(),
        &[
            (
                "Cargo.toml",
                "[workspace]\nmembers = [\"crates/*\"]\nexclude = [\"crates/skipped\"]\n",
            ),
            // `[lib].path` moves the library root out of `src/lib.rs`.
            (
                "crates/ledger-core/Cargo.toml",
                "[package]\nname = \"ledger-core\"\n\n[lib]\npath = \"lib/core.rs\"\n",
            ),
            ("crates/ledger-core/lib/core.rs", "pub mod math;\n"),
            (
                "crates/ledger-core/lib/math.rs",
                "pub fn add(a: u8, b: u8) -> u8 { a + b }\n",
            ),
            (
                "crates/ledger-app/Cargo.toml",
                "[package]\nname = \"ledger-app\"\n\n[dependencies]\nledger-core = { path = \"../ledger-core\" }\n",
            ),
            ("crates/ledger-app/src/lib.rs", "pub mod post;\n"),
            ("crates/ledger-app/src/post.rs", "pub fn post() {}\n"),
            (
                "crates/skipped/Cargo.toml",
                "[package]\nname = \"skipped\"\n",
            ),
            ("crates/skipped/src/lib.rs", "pub fn x() {}\n"),
            (
                "crates/ledger-app/tests/common/mod.rs",
                "pub fn setup() {}\n",
            ),
            // An integration test imports its own package by crate name.
            (
                "crates/ledger-app/tests/post_formal.rs",
                "mod common;\nuse ledger_app::post;\nuse ledger_core::math::add;\n\n#[test]\nfn adds() {\n    common::setup();\n    assert_eq!(add(1, 2), 3);\n    post::post();\n}\n",
            ),
            // In an integration test `crate::` is the test crate itself, and `skipped` is a
            // local module here (the excluded crate is not a workspace member).
            (
                "crates/ledger-app/tests/spec_formal.rs",
                "mod post {\n    pub fn post() {}\n}\nmod skipped {\n    pub fn x() {}\n}\nuse crate::post;\nuse skipped::x;\n\n#[test]\nfn spec() {\n    post::post();\n    x();\n}\n",
            ),
        ],
    );

    let binding = inspect_formal_file_binding(
        tmp.path(),
        "crates/ledger-app/tests/post_formal.rs",
        &[],
        Some(&all_files),
    );
    assert_eq!(
        binding.imported_production_modules,
        [
            "crates/ledger-app/src/post.rs",
            "crates/ledger-core/lib/math.rs"
        ],
        "{binding:?}"
    );
    assert!(binding.code_bound);

    let spec = inspect_formal_file_binding(
        tmp.path(),
        "crates/ledger-app/tests/spec_formal.rs",
        &[],
        Some(&all_files),
    );
    assert!(spec.imported_production_modules.is_empty(), "{spec:?}");
    assert!(!spec.code_bound, "{spec:?}");
}

#[test]
fn rust_crate_names_resolve_only_to_dependencies_and_declared_modules() {
    let tmp = tempdir().unwrap();
    let all_files = write_repo_files(
        tmp.path(),
        &[
            ("Cargo.toml", "[workspace]\nmembers = [\"crates/*\"]\n\n[workspace.dependencies]\nengine = { path = \"crates/rules\", package = \"rules\" }\n"),
            ("crates/rules/Cargo.toml", "[package]\nname = \"rules\"\n\n[lib]\npath = \"lib/core.rs\"\n"),
            ("crates/rules/lib/core.rs", "pub mod check;\npub fn root() {}\n"),
            ("crates/rules/lib/check.rs", "pub fn check() {}\n"),
            // A sibling file that `lib/core.rs` never declares as a module.
            ("crates/rules/lib/stray.rs", "pub fn stray() {}\n"),
            ("crates/app/Cargo.toml", "[package]\nname = \"app\"\n"),
            ("crates/app/src/lib.rs", "pub fn app() {}\n"),
            // `rules` is a workspace package, but `app` does not depend on it.
            ("crates/app/tests/undeclared_formal.rs", "use rules::check::check;\n\n#[test]\nfn t() { check(); }\n"),
            // A local `mod rules` shadows the crate of the same name.
            ("crates/app/tests/local_formal.rs", "mod rules {\n    pub fn check() {}\n}\nuse rules::check;\n\n#[test]\nfn t() { check(); }\n"),
            ("crates/user/Cargo.toml", "[package]\nname = \"user\"\n\n[dev-dependencies]\nrules = { path = \"../rules\" }\n"),
            ("crates/user/src/lib.rs", "pub fn user() {}\n"),
            ("crates/user/tests/rules_formal.rs", "use rules::check::check;\n\n#[test]\nfn t() { check(); }\n"),
            ("crates/user/tests/stray_formal.rs", "use rules::stray::stray;\n\n#[test]\nfn t() { stray(); }\n"),
            ("crates/user/tests/local_formal.rs", "mod rules;\nuse rules::check;\n\n#[test]\nfn t() { check(); }\n"),
            ("crates/user/tests/rules.rs", "pub fn check() {}\n"),
            // A renamed workspace dependency is named by its key in code.
            ("crates/renamed/Cargo.toml", "[package]\nname = \"renamed\"\n\n[dev-dependencies]\nengine = { workspace = true }\n"),
            ("crates/renamed/src/lib.rs", "pub fn renamed() {}\n"),
            ("crates/renamed/tests/engine_formal.rs", "use engine::check::check;\nuse rules::check as other;\n\n#[test]\nfn t() { check(); }\n"),
        ],
    );
    let modules = |file: &str| {
        inspect_formal_file_binding(tmp.path(), file, &[], Some(&all_files))
            .imported_production_modules
    };
    assert!(modules("crates/app/tests/undeclared_formal.rs").is_empty());
    assert!(modules("crates/app/tests/local_formal.rs").is_empty());
    assert!(modules("crates/user/tests/local_formal.rs").is_empty());
    assert_eq!(
        modules("crates/user/tests/rules_formal.rs"),
        ["crates/rules/lib/check.rs"]
    );
    // An undeclared sibling of a custom `[lib].path` root is not a module of the crate.
    assert_eq!(
        modules("crates/user/tests/stray_formal.rs"),
        ["crates/rules/lib/core.rs"]
    );
    assert_eq!(
        modules("crates/renamed/tests/engine_formal.rs"),
        ["crates/rules/lib/check.rs"]
    );
}

#[test]
fn prove_fails_on_retired_formal_target_keys_in_pdd_json() {
    let tmp = tempdir().unwrap();
    init_git_repo(tmp.path());
    fs::create_dir_all(tmp.path().join("src")).unwrap();
    fs::create_dir_all(tmp.path().join("test")).unwrap();
    fs::write(
        tmp.path().join("pdd.json"),
        r#"{
  "verify": {
    "test": "sh test/run.sh",
    "formal_targets": ["src/calc.sh"],
    "paths": [{ "id": "calc", "when": ["src/**"], "run": "sh test/run.sh" }]
  },
  "formal": { "target_files": ["src/calc.sh"] }
}
"#,
    )
    .unwrap();
    fs::write(tmp.path().join("src/calc.sh"), "echo 4\n").unwrap();
    fs::write(tmp.path().join("test/run.sh"), "sh src/calc.sh\n").unwrap();
    commit_all(tmp.path(), "base");
    assert!(Command::new("git")
        .args(["checkout", "-q", "-b", "feat"])
        .current_dir(tmp.path())
        .status()
        .unwrap()
        .success());
    fs::write(tmp.path().join("src/calc.sh"), "echo 4 # v2\n").unwrap();
    commit_all(tmp.path(), "change");

    let env: BTreeMap<String, String> = std::env::vars().collect();
    let out = run_prove(&ProveRequest {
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
    assert_eq!(out.outcome, OUTCOME_FAILED, "{:?}", out.receipt);
    assert_eq!(out.exit_code, EXIT_FAILED);
    let errors = out.receipt.as_ref().unwrap()["configErrors"].to_string();
    for key in ["verify.formal_targets", "formal.target_files"] {
        assert!(errors.contains(key), "{key}: {errors}");
    }
}

#[test]
fn prove_passes_when_branch_removes_retired_formal_target_keys_from_base() {
    let tmp = tempdir().unwrap();
    init_git_repo(tmp.path());
    fs::create_dir_all(tmp.path().join("src")).unwrap();
    fs::create_dir_all(tmp.path().join("test")).unwrap();
    let config = |retired: &str| {
        format!(
            r#"{{
  "verify": {{
    "test": "sh test/run.sh",{retired}
    "paths": [{{ "id": "calc", "when": ["src/**"], "run": "sh test/run.sh" }}]
  }}
}}
"#
        )
    };
    fs::write(
        tmp.path().join("pdd.json"),
        config("\n    \"formal_targets\": [\"src/calc.sh\"],"),
    )
    .unwrap();
    fs::write(tmp.path().join("src/calc.sh"), "echo 4\n").unwrap();
    fs::write(tmp.path().join("test/run.sh"), "sh src/calc.sh\n").unwrap();
    commit_all(tmp.path(), "base");
    assert!(Command::new("git")
        .args(["checkout", "-q", "-b", "feat"])
        .current_dir(tmp.path())
        .status()
        .unwrap()
        .success());
    // The branch applies the fix: it removes the retired key from the base config.
    fs::write(tmp.path().join("pdd.json"), config("")).unwrap();
    fs::write(tmp.path().join("src/calc.sh"), "echo 4 # v2\n").unwrap();
    commit_all(tmp.path(), "remove retired key");

    let env: BTreeMap<String, String> = std::env::vars().collect();
    let out = run_prove(&ProveRequest {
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
    let receipt = out.receipt.as_ref().unwrap();
    assert!(receipt.get("configErrors").is_none(), "{receipt:#}");
    assert_ne!(out.outcome, OUTCOME_FAILED, "{receipt:#}");
    assert_eq!(out.outcome, OUTCOME_PROVED, "{receipt:#}");
}

#[test]
fn rust_workspace_crates_bind_only_through_path_dependencies_and_same_line_mods() {
    let tmp = tempdir().unwrap();
    let all_files = write_repo_files(
        tmp.path(),
        &[
            ("Cargo.toml", "[workspace]\nmembers = [\"crates/*\"]\n\n[workspace.dependencies]\nrules = { path = \"crates/rules\" }\n"),
            ("crates/rules/Cargo.toml", "[package]\nname = \"rules\"\n"),
            // `mod check;` is declared after another item on the same line.
            ("crates/rules/src/lib.rs", "pub fn root() {} pub mod check;\n"),
            ("crates/rules/src/check.rs", "pub fn check() {}\n"),
            // A registry or git dependency of the same name is not the workspace package.
            ("crates/registry/Cargo.toml", "[package]\nname = \"registry\"\n\n[dev-dependencies]\nrules = \"1.0\"\n"),
            ("crates/registry/src/lib.rs", "pub fn r() {}\n"),
            ("crates/registry/tests/rules_formal.rs", "use rules::check::check;\n\n#[test]\nfn t() { check(); }\n"),
            ("crates/git/Cargo.toml", "[package]\nname = \"git\"\n\n[dev-dependencies]\nrules = { git = \"https://example.invalid/rules\", version = \"1\" }\n"),
            ("crates/git/src/lib.rs", "pub fn g() {}\n"),
            ("crates/git/tests/rules_formal.rs", "use rules::check::check;\n\n#[test]\nfn t() { check(); }\n"),
            // Path and workspace-path dependencies do name the workspace package.
            ("crates/user/Cargo.toml", "[package]\nname = \"user\"\n\n[dev-dependencies]\nrules = { path = \"../rules\" }\n"),
            ("crates/user/src/lib.rs", "pub fn u() {}\n"),
            ("crates/user/tests/rules_formal.rs", "use rules::check::check;\n\n#[test]\nfn t() { check(); }\n"),
            // A local `mod rules;` after an attribute on the same line shadows the crate.
            ("crates/user/tests/local_formal.rs", "#[path = \"rules.rs\"] mod rules;\nuse rules::check;\n\n#[test]\nfn t() { check(); }\n"),
            ("crates/user/tests/rules.rs", "pub fn check() {}\n"),
            ("crates/inherit/Cargo.toml", "[package]\nname = \"inherit\"\n\n[dev-dependencies]\nrules = { workspace = true }\n"),
            ("crates/inherit/src/lib.rs", "pub fn i() {}\n"),
            ("crates/inherit/tests/rules_formal.rs", "use rules::check::check;\n\n#[test]\nfn t() { check(); }\n"),
        ],
    );
    let modules = |file: &str| {
        inspect_formal_file_binding(tmp.path(), file, &[], Some(&all_files))
            .imported_production_modules
    };
    assert!(modules("crates/registry/tests/rules_formal.rs").is_empty());
    assert!(modules("crates/git/tests/rules_formal.rs").is_empty());
    assert!(modules("crates/user/tests/local_formal.rs").is_empty());
    for file in [
        "crates/user/tests/rules_formal.rs",
        "crates/inherit/tests/rules_formal.rs",
    ] {
        assert_eq!(modules(file), ["crates/rules/src/check.rs"], "{file}");
    }
}

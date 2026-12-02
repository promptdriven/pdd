use pdd_core::discovery::discover_project;
use pdd_core::discovery::project_files::inspect_project_files;
use pdd_core::ownership::is_test_owned_path;
use pdd_core::scenario::compile_scenario;
use pdd_core::verify_paths::{
    classify_verify_path_tier, format_proof_tiers_line, match_verify_paths_with_context,
    parse_verify_config, summarize_proof_tiers, MatchVerifyPathsContext, ProofTierPathInput,
    ProofTierTestInput,
};
use pdd_infra::test_paths::{
    detect_pytest_config_edits, is_configured_test_path, is_non_production_pyproject_edit,
    read_pytest_testpaths,
};
use serde_json::json;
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
fn lazy_discovery_and_p2_1_fixture_exclusion_match_0154() {
    let dir = tempfile::tempdir().expect("tempdir");
    let root = dir.path();
    git(root, &["init", "-q"]);
    fs::create_dir_all(root.join("prompts")).unwrap();
    fs::create_dir_all(root.join("examples/demo/prompts")).unwrap();
    fs::create_dir_all(root.join("user_stories")).unwrap();
    fs::create_dir_all(root.join("tests")).unwrap();
    fs::create_dir_all(root.join("test/fixtures/nested/prompts")).unwrap();
    fs::create_dir_all(root.join("test/fixtures/nested/user_stories")).unwrap();
    fs::create_dir_all(root.join("test/fixtures/nested/tests")).unwrap();

    fs::write(
        root.join("prompts/app.prompt.md"),
        "# App\n\nAdds two numbers.\n",
    )
    .unwrap();
    fs::write(
        root.join("examples/demo/prompts/ex.prompt.md"),
        "# Example\n\nExample prompt should be discovered.\n",
    )
    .unwrap();
    fs::write(
        root.join("user_stories/add.md"),
        "# Add\n\n## Acceptance Criteria\n1. Adds numbers.\n",
    )
    .unwrap();
    fs::write(
        root.join("tests/add.json"),
        serde_json::to_string_pretty(&json!({
            "entry_path": "prompts/app.prompt.md",
            "steps": [{
                "id": "s1",
                "op": "add",
                "input": {"a": 1, "b": 2},
                "checks": {"1": [["result", "/sum", "==", 3]]}
            }]
        }))
        .unwrap(),
    )
    .unwrap();
    // Nested fixture project with BOTH user_stories/ and tests/ must be skipped
    fs::write(
        root.join("test/fixtures/nested/prompts/fix.prompt.md"),
        "# Fixture\n",
    )
    .unwrap();
    fs::write(
        root.join("test/fixtures/nested/user_stories/f.md"),
        "# F\n\n## Acceptance Criteria\n1. Ok.\n",
    )
    .unwrap();
    fs::write(
        root.join("test/fixtures/nested/tests/f.json"),
        r#"{"entry_path":"test/fixtures/nested/prompts/fix.prompt.md","steps":[]}"#,
    )
    .unwrap();

    git(root, &["add", "."]);
    git(root, &["commit", "-q", "-m", "init"]);

    let discovered = discover_project(root, true).expect("discover");
    // examples/ is included (P2-1), test/fixtures/nested/ is excluded
    let prompt_files: Vec<&String> = discovered
        .discovery_visible()
        .iter()
        .filter(|p| p.ends_with(".prompt.md"))
        .collect();
    assert_eq!(prompt_files.len(), 2);
    assert!(prompt_files
        .iter()
        .any(|p| p.as_str() == "examples/demo/prompts/ex.prompt.md"));
    assert!(!prompt_files
        .iter()
        .any(|p| p.starts_with("test/fixtures/nested/")));
    assert!(discovered
        .warnings()
        .iter()
        .any(|w| w.contains("skipped nested fixture project test/fixtures/nested")));

    // Streaming inspection extracts entry_paths without eagerly retaining compiled DOMs
    let test_ref = &discovered.tests()[0];
    let streamed = discovered.inspect_test_streaming(test_ref);
    assert_eq!(
        streamed.entry_paths(),
        &["prompts/app.prompt.md".to_string()]
    );
    assert!(streamed.refusals().is_empty());

    // Project files report uses streaming inspection cleanly
    let report = inspect_project_files(root).expect("files");
    assert_eq!(report.prompts().len(), 2);
    assert_eq!(report.tests().len(), 1);
    let report_json = serde_json::to_value(&report).expect("json");
    assert_eq!(
        report_json["tests"][0]["prompts"],
        json!(["prompts/app.prompt.md"])
    );

    // Lazy doc() compiles on demand when needed
    let compiled_doc = test_ref.doc().expect("compiled doc");
    assert_eq!(
        compiled_doc
            .pointer("/steps/0/checks/0/op")
            .and_then(|v| v.as_str()),
        Some("equals")
    );
}

#[test]
fn short_json_compiler_supports_symbol_aliases_and_rejects_eq_ne() {
    let short_doc = json!({
        "entry_path": "prompts/calc.prompt.md",
        "steps": [{
            "id": "s1",
            "op": "compute",
            "input": {"x": 2},
            "checks": {
                "1": [
                    ["result", "/ok", "=", true],
                    ["result", "/ok2", "==", true],
                    ["result", "/code", "!=", "ERR"]
                ]
            }
        }]
    });
    let compiled = compile_scenario(
        &short_doc,
        "tests/calc.json",
        Some("user_stories/calc.md"),
        Some("# Calc\n\n## Acceptance Criteria\n1. Computes.\n"),
    );
    assert!(compiled.refusal().is_none(), "{:?}", compiled.refusal());
    let checks = compiled
        .doc()
        .pointer("/steps/0/checks")
        .and_then(|v| v.as_array())
        .expect("checks");
    assert_eq!(checks[0]["op"].as_str(), Some("equals"));
    assert_eq!(checks[1]["op"].as_str(), Some("equals"));
    assert_eq!(checks[2]["op"].as_str(), Some("not_equals"));

    for rejected_op in ["eq", "ne"] {
        let bad_doc = json!({
            "entry_path": "prompts/calc.prompt.md",
            "steps": [{
                "id": "s1",
                "op": "compute",
                "input": {"x": 2},
                "checks": {
                    "1": [["result", "/ok", rejected_op, true]]
                }
            }]
        });
        let refused = compile_scenario(
            &bad_doc,
            "tests/calc.json",
            Some("user_stories/calc.md"),
            Some("# Calc\n\n## Acceptance Criteria\n1. Computes.\n"),
        );
        let refusal = refused
            .refusal()
            .unwrap_or_else(|| panic!("expected {rejected_op:?} to be rejected"));
        assert_eq!(refusal.code(), "invalid-check");
    }
}

#[test]
fn c1_rust_src_production_modules_exempt_and_tests_py_supported() {
    // Production Rust modules under src/ must NOT be flagged as test files (C1)
    assert!(!is_test_owned_path("src/compiled_test.rs"));
    assert!(!is_test_owned_path(
        "crates/pdd-runtime/src/compiled_test.rs"
    ));
    assert!(!is_test_owned_path(
        "crates/pdd-validator/src/gates/test_env.rs"
    ));
    assert!(!is_test_owned_path(
        "crates/pdd-validator/src/probes/test_probes.rs"
    ));

    // Actual test files MUST still be recognized
    assert!(is_test_owned_path("tests/compiled_test.rs"));
    assert!(is_test_owned_path("crates/pdd-core/tests/unit.rs"));
    assert!(is_test_owned_path("src/tests/helper.rs"));
    assert!(is_test_owned_path("src/foo.test.rs"));
    assert!(is_test_owned_path("src/foo_test.go"));
    assert!(is_test_owned_path("src/test_foo.py"));
    assert!(is_test_owned_path("tests_py/test_login.py"));
    assert!(is_test_owned_path("tests-e2e/smoke.mjs"));
}

#[test]
fn pytest_testpaths_and_pyproject_exemption_work_for_verify_paths() {
    let dir = tempfile::tempdir().expect("tempdir");
    let root = dir.path();
    git(root, &["init", "-q"]);
    let base_pyproject =
        "[project]\nname = \"demo\"\n\n[tool.pytest.ini_options]\ntestpaths = [\"custom_suite\"]\n";
    fs::write(root.join("pyproject.toml"), base_pyproject).unwrap();
    fs::create_dir_all(root.join("custom_suite")).unwrap();
    fs::write(
        root.join("custom_suite/smoke.py"),
        "def test_ok(): assert True\n",
    )
    .unwrap();
    git(root, &["add", "."]);
    git(root, &["commit", "-q", "-m", "base"]);

    let testpaths = read_pytest_testpaths(root, None);
    assert_eq!(testpaths, vec!["custom_suite".to_string()]);
    assert!(is_configured_test_path("custom_suite/smoke.py", &testpaths));
    assert!(!is_configured_test_path("src/app.py", &testpaths));

    // Only pytest/ruff sections edited -> exempt from production surfaces
    let ruff_only = format!("{base_pyproject}\n[tool.ruff]\nline-length = 100\n");
    assert!(is_non_production_pyproject_edit(
        Some(base_pyproject),
        Some(&ruff_only)
    ));
    // Production dependency edited -> NOT exempt
    let prod_edit = base_pyproject.replace("name = \"demo\"", "name = \"demo2\"");
    assert!(!is_non_production_pyproject_edit(
        Some(base_pyproject),
        Some(&prod_edit)
    ));

    // Verify match_verify_paths_with_context excludes configured testpaths & non-prod pyproject edits
    fs::write(root.join("pyproject.toml"), &ruff_only).unwrap();
    let cfg = parse_verify_config(
        Some(&json!({
            "test": "pytest",
            "paths": [
                {"id": "api", "name": "API", "when": ["src/**"], "run": "pytest"}
            ]
        })),
        "pdd.json",
    );
    let touched = vec![
        "custom_suite/smoke.py".to_string(),
        "pyproject.toml".to_string(),
    ];
    let matched = match_verify_paths_with_context(
        &cfg,
        &touched,
        &MatchVerifyPathsContext {
            root: Some(root),
            base_sha: Some("HEAD"),
            base_root: None,
            testpaths: None,
        },
    );
    assert!(matched.changed_surfaces().is_empty());
    assert!(matched.unmapped_surfaces().is_empty());

    // Editing [tool.pytest.ini_options] is detected as a pytest config edit
    let edited_pytest = base_pyproject.replace("custom_suite", "other_suite");
    fs::write(root.join("pyproject.toml"), &edited_pytest).unwrap();
    let changed_cfg = detect_pytest_config_edits(root, "HEAD", &["pyproject.toml".to_string()]);
    assert_eq!(
        changed_cfg,
        vec!["pyproject.toml:[tool.pytest]".to_string()]
    );
}

#[test]
fn verify_path_tiers_and_honest_proof_tier_summary() {
    let cfg = parse_verify_config(
        Some(&json!({
            "paths": [
                {"id": "unit", "name": "Unit", "tier": "simulated", "when": ["src/**"], "run": "true"},
                {"id": "host", "name": "Host", "tier": "real-host", "when": ["src/**"], "run": "true"},
                {"id": "adv", "name": "Break-it", "tier": "adversarial", "when": ["src/**"], "run": "true"},
                {"id": "bad", "name": "Bad", "tier": "bogus", "when": ["src/**"], "run": "true"}
            ]
        })),
        "pdd.json",
    );
    assert_eq!(cfg.paths().len(), 3);
    assert_eq!(cfg.paths()[0].tier(), Some("simulated"));
    assert_eq!(cfg.paths()[1].tier(), Some("real-host"));
    assert_eq!(cfg.paths()[2].tier(), Some("adversarial"));
    assert_eq!(cfg.errors().len(), 1);
    assert!(cfg.errors()[0].contains("verify.paths[\"bad\"].tier"));

    assert_eq!(
        classify_verify_path_tier(None, Some("break-it")),
        "adversarial"
    );
    assert_eq!(classify_verify_path_tier(None, Some("unit")), "simulated");
    assert_eq!(
        classify_verify_path_tier(None, Some("integration")),
        "real-host"
    );

    let test_in = ProofTierTestInput {
        command: "cargo test",
        ok: true,
        timed_out: false,
    };
    let path_in = vec![ProofTierPathInput {
        id: "host",
        tier: Some("real-host"),
        scope: None,
        status: "proved",
    }];
    let summary = summarize_proof_tiers(Some(&test_in), &path_in);
    assert_eq!(summary.simulated().status(), "Proved");
    assert_eq!(summary.real_host().status(), "Proved");
    assert_eq!(summary.adversarial().status(), "Not proved");
    assert_eq!(
        format_proof_tiers_line(&summary),
        "Proof tiers: simulated=Proved, real-host run=Proved, adversarial run=Not proved"
    );
}

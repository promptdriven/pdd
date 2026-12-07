//! Rust ports of test/test-paths-3631.test.mjs (pdd-infra rows) and the path classifier part of
//! test/polyglot-orphan-test-json.test.mjs.

use pdd_infra::test_paths::{
    is_candidate_scenario_json_path, is_colocated_test_path, is_non_production_pyproject_edit,
    is_test_helper_specifier, is_test_owned_path_match, is_test_target_file, read_pytest_testpaths,
};
use std::collections::{BTreeSet, HashSet};
use std::fs;
use std::path::Path;
use std::process::Command;

fn git(root: &Path, args: &[&str]) -> String {
    let out = Command::new("git")
        .args(args)
        .current_dir(root)
        .env("GIT_AUTHOR_NAME", "t")
        .env("GIT_AUTHOR_EMAIL", "t@example.com")
        .env("GIT_COMMITTER_NAME", "t")
        .env("GIT_COMMITTER_EMAIL", "t@example.com")
        .output()
        .expect("git");
    assert!(
        out.status.success(),
        "git {args:?}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

#[test]
fn tests_py_paths_and_test_helper_private_imports_are_test_code() {
    assert!(is_colocated_test_path("tests_py/pdd_harness.py"));
    assert!(is_test_owned_path_match("tests_py/pdd_harness.py"));
    assert!(is_test_target_file("tests_py/test_wave1.py"));

    let files: HashSet<String> = ["tests_py/common.py", "tests_py/test_a.py"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    let only_test_b: HashSet<String> = ["tests/test_b.py".to_string()].into_iter().collect();
    for (spec, from, repo_files, want) in [
        ("tests_py.pdd_harness", "tests_py/test_a.py", None, true),
        (".pdd_harness", "tests_py/test_a.py", None, true),
        (".common", "tests_py/test_a.py", Some(&files), true),
        (
            "equity_ledger.trust.service",
            "tests_py/test_a.py",
            None,
            false,
        ),
        ("equity_ledger.helpers", "tests_py/test_a.py", None, false),
        (
            "equity_ledger.auth_harness",
            "tests_py/test_a.py",
            None,
            false,
        ),
        ("equity_ledger.conftest", "tests_py/test_a.py", None, false),
        ("equity_ledger.fixtures", "tests_py/test_a.py", None, false),
        (
            "...equity_ledger.trust",
            "tests_py/sub/test_a.py",
            None,
            false,
        ),
        (".service", "tests/test_b.py", Some(&only_test_b), false),
    ] {
        assert_eq!(
            is_test_helper_specifier(spec, from, &[], repo_files),
            want,
            "{spec} from {from}"
        );
    }
}

#[test]
fn pyproject_edits_are_exempt_only_for_dev_only_sections() {
    let base = "[project]\nname = \"demo\"\nversion = \"0.1.0\"\ndependencies = [\"fastapi>=0.115\"]\n\n[project.optional-dependencies]\ndev = [\"pytest>=8.0\"]\n\n[project.scripts]\nequity = \"equity_ledger.cli.terminal:cli_entrypoint\"\n\n[tool.release]\ndate = 2026-01-01\nbig_id = 9007199254740993\n\n[tool.pytest.ini_options]\ntestpaths = [\"tests_py\"]\n";
    for (label, head, exempt) in [
        (
            "ruff",
            format!("{base}\n[tool.ruff]\nline-length = 100\n"),
            true,
        ),
        (
            "dev deps",
            base.replace("\"pytest>=8.0\"", "\"pytest>=8.0\", \"httpx>=0.27\""),
            true,
        ),
        (
            "pytest addopts",
            format!("{base}addopts = [\"-k\", \"test_smoke\"]\n"),
            false,
        ),
        (
            "project.scripts",
            base.replace("cli_entrypoint", "other_entrypoint"),
            false,
        ),
        (
            "project dependency",
            base.replace("fastapi>=0.115", "fastapi>=0.116"),
            false,
        ),
        ("TOML date", base.replace("2026-01-01", "2099-12-31"), false),
    ] {
        assert_eq!(
            is_non_production_pyproject_edit(Some(base), Some(&head)),
            exempt,
            "{label}"
        );
    }
}

#[test]
fn pytest_testpaths_read_multiline_ini_and_trusted_base_ref_but_skip_other_sections() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(
        root.join("pyproject.toml"),
        "[project]\nname = \"demo\"\n\n[tool.pytest.ini_options]\ntestpaths = [\"tests_py\", \"py_suite\"]\n",
    )
    .unwrap();
    fs::write(
        root.join("pytest.ini"),
        "[pytest]\ntestpaths =\n    custom_a\n    custom_b\n",
    )
    .unwrap();
    fs::write(
        root.join("setup.cfg"),
        "[other_section]\ntestpaths = equity_ledger\n",
    )
    .unwrap();
    git(root, &["init", "-q"]);
    git(root, &["add", "."]);
    git(root, &["commit", "-qm", "init"]);
    let base = git(root, &["rev-parse", "HEAD"]);
    let want: BTreeSet<&str> = ["tests_py", "py_suite", "custom_a", "custom_b"]
        .into_iter()
        .collect();
    let as_set = |v: Vec<String>| v.into_iter().collect::<BTreeSet<_>>();
    assert_eq!(
        as_set(read_pytest_testpaths(root, None)),
        want.iter().map(|s| s.to_string()).collect()
    );
    // The trusted base ref ignores a working-tree edit that adds a production folder.
    fs::write(
        root.join("setup.cfg"),
        "[tool:pytest]\ntestpaths = equity_ledger\n",
    )
    .unwrap();
    assert_eq!(
        as_set(read_pytest_testpaths(root, Some(&base))),
        want.iter().map(|s| s.to_string()).collect()
    );
    assert!(read_pytest_testpaths(root, None).contains(&"equity_ledger".to_string()));
}

#[test]
fn polyglot_json_vectors_manifests_and_tool_configs_are_not_scenario_candidates() {
    for path in [
        "tests/runtime/667_orchestrator.cases.json",
        "tests/cases.json",
        "tests/api-cases.json",
        "tests/runtime/neutral-937.app-map.json",
        "tests/app-map.json",
        "tests/pdd.json",
        "tests/tsconfig.test.json",
        "tests/fixtures/seed.json",
        "test/golden/expected.json",
    ] {
        assert!(!is_candidate_scenario_json_path(path, false), "{path}");
    }
    assert!(is_candidate_scenario_json_path("tests/alpha.json", false));
}

use pdd_prove::runner::{run_prove, ProveRequest, EXIT_NOT_PROVED, EXIT_PROVED};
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
fn prove_emits_honest_proof_tiers_and_handles_pytest_testpaths() {
    let dir = tempfile::tempdir().expect("tempdir");
    let root = dir.path();
    git(root, &["init", "-q", "-b", "main"]);
    fs::create_dir_all(root.join("src")).unwrap();
    fs::create_dir_all(root.join("tests_py")).unwrap();
    fs::write(
        root.join("src/calc.py"),
        "def add(a, b):\n    return a + b\n",
    )
    .unwrap();
    fs::write(
        root.join("tests_py/test_calc.py"),
        "def test_add():\n    assert 1 + 1 == 2\n",
    )
    .unwrap();
    fs::write(
        root.join("pyproject.toml"),
        "[project]\nname = \"demo\"\n\n[tool.pytest.ini_options]\ntestpaths = [\"tests_py\"]\n",
    )
    .unwrap();
    fs::write(
        root.join("pdd.json"),
        serde_json::to_string_pretty(&json!({
            "verify": {
                "test": "true",
                "paths": [
                    {
                        "id": "live-calc",
                        "name": "Real host calc",
                        "tier": "real-host",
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

    // Feature branch touches src/calc.py and tests_py/test_calc.py
    git(root, &["checkout", "-q", "-b", "feat"]);
    fs::write(
        root.join("src/calc.py"),
        "def add(a, b):\n    return int(a) + int(b)\n",
    )
    .unwrap();
    fs::write(
        root.join("tests_py/test_calc.py"),
        "def test_add():\n    assert 1 + 1 == 2\n    assert 2 + 2 == 4\n",
    )
    .unwrap();
    git(root, &["add", "."]);
    git(root, &["commit", "-q", "-m", "feat"]);

    let env: BTreeMap<String, String> = std::env::vars().collect();
    let out = run_prove(&ProveRequest {
        cwd: root,
        base: Some("main"),
        test: None,
        expect: None,
        overlay: None,
        setup: None,
        timeout_minutes: 2,
        json: true,
        env: &env,
    });
    assert_eq!(out.exit_code, EXIT_PROVED, "receipt={:?}", out.receipt);
    let receipt = out.receipt.expect("receipt");
    assert_eq!(
        receipt["proofTiers"]["simulated"]["status"],
        json!("Proved")
    );
    assert_eq!(receipt["proofTiers"]["realHost"]["status"], json!("Proved"));
    assert_eq!(
        receipt["proofTiers"]["adversarial"]["status"],
        json!("Not proved")
    );
    assert_eq!(receipt["paths"][0]["tier"], json!("real-host"));
    // tests_py/test_calc.py is NOT reported as a changed production surface
    let surfaces = receipt["changedSurfaces"].as_array().expect("surfaces");
    assert_eq!(surfaces, &vec![json!("src/calc.py")]);

    // Untrusted working-tree pytest config edit causes Not proved when verify commands mention pytest
    fs::write(
        root.join("pdd.json"),
        serde_json::to_string_pretty(&json!({
            "verify": {
                "test": "true # pytest",
                "paths": [
                    {"id": "live-calc", "name": "Real host", "when": ["src/**"], "run": "true"}
                ]
            }
        }))
        .unwrap(),
    )
    .unwrap();
    git(root, &["checkout", "-q", "main"]);
    fs::write(
        root.join("pdd.json"),
        serde_json::to_string_pretty(&json!({
            "verify": {
                "test": "true # pytest",
                "paths": [
                    {"id": "live-calc", "name": "Real host", "when": ["src/**"], "run": "true"}
                ]
            }
        }))
        .unwrap(),
    )
    .unwrap();
    git(root, &["add", "pdd.json"]);
    git(root, &["commit", "-q", "-m", "use pytest"]);
    git(root, &["checkout", "-q", "-b", "pytest-edit"]);
    fs::write(
        root.join("pyproject.toml"),
        "[project]\nname = \"demo\"\n\n[tool.pytest.ini_options]\ntestpaths = [\"other\"]\n",
    )
    .unwrap();
    git(root, &["add", "pyproject.toml"]);
    git(root, &["commit", "-q", "-m", "change pytest cfg"]);

    let out_untrusted = run_prove(&ProveRequest {
        cwd: root,
        base: Some("main"),
        test: None,
        expect: None,
        overlay: None,
        setup: None,
        timeout_minutes: 2,
        json: true,
        env: &env,
    });
    assert_eq!(out_untrusted.exit_code, EXIT_NOT_PROVED);
    let rec2 = out_untrusted.receipt.expect("receipt");
    let reasons = rec2["notProvedReasons"].as_array().expect("reasons");
    assert!(reasons
        .iter()
        .any(|r| r.as_str().unwrap_or("").contains("pytest configuration")));
}

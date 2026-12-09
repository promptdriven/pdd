//! Verify `pdd.json` `"verify"` schema validation in offline lint (#3842).
//!
//! `pdd prove` parses the `verify` section with
//! `pdd_core::verify_paths::parse_verify_config`. Offline `pdd lint` must report the
//! same problems instead of passing while `pdd prove` fails. These tests are
//! table-driven over the prove parser's cases so both stay in lockstep.

use pdd_core::verify_paths::parse_verify_config;
use pdd_lint::rules::config::{load_project_lint_config, load_project_lint_config_from_value};
use pdd_lint::rules::{lint_repo_project, ProjectLintRequest};
use serde_json::{json, Value};
use std::fs;
use std::path::Path;
use std::process::Command;
use tempfile::tempdir;

fn git(root: &Path, args: &[&str]) {
    let out = Command::new("git")
        .args(["-c", "user.name=Test", "-c", "user.email=test@example.com"])
        .args(args)
        .current_dir(root)
        .output()
        .expect("run git");
    assert!(
        out.status.success(),
        "git {args:?}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

fn write(root: &Path, rel: &str, body: &str) {
    let abs = root.join(rel);
    fs::create_dir_all(abs.parent().unwrap()).unwrap();
    fs::write(abs, body).unwrap();
}

fn init_repo(root: &Path, files: &[(&str, &str)]) {
    git(root, &["init", "-q", "-b", "main"]);
    for (rel, body) in files {
        write(root, rel, body);
    }
    git(root, &["add", "-A"]);
    git(root, &["commit", "-q", "-m", "init"]);
}

fn project(root: &Path) -> pdd_lint::rules::ProjectLintResult {
    lint_repo_project(ProjectLintRequest {
        root,
        files: None,
        prompt_paths: None,
        test_paths: None,
        scope: None,
        config: None,
        workspace_policy: None,
        trust_base_ref: None,
        enforce_base_trust: false,
        require_full_story_criteria: false,
    })
}

#[derive(Debug, Clone)]
struct Finding {
    code: String,
    severity: String,
    detail: String,
    fix: Option<String>,
}

fn verify_findings(pdd: &Value) -> Vec<Finding> {
    load_project_lint_config_from_value(pdd)
        .config_errors()
        .iter()
        .filter(|f| f.code().starts_with("verify-config-"))
        .map(|f| Finding {
            code: f.code().to_string(),
            severity: f.default_severity().to_string(),
            detail: f.detail().to_string(),
            fix: f.fix().map(String::from),
        })
        .collect()
}

struct Case {
    name: &'static str,
    pdd: Value,
    codes: &'static [&'static str],
    details: &'static [&'static str],
}

const INVALID: &[&str] = &["verify-config-invalid"];
const UNSUPPORTED: &[&str] = &["verify-config-unsupported"];

fn cases() -> Vec<Case> {
    let recipe = json!({
        "id": "smoke",
        "name": "Smoke suite",
        "when": ["src/**", "test/**"],
        "run": "npm test",
        "needs": ["node"],
        "tier": "simulated",
        "scope": "unit",
        "future_key": {"ignored": true}
    });
    vec![
        Case {
            name: "valid recipe with optional fields",
            pdd: json!({"verify": {"test": "npm test", "paths": [recipe]}}),
            codes: &[],
            details: &[],
        },
        Case {
            name: "valid recipe with string needs and no optional fields",
            pdd: json!({"verify": {"paths": [{"id": "e2e", "when": "tests/e2e/**", "run": "npx playwright test", "needs": "browser"}]}}),
            codes: &[],
            details: &[],
        },
        Case {
            name: "valid legacy verify fields",
            pdd: json!({"verify": {
                "test": "npm test",
                "report": "reports/junit.xml",
                "external": [{"id": "site", "run": "node check.mjs", "kind": "web"}],
                "perf": [{"id": "boot", "run": "node bench.mjs", "metric": "json:boot.ms", "max_regression_pct": 10.0}],
                "integration_exclude_parts": ["docs"]
            }}),
            codes: &[],
            details: &[],
        },
        Case {
            name: "no verify section",
            pdd: json!({"lint": {"disable": ["prompt-missing-title"]}}),
            codes: &[],
            details: &[],
        },
        Case {
            name: "string entry instead of recipe object",
            pdd: json!({"verify": {"paths": ["scripts/check.sh"]}}),
            codes: INVALID,
            details: &["verify.paths[0] must be an object"],
        },
        Case {
            name: "paths is not an array",
            pdd: json!({"verify": {"paths": {"id": "smoke"}}}),
            codes: INVALID,
            details: &["\"verify.paths\" must be an array of path recipe objects"],
        },
        Case {
            name: "missing id",
            pdd: json!({"verify": {"paths": [{"when": ["src/**"], "run": "npm test"}]}}),
            codes: INVALID,
            details: &[".id must be a valid identifier"],
        },
        Case {
            name: "invalid id",
            pdd: json!({"verify": {"paths": [{"id": "bad id!", "when": ["src/**"], "run": "npm test"}]}}),
            codes: INVALID,
            details: &[".id must be a valid identifier"],
        },
        Case {
            name: "duplicate id",
            pdd: json!({"verify": {"paths": [
                {"id": "dup", "when": ["src/**"], "run": "npm test"},
                {"id": "dup", "when": ["test/**"], "run": "npm test"}
            ]}}),
            codes: INVALID,
            details: &["duplicate verify.paths id \"dup\""],
        },
        Case {
            name: "missing when",
            pdd: json!({"verify": {"paths": [{"id": "smoke", "run": "npm test"}]}}),
            codes: INVALID,
            details: &[".when must be a non-empty glob or array of globs"],
        },
        Case {
            name: "empty when array",
            pdd: json!({"verify": {"paths": [{"id": "smoke", "when": [], "run": "npm test"}]}}),
            codes: INVALID,
            details: &[".when must be a non-empty glob or array of globs"],
        },
        Case {
            name: "when array with a non-string",
            pdd: json!({"verify": {"paths": [{"id": "smoke", "when": ["src/**", 3], "run": "npm test"}]}}),
            codes: INVALID,
            details: &[".when must be a non-empty glob or array of globs"],
        },
        Case {
            name: "missing run",
            pdd: json!({"verify": {"paths": [{"id": "smoke", "when": ["src/**"]}]}}),
            codes: INVALID,
            details: &[".run must be a nonblank command string"],
        },
        Case {
            name: "blank run",
            pdd: json!({"verify": {"paths": [{"id": "smoke", "when": ["src/**"], "run": "   "}]}}),
            codes: INVALID,
            details: &[".run must be a nonblank command string"],
        },
        Case {
            name: "invalid tier",
            pdd: json!({"verify": {"paths": [{"id": "smoke", "when": ["src/**"], "run": "npm test", "tier": "imaginary"}]}}),
            codes: INVALID,
            details: &[".tier must be one of"],
        },
        Case {
            name: "invalid scope",
            pdd: json!({"verify": {"paths": [{"id": "smoke", "when": ["src/**"], "run": "npm test", "scope": "not a scope"}]}}),
            codes: INVALID,
            details: &[".scope must be a valid identifier"],
        },
        Case {
            name: "needs array with a non-string",
            pdd: json!({"verify": {"paths": [{"id": "smoke", "when": ["src/**"], "run": "npm test", "needs": ["browser", 1]}]}}),
            codes: INVALID,
            details: &[".needs must be an array of capability identifiers"],
        },
        Case {
            name: "retired verify.formal_targets",
            pdd: json!({"verify": {"formal_targets": ["src/policy.mjs"]}}),
            codes: UNSUPPORTED,
            details: &["\"verify.formal_targets\" is no longer supported"],
        },
        Case {
            name: "retired formal.target_files",
            pdd: json!({"formal": {"target_files": ["./lib/rules.py"]}}),
            codes: UNSUPPORTED,
            details: &["\"formal.target_files\" is no longer supported"],
        },
        Case {
            name: "verify boolean instead of object",
            pdd: json!({"verify": true}),
            codes: INVALID,
            details: &["\"verify\" must be a JSON object"],
        },
        Case {
            name: "verify string instead of object",
            pdd: json!({"verify": "on"}),
            codes: INVALID,
            details: &["\"verify\" must be a JSON object"],
        },
    ]
}

#[test]
fn reproduces_3842_lint_accepted_verify_paths_string_entries_that_prove_rejected() {
    let pdd = json!({"verify": {"paths": ["scripts/check.sh"]}});

    // pdd prove rejects this today: a string is not a recipe object.
    let prove = parse_verify_config(Some(&pdd), "pdd.json");
    assert!(
        prove
            .errors()
            .iter()
            .any(|e| e.contains("verify.paths[0] must be an object")),
        "{:?}",
        prove.errors()
    );

    // Offline pdd lint must report the same problem instead of passing.
    let findings = verify_findings(&pdd);
    assert_eq!(findings.len(), 1, "{findings:?}");
    assert_eq!(findings[0].code, "verify-config-invalid");
    assert_eq!(findings[0].severity, "error");
    assert!(
        findings[0]
            .detail
            .contains("verify.paths[0] must be an object"),
        "{findings:?}"
    );
    let fix = findings[0].fix.as_deref().unwrap_or("");
    for key in ["\"id\"", "\"when\"", "\"run\""] {
        assert!(fix.contains(key), "fix should show the recipe shape: {fix}");
    }
}

#[test]
fn verify_schema_cases_report_expected_codes_and_details() {
    for Case {
        name,
        pdd,
        codes,
        details,
    } in cases()
    {
        let findings = verify_findings(&pdd);
        let got_codes: Vec<&str> = findings.iter().map(|f| f.code.as_str()).collect();
        assert_eq!(got_codes, codes, "{name}: {findings:?}");
        for detail in details {
            assert!(
                findings.iter().any(|f| f.detail.contains(detail)),
                "{name}: expected detail containing {detail:?}, got {findings:?}"
            );
        }
        for finding in &findings {
            assert_eq!(finding.severity, "error", "{name}: {finding:?}");
            assert!(finding.fix.is_some(), "{name}: every finding is actionable");
        }
    }
}

#[test]
fn verify_findings_are_parity_with_the_prove_parser() {
    for Case { name, pdd, .. } in cases() {
        let prove = parse_verify_config(Some(&pdd), "pdd.json");
        let findings = verify_findings(&pdd);
        assert_eq!(
            findings.len(),
            prove.errors().len(),
            "{name}: lint findings {findings:?} vs prove errors {:?}",
            prove.errors()
        );
        for error in prove.errors() {
            assert!(
                findings.iter().any(|f| f.detail.contains(error)),
                "{name}: prove error {error:?} missing from lint findings {findings:?}"
            );
        }
    }
}

#[test]
fn verify_schema_findings_follow_normal_lint_severity_and_suppression() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    init_repo(
        root,
        &[(
            "pdd.json",
            &json!({
                "lint": {"rules": {"verify-config-invalid": "warn"}},
                "verify": {"paths": ["scripts/check.sh"]}
            })
            .to_string(),
        )],
    );
    let downgraded = project(root);
    let finding = downgraded
        .findings()
        .iter()
        .find(|f| f.code() == "verify-config-invalid")
        .unwrap_or_else(|| panic!("{:?}", downgraded.findings()));
    assert_eq!(finding.severity(), "warn");
    assert!(downgraded.ok(), "{:?}", downgraded.errors());

    // The finding is a normal rule code: it can also be disabled explicitly.
    write(
        root,
        "pdd.json",
        &json!({
            "lint": {"disable": ["verify-config-invalid"]},
            "verify": {"paths": ["scripts/check.sh"]}
        })
        .to_string(),
    );
    let disabled = project(root);
    assert!(
        !disabled
            .findings()
            .iter()
            .any(|f| f.code() == "verify-config-invalid"),
        "{:?}",
        disabled.findings()
    );
    assert!(disabled.ok(), "{:?}", disabled.errors());
}

#[test]
fn absent_or_malformed_pdd_json_keeps_existing_behavior() {
    // Missing pdd.json: no config findings.
    let dir = tempdir().unwrap();
    let cfg = load_project_lint_config(dir.path());
    assert!(cfg.config_errors().is_empty());
    assert!(cfg.json_errors().is_empty());

    // Malformed JSON: the existing invalid-json finding only; no verify findings.
    fs::write(dir.path().join("pdd.json"), "{ \"verify\": ").unwrap();
    let cfg = load_project_lint_config(dir.path());
    assert!(cfg.config_errors().is_empty(), "{:?}", cfg.config_errors());
    assert_eq!(cfg.json_errors().len(), 1);
    assert_eq!(cfg.json_errors()[0].code(), "invalid-json");
}

#[test]
fn offline_lint_exit_behavior_matches_verify_config_validity() {
    let valid = json!({
        "verify": {"paths": [{"id": "smoke", "when": ["src/**"], "run": "npm test", "needs": ["browser"]}]}
    });
    let dir = tempdir().unwrap();
    let root = dir.path();
    init_repo(root, &[("pdd.json", &valid.to_string())]);
    let ok = project(root);
    assert!(ok.ok(), "{:?}", ok.errors());
    assert!(
        !ok.findings()
            .iter()
            .any(|f| f.code().starts_with("verify-config-")),
        "{:?}",
        ok.findings()
    );

    // The #3842 counterfactual: string entries pass no other lint rule, but prove fails.
    let invalid = json!({"verify": {"paths": ["scripts/check.sh"]}});
    write(root, "pdd.json", &invalid.to_string());
    let failed = project(root);
    assert!(!failed.ok(), "{:?}", failed.findings());
    assert!(
        failed
            .errors()
            .iter()
            .any(|e| e.contains("[verify-config-invalid]") && e.contains("pdd.json")),
        "{:?}",
        failed.errors()
    );

    // CLI-level offline lint exit code follows the same finding.
    let request = pdd_lint::runner::LocalLintRequest::new(root, &[]);
    let mut out = String::new();
    let mut err = String::new();
    let exit = pdd_lint::runner::run_local_lint_buffered(&request, &mut out, &mut err);
    assert_eq!(exit, 1, "{out}{err}");

    write(root, "pdd.json", &valid.to_string());
    let request = pdd_lint::runner::LocalLintRequest::new(root, &[]);
    let mut out = String::new();
    let mut err = String::new();
    let exit = pdd_lint::runner::run_local_lint_buffered(&request, &mut out, &mut err);
    assert_eq!(exit, 0, "{out}{err}");
}

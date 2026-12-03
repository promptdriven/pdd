use super::*;
use serde_json::json;

#[test]
fn production_entrypoints_in_verify_run_are_never_exempt_from_changed_surfaces() {
    let cfg = parse_verify_config(
        Some(&json!({
            "verify": {
                "paths": [
                    {
                        "id": "smoke",
                        "when": ["src/**"],
                        "run": "node bin/app.mjs --smoke && python3 src/cli.py --check && sh scripts/verify-smoke.sh"
                    }
                ]
            }
        })),
        "pdd.json",
    );
    assert!(cfg.errors().is_empty(), "{:?}", cfg.errors());

    let matched = match_verify_paths(
        &cfg,
        &[
            "bin/app.mjs".to_string(),
            "src/cli.py".to_string(),
            "scripts/verify-smoke.sh".to_string(),
        ],
    );
    assert!(
        matched
            .changed_surfaces()
            .contains(&"bin/app.mjs".to_string()),
        "bin/app.mjs must NOT be stripped from changedSurfaces: {:?}",
        matched.changed_surfaces()
    );
    assert!(
        matched
            .unmapped_surfaces()
            .contains(&"bin/app.mjs".to_string()),
        "unmapped bin/app.mjs must remain unmapped: {:?}",
        matched.unmapped_surfaces()
    );
    assert!(
        matched
            .changed_surfaces()
            .contains(&"src/cli.py".to_string()),
        "src/cli.py must NOT be stripped from changedSurfaces: {:?}",
        matched.changed_surfaces()
    );
    assert!(
        !matched
            .changed_surfaces()
            .contains(&"scripts/verify-smoke.sh".to_string()),
        "dedicated harness scripts/verify-smoke.sh should stay excluded: {:?}",
        matched.changed_surfaces()
    );
}

#[test]
fn formal_targets_normalizes_dot_slash_and_validates_after_bad_integration_exclude() {
    let cfg = parse_verify_config(
        Some(&json!({
            "verify": {
                "formal_targets": ["./src/policy.mjs", "src/policy.mjs"]
            },
            "formal": {
                "target_files": ["./lib/rules.py"]
            }
        })),
        "pdd.json",
    );
    assert!(cfg.errors().is_empty(), "{:?}", cfg.errors());
    assert_eq!(cfg.formal_targets(), &["src/policy.mjs", "lib/rules.py"]);

    let bad = parse_verify_config(
        Some(&json!({
            "verify": {
                "integration_exclude_parts": "not-an-array",
                "formal_targets": ["../escape.mjs"]
            }
        })),
        "pdd.json",
    );
    assert!(
        bad.errors()
            .iter()
            .any(|e| e.contains("integration_exclude_parts")),
        "{:?}",
        bad.errors()
    );
    assert!(
        bad.errors().iter().any(|e| e.contains("formal_targets")),
        "must not early-return before validating formal_targets: {:?}",
        bad.errors()
    );
}

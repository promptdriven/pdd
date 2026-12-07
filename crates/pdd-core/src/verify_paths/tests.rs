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
fn retired_formal_target_keys_are_rejected_after_bad_integration_exclude() {
    let bad = parse_verify_config(
        Some(&json!({
            "verify": {
                "integration_exclude_parts": "not-an-array",
                "formal_targets": ["src/policy.mjs"]
            },
            "formal": {
                "target_files": ["./lib/rules.py"]
            }
        })),
        "pdd.json",
    );
    assert_eq!(bad.load_status(), &VerifyLoadStatus::Invalid);
    let errors = bad.errors();
    assert!(
        errors
            .iter()
            .any(|e| e.contains("integration_exclude_parts")),
        "{errors:?}"
    );
    for key in ["verify.formal_targets", "formal.target_files"] {
        assert!(
            errors
                .iter()
                .any(|e| e.contains(key) && e.contains("no longer supported")),
            "{key} must be rejected, not dropped: {errors:?}"
        );
    }

    // `formal.target_files` is reported even when `verify` is not an object.
    let string_verify = parse_verify_config(
        Some(&json!({ "verify": "on", "formal": { "target_files": ["src/a.py"] } })),
        "pdd.json",
    );
    assert_eq!(string_verify.load_status(), &VerifyLoadStatus::Invalid);
    let string_errors = string_verify.errors();
    assert!(
        string_errors
            .iter()
            .any(|e| e.contains("formal.target_files") && e.contains("no longer supported")),
        "{string_errors:?}"
    );
    assert!(
        string_errors
            .iter()
            .any(|e| e.contains("must be a JSON object")),
        "{string_errors:?}"
    );

    // `formal.target_files` is reported even when the `verify` section is null.
    let null_verify = parse_verify_config(
        Some(&json!({ "verify": null, "formal": { "target_files": [] } })),
        "pdd.json",
    );
    assert_eq!(null_verify.load_status(), &VerifyLoadStatus::Invalid);
    assert!(
        null_verify
            .errors()
            .iter()
            .any(|e| e.contains("formal.target_files")),
        "{:?}",
        null_verify.errors()
    );
}

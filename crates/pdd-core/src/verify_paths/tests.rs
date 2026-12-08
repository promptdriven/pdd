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

#[test]
fn cross_part_attribute_parsing_and_explicit_integration_designation() {
    let valid = parse_verify_config(
        Some(&json!({
            "verify": {
                "paths": [
                    {
                        "id": "host-e2e",
                        "name": "Host end-to-end check",
                        "when": ["host/**"],
                        "run": "echo host-e2e"
                    },
                    {
                        "id": "host-scope-e2e",
                        "scope": "e2e",
                        "when": ["host/**"],
                        "run": "echo host-scope-e2e"
                    },
                    {
                        "id": "shared-unit",
                        "name": "Cross-part integration looking name",
                        "when": ["host/**", "app/**", "product/plan.md"],
                        "run": "echo shared"
                    },
                    {
                        "id": "opted-out-int",
                        "scope": "integration",
                        "cross_part": false,
                        "when": ["host/**"],
                        "run": "echo opted-out"
                    },
                    {
                        "id": "explicit-false",
                        "cross_part": false,
                        "when": ["landing/**"],
                        "run": "echo explicit-false"
                    },
                    {
                        "id": "explicit-true-unit",
                        "scope": "unit",
                        "cross_part": true,
                        "when": ["host/**", "app/**"],
                        "run": "echo explicit-true-unit"
                    },
                    {
                        "id": "scope-integration",
                        "scope": "integration",
                        "when": ["host/**", "app/**"],
                        "run": "echo scope-int"
                    },
                    {
                        "id": "scope-cross-part",
                        "scope": "cross-part",
                        "when": ["host/**", "app/**"],
                        "run": "echo scope-cp"
                    },
                    {
                        "id": "scope-journey",
                        "scope": "journey",
                        "when": ["host/**", "app/**"],
                        "run": "echo scope-journey"
                    }
                ]
            }
        })),
        "pdd.json",
    );
    assert_eq!(valid.load_status(), &VerifyLoadStatus::Ok);
    assert!(valid.errors().is_empty(), "{:?}", valid.errors());

    let by_id = |id: &str| {
        valid
            .paths()
            .iter()
            .find(|r| r.id() == id)
            .unwrap_or_else(|| panic!("missing recipe {id}"))
    };

    assert_eq!(by_id("host-e2e").cross_part(), None);
    assert!(!recipe_covers_cross_part_integration(by_id("host-e2e")));
    assert!(!recipe_covers_cross_part_integration(by_id(
        "host-scope-e2e"
    )));
    assert!(!recipe_covers_cross_part_integration(by_id("shared-unit")));

    assert_eq!(by_id("opted-out-int").cross_part(), Some(false));
    assert!(!recipe_covers_cross_part_integration(by_id(
        "opted-out-int"
    )));
    assert_eq!(by_id("explicit-false").cross_part(), Some(false));
    assert!(!recipe_covers_cross_part_integration(by_id(
        "explicit-false"
    )));

    assert_eq!(by_id("explicit-true-unit").cross_part(), Some(true));
    assert!(recipe_covers_cross_part_integration(by_id(
        "explicit-true-unit"
    )));
    assert!(recipe_covers_cross_part_integration(by_id(
        "scope-integration"
    )));
    assert!(recipe_covers_cross_part_integration(by_id(
        "scope-cross-part"
    )));
    assert!(recipe_covers_cross_part_integration(by_id("scope-journey")));

    // Non-boolean `cross_part` values are rejected cleanly without panicking.
    for bad_val in [json!("true"), json!(1), json!(null), json!([])] {
        let bad = parse_verify_config(
            Some(&json!({
                "verify": {
                    "paths": [
                        {
                            "id": "bad-cp",
                            "cross_part": bad_val,
                            "when": ["host/**"],
                            "run": "echo nope"
                        }
                    ]
                }
            })),
            "pdd.json",
        );
        assert_eq!(bad.load_status(), &VerifyLoadStatus::Invalid);
        assert!(
            bad.errors()
                .iter()
                .any(|e| e.contains("verify.paths[\"bad-cp\"].cross_part must be a boolean.")),
            "{:?}",
            bad.errors()
        );
        assert!(bad.paths().is_empty());
    }
}

#[test]
fn focused_multi_part_guard_checks_part_crossing_and_contract_boundaries() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("product")).unwrap();
    fs::write(
        root.join("product/map.md"),
        "# Multi-Part Demo\n\n## Parts\n| Part | Folder | What it is |\n|---|---|---|\n| host | host | Host service |\n| app | app | Client app |\n| landing | landing | Static site |\n",
    )
    .unwrap();
    fs::write(
        root.join("product/plan.md"),
        "# Plan\n\n## Boundaries\n| From | To | Contract |\n|---|---|---|\n| app | host | contracts/host-app.md |\n\n## Runs\n| Run | Part | Slice | Stories | Needs |\n|---|---|---|---|---|\n| host-1 | host | 1 | H1 | - |\n| app-1 | app | 1 | A1 | host-1 |\n| landing-1 | landing | 1 | L1 | - |\n",
    )
    .unwrap();

    let cfg = parse_verify_config(
        Some(&json!({
            "verify": {
                "paths": [
                    { "id": "host-e2e", "when": ["host/**"], "run": "echo host-ok" },
                    { "id": "landing-check", "when": ["landing/**"], "run": "echo landing-ok" },
                    { "id": "app-check", "when": ["app/**"], "run": "echo app-ok" },
                    {
                        "id": "cross-part-flow",
                        "cross_part": true,
                        "when": ["product/contracts/**"],
                        "run": "echo cross-part-ok"
                    }
                ]
            }
        })),
        "pdd.json",
    );
    assert_eq!(cfg.load_status(), &VerifyLoadStatus::Ok);

    // 1. Focused single-part diff (host only) does not require cross-part integration.
    let proved_host: HashSet<String> = ["host-e2e".to_string()].into_iter().collect();
    let host_only = vec!["host/server.py".to_string()];
    let res_host = inspect_multi_part_integration_guard_with_options(
        root,
        &cfg,
        &MultiPartGuardOptions {
            executed_proved_ids: Some(&proved_host),
            changed_surfaces: Some(&host_only),
            touched_files: Some(&host_only),
            matched_outcomes: None,
            focused: true,
            ..Default::default()
        },
    );
    assert!(
        res_host.applicable() && res_host.covered(),
        "{:?}",
        res_host.reasons()
    );

    // 2. Non-focused single-part diff on wired part `host` STILL requires cross-part integration.
    let res_non_focused = inspect_multi_part_integration_guard_with_options(
        root,
        &cfg,
        &MultiPartGuardOptions {
            executed_proved_ids: Some(&proved_host),
            changed_surfaces: Some(&host_only),
            touched_files: Some(&host_only),
            matched_outcomes: None,
            focused: false,
            ..Default::default()
        },
    );
    assert!(!res_non_focused.covered());
    assert!(
        res_non_focused
            .reasons()
            .iter()
            .any(|r| r.contains("[multi-part-integration-not-executed]")),
        "{:?}",
        res_non_focused.reasons()
    );

    // 3. Focused multi-part diff (host + app) STILL requires cross-part integration.
    let two_parts = vec!["host/server.py".to_string(), "app/client.rs".to_string()];
    let proved_two: HashSet<String> = ["host-e2e".to_string(), "app-check".to_string()]
        .into_iter()
        .collect();
    let res_multi = inspect_multi_part_integration_guard_with_options(
        root,
        &cfg,
        &MultiPartGuardOptions {
            executed_proved_ids: Some(&proved_two),
            changed_surfaces: Some(&two_parts),
            touched_files: Some(&two_parts),
            matched_outcomes: None,
            focused: true,
            ..Default::default()
        },
    );
    assert!(!res_multi.covered());
    assert!(
        res_multi
            .reasons()
            .iter()
            .any(|r| r.contains("[multi-part-integration-not-executed]")),
        "{:?}",
        res_multi.reasons()
    );

    // 4. Focused diff touching `product/contracts/**` STILL requires cross-part integration
    //    even when `changed_surfaces` is empty (markdown contract file).
    let empty_surfaces: Vec<String> = Vec::new();
    let empty_proved: HashSet<String> = HashSet::new();
    let product_contract = vec!["product/contracts/wire.md".to_string()];
    let res_prod_contract = inspect_multi_part_integration_guard_with_options(
        root,
        &cfg,
        &MultiPartGuardOptions {
            executed_proved_ids: Some(&empty_proved),
            changed_surfaces: Some(&empty_surfaces),
            touched_files: Some(&product_contract),
            matched_outcomes: None,
            focused: true,
            ..Default::default()
        },
    );
    assert!(!res_prod_contract.covered());
    assert!(
        res_prod_contract
            .reasons()
            .iter()
            .any(|r| r.contains("[multi-part-integration-not-executed]")),
        "{:?}",
        res_prod_contract.reasons()
    );

    // 5. Focused diff touching a declared `## Boundaries` contract path STILL requires integration.
    let boundary_contract = vec!["contracts/host-app.md".to_string()];
    let res_boundary_contract = inspect_multi_part_integration_guard_with_options(
        root,
        &cfg,
        &MultiPartGuardOptions {
            executed_proved_ids: Some(&empty_proved),
            changed_surfaces: Some(&empty_surfaces),
            touched_files: Some(&boundary_contract),
            matched_outcomes: None,
            focused: true,
            ..Default::default()
        },
    );
    assert!(!res_boundary_contract.covered());
    assert!(
        res_boundary_contract
            .reasons()
            .iter()
            .any(|r| r.contains("[multi-part-integration-not-executed]")),
        "{:?}",
        res_boundary_contract.reasons()
    );

    // 6. Executing the explicit `cross_part: true` recipe satisfies the focused multi-part guard.
    let proved_with_int: HashSet<String> = [
        "host-e2e".to_string(),
        "app-check".to_string(),
        "cross-part-flow".to_string(),
    ]
    .into_iter()
    .collect();
    let res_covered = inspect_multi_part_integration_guard_with_options(
        root,
        &cfg,
        &MultiPartGuardOptions {
            executed_proved_ids: Some(&proved_with_int),
            changed_surfaces: Some(&two_parts),
            touched_files: Some(&two_parts),
            matched_outcomes: None,
            focused: true,
            ..Default::default()
        },
    );
    assert!(
        res_covered.applicable() && res_covered.covered(),
        "{:?}",
        res_covered.reasons()
    );
}

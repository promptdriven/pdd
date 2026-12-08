//! Code-bound finite-grid formal property tests for explicit cross-part
//! integration designation, case-sensitive contract boundary matching, and
//! `--focused` multi-part guard invariants (#3827).

use pdd_core::verify_paths::{
    extract_declared_contract_paths, inspect_multi_part_integration_guard_with_options,
    is_cross_part_contract_file, parse_verify_config, recipe_covers_cross_part_integration,
    MultiPartGuardOptions, VerifyLoadStatus,
};
use serde_json::json;
use std::collections::HashSet;
use std::fs;

#[test]
fn formal_grid_recipe_cross_part_designation_is_strictly_explicit() {
    let cross_part_vals = [None, Some(true), Some(false)];
    // Explicit expected classifications per raw scope spelling (independent of production code).
    let scopes: &[(Option<&str>, bool)] = &[
        (None, false),
        (Some("integration"), true),
        (Some("cross-part"), true),
        (Some("cross_part"), true),
        (Some("journey"), true),
        (Some("  INTEGRATION  "), true),
        (Some("Cross-Part"), true),
        (Some("Cross_Part"), true),
        (Some("JOURNEY"), true),
        (Some("e2e"), false),
        (Some("end-to-end"), false),
        (Some("unit"), false),
        (Some("simulated"), false),
    ];
    let labels = [
        ("host-e2e", "Host E2E"),
        ("app-integration", "App Integration"),
        ("end-to-end-smoke", "End-to-End Smoke"),
        ("plain-flow", "Plain Flow"),
    ];

    for cp in cross_part_vals {
        for &(scope, expected_from_scope) in scopes {
            for (id, name) in labels {
                let mut entry = json!({
                    "id": id,
                    "name": name,
                    "when": ["host/**"],
                    "run": "echo ok"
                });
                if let Some(b) = cp {
                    entry["cross_part"] = json!(b);
                }
                if let Some(s) = scope {
                    entry["scope"] = json!(s);
                }
                let cfg = parse_verify_config(
                    Some(&json!({ "verify": { "paths": [entry] } })),
                    "pdd.json",
                );
                assert_eq!(cfg.load_status(), &VerifyLoadStatus::Ok);
                let recipe = &cfg.paths()[0];
                let expected = cp.unwrap_or(expected_from_scope);
                assert_eq!(
                    recipe_covers_cross_part_integration(recipe),
                    expected,
                    "designation mismatch for id={id} cp={cp:?} scope={scope:?}"
                );
            }
        }
    }
}

#[test]
fn formal_grid_contract_path_matching_is_case_sensitive_and_supports_dirs_and_globs() {
    let plan = "\
# Plan

## Boundaries
| From | To | Contract |
|---|---|---|
| app | host | contracts/wire.md, contracts/api/, schemas/*.json |
";
    let declared = extract_declared_contract_paths(plan, "");
    assert_eq!(
        declared,
        vec![
            "contracts/wire.md".to_string(),
            "contracts/api".to_string(),
            "schemas/*.json".to_string()
        ]
    );

    let cases: &[(&str, bool)] = &[
        // Built-in product/contracts/** prefix (case-sensitive)
        ("product/contracts/proto.md", true),
        ("./product/contracts/nested/a.md", true),
        ("Product/Contracts/proto.md", false),
        ("product/contracts-other/proto.md", false),
        // Exact file path (case-sensitive)
        ("contracts/wire.md", true),
        ("./contracts/wire.md", true),
        ("contracts/Wire.md", false),
        ("Contracts/wire.md", false),
        // Directory prefix (case-sensitive, segment boundary)
        ("contracts/api/v1.md", true),
        ("contracts/api/v1/schema.json", true),
        ("contracts/Api/v1.md", false),
        ("contracts/api-v2/v1.md", false),
        // Glob pattern (case-sensitive)
        ("schemas/events.json", true),
        ("Schemas/events.json", false),
        ("schemas/events.JSON", false),
        ("schemas/events.md", false),
    ];

    for (path, expected) in cases {
        assert_eq!(
            is_cross_part_contract_file(path, &declared),
            *expected,
            "contract match mismatch for {path}"
        );
    }
}

#[test]
fn formal_grid_focused_guard_and_uniform_exemption_invariants() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("product")).unwrap();
    fs::write(
        root.join("product/map.md"),
        "# Demo\n\n## Parts\n| Part | Folder | What it is |\n|---|---|---|\n| host | host | Host |\n| app | app | App |\n| landing | landing | Static site |\n",
    )
    .unwrap();
    fs::write(
        root.join("product/plan.md"),
        "# Plan\n\n## Boundaries\n| From | To | Contract |\n|---|---|---|\n| app | host | contracts/wire.md, contracts/api/, schemas/*.json |\n\n## Runs\n| Run | Part | Slice | Stories | Needs |\n|---|---|---|---|---|\n| host-1 | host | 1 | H1 | - |\n| app-1 | app | 1 | A1 | host-1 |\n| landing-1 | landing | 1 | L1 | - |\n",
    )
    .unwrap();

    let cfg_without_cross = parse_verify_config(
        Some(&json!({
            "verify": {
                "paths": [
                    { "id": "host-e2e", "when": ["host/**"], "run": "echo host" },
                    { "id": "app-check", "when": ["app/**"], "run": "echo app" },
                    { "id": "landing-check", "when": ["landing/**"], "run": "echo landing" }
                ]
            }
        })),
        "pdd.json",
    );
    let cfg_with_cross = parse_verify_config(
        Some(&json!({
            "verify": {
                "paths": [
                    { "id": "host-e2e", "when": ["host/**"], "run": "echo host" },
                    { "id": "app-check", "when": ["app/**"], "run": "echo app" },
                    { "id": "landing-check", "when": ["landing/**"], "run": "echo landing" },
                    { "id": "cross-part-flow", "cross_part": true, "when": ["product/plan.md"], "run": "echo cross" }
                ]
            }
        })),
        "pdd.json",
    );
    let empty_proved: HashSet<String> = HashSet::new();

    // (label, changed_surfaces, touched_files, expected_required_in_focused, expected_exempt_in_non_focused)
    type GuardCase<'a> = (&'a str, &'a [&'a str], &'a [&'a str], bool, bool);
    let cases: &[GuardCase<'_>] = &[
        ("empty_diff", &[], &[], false, false),
        (
            "single_wired_host",
            &["host/a.py"],
            &["host/a.py"],
            false,
            false,
        ),
        (
            "single_wired_app",
            &["app/a.js"],
            &["app/a.js"],
            false,
            false,
        ),
        (
            "single_unwired_landing",
            &["landing/a.html"],
            &["landing/a.html"],
            false,
            true,
        ),
        (
            "two_wired_parts",
            &["host/a.py", "app/a.js"],
            &["host/a.py", "app/a.js"],
            true,
            false,
        ),
        (
            "mapped_plus_unattributed",
            &["host/a.py", "shared/util.py"],
            &["host/a.py", "shared/util.py"],
            true,
            false,
        ),
        (
            "only_unattributed",
            &["shared/util.py"],
            &["shared/util.py"],
            true,
            false,
        ),
        ("contract_exact", &[], &["contracts/wire.md"], true, false),
        (
            "contract_case_mismatch_not_triggered",
            &["host/a.py"],
            &["host/a.py", "contracts/Wire.md"],
            false,
            false,
        ),
        (
            "contract_dir_prefix",
            &[],
            &["contracts/api/v1.md"],
            true,
            false,
        ),
        ("contract_glob", &[], &["schemas/msg.json"], true, false),
        (
            "product_contracts_prefix",
            &[],
            &["product/contracts/x.md"],
            true,
            false,
        ),
        (
            "unwired_plus_contract_not_exempt",
            &["landing/a.html"],
            &["landing/a.html", "contracts/wire.md"],
            true,
            false,
        ),
        // Declared folder precedence: `app/vendor/host/parser.rs` belongs ONLY to `app/`
        // (does not falsely match `host` by interior segment name), while
        // `shared/app/parser.rs` belongs to NO declared folder (unattributed -> fail closed).
        (
            "declared_folder_precedence_nested_other_part_name",
            &["app/vendor/host/parser.rs"],
            &["app/vendor/host/parser.rs"],
            false,
            false,
        ),
        (
            "declared_folder_precedence_shared_subdir_is_unattributed",
            &["shared/app/parser.rs"],
            &["shared/app/parser.rs"],
            true,
            false,
        ),
    ];

    for (label, surfaces_s, touched_s, req_focused, exempt_non_focused) in cases {
        let surfaces: Vec<String> = surfaces_s.iter().map(|s| (*s).to_string()).collect();
        let touched: Vec<String> = touched_s.iter().map(|s| (*s).to_string()).collect();

        // Focused mode: missing-recipe and unexecuted-recipe must agree on whether
        // cross-part integration is required.
        let f_missing = inspect_multi_part_integration_guard_with_options(
            root,
            &cfg_without_cross,
            &MultiPartGuardOptions {
                executed_proved_ids: Some(&empty_proved),
                changed_surfaces: Some(&surfaces),
                touched_files: Some(&touched),
                matched_outcomes: None,
                focused: true,
                base_ref: None,
            },
        );
        let f_unexec = inspect_multi_part_integration_guard_with_options(
            root,
            &cfg_with_cross,
            &MultiPartGuardOptions {
                executed_proved_ids: Some(&empty_proved),
                changed_surfaces: Some(&surfaces),
                touched_files: Some(&touched),
                matched_outcomes: None,
                focused: true,
                base_ref: None,
            },
        );
        assert_eq!(
            !f_missing.covered(),
            *req_focused,
            "focused missing-recipe mismatch on {label}: {:?}",
            f_missing.reasons()
        );
        assert_eq!(
            !f_unexec.covered(),
            *req_focused,
            "focused unexecuted-recipe mismatch on {label}: {:?}",
            f_unexec.reasons()
        );

        // Non-focused mode with non-empty surfaces: missing-recipe and unexecuted-recipe
        // must obey the exact same exemption decision.
        if !surfaces.is_empty() {
            let nf_missing = inspect_multi_part_integration_guard_with_options(
                root,
                &cfg_without_cross,
                &MultiPartGuardOptions {
                    executed_proved_ids: Some(&empty_proved),
                    changed_surfaces: Some(&surfaces),
                    touched_files: Some(&touched),
                    matched_outcomes: None,
                    focused: false,
                    base_ref: None,
                },
            );
            let nf_unexec = inspect_multi_part_integration_guard_with_options(
                root,
                &cfg_with_cross,
                &MultiPartGuardOptions {
                    executed_proved_ids: Some(&empty_proved),
                    changed_surfaces: Some(&surfaces),
                    touched_files: Some(&touched),
                    matched_outcomes: None,
                    focused: false,
                    base_ref: None,
                },
            );
            assert_eq!(
                nf_missing.covered(),
                *exempt_non_focused,
                "non-focused missing-recipe exemption mismatch on {label}: {:?}",
                nf_missing.reasons()
            );
            assert_eq!(
                nf_unexec.covered(),
                *exempt_non_focused,
                "non-focused unexecuted-recipe exemption mismatch on {label}: {:?}",
                nf_unexec.reasons()
            );
        }
    }

    // Empty `## Boundaries` table (no wired parts declared): non-focused single-part
    // diffs must NOT be silently exempted either with or without an explicit recipe.
    let dir_empty_b = tempfile::tempdir().unwrap();
    let root_eb = dir_empty_b.path();
    fs::create_dir_all(root_eb.join("product")).unwrap();
    fs::write(
        root_eb.join("product/map.md"),
        "# Demo\n\n## Parts\n| Part | Folder | What it is |\n|---|---|---|\n| host | host | Host |\n| landing | landing | Static site |\n",
    )
    .unwrap();
    fs::write(
        root_eb.join("product/plan.md"),
        "# Plan\n\n## Runs\n| Run | Part | Slice | Stories | Needs |\n|---|---|---|---|---|\n| host-1 | host | 1 | H1 | - |\n| landing-1 | landing | 1 | L1 | - |\n",
    )
    .unwrap();
    let landing_surf = vec!["landing/a.html".to_string()];
    for (cfg_label, cfg) in [
        ("without_recipe", &cfg_without_cross),
        ("with_recipe", &cfg_with_cross),
    ] {
        let res = inspect_multi_part_integration_guard_with_options(
            root_eb,
            cfg,
            &MultiPartGuardOptions {
                executed_proved_ids: Some(&empty_proved),
                changed_surfaces: Some(&landing_surf),
                touched_files: Some(&landing_surf),
                matched_outcomes: None,
                focused: false,
                base_ref: None,
            },
        );
        assert!(
            res.applicable() && !res.covered(),
            "empty-boundaries non-focused {cfg_label} must require integration: {:?}",
            res.reasons()
        );
    }
}

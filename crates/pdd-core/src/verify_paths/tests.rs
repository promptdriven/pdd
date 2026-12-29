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
        bad.warnings()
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
fn leftover_root_pdd_bindings_json_is_excluded_from_production_surfaces() {
    for path in ["pdd-bindings.json", "PDD-BINDINGS.JSON"] {
        assert!(
            !is_production_surface_file(path),
            "leftover root {path} must not count as a production surface"
        );
    }
    assert!(
        is_production_surface_file("sub/pdd-bindings.json"),
        "non-root pdd-bindings.json must remain a production surface"
    );

    let src_only_cfg = parse_verify_config(
        Some(&json!({
            "verify": {
                "paths": [{"id": "src", "when": ["src/**"], "run": "true"}]
            }
        })),
        "pdd.json",
    );
    assert!(src_only_cfg.errors().is_empty());

    let bindings_only = match_verify_paths(&src_only_cfg, &["pdd-bindings.json".to_string()]);
    assert!(bindings_only.matched().is_empty());
    assert!(bindings_only.changed_surfaces().is_empty());
    assert!(bindings_only.unmapped_surfaces().is_empty());
}

#[test]
fn github_automation_files_are_excluded_from_default_surfaces_but_still_match_explicit_recipes() {
    for path in [
        ".github/workflows/ci.yml",
        ".github/workflows/CODEOWNERS",
        ".github/actions/setup/action.yml",
        ".github/scripts/helper.py",
        ".github/scripts/check.sh",
        ".github/CODEOWNERS",
        ".github/codeowners",
        ".github/dependabot.yml",
        ".github/ISSUE_TEMPLATE/bug.md",
        ".github/ISSUE_TEMPLATE/config.yml",
        ".github/PULL_REQUEST_TEMPLATE.md",
        ".github/PULL_REQUEST_TEMPLATE/default.md",
        ".GITHUB/WORKFLOWS/RELEASE.YML",
        "CODEOWNERS",
        "docs/CODEOWNERS",
    ] {
        assert!(
            !is_production_surface_file(path),
            "root .github/** and CODEOWNERS must not be default production surfaces: {path}"
        );
    }

    for path in [
        "src/unmapped.py",
        "src/CODEOWNERS",
        "sub/.github/CODEOWNERS",
        "sub/.github/workflows/ci.yml",
        "CODEOWNERS.bak",
        "requirements.txt",
        "CMakeLists.txt",
        "package.json",
    ] {
        assert!(
            is_production_surface_file(path),
            "production/runtime or non-root paths must remain production surfaces: {path}"
        );
    }

    // Without an explicit .github/** recipe, .github/** edits produce empty changed/unmapped surfaces.
    let src_only_cfg = parse_verify_config(
        Some(&json!({
            "verify": {
                "paths": [{"id": "src", "when": ["src/**"], "run": "true"}]
            }
        })),
        "pdd.json",
    );
    assert!(src_only_cfg.errors().is_empty());

    let github_only = match_verify_paths(
        &src_only_cfg,
        &[
            ".github/workflows/ci.yml".to_string(),
            ".github/scripts/helper.py".to_string(),
            ".github/actions/foo/action.yml".to_string(),
            ".github/dependabot.yml".to_string(),
            ".github/ISSUE_TEMPLATE/bug.md".to_string(),
        ],
    );
    assert!(github_only.matched().is_empty());
    assert!(github_only.changed_surfaces().is_empty());
    assert!(github_only.unmapped_surfaces().is_empty());

    // Mapped src file + .github/** files -> matches src recipe, no unmapped surfaces.
    let mixed_mapped = match_verify_paths(
        &src_only_cfg,
        &[
            "src/app.py".to_string(),
            ".github/workflows/ci.yml".to_string(),
            ".github/scripts/check.sh".to_string(),
        ],
    );
    assert_eq!(mixed_mapped.matched().len(), 1);
    assert_eq!(mixed_mapped.matched()[0].recipe().id(), "src");
    assert_eq!(mixed_mapped.changed_surfaces(), &["src/app.py"]);
    assert!(mixed_mapped.unmapped_surfaces().is_empty());

    // Genuine unmapped production file alongside .github/** -> still fails closed.
    let mixed_unmapped = match_verify_paths(
        &src_only_cfg,
        &[
            "lib/unmapped.py".to_string(),
            ".github/workflows/ci.yml".to_string(),
        ],
    );
    assert!(mixed_unmapped.matched().is_empty());
    assert_eq!(mixed_unmapped.changed_surfaces(), &["lib/unmapped.py"]);
    assert_eq!(mixed_unmapped.unmapped_surfaces(), &["lib/unmapped.py"]);

    // Explicit verify.paths glob targeting .github/scripts/** STILL matches that recipe.
    let explicit_cfg = parse_verify_config(
        Some(&json!({
            "verify": {
                "paths": [
                    {"id": "src", "when": ["src/**"], "run": "true"},
                    {"id": "ci-scripts", "when": [".github/scripts/**"], "run": "true"}
                ]
            }
        })),
        "pdd.json",
    );
    assert!(explicit_cfg.errors().is_empty());

    let matched_ci = match_verify_paths(
        &explicit_cfg,
        &[
            ".github/workflows/ci.yml".to_string(),
            ".github/scripts/helper.py".to_string(),
        ],
    );
    assert_eq!(matched_ci.matched().len(), 1);
    assert_eq!(matched_ci.matched()[0].recipe().id(), "ci-scripts");
    assert_eq!(
        matched_ci.matched()[0].matched_files(),
        &[".github/scripts/helper.py"]
    );
    assert!(matched_ci.changed_surfaces().is_empty());
    assert!(matched_ci.unmapped_surfaces().is_empty());
}

#[test]
fn verify_test_paths_parses_validates_and_matches_globs() {
    let valid = parse_verify_config(
        Some(&json!({
            "verify": {
                "test": "python3 -m unittest discover -s host/tests",
                "test_paths": ["host/**", "pyproject.toml"]
            }
        })),
        "pdd.json",
    );
    assert_eq!(valid.load_status(), &VerifyLoadStatus::Ok);
    assert!(valid.errors().is_empty(), "{:?}", valid.errors());
    assert_eq!(valid.test_paths(), &["host/**", "pyproject.toml"]);
    assert!(valid.matches_test_paths(&["host/server.py".to_string()]));
    assert!(valid.matches_test_paths(&["./pyproject.toml".to_string()]));
    assert!(!valid.matches_test_paths(&["infra/main.tf".to_string(), "app/Main.kt".to_string()]));
    assert!(!valid.matches_test_paths(&[]));

    // Omitted test_paths stays unscoped (matches any touched file set).
    let unscoped = parse_verify_config(
        Some(&json!({ "verify": { "test": "npm test" } })),
        "pdd.json",
    );
    assert!(unscoped.test_paths().is_empty());
    assert!(unscoped.matches_test_paths(&["infra/main.tf".to_string()]));
    assert!(unscoped.matches_test_paths(&[]));

    // Invalid forms fail closed with explicit schema errors.
    for bad_val in [
        json!([]),
        json!("host/**"),
        json!([""]),
        json!([123]),
        json!([format!("a/{}", "x".repeat(600))]),
    ] {
        let bad = parse_verify_config(
            Some(&json!({ "verify": { "test": "true", "test_paths": bad_val } })),
            "pdd.json",
        );
        assert_eq!(bad.load_status(), &VerifyLoadStatus::Invalid, "{bad_val:?}");
        assert!(
            bad.errors().iter().any(|e| e.contains("verify.test_paths")),
            "{bad_val:?}: {:?}",
            bad.errors()
        );
    }
}

#[test]
fn untiered_verify_path_defaults_to_simulated_never_real_host() {
    assert_eq!(classify_verify_path_tier(None, None), "simulated");
    assert_eq!(
        classify_verify_path_tier(None, Some("custom-smoke")),
        "simulated"
    );
    assert_eq!(classify_verify_path_tier(None, Some("unit")), "simulated");
    assert_eq!(
        classify_verify_path_tier(None, Some("real-host")),
        "real-host"
    );
    assert_eq!(
        classify_verify_path_tier(None, Some("integration")),
        "real-host"
    );
    assert_eq!(classify_verify_path_tier(None, Some("e2e")), "real-host");
    assert_eq!(
        classify_verify_path_tier(Some("real-host"), None),
        "real-host"
    );
    assert_eq!(
        classify_verify_path_tier(Some("simulated"), Some("integration")),
        "simulated"
    );
    assert_eq!(
        classify_verify_path_tier(None, Some("break-it")),
        "adversarial"
    );

    let cfg = parse_verify_config(
        Some(&json!({
            "verify": {
                "paths": [
                    {
                        "id": "cli-smoke",
                        "when": ["src/**"],
                        "run": ".venv/bin/python -m pytest -q tests/test_cli.py",
                        "needs": []
                    }
                ]
            }
        })),
        "pdd.json",
    );
    assert!(cfg.errors().is_empty(), "{:?}", cfg.errors());
    let recipe = &cfg.paths()[0];
    assert_eq!(classify_recipe_tier(recipe), "simulated");

    let summary = summarize_proof_tiers(
        None,
        &[ProofTierPathInput {
            id: recipe.id(),
            tier: Some(classify_recipe_tier(recipe)),
            scope: recipe.scope(),
            status: "proved",
        }],
    );
    assert_eq!(summary.simulated().status(), "Proved");
    assert_eq!(summary.simulated().runs(), &["cli-smoke".to_string()]);
    assert_eq!(summary.real_host().status(), "Not proved");
    assert!(summary.real_host().runs().is_empty());
    assert_eq!(summary.adversarial().status(), "Not proved");
}

#[test]
fn detect_host_capabilities_probes_bare_cli_tools_on_path_case_insensitively() {
    let dir = tempfile::tempdir().unwrap();
    let bin = dir.path().join("bin");
    fs::create_dir_all(&bin).unwrap();

    let make_bin = |name: &str, executable: bool| {
        let p = bin.join(name);
        #[cfg(unix)]
        if executable {
            crate::test_executable::write_executable(&p, "#!/bin/sh\nexit 0\n", 0o755);
        } else {
            use std::os::unix::fs::PermissionsExt;
            fs::write(&p, "#!/bin/sh\nexit 0\n").unwrap();
            fs::set_permissions(&p, fs::Permissions::from_mode(0o644)).unwrap();
        }
        #[cfg(not(unix))]
        {
            fs::write(&p, "#!/bin/sh\nexit 0\n").unwrap();
            let _ = executable;
        }
    };
    make_bin("cargo", true);
    make_bin("node", true);
    make_bin("mock-tool", true);
    make_bin("nonexec-tool", false);

    let bin_str = bin.to_string_lossy().into_owned();
    let needs: Vec<String> = vec![
        "cargo",
        "node",
        "mock-tool",
        "no-such-cli-tool-xyz",
        "unknown:cap",
        "../bin/sh",
        "..\\bin\\sh",
        ".",
        "..",
    ]
    .into_iter()
    .map(String::from)
    .collect();

    for path_key in ["PATH", "Path"] {
        let mut env_map = HashMap::new();
        env_map.insert(path_key.to_string(), bin_str.clone());
        let caps = detect_host_capabilities(&needs, Some(&env_map));
        assert_eq!(caps.checked().get("cargo"), Some(&true), "key={path_key}");
        assert_eq!(caps.checked().get("node"), Some(&true), "key={path_key}");
        assert_eq!(
            caps.checked().get("mock-tool"),
            Some(&true),
            "key={path_key}"
        );
        assert_eq!(
            caps.checked().get("no-such-cli-tool-xyz"),
            Some(&false),
            "key={path_key}"
        );
        assert_eq!(
            caps.checked().get("unknown:cap"),
            Some(&false),
            "key={path_key}"
        );
        assert_eq!(
            caps.checked().get("../bin/sh"),
            Some(&false),
            "key={path_key}"
        );
        assert_eq!(
            caps.checked().get("..\\bin\\sh"),
            Some(&false),
            "key={path_key}"
        );
        assert_eq!(caps.checked().get("."), Some(&false), "key={path_key}");
        assert_eq!(caps.checked().get(".."), Some(&false), "key={path_key}");
    }

    #[cfg(unix)]
    {
        let mut env_map = HashMap::new();
        env_map.insert("PATH".to_string(), bin_str.clone());
        let caps = detect_host_capabilities(&["nonexec-tool".to_string()], Some(&env_map));
        assert_eq!(caps.checked().get("nonexec-tool"), Some(&false));
    }

    // Isolated empty env without PATH returns false (does not leak host PATH).
    let empty_env = HashMap::new();
    let isolated = detect_host_capabilities(&["cargo".to_string()], Some(&empty_env));
    assert_eq!(isolated.checked().get("cargo"), Some(&false));

    // Explicit PDD_CAPABILITIES negation still overrides PATH discovery.
    let mut negated_env = HashMap::new();
    negated_env.insert("PATH".to_string(), bin_str);
    negated_env.insert("PDD_CAPABILITIES".to_string(), "!cargo".to_string());
    let negated = detect_host_capabilities(&["cargo".to_string()], Some(&negated_env));
    assert_eq!(negated.checked().get("cargo"), Some(&false));
}

#[test]
fn validates_timeout_and_compatibility_in_project_config() {
    let config = validate_verify_config(
        &serde_json::json!({"verify": {"timeout_minutes": 25, "paths": [
            {"id": "legacy", "when": ["src/**"], "run": "echo legacy", "tier": "local-live"}
        ], "formal_command": "echo formal"}}),
        "pdd.json",
    );
    assert!(config.errors().is_empty());
    assert_eq!(config.timeout_minutes(), Some(25));
    assert_eq!(config.formal_command(), Some("echo formal"));
    assert_eq!(config.checks()[0].tier(), Some("local-live"));

    for timeout in [0, 121] {
        let config = validate_verify_config(
            &serde_json::json!({"verify": {"timeout_minutes": timeout}}),
            "pdd.json",
        );
        assert_eq!(config.load_status(), &VerifyLoadStatus::Invalid);
        assert!(config.errors()[0].contains("verify.timeout_minutes"));
    }
}

#[test]
fn retired_recipes_warn_without_disabling_active_checks_or_accepting_typos() {
    let config = parse_verify_config(
        Some(
            &json!({"verify":{"test":"true","report":"proof.json","perf":[],"external":[],"mutation_command":"false","integration_exclude_parts":[]}}),
        ),
        "pdd.json",
    );
    assert_eq!(config.warnings().len(), 5);
    assert!(config.errors().is_empty());
    assert_eq!(config.test_cmd(), Some("true"));
    let typo = parse_verify_config(Some(&json!({"verify":{"test_path":[]}})), "pdd.json");
    assert_eq!(typo.load_status(), &VerifyLoadStatus::Invalid);
}

#[test]
fn verify_required_tiers_parses_validates_and_formats_tiers_line() {
    let valid = parse_verify_config(
        Some(&json!({
            "verify": {
                "test": "cargo test",
                "required_tiers": ["Real-Host", "adversarial"]
            }
        })),
        "pdd.json",
    );
    assert!(valid.errors().is_empty(), "{:?}", valid.errors());
    assert_eq!(
        valid.required_tiers(),
        &["real-host".to_string(), "adversarial".to_string()]
    );

    for bad in [
        json!({"verify": {"required_tiers": []}}),
        json!({"verify": {"required_tiers": "real-host"}}),
        json!({"verify": {"required_tiers": ["unknown-tier"]}}),
        json!({"verify": {"required_tiers": ["real-host", "real-host"]}}),
    ] {
        let cfg = parse_verify_config(Some(&bad), "pdd.json");
        assert!(
            cfg.errors().iter().any(|e| e.contains("required_tiers")),
            "{bad:?}: {:?}",
            cfg.errors()
        );
    }

    let with_local_live = summarize_proof_tiers(
        Some(&ProofTierTestInput {
            command: "cargo test",
            ok: true,
            timed_out: false,
        }),
        &[
            ProofTierPathInput {
                id: "sandbox-live",
                tier: Some("local-live"),
                scope: None,
                status: "proved",
            },
            ProofTierPathInput {
                id: "api-real",
                tier: Some("real-host"),
                scope: None,
                status: "proved",
            },
        ],
    );
    assert_eq!(with_local_live.status_for("simulated"), "Proved");
    assert_eq!(with_local_live.status_for("local-live"), "Proved");
    assert_eq!(with_local_live.status_for("real-host"), "Proved");
    assert_eq!(with_local_live.status_for("adversarial"), "Not proved");
    assert_eq!(
        format_proof_tiers_line(&with_local_live),
        "Proof tiers: simulated=Proved, local-live=Proved, real-host run=Proved, adversarial run=Not proved"
    );
}

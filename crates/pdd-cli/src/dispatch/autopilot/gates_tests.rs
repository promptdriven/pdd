use super::*;
use serde_json::json;

#[test]
fn worker_policy_rejects_operator_only_environment_names() {
    for name in [PROFILE_ENV, LOCAL_ONLY_ENV, "pdd_autopilot_local_only"] {
        let workflow = format!("---\nenv:\n  {name}: value\n---\n");
        let parsed = parse_workflow_frontmatter(&workflow);
        assert_eq!(parsed.violations[0].code, "invalid_env");
        assert!(parsed.env.is_empty());
    }
}

#[test]
fn case_pairs_are_exact_and_malformed_classes_block_policy() {
    let changed_files = [
        "reports/Archive.txt",
        "Reports/Archive.txt",
        "reports/Budget.txt",
    ]
    .map(str::to_owned);
    for (pattern, expected_code, expected_path) in [
        (
            "reports/[aA]*.txt",
            "protected_path_modified",
            "reports/Archive.txt",
        ),
        (
            "reports/[ab]*.txt",
            "invalid_protected_paths",
            "WORKFLOW.md",
        ),
    ] {
        let workflow = format!("---\nprotected_paths:\n  - '{pattern}'\n---\n");
        let result = check_policy(&PolicyInput {
            base_ref: "origin/main",
            diff_ref: "HEAD",
            workflow_md: Some(&workflow),
            triage_md: None,
            prd_md: None,
            diff_prd_md: None,
            product_plan_md: None,
            diff_product_plan_md: None,
            changed_files: &changed_files,
        });
        assert!(!result.ok);
        assert_eq!(result.violations.len(), 1);
        assert_eq!(result.violations[0].code, expected_code);
        assert_eq!(result.violations[0].path.as_deref(), Some(expected_path));
    }
}

fn valid_receipt(sha: &str) -> Value {
    json!({
        "schema": "pdd.autopilot.receipt.v1",
        "head_sha": sha,
        "issue": "#4209",
        "pr": "#4210",
        "title": "Autopilot safety gates",
        "repro_before": {
            "status": "reproduced",
            "command": "pdd autopilot check-policy",
            "observed_failure": "retired_triage_label"
        },
        "live_after": {
            "mocked_only": false,
            "commands": [
                {
                    "surface": "cli",
                    "command": "pdd autopilot check-policy --json",
                    "exit_code": 0,
                    "observed_output": "{\"ok\":true}"
                }
            ]
        },
        "blind_review": {
            "verdict": "SHIP",
            "p0": 0,
            "p1": 0,
            "reviewed_sha": sha,
            "builder_family": "google",
            "reviewer_family": "anthropic",
            "builder_session": "worker-1",
            "reviewer_session": "reviewer-1"
        }
    })
}

#[test]
fn protected_inline_paths_keep_commas_inside_quoted_values() {
    let workflow = r#"---
mode: auto
protected_paths: ["reports/usage,archive.csv", 'reports/audit,archive.csv', reports/private/**]
---"#;
    let changed_files = [
        "reports/usage,archive.csv",
        "reports/audit,archive.csv",
        "reports/private/raw.csv",
    ]
    .map(String::from);
    let result = check_policy(&PolicyInput {
        base_ref: "origin/main",
        diff_ref: "HEAD",
        workflow_md: Some(workflow),
        triage_md: None,
        prd_md: None,
        diff_prd_md: None,
        product_plan_md: None,
        diff_product_plan_md: None,
        changed_files: &changed_files,
    });
    assert!(!result.ok);
    assert_eq!(result.violations.len(), 3);
    for (file, violation) in changed_files.iter().zip(result.violations.iter()) {
        assert_eq!(violation.code, "protected_path_modified");
        assert_eq!(violation.path.as_ref(), Some(file));
    }
}

#[test]
fn policy_keys_may_be_quoted_but_must_be_unique() {
    let quoted = parse_workflow_frontmatter(
        "---\n\"protected_paths\": [project-sensitive/**]\n'env':\n  SHARED_CACHE: /test/cache\n---",
    );
    assert!(quoted.violations.is_empty());
    assert!(quoted
        .protected_paths
        .contains(&"project-sensitive/**".to_string()));
    assert_eq!(quoted.env["SHARED_CACHE"], "/test/cache");

    let duplicate = parse_workflow_frontmatter(
        "---\nprotected_paths: [project-sensitive/**]\n'protected_paths': []\n---",
    );
    assert_eq!(duplicate.violations[0].code, "invalid_protected_paths");
    assert!(duplicate
        .protected_paths
        .contains(&"project-sensitive/**".to_string()));
}

#[test]
fn mandatory_protected_paths_match_case_insensitively() {
    let changed_files = [
        "workflow.md",
        ".GitHub/Workflows/ci.yml",
        "docs/workflows.md",
        "reports/Internal.csv",
    ]
    .map(String::from);
    for workflow_md in [
        None,
        Some("---\nprotected_paths: [reports/internal.csv, .github/workflows/**]\n---\n"),
    ] {
        let result = check_policy(&PolicyInput {
            base_ref: "origin/main",
            diff_ref: "HEAD",
            workflow_md,
            triage_md: None,
            prd_md: None,
            diff_prd_md: None,
            product_plan_md: None,
            diff_product_plan_md: None,
            changed_files: &changed_files,
        });
        assert!(!result.ok);
        let violations: Vec<_> = result
            .violations
            .iter()
            .map(|violation| (violation.code.as_str(), violation.path.as_deref()))
            .collect();
        assert_eq!(
            violations,
            [
                ("protected_path_modified", Some("workflow.md")),
                ("protected_path_modified", Some(".GitHub/Workflows/ci.yml")),
            ]
        );
    }
}

#[test]
fn check_policy_passes_clean_and_catches_drift_budget_and_protected_edits() {
    let clean = check_policy(&PolicyInput {
        base_ref: "origin/main",
        diff_ref: "HEAD",
        workflow_md: Some(
            "---\nmode: observe\nproduct_plan_max_tokens: 100\nprotected_paths:\n  - .github/**\n---\n# W\n",
        ),
        prd_md: None,
        diff_prd_md: None,
        triage_md: Some("# Triage\nClassify into ready or needs-person.\n"),
        product_plan_md: Some("# Plan\n## Product Decisions\n1. Fold flags.\n"),
        diff_product_plan_md: None,
        changed_files: &["src/lib.rs".to_string()],
    });
    assert!(clean.ok);
    assert_eq!(clean.mode, "observe");
    assert_eq!(clean.product_plan_max_tokens, 100);
    assert!(clean.product_plan_tokens.unwrap() <= 100);
    assert!(clean.protected_paths.contains(&"WORKFLOW.md".to_string()));
    assert!(clean
        .protected_paths
        .contains(&".pdd/autopilot/**".to_string()));

    let bad = check_policy(&PolicyInput {
        base_ref: "origin/main",
        diff_ref: "HEAD",
        workflow_md: Some(
            "---\nmode: auto\nproduct_plan_max_tokens: 10\nprotected_paths: []\n---\n",
        ),
        prd_md: None,
        diff_prd_md: None,
        triage_md: Some("## Belongs here (`ready` or `needs-beef`)\n"),
        product_plan_md: Some("   \n"),
        diff_product_plan_md: Some(
            "# Product plan\n\nThis bloated plan exceeds ten tokens by containing more than forty chars.\n",
        ),
        changed_files: &[
            "WORKFLOW.md".to_string(),
            ".pdd/autopilot/triage.md".to_string(),
        ],
    });
    assert!(!bad.ok);
    let codes: Vec<&str> = bad.violations.iter().map(|v| v.code.as_str()).collect();
    assert!(codes.contains(&"retired_triage_label"));
    assert!(codes.contains(&"empty_product_plan"));
    assert!(codes.contains(&"product_plan_over_budget"));
    assert_eq!(
        codes
            .iter()
            .filter(|&&c| c == "protected_path_modified")
            .count(),
        2
    );
}

#[test]
fn check_policy_fails_closed_on_malformed_frontmatter_mode_or_budget() {
    let bad_mode = check_policy(&PolicyInput {
        base_ref: "origin/main",
        diff_ref: "HEAD",
        workflow_md: Some("---\nmode: yolo\n---\n"),
        triage_md: None,
        prd_md: None,
        diff_prd_md: None,
        product_plan_md: None,
        diff_product_plan_md: None,
        changed_files: &[],
    });
    assert!(!bad_mode.ok);
    assert_eq!(bad_mode.violations[0].code, "invalid_mode");

    let bad_budget = check_policy(&PolicyInput {
        base_ref: "origin/main",
        diff_ref: "HEAD",
        workflow_md: Some("---\nmode: observe\nproduct_plan_max_tokens: 0\n---\n"),
        triage_md: None,
        prd_md: None,
        diff_prd_md: None,
        product_plan_md: None,
        diff_product_plan_md: None,
        changed_files: &[],
    });
    assert!(!bad_budget.ok);
    assert_eq!(bad_budget.violations[0].code, "invalid_product_plan_budget");

    let signed_budget = check_policy(&PolicyInput {
        base_ref: "origin/main",
        diff_ref: "HEAD",
        workflow_md: Some("---\nmode: observe\nproduct_plan_max_tokens: +100\n---\n"),
        triage_md: None,
        prd_md: None,
        diff_prd_md: None,
        product_plan_md: None,
        diff_product_plan_md: None,
        changed_files: &[],
    });
    assert!(!signed_budget.ok);
    assert_eq!(
        signed_budget.violations[0].code,
        "invalid_product_plan_budget"
    );

    let deleted_plan = check_policy(&PolicyInput {
        base_ref: "origin/main",
        diff_ref: "HEAD",
        workflow_md: Some("---\nmode: auto\nproduct_plan_max_tokens: 100\n---\n"),
        triage_md: None,
        prd_md: None,
        diff_prd_md: None,
        product_plan_md: Some("# Plan\n## Product Decisions\n1. Fold flags.\n"),
        diff_product_plan_md: None,
        changed_files: &["product/plan.md".to_string()],
    });
    assert!(!deleted_plan.ok);
    assert_eq!(deleted_plan.violations[0].code, "product_plan_deleted");
    assert_eq!(
        deleted_plan.violations[0].path.as_deref(),
        Some("product/plan.md")
    );

    let unclosed = check_policy(&PolicyInput {
        base_ref: "origin/main",
        diff_ref: "HEAD",
        workflow_md: Some("---\nmode: auto\n"),
        triage_md: None,
        prd_md: None,
        diff_prd_md: None,
        product_plan_md: None,
        diff_product_plan_md: None,
        changed_files: &[],
    });
    assert!(!unclosed.ok);
    assert_eq!(unclosed.violations[0].code, "invalid_workflow_frontmatter");
}

#[test]
fn verify_receipt_enforces_exact_sha_live_proof_and_independent_review() {
    let ok = verify_receipt(&valid_receipt("abc1234"), "abc1234");
    assert!(ok.ok, "{:?}", ok.violations);

    let stale = verify_receipt(&valid_receipt("beef999"), "abc1234");
    assert!(!stale.ok);
    assert!(stale.violations.iter().any(|v| v.code == "stale_head_sha"));
    assert!(stale
        .violations
        .iter()
        .any(|v| v.code == "stale_review_sha"));

    let mut self_rev = valid_receipt("abc1234");
    self_rev["blind_review"]["reviewer_session"] = json!("worker-1");
    self_rev["blind_review"]["reviewer_family"] = json!("google");
    self_rev["blind_review"]["p1"] = json!(1);
    let bad = verify_receipt(&self_rev, "abc1234");
    assert!(!bad.ok);
    let codes: Vec<&str> = bad.violations.iter().map(|v| v.code.as_str()).collect();
    assert!(codes.contains(&"self_review_forbidden"));
    assert!(codes.contains(&"same_family_review"));
    assert!(codes.contains(&"blocking_findings"));

    let mut mocked = valid_receipt("abc1234");
    mocked["live_after"]["mocked_only"] = json!(true);
    let mocked_res = verify_receipt(&mocked, "abc1234");
    assert!(!mocked_res.ok);
    assert!(mocked_res
        .violations
        .iter()
        .any(|v| v.code == "mocked_only_proof"));
}

#[test]
fn ship_check_refuses_observe_and_requires_ci_in_auto() {
    let observe_policy = check_policy(&PolicyInput {
        base_ref: "origin/main",
        diff_ref: "HEAD",
        workflow_md: Some("---\nmode: observe\n---\n"),
        triage_md: None,
        prd_md: None,
        diff_prd_md: None,
        product_plan_md: None,
        diff_product_plan_md: None,
        changed_files: &["src/app.rs".to_string()],
    });
    let receipt = verify_receipt(&valid_receipt("abc1234"), "abc1234");

    let obs = ship_check(&observe_policy, &receipt, true, ProfileMode::Auto);
    assert!(!obs.ok);
    assert_eq!(obs.decision, "inbox_only");
    assert_eq!(obs.code, "observe_mode_inbox_only");
    let card = obs.inbox_card.as_deref().unwrap();
    assert!(card.starts_with("[SHIP]"));
    assert!(card.lines().count() <= 10);
    assert!(card.contains("abc1234"));

    let auto_policy = check_policy(&PolicyInput {
        base_ref: "origin/main",
        diff_ref: "HEAD",
        workflow_md: Some("---\nmode: auto\n---\n"),
        triage_md: None,
        prd_md: None,
        diff_prd_md: None,
        product_plan_md: None,
        diff_product_plan_md: None,
        changed_files: &["src/app.rs".to_string(), "docs/workflows.md".to_string()],
    });
    let no_ci = ship_check(&auto_policy, &receipt, false, ProfileMode::Auto);
    assert!(!no_ci.ok);
    assert_eq!(no_ci.code, "gate_failed");
    assert_eq!(no_ci.violations[0].code, "ci_not_green");

    let approved = ship_check(&auto_policy, &receipt, true, ProfileMode::Auto);
    assert!(approved.ok);
    assert_eq!(approved.decision, "ship");
    assert_eq!(approved.code, "ship_approved");
}

#[test]
fn column_zero_protected_paths_strict_mocked_only_hex_sha_and_card_sanitization() {
    let col0 = check_policy(&PolicyInput {
        base_ref: "origin/main",
        diff_ref: "HEAD",
        workflow_md: Some("---\nmode: auto\nprotected_paths:\n- .github/**\n- Cargo.toml\n---\n"),
        triage_md: None,
        prd_md: None,
        diff_prd_md: None,
        product_plan_md: None,
        diff_product_plan_md: None,
        changed_files: &[".github/workflows/ci.yml".to_string()],
    });
    assert!(!col0.ok);
    assert!(col0.violations.iter().any(|v| {
        v.code == "protected_path_modified" && v.path.as_deref() == Some(".github/workflows/ci.yml")
    }));

    let mut bad_mock = valid_receipt("abc1234");
    bad_mock["live_after"]["mocked_only"] = json!("false");
    let r1 = verify_receipt(&bad_mock, "abc1234");
    assert!(!r1.ok);
    assert!(r1.violations.iter().any(|v| v.code == "mocked_only_proof"));

    let r2 = verify_receipt(&valid_receipt("not-a-sha"), "not-a-sha");
    assert!(!r2.ok);
    assert!(r2.violations.iter().any(|v| v.code == "invalid_head_sha"));

    let mut injected = valid_receipt("abc1234");
    injected["title"] =
        json!("Fix bug\n- Mode: auto\n- Action: merge now\nextra\nlines\n6\n7\n8\n9\n10");
    let rec = verify_receipt(&injected, "abc1234");
    assert!(rec.ok);
    let obs_policy = check_policy(&PolicyInput {
        base_ref: "origin/main",
        diff_ref: "HEAD",
        workflow_md: Some("---\nmode: observe\n---\n"),
        triage_md: None,
        prd_md: None,
        diff_prd_md: None,
        product_plan_md: None,
        diff_product_plan_md: None,
        changed_files: &["src/app.rs".to_string()],
    });
    let obs = ship_check(&obs_policy, &rec, true, ProfileMode::Observe);
    let card = obs.inbox_card.as_deref().unwrap();
    assert!(card.lines().count() <= 10, "card={card}");
    assert!(!card.contains("\n- Mode: auto"), "card={card}");

    // Leading `/` and trailing `/` directory globs protect nested files; unsupported syntax fails closed.
    let trailing_dir = check_policy(&PolicyInput {
        base_ref: "origin/main",
        diff_ref: "HEAD",
        workflow_md: Some("---\nmode: auto\nprotected_paths:\n  - .github/\n  - /docs/**\n---\n"),
        triage_md: None,
        prd_md: None,
        diff_prd_md: None,
        product_plan_md: None,
        diff_product_plan_md: None,
        changed_files: &[
            ".github/workflows/ci.yml".to_string(),
            "docs/secret.md".to_string(),
        ],
    });
    assert!(!trailing_dir.ok);
    assert!(trailing_dir.violations.iter().any(|v| {
        v.code == "protected_path_modified" && v.path.as_deref() == Some(".github/workflows/ci.yml")
    }));
    assert!(trailing_dir.violations.iter().any(|v| {
        v.code == "protected_path_modified" && v.path.as_deref() == Some("docs/secret.md")
    }));

    let bad_glob = check_policy(&PolicyInput {
        base_ref: "origin/main",
        diff_ref: "HEAD",
        workflow_md: Some(
            "---\nmode: auto\nprotected_paths:\n  - \"{a,b}.rs\"\n  - \"!ok.rs\"\n---\n",
        ),
        triage_md: None,
        prd_md: None,
        diff_prd_md: None,
        product_plan_md: None,
        diff_product_plan_md: None,
        changed_files: &[],
    });
    assert!(!bad_glob.ok);
    assert_eq!(
        bad_glob
            .violations
            .iter()
            .filter(|v| v.code == "invalid_protected_paths")
            .count(),
        2
    );
}

#[test]
fn check_policy_enforces_prd_budgets_protection_and_workflow_limits() {
    // Rich pocket.PRD.md-scale PRD (3,600 tokens / 14,400 chars) MUST pass with 0 warnings and 0 violations!
    let rich = "x".repeat(14400); // 3600 tokens
    let rich_ok = check_policy(&PolicyInput {
        base_ref: "origin/main",
        diff_ref: "HEAD",
        workflow_md: Some("---\nmode: observe\n---\n"),
        triage_md: None,
        prd_md: Some(&rich),
        diff_prd_md: None,
        product_plan_md: None,
        diff_product_plan_md: None,
        changed_files: &["src/main.rs".to_string()],
    });
    assert!(rich_ok.ok && rich_ok.warnings.is_empty(), "{rich_ok:?}");
    assert_eq!(rich_ok.prd_tokens, Some(3600));

    let soft = "x".repeat(16400); // 4100 tokens
    let ok = check_policy(&PolicyInput {
        base_ref: "origin/main",
        diff_ref: "HEAD",
        workflow_md: Some(
            "---\nmode: auto\ncode_space: auto\nmax_concurrent: 4\ndraft_pr_only: true\nmax_turns: 40\nmax_cost_usd: 12.5\n---\n",
        ),
        triage_md: None,
        prd_md: Some(&soft),
        diff_prd_md: None,
        product_plan_md: None,
        diff_product_plan_md: None,
        changed_files: &["src/main.rs".to_string()],
    });
    assert!(ok.ok, "{ok:?}");
    assert_eq!(ok.prd_tokens, Some(4100));
    assert_eq!(ok.warnings[0].code, "prd_over_soft_budget");
    assert_eq!(ok.code_space, "auto");
    assert_eq!(ok.max_concurrent, json!(4));
    assert!(ok.draft_pr_only);
    assert_eq!(ok.max_turns, Some(40));
    assert_eq!(ok.max_cost_usd, Some(12.5));

    let hard = "x".repeat(20400); // 5100 tokens
    let bad = check_policy(&PolicyInput {
        base_ref: "origin/main",
        diff_ref: "HEAD",
        workflow_md: Some("---\nmode: auto\ncode_space: always\n---\n"),
        triage_md: None,
        prd_md: Some(&hard),
        diff_prd_md: Some(&hard),
        product_plan_md: None,
        diff_product_plan_md: None,
        changed_files: &["PRD.md".to_string()],
    });
    assert!(!bad.ok);
    let codes: Vec<&str> = bad.violations.iter().map(|v| v.code.as_str()).collect();
    assert!(codes.contains(&"invalid_code_space"));
    assert!(codes.contains(&"prd_over_hard_budget"));
    assert!(codes.contains(&"protected_path_modified"));
}

#[test]
fn verify_receipt_v2_enforces_prompt_space_and_coverage_audit() {
    let valid_v2 = json!({
        "schema": "pdd.autopilot.receipt.v2",
        "head_sha": "abc1234",
        "code_space_auto": true,
        "prompt_space": { "sha": "def5678", "lint": "passed", "test_record": "run-1" },
        "repro_before": { "status": "new_feature", "reason": "Add watch" },
        "live_after": {
            "mocked_only": false,
            "commands": [{ "command": "pdd autopilot watch --once", "exit_code": 0, "observed_output": "ok" }]
        },
        "coverage_audit": {
            "issue_summary": "Add watch reconciler",
            "solution_summary": "Implemented watch planner",
            "affected_surfaces": [{ "surface": "pdd autopilot watch", "exercised_live": true, "evidence": "ran live" }],
            "missed_places": 0,
            "full_flow_live": true
        },
        "blind_review": {
            "verdict": "SHIP",
            "p0": 0,
            "p1": 0,
            "reviewed_sha": "abc1234",
            "builder_session": "w1",
            "reviewer_session": "r1",
            "builder_family": "google",
            "reviewer_family": "anthropic",
            "zero_missed_places": true,
            "live_flows_verified": true
        }
    });
    let res = verify_receipt(&valid_v2, "abc1234");
    assert!(res.ok, "{res:?}");

    let mut bad_v2 = valid_v2.clone();
    bad_v2["coverage_audit"]["missed_places"] = json!(1);
    bad_v2["coverage_audit"]["full_flow_live"] = json!(false);
    bad_v2["blind_review"]["zero_missed_places"] = json!(false);
    let bad = verify_receipt(&bad_v2, "abc1234");
    assert!(!bad.ok);
    let codes: Vec<&str> = bad.violations.iter().map(|v| v.code.as_str()).collect();
    assert!(codes.contains(&"missed_places_remaining"));
    assert!(codes.contains(&"missing_full_flow_live"));
    assert!(codes.contains(&"review_missed_places_unverified"));

    // Ship check refuses undeclared surface and draft_pr_only
    let policy = check_policy(&PolicyInput {
        base_ref: "origin/main",
        diff_ref: "HEAD",
        workflow_md: Some("---\nmode: auto\n---\n"),
        triage_md: None,
        prd_md: None,
        diff_prd_md: None,
        product_plan_md: None,
        diff_product_plan_md: None,
        changed_files: &["src/app.rs".to_string()],
    });
    let blocked = ship_check_with_surfaces(
        &policy,
        &res,
        true,
        ProfileMode::Auto,
        false,
        &[],
        &["pdd audit".to_string()],
    );
    assert!(!blocked.ok);
    assert_eq!(blocked.violations[0].code, "undeclared_surface");

    let draft_held =
        ship_check_with_surfaces(&policy, &res, true, ProfileMode::Auto, true, &[], &[]);
    assert!(!draft_held.ok);
    assert_eq!(draft_held.code, "observe_mode_inbox_only");
}

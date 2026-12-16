//! Unit and integration tests for normalized repository metadata, `pdd.json` budget/telemetry
//! config loading, and budget circuit-breaker evaluation in `pdd-runtime`.

use pdd_runtime::bridge::{run_check_ext, run_try_ext, CheckOptionsExt, TryOptionsExt};
use pdd_runtime::telemetry::{
    evaluate_budget_trip, load_project_runtime_config, normalize_github_repo_slug,
    parse_cost_usd_to_micros, resolve_budget_config, resolve_repo_metadata,
    resolve_repo_metadata_for_workspace, BudgetLimits, ObservedBudgetUsage, ProjectTelemetryConfig,
};
use std::collections::BTreeMap;
use std::fs;
use std::process::Command;
use tempfile::tempdir;

#[test]
fn normalize_github_repo_slug_strips_secrets_and_rejects_local_paths() {
    assert_eq!(
        normalize_github_repo_slug("https://github.com/acme/shop.git").as_deref(),
        Some("acme/shop")
    );
    assert_eq!(
        normalize_github_repo_slug("git@github.com:Acme/Shop.git").as_deref(),
        Some("Acme/Shop")
    );
    assert_eq!(
        normalize_github_repo_slug("ssh://git@github.com/acme/shop").as_deref(),
        Some("acme/shop")
    );
    assert_eq!(
        normalize_github_repo_slug(
            "https://x-access-token:ghs_secret123@github.com/acme/shop.git?token=x#frag"
        )
        .as_deref(),
        Some("acme/shop")
    );
    assert_eq!(
        normalize_github_repo_slug("/Users/alice/private/repo"),
        None
    );
    assert_eq!(
        normalize_github_repo_slug("file:///home/alice/secret/repo.git"),
        None
    );
    assert_eq!(
        normalize_github_repo_slug("https://gitlab.com/acme/shop"),
        None
    );
    assert_eq!(
        normalize_github_repo_slug("https://github.com/acme/shop/extra"),
        None
    );
    assert_eq!(
        normalize_github_repo_slug("https://github.com/../etc"),
        None
    );
}

#[test]
fn resolve_repo_metadata_handles_opt_out_determinism_and_zero_path_leakage() {
    let meta =
        resolve_repo_metadata(Some("git@github.com:acme/shop.git"), None, None, false).unwrap();
    assert!(meta.enabled);
    assert_eq!(meta.repo_slug.as_deref(), Some("acme/shop"));
    let pid = meta.project_id.as_deref().unwrap();
    assert!(pid.starts_with("proj-"));
    assert_eq!(pid.len(), 21);

    // Case-insensitive repo slug produces identical project_id across machines/clones.
    let meta2 =
        resolve_repo_metadata(Some("https://github.com/Acme/Shop"), None, None, false).unwrap();
    assert_eq!(meta.project_id, meta2.project_id);

    // Local-only Git repo with git_common_dir_sha256 gets opaque proj- id with no local path.
    let fake_hash = "a".repeat(64);
    let local_meta = resolve_repo_metadata(None, Some(&fake_hash), None, false).unwrap();
    assert!(local_meta.enabled);
    assert_eq!(local_meta.repo_slug, None);
    assert!(local_meta
        .project_id
        .as_deref()
        .is_some_and(|id| id.starts_with("proj-")));

    // Explicit config project_id works when safe and fails on traversal/separators.
    let explicit = resolve_repo_metadata(None, None, Some("team.checkout_v2"), false).unwrap();
    assert_eq!(explicit.project_id.as_deref(), Some("team.checkout_v2"));
    assert!(resolve_repo_metadata(None, None, Some("../escape"), false).is_err());
    assert!(resolve_repo_metadata(None, None, Some("a/b"), false).is_err());

    // Opt-out clears everything.
    let off = resolve_repo_metadata(
        Some("git@github.com:acme/shop.git"),
        Some(&fake_hash),
        Some("team.checkout"),
        true,
    )
    .unwrap();
    assert!(!off.enabled);
    assert_eq!(off.repo_slug, None);
    assert_eq!(off.project_id, None);
}

#[test]
fn resolve_repo_metadata_for_workspace_honors_all_opt_out_switches() {
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("secret-user-dir").join("my-project");
    fs::create_dir_all(&repo).unwrap();
    assert!(Command::new("git")
        .args(["init", "-q"])
        .current_dir(&repo)
        .status()
        .unwrap()
        .success());
    assert!(Command::new("git")
        .args([
            "remote",
            "add",
            "origin",
            "https://github.com/acme/demo.git"
        ])
        .current_dir(&repo)
        .status()
        .unwrap()
        .success());

    let empty_env = BTreeMap::new();
    let default_cfg = ProjectTelemetryConfig::default();

    let enabled =
        resolve_repo_metadata_for_workspace(&repo, &empty_env, false, &default_cfg).unwrap();
    assert!(enabled.enabled);
    assert_eq!(enabled.repo_slug.as_deref(), Some("acme/demo"));
    assert!(!enabled
        .project_id
        .as_deref()
        .unwrap()
        .contains("secret-user-dir"));

    // CLI opt-out
    let cli_off =
        resolve_repo_metadata_for_workspace(&repo, &empty_env, true, &default_cfg).unwrap();
    assert!(!cli_off.enabled);
    assert_eq!(cli_off.repo_slug, None);
    assert_eq!(cli_off.project_id, None);

    // Env PDD_NO_REPO_METADATA=1
    let mut env1 = BTreeMap::new();
    env1.insert("PDD_NO_REPO_METADATA".into(), "1".into());
    let env_off = resolve_repo_metadata_for_workspace(&repo, &env1, false, &default_cfg).unwrap();
    assert!(!env_off.enabled);

    // Env PDD_TELEMETRY=off
    let mut env2 = BTreeMap::new();
    env2.insert("PDD_TELEMETRY".into(), "off".into());
    let tel_off = resolve_repo_metadata_for_workspace(&repo, &env2, false, &default_cfg).unwrap();
    assert!(!tel_off.enabled);

    // pdd.json telemetry.repo_metadata: false
    let cfg_off = ProjectTelemetryConfig {
        repo_metadata: Some(false),
        project_id: None,
    };
    let file_off = resolve_repo_metadata_for_workspace(&repo, &empty_env, false, &cfg_off).unwrap();
    assert!(!file_off.enabled);
}

#[test]
fn parse_cost_and_budget_config_merge_and_evaluate_strict_priority() {
    assert_eq!(parse_cost_usd_to_micros("0.50").unwrap(), 500_000);
    assert_eq!(parse_cost_usd_to_micros("$2.5").unwrap(), 2_500_000);
    assert_eq!(parse_cost_usd_to_micros("0.000001").unwrap(), 1);
    assert_eq!(parse_cost_usd_to_micros("10000").unwrap(), 10_000_000_000);

    for bad in [
        "",
        "0",
        "0.00",
        "-1",
        "NaN",
        "1.1234567",
        "10000.01",
        "1e2",
        "abc",
    ] {
        assert!(
            parse_cost_usd_to_micros(bad).is_err(),
            "expected err for {bad:?}"
        );
    }

    let tmp = tempdir().unwrap();
    fs::write(
        tmp.path().join("pdd.json"),
        r#"{"budget":{"max_tokens":200000,"max_cost_usd":1.5,"max_consecutive_retries":4},"telemetry":{"repo_metadata":false}}"#,
    )
    .unwrap();
    let cfg = load_project_runtime_config(tmp.path()).unwrap();
    assert_eq!(cfg.budget.max_tokens, Some(200_000));
    assert_eq!(cfg.budget.max_cost_micros, Some(1_500_000));
    assert_eq!(cfg.budget.max_consecutive_retries, Some(4));
    assert_eq!(cfg.telemetry.repo_metadata, Some(false));

    // CLI overrides pdd.json per field.
    let merged = resolve_budget_config(Some(50_000), None, None, Some(&cfg.budget)).unwrap();
    assert_eq!(merged.max_tokens, Some(50_000));
    assert_eq!(merged.max_cost_micros, Some(1_500_000));
    assert_eq!(merged.max_consecutive_retries, Some(4));

    // Below all limits -> ok.
    let ok = evaluate_budget_trip(
        &merged,
        &ObservedBudgetUsage {
            total_tokens: 49_999,
            cost_micros: 1_499_999,
            consecutive_retries: 3,
        },
    );
    assert!(!ok.tripped);
    assert_eq!(ok.outcome, "ok");

    // Priority 1: max_tokens beats max_cost and retries.
    let t1 = evaluate_budget_trip(
        &merged,
        &ObservedBudgetUsage {
            total_tokens: 50_000,
            cost_micros: 2_000_000,
            consecutive_retries: 10,
        },
    );
    assert!(t1.tripped);
    assert_eq!(t1.outcome, "budget_exceeded");
    assert_eq!(t1.trigger.as_deref(), Some("max_tokens"));

    // Priority 2: max_cost.
    let t2 = evaluate_budget_trip(
        &merged,
        &ObservedBudgetUsage {
            total_tokens: 10_000,
            cost_micros: 1_500_000,
            consecutive_retries: 10,
        },
    );
    assert!(t2.tripped);
    assert_eq!(t2.trigger.as_deref(), Some("max_cost"));

    // Priority 3: max_consecutive_retries.
    let t3 = evaluate_budget_trip(
        &merged,
        &ObservedBudgetUsage {
            total_tokens: 10_000,
            cost_micros: 100_000,
            consecutive_retries: 4,
        },
    );
    assert!(t3.tripped);
    assert_eq!(t3.trigger.as_deref(), Some("max_consecutive_retries"));
}

#[test]
fn bridge_fails_closed_before_node_on_invalid_pdd_json_budget_or_telemetry() {
    let tmp = tempdir().unwrap();
    assert!(Command::new("git")
        .args(["init", "-q"])
        .current_dir(tmp.path())
        .status()
        .unwrap()
        .success());
    fs::write(
        tmp.path().join("pdd.json"),
        r#"{"budget":{"max_tokens":0}}"#,
    )
    .unwrap();
    let env = BTreeMap::new();
    let code = run_check_ext(tmp.path(), &[], &CheckOptionsExt::default(), &env);
    assert_eq!(code, 2, "invalid budget.max_tokens must exit 2 before Node");

    fs::write(
        tmp.path().join("pdd.json"),
        r#"{"telemetry":{"project_id":"../bad/path"}}"#,
    )
    .unwrap();
    let try_code = run_try_ext(tmp.path(), &[".".into()], &TryOptionsExt::default(), &env);
    assert_eq!(
        try_code, 2,
        "invalid telemetry.project_id must exit 2 before Node"
    );
    let _ = BudgetLimits::default();
}

#[test]
fn load_project_runtime_config_fails_closed_on_symlink_directory_and_oversized_file() {
    use pdd_runtime::telemetry::{
        load_project_runtime_config, normalize_github_repo_slug, parse_budget_and_telemetry_value,
    };

    // Case-insensitive SCP host works.
    assert_eq!(
        normalize_github_repo_slug("git@GitHub.com:Acme/App.git").as_deref(),
        Some("Acme/App")
    );

    // Cost boundaries & scientific notation float in pdd.json.
    assert_eq!(parse_cost_usd_to_micros("10000").unwrap(), 10_000_000_000);
    assert!(parse_cost_usd_to_micros("10000.000001").is_err());
    assert!(parse_cost_usd_to_micros("0.0000001").is_err());
    let sci = parse_budget_and_telemetry_value(
        &serde_json::json!({"budget": {"max_cost_usd": 1e2}}),
        "pdd.json",
    )
    .unwrap();
    assert_eq!(sci.budget.max_cost_micros, Some(100_000_000));

    // Directory at pdd.json -> NonFile -> fails closed.
    let dir_repo = tempdir().unwrap();
    fs::create_dir(dir_repo.path().join("pdd.json")).unwrap();
    assert!(load_project_runtime_config(dir_repo.path()).is_err());

    // Oversized (> 2 MiB) pdd.json -> TooLarge -> fails closed.
    let big_repo = tempdir().unwrap();
    let big_pad = " ".repeat(2 * 1024 * 1024 + 64);
    fs::write(
        big_repo.path().join("pdd.json"),
        format!("{{\"budget\":{{\"max_tokens\":100}}}}{big_pad}"),
    )
    .unwrap();
    assert!(load_project_runtime_config(big_repo.path()).is_err());

    // Symlinked pdd.json -> Symlink -> fails closed.
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let sym_repo = tempdir().unwrap();
        let target = sym_repo.path().join("real.json");
        fs::write(&target, r#"{"budget":{"max_tokens":100}}"#).unwrap();
        symlink(&target, sym_repo.path().join("pdd.json")).unwrap();
        assert!(load_project_runtime_config(sym_repo.path()).is_err());
    }
}

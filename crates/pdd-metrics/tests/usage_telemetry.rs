//! Unit and integration tests for `pdd usage` / `pdd metrics --runtime` (`pdd.usage.v1`).

use pdd_infra::git::git_context;
use pdd_infra::glob_regex::sha256_hex;
use pdd_metrics::metrics::universal::run_universal_metrics;
use pdd_metrics::usage::{
    calculate_usage_report, estimate_cost_micros, format_usage_markdown, format_usage_text,
    nearest_rank_percentile, parse_batch_name_timestamp_ms, run_usage_command, weighted_tokens,
    BatchRowInput, BatchSummaryInput, CallUsageRecord, ModelTier, USAGE_SCHEMA,
};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::Command;
use tempfile::tempdir;

fn git(dir: &Path, args: &[&str]) {
    let status = Command::new("git")
        .args(args)
        .current_dir(dir)
        .status()
        .expect("git");
    assert!(status.success(), "git {args:?} failed in {}", dir.display());
}

fn write_batch(state_dir: &Path, batch_id: &str, summary: &Value) {
    let dir = state_dir.join("batches").join(batch_id);
    fs::create_dir_all(&dir).unwrap();
    fs::write(
        dir.join("summary.json"),
        serde_json::to_string_pretty(summary).unwrap(),
    )
    .unwrap();
}

#[test]
fn pure_weighted_tokens_cost_and_percentiles_match_contract() {
    assert_eq!(weighted_tokens(100_000, 80_000, 5_000), 48_000);
    // Clamping cached > input never underflows.
    assert_eq!(weighted_tokens(1_000, 5_000, 0), 100);
    assert_eq!(
        estimate_cost_micros(100_000, 80_000, 5_000, ModelTier::Primary),
        120_000
    );
    assert_eq!(
        estimate_cost_micros(100_000, 50_000, 10_000, ModelTier::Fast),
        38_000
    );
    assert_eq!(nearest_rank_percentile(&[], 50), None);
    assert_eq!(
        nearest_rank_percentile(&[1.0, 2.0, 3.0, 10.0], 50),
        Some(2.0)
    );
    assert_eq!(
        nearest_rank_percentile(&[1.0, 2.0, 3.0, 10.0], 95),
        Some(10.0)
    );
    assert!(parse_batch_name_timestamp_ms("20261216-075846-q707").is_some());
    assert!(parse_batch_name_timestamp_ms("invalid").is_none());
}

#[test]
fn calculate_usage_report_rolls_up_outcomes_tiers_retries_and_story_ranking() {
    let batches = vec![
        BatchSummaryInput {
            batch: "20261215-100000-aa01".into(),
            created_ms: Some(1_797_328_800_000),
            worktree_key: Some("wt-main".into()),
            unmetered_calls: 1,
            extra_reasoning_output_tokens: 0,
            extra_call_records: vec![],
            rows: vec![
                BatchRowInput {
                    story: "checkout".into(),
                    test: "tests/checkout.json".into(),
                    state: "passed".into(),
                    cached: false,
                    unsent: false,
                    calls: Some(4),
                    calls_unknown: false,
                    seconds: Some(12.0),
                    input_tokens: Some(100_000),
                    cached_input_tokens: Some(80_000),
                    output_tokens: Some(5_000),
                    reasoning_output_tokens: 120,
                    tokens_unknown: false,
                    refusal_codes: vec![],
                    note_code: None,
                    request_id: Some("req-1".into()),
                    call_records: vec![
                        CallUsageRecord {
                            tier: Some("primary".into()),
                            input_tokens: 80_000,
                            cached_input_tokens: 70_000,
                            output_tokens: 4_000,
                            reasoning_output_tokens: 100,
                            attempt: 1,
                            dispatch_state: "completed".into(),
                            duration_ms: Some(9_000),
                        },
                        CallUsageRecord {
                            tier: Some("fast".into()),
                            input_tokens: 20_000,
                            cached_input_tokens: 10_000,
                            output_tokens: 1_000,
                            reasoning_output_tokens: 20,
                            attempt: 2,
                            dispatch_state: "timed_out".into(),
                            duration_ms: Some(3_000),
                        },
                    ],
                },
                BatchRowInput {
                    story: "login".into(),
                    test: "tests/login.json".into(),
                    state: "passed".into(),
                    cached: false,
                    unsent: false,
                    calls: Some(1),
                    calls_unknown: false,
                    seconds: Some(2.0),
                    input_tokens: Some(10_000),
                    cached_input_tokens: Some(0),
                    output_tokens: Some(1_000),
                    reasoning_output_tokens: 0,
                    tokens_unknown: false,
                    refusal_codes: vec![],
                    note_code: None,
                    request_id: None,
                    call_records: vec![],
                },
            ],
        },
        BatchSummaryInput {
            batch: "20261215-110000-bb02".into(),
            created_ms: Some(1_797_332_400_000),
            worktree_key: Some("wt-feature".into()),
            unmetered_calls: 0,
            extra_reasoning_output_tokens: 0,
            extra_call_records: vec![],
            rows: vec![BatchRowInput {
                story: "checkout".into(),
                test: "tests/checkout.json".into(),
                state: "refused".into(),
                cached: false,
                unsent: false,
                calls: Some(0),
                calls_unknown: false,
                seconds: Some(1.0),
                input_tokens: Some(0),
                cached_input_tokens: Some(0),
                output_tokens: Some(0),
                reasoning_output_tokens: 0,
                tokens_unknown: false,
                refusal_codes: vec!["budget_exceeded".into()],
                note_code: None,
                request_id: None,
                call_records: vec![],
            }],
        },
    ];

    let report = calculate_usage_report(&batches, "repo", None, 5, 0).unwrap();
    assert_eq!(report.schema, USAGE_SCHEMA);
    assert_eq!(report.batches, 2);
    assert_eq!(report.worktrees_indexed, 2);
    assert_eq!(report.outcomes.total, 3);
    assert_eq!(report.outcomes.passed, 2);
    assert_eq!(report.outcomes.budget_exceeded, 1);
    assert_eq!(report.outcomes.refused, 0);
    assert_eq!(report.outcomes.pass_rate_pct, Some(66.7));
    assert_eq!(report.outcomes.budget_exceeded_rate_pct, Some(33.3));
    assert_eq!(report.tokens.input_tokens, 110_000);
    assert_eq!(report.tokens.cached_input_tokens, 80_000);
    assert_eq!(report.tokens.uncached_input_tokens, 30_000);
    assert_eq!(report.tokens.output_tokens, 6_000);
    assert_eq!(report.tokens.reasoning_output_tokens, 120);
    assert_eq!(report.tokens.weighted_tokens, 62_000);
    assert_eq!(report.tokens.first_try_calls, 1);
    assert_eq!(report.tokens.retry_calls, 1);
    assert_eq!(report.tokens.wasted_retry_tokens, 21_000);
    assert_eq!(report.tokens.unmetered_calls, 1);
    assert_eq!(report.latency.p50_seconds, Some(2.0));
    assert_eq!(report.latency.p95_seconds, Some(12.0));
    assert_eq!(report.by_tier.len(), 2);
    assert_eq!(report.by_tier[0].tier, "primary");
    assert_eq!(report.by_tier[1].tier, "fast");
    assert_eq!(report.top_stories[0].story, "checkout");
    assert_eq!(report.top_stories[1].story, "login");

    let text = format_usage_text(&report);
    assert!(text.contains("PDD Usage"));
    assert!(text.contains("budget-exceeded=1"));
    assert!(text.contains("checkout"));
    let md = format_usage_markdown(&report);
    assert!(md.contains("| Story | Runs |"));
    assert!(md.contains("`checkout`"));

    assert!(calculate_usage_report(&batches, "repo", None, 0, 0).is_err());
    assert!(calculate_usage_report(&batches, "repo", None, 101, 0).is_err());
}

#[test]
fn run_usage_command_indexes_linked_worktrees_filters_windows_and_matches_metrics_runtime() {
    let tmp = tempdir().unwrap();
    let main_repo = tmp.path().join("repo-main");
    let wt_repo = tmp.path().join("repo-wt");
    let other_repo = tmp.path().join("other-repo");
    let state_dir = tmp.path().join("state");
    fs::create_dir_all(&main_repo).unwrap();
    fs::create_dir_all(&other_repo).unwrap();

    git(&main_repo, &["init", "-q"]);
    git(&main_repo, &["config", "user.name", "Test"]);
    git(&main_repo, &["config", "user.email", "test@example.com"]);
    fs::write(main_repo.join("README.md"), "demo\n").unwrap();
    git(&main_repo, &["add", "README.md"]);
    git(&main_repo, &["commit", "-q", "-m", "init"]);
    git(
        &main_repo,
        &[
            "worktree",
            "add",
            "-q",
            "-b",
            "feat-wt",
            wt_repo.to_str().unwrap(),
        ],
    );

    let ctx = git_context(&main_repo).unwrap();
    let common_sha = sha256_hex(ctx.common_dir.to_string_lossy().as_bytes());
    let main_canon = fs::canonicalize(&main_repo).unwrap();
    let wt_canon = fs::canonicalize(&wt_repo).unwrap();

    // Batch 1 from main worktree (Dec 15)
    write_batch(
        &state_dir,
        "20261215-100000-aa01",
        &json!({
            "batch": "20261215-100000-aa01",
            "repo": main_canon,
            "worktree_root": main_canon,
            "git_common_dir_sha256": common_sha,
            "rows": [{
                "story": "billing-flow",
                "test": "tests/billing-flow.json",
                "state": "passed",
                "calls": 5,
                "seconds": 18.5,
                "input_tokens": 100000,
                "cached_input_tokens": 80000,
                "output_tokens": 5000
            }]
        }),
    );

    // Batch 2 from linked worktree (Dec 16) — visible from main worktree!
    write_batch(
        &state_dir,
        "20261216-120000-bb02",
        &json!({
            "batch": "20261216-120000-bb02",
            "repo": wt_canon,
            "worktree_root": wt_canon,
            "git_common_dir_sha256": common_sha,
            "rows": [{
                "story": "auth-flow",
                "test": "tests/auth-flow.json",
                "state": "refused",
                "calls": 0,
                "seconds": 0.5,
                "input_tokens": 0,
                "cached_input_tokens": 0,
                "output_tokens": 0,
                "refusals": [{"code": "budget_exceeded"}]
            }]
        }),
    );

    // Batch 3 from a completely unrelated repo
    write_batch(
        &state_dir,
        "20261216-130000-cc03",
        &json!({
            "batch": "20261216-130000-cc03",
            "repo": other_repo,
            "worktree_root": other_repo,
            "git_common_dir_sha256": "0000000000000000000000000000000000000000000000000000000000000000",
            "rows": [{
                "story": "other-story",
                "test": "tests/other.json",
                "state": "passed",
                "calls": 2,
                "seconds": 4.0,
                "input_tokens": 20000,
                "cached_input_tokens": 0,
                "output_tokens": 1000
            }]
        }),
    );

    // Corrupt batch should be counted in skipped_batches without failing
    let bad_dir = state_dir.join("batches").join("20261216-140000-dd04");
    fs::create_dir_all(&bad_dir).unwrap();
    fs::write(bad_dir.join("summary.json"), "{ not valid json").unwrap();

    let mut env = BTreeMap::new();
    env.insert(
        "PDD_STATE_DIR".into(),
        state_dir.to_string_lossy().into_owned(),
    );

    // Default repo scope from main worktree sees BOTH main + linked worktree, excludes other repo
    let res = run_usage_command(&["--json".into()], &main_repo, None, &env, None);
    assert_eq!(res.exit_code, 0, "stderr={}", res.stderr);
    let doc: Value = serde_json::from_str(&res.stdout).unwrap();
    assert_eq!(doc["schema"], "pdd.usage.v1");
    assert_eq!(doc["scope"], "repo");
    assert_eq!(doc["batches"], 2);
    assert_eq!(doc["worktrees_indexed"], 2);
    assert_eq!(doc["skipped_batches"], 1);
    assert_eq!(doc["outcomes"]["passed"], 1);
    assert_eq!(doc["outcomes"]["budget_exceeded"], 1);
    assert!(
        !res.stdout.contains("repo-main"),
        "must not leak raw local paths"
    );
    assert!(
        !res.stdout.contains("repo-wt"),
        "must not leak raw local paths"
    );

    // --all includes the third unrelated repo batch
    let all_res = run_usage_command(
        &["--all".into(), "--json".into()],
        &main_repo,
        None,
        &env,
        None,
    );
    assert_eq!(all_res.exit_code, 0);
    let all_doc: Value = serde_json::from_str(&all_res.stdout).unwrap();
    assert_eq!(all_doc["scope"], "all");
    assert_eq!(all_doc["batches"], 3);

    // --since filters out Dec 15 batch
    let since_res = run_usage_command(
        &["--since".into(), "2026-12-16".into(), "--json".into()],
        &main_repo,
        None,
        &env,
        Some(1_797_465_600_000), // 2026-12-17T00:00:00Z
    );
    assert_eq!(since_res.exit_code, 0, "stderr={}", since_res.stderr);
    let since_doc: Value = serde_json::from_str(&since_res.stdout).unwrap();
    assert_eq!(since_doc["batches"], 1);
    assert_eq!(since_doc["outcomes"]["budget_exceeded"], 1);

    // `pdd metrics --runtime --json` produces the exact same offline pdd.usage.v1 rollup
    let metrics_res = run_universal_metrics(
        &["--runtime".into(), "--json".into()],
        &main_repo,
        None,
        &env,
        None,
    );
    assert_eq!(metrics_res.exit_code, 0, "stderr={}", metrics_res.stderr);
    let metrics_doc: Value = serde_json::from_str(&metrics_res.stdout).unwrap();
    assert_eq!(metrics_doc["schema"], "pdd.usage.v1");
    assert_eq!(metrics_doc["batches"], 2);
    assert_eq!(metrics_doc["worktrees_indexed"], 2);

    // Conflicting format exits 2
    let conflict = run_usage_command(
        &["--json".into(), "--markdown".into()],
        &main_repo,
        None,
        &env,
        None,
    );
    assert_eq!(conflict.exit_code, 2);
    assert!(conflict.stdout.is_empty());
}

#[test]
fn loader_prefers_created_at_over_folder_name_skips_symlinks_and_aligns_extra_ledger_cost() {
    let tmp = tempdir().unwrap();
    let state_dir = tmp.path().join("state");
    let repo_dir = tmp.path().join("repo");
    fs::create_dir_all(&repo_dir).unwrap();

    // Folder name is Dec 01, but receipt created_at is Dec 16 -> MUST be included in --since 2026-12-16!
    // Also includes an unmatched ledger request (extra_call_records) to verify headline cost == sum(by_tier).
    write_batch(
        &state_dir,
        "20261201-010000-aa01",
        &json!({
            "batch": "20261201-010000-aa01",
            "created_at": "2026-12-16T10:00:00Z",
            "worktree_root": repo_dir.to_string_lossy(),
            "rows": [{
                "story": "checkout",
                "test": "tests/checkout.json",
                "state": "passed",
                "calls": 1,
                "seconds": 3.0,
                "request_id": "req-matched",
                "input_tokens": 100000,
                "cached_input_tokens": 0,
                "output_tokens": 10000
            }],
            "usage_ledger": {
                "requests": [
                    {
                        "request_id": "req-matched",
                        "model_usage": {
                            "calls": [{
                                "tier": "primary",
                                "input_tokens": 100000,
                                "cached_input_tokens": 0,
                                "output_tokens": 10000,
                                "dispatch_state": "completed"
                            }]
                        }
                    },
                    {
                        "request_id": "req-unmatched-retry",
                        "model_usage": {
                            "calls": [{
                                "tier": "fast",
                                "input_tokens": 50000,
                                "cached_input_tokens": 0,
                                "output_tokens": 5000,
                                "dispatch_state": "retry"
                            }]
                        }
                    }
                ]
            }
        }),
    );

    // Folder name is Dec 16, but receipt created_at is Dec 01 -> MUST be excluded from --since 2026-12-16!
    write_batch(
        &state_dir,
        "20261216-120000-bb02",
        &json!({
            "batch": "20261216-120000-bb02",
            "created_at": "2026-12-01T10:00:00Z",
            "worktree_root": repo_dir.to_string_lossy(),
            "rows": [{
                "story": "old-story",
                "test": "tests/old.json",
                "state": "passed",
                "calls": 1,
                "seconds": 2.0,
                "input_tokens": 10000,
                "cached_input_tokens": 0,
                "output_tokens": 1000
            }]
        }),
    );

    // Folder name is Dec 02 and summary.json has no created_at, but batch.json created_at is Dec 16 -> MUST be included!
    write_batch(
        &state_dir,
        "20261202-050000-dd04",
        &json!({
            "batch": "20261202-050000-dd04",
            "worktree_root": repo_dir.to_string_lossy(),
            "rows": [{
                "story": "/Users/dev/secret-repo/user_stories/batch-json-dated.md",
                "test": "tests/batch-json-dated.json",
                "state": "passed",
                "calls": 1,
                "seconds": 1.0,
                "input_tokens": 0,
                "cached_input_tokens": 0,
                "output_tokens": 0
            }]
        }),
    );
    fs::write(
        state_dir
            .join("batches")
            .join("20261202-050000-dd04")
            .join("batch.json"),
        r#"{"created_at":"2026-12-16T11:00:00Z"}"#,
    )
    .unwrap();

    // Symlinked summary.json must be skipped safely
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let secret = tmp.path().join("outside.json");
        fs::write(&secret, r#"{"batch":"secret","rows":[]}"#).unwrap();
        let sym_dir = state_dir.join("batches").join("20261216-130000-cc03");
        fs::create_dir_all(&sym_dir).unwrap();
        symlink(&secret, sym_dir.join("summary.json")).unwrap();
    }

    let mut env = BTreeMap::new();
    env.insert(
        "PDD_STATE_DIR".into(),
        state_dir.to_string_lossy().into_owned(),
    );

    let res = run_usage_command(
        &["--since".into(), "2026-12-16".into(), "--json".into()],
        &repo_dir,
        None,
        &env,
        Some(1_797_465_600_000), // 2026-12-17T00:00:00Z
    );
    assert_eq!(res.exit_code, 0, "stderr={}", res.stderr);
    let doc: Value = serde_json::from_str(&res.stdout).unwrap();
    assert_eq!(
        doc["batches"], 2,
        "both summary.json created_at and batch.json created_at must override folder name"
    );
    #[cfg(unix)]
    assert_eq!(
        doc["skipped_batches"], 1,
        "symlinked summary.json must be skipped"
    );
    assert_eq!(doc["top_stories"][0]["story"], "checkout");
    assert!(
        !res.stdout.contains("/Users/dev/secret-repo"),
        "absolute story path must be sanitized"
    );

    let headline_cost = doc["tokens"]["estimated_cost_micros"].as_u64().unwrap();
    let tier_cost_sum: u64 = doc["by_tier"]
        .as_array()
        .unwrap()
        .iter()
        .map(|t| t["estimated_cost_micros"].as_u64().unwrap())
        .sum();
    assert_eq!(
        headline_cost, tier_cost_sum,
        "headline cost must match sum of by_tier costs including unmatched ledger calls"
    );
    // primary: 100k*2.5 + 10k*10 = 250k + 100k = 350_000 micros; fast: 50k*0.4 + 5k*1.6 = 20k + 8k = 28_000 micros
    assert_eq!(headline_cost, 378_000);
}

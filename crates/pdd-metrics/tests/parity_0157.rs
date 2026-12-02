//! Parity tests for 0.1.57 `pdd-metrics` (PR #3776 universal `pdd metrics`):
//! - `--tz`, `--day-start`, `--window` (today/yesterday/Nh/Nd), `--since`/`--until`
//! - DST-exact wall-clock conversion and custom day-start bucketing
//! - Refusal exit code 2 for invalid timezone, invalid day-start, conflicting flags, bad ranges
//! - Autopilot PR detection (ledger/branch/body/label), revert/regression detection,
//!   and `pdd.metrics.v1` JSON / text / markdown rendering
//! - Offline ledger synthesis via both `run_universal_metrics` and `run_metrics`

use pdd_metrics::core::tz::parse_timestamp_ms;
use pdd_metrics::metrics::command::run_metrics;
use pdd_metrics::metrics::universal::{
    bucket_day_for_ms, calculate_universal_metrics_report, format_universal_metrics_markdown,
    format_universal_metrics_text, parse_day_start, resolve_time_window, run_universal_metrics,
    TimeWindowRequest, UniversalPrInput, UniversalRepoInput, METRICS_SCHEMA,
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs;
use tempfile::tempdir;

fn short_hash_12(input: &str) -> String {
    let mut h = Sha256::new();
    h.update(input.as_bytes());
    hex::encode(h.finalize()).chars().take(12).collect()
}

#[test]
fn pr3776_window_tz_and_day_start_bucketing_and_refusals() {
    // 2026-04-15T15:30:00Z = 08:30 America/Los_Angeles (PDT, UTC-7).
    // With --day-start 09:00, 08:30 PDT belongs to 2026-04-14!
    let now_ms = parse_timestamp_ms("2026-04-15T15:30:00Z").unwrap();
    let ds = parse_day_start("09:00").unwrap();
    let b = bucket_day_for_ms(now_ms, "America/Los_Angeles", &ds).unwrap();
    assert_eq!(b.iso_date, "2026-04-14");

    // 31 minutes later (09:01 PDT = 16:01Z) crosses into 2026-04-15.
    let later_ms = parse_timestamp_ms("2026-04-15T16:01:00Z").unwrap();
    let b2 = bucket_day_for_ms(later_ms, "America/Los_Angeles", &ds).unwrap();
    assert_eq!(b2.iso_date, "2026-04-15");

    // --window today anchored at 09:00 America/Los_Angeles -> 2026-04-14T16:00:00.000Z
    let win_today = resolve_time_window(&TimeWindowRequest {
        now_ms,
        tz: "America/Los_Angeles",
        day_start: "09:00",
        window: Some("today"),
        since: None,
        until: None,
    })
    .unwrap();
    assert_eq!(win_today.label, "today");
    assert_eq!(win_today.since_iso, "2026-04-14T16:00:00.000Z");
    assert_eq!(win_today.timezone, "America/Los_Angeles");
    assert_eq!(win_today.day_start, "09:00");

    // --window yesterday is exclusive of today's day-start
    let win_yest = resolve_time_window(&TimeWindowRequest {
        now_ms,
        tz: "America/Los_Angeles",
        day_start: "09:00",
        window: Some("yesterday"),
        since: None,
        until: None,
    })
    .unwrap();
    assert!(!win_yest.inclusive_end);
    assert_eq!(win_yest.since_iso, "2026-04-13T16:00:00.000Z");
    assert_eq!(win_yest.until_iso, "2026-04-14T16:00:00.000Z");

    // --window 24h rolling window
    let win_24h = resolve_time_window(&TimeWindowRequest {
        now_ms,
        tz: "UTC",
        day_start: "00:00",
        window: Some("24h"),
        since: None,
        until: None,
    })
    .unwrap();
    assert_eq!(win_24h.label, "24h");
    assert_eq!(win_24h.until_ms - win_24h.since_ms, 24 * 3_600_000);

    // Refusals (exit code 2): invalid tz, invalid day-start, conflicting flags, until without since
    let err_tz = resolve_time_window(&TimeWindowRequest {
        now_ms,
        tz: "Mars/Olympus_Mons",
        day_start: "00:00",
        window: Some("7d"),
        since: None,
        until: None,
    })
    .unwrap_err();
    assert_eq!(err_tz.exit_code, 2);
    assert_eq!(err_tz.code, "invalid_timezone");

    let err_ds = resolve_time_window(&TimeWindowRequest {
        now_ms,
        tz: "UTC",
        day_start: "25:99",
        window: Some("7d"),
        since: None,
        until: None,
    })
    .unwrap_err();
    assert_eq!(err_ds.exit_code, 2);
    assert_eq!(err_ds.code, "invalid_day_start");

    let err_conflict = resolve_time_window(&TimeWindowRequest {
        now_ms,
        tz: "UTC",
        day_start: "00:00",
        window: Some("7d"),
        since: Some("2026-04-01"),
        until: None,
    })
    .unwrap_err();
    assert_eq!(err_conflict.code, "conflicting_window");

    let err_until = resolve_time_window(&TimeWindowRequest {
        now_ms,
        tz: "UTC",
        day_start: "00:00",
        window: None,
        since: None,
        until: Some("2026-04-15"),
    })
    .unwrap_err();
    assert_eq!(err_until.code, "missing_since");
}

#[test]
fn pr3776_report_calculation_reverts_and_text_markdown_formats() {
    let now_ms = parse_timestamp_ms("2026-04-15T18:00:00Z").unwrap();
    let win = resolve_time_window(&TimeWindowRequest {
        now_ms,
        tz: "America/Los_Angeles",
        day_start: "09:00",
        window: Some("7d"),
        since: None,
        until: None,
    })
    .unwrap();

    let repo_in = UniversalRepoInput {
        repo: "promptdriven/demo".to_string(),
        autopilot_label: "pdd:autopilot".to_string(),
        ledger_available: true,
        ledger_entries: vec![
            json!({"event": "tick", "at": "2026-04-15T16:10:00Z", "prNumber": 101, "status": "pr-opened"}),
            json!({"event": "tick", "at": "2026-04-15T16:20:00Z", "status": "already-fixed"}),
        ],
        github_status: "live".to_string(),
        warning: None,
        open_issues: Some(4),
        commit_messages: vec!["Revert \"Fix billing (#102)\"".to_string()],
        prs: vec![
            UniversalPrInput {
                number: 101,
                title: "Clean autopilot fix".to_string(),
                state: "MERGED".to_string(),
                head_ref: "pdd/issue-10".to_string(),
                created_at: Some("2026-04-15T16:10:00Z".to_string()),
                merged_at: Some("2026-04-15T16:30:00Z".to_string()),
                closed_at: Some("2026-04-15T16:30:00Z".to_string()),
                url: Some("https://github.com/promptdriven/demo/pull/101".to_string()),
                body: "- **Break-It:** ok\n- **Blind Review:** ok\n".to_string(),
                merge_commit_sha: Some("aaaa1111bbbb".to_string()),
                labels: vec!["pdd:autopilot".to_string()],
            },
            UniversalPrInput {
                number: 102,
                title: "Fix billing".to_string(),
                state: "MERGED".to_string(),
                head_ref: "pdd/issue-11".to_string(),
                created_at: Some("2026-04-14T18:00:00Z".to_string()),
                merged_at: Some("2026-04-14T19:00:00Z".to_string()),
                closed_at: Some("2026-04-14T19:00:00Z".to_string()),
                url: None,
                body: String::new(),
                merge_commit_sha: Some("cccc2222dddd".to_string()),
                labels: vec![],
            },
            UniversalPrInput {
                number: 103,
                title: "Human PR ignored".to_string(),
                state: "MERGED".to_string(),
                head_ref: "feat/human-work".to_string(),
                created_at: Some("2026-04-15T17:00:00Z".to_string()),
                merged_at: Some("2026-04-15T17:10:00Z".to_string()),
                closed_at: None,
                url: None,
                body: "Manual PR".to_string(),
                merge_commit_sha: None,
                labels: vec![],
            },
        ],
    };

    let report = calculate_universal_metrics_report(&[repo_in], &win, now_ms);
    assert_eq!(report.schema, METRICS_SCHEMA);
    assert_eq!(report.totals.opened, 2);
    assert_eq!(report.totals.merged, 2);
    assert_eq!(report.totals.reverted, 1);
    assert_eq!(report.totals.clean_merged, 1);
    assert_eq!(report.totals.merge_rate_decided_pct, Some(100.0));
    assert_eq!(report.totals.regression_rate_pct, Some(50.0));
    assert_eq!(report.runs.counts.pr_opened, 1);
    assert_eq!(report.runs.counts.already_fixed, 1);

    let text = format_universal_metrics_text(&report);
    assert!(text.contains("PDD Autopilot Metrics · promptdriven/demo"));
    assert!(text.contains("(day start 09:00) · Open issues: 4"));
    assert!(text.contains("Daily (09:00-09:00 America/Los_Angeles)"));
    assert!(text.contains("[reverted]"));

    let md = format_universal_metrics_markdown(&report);
    assert!(md.contains("**PDD Autopilot Metrics**"));
    assert!(md.contains("`09:00-09:00` `America/Los_Angeles`"));
    assert!(md.contains("| **Total** |"));
}

#[test]
fn pr3776_run_metrics_dispatches_universal_flags_and_synthesizes_offline_ledger() {
    let dir = tempdir().unwrap();
    let state_root = dir.path().join("ap-state");
    let ledger_dir = state_root.join("ledger");
    fs::create_dir_all(&ledger_dir).unwrap();

    let repo = "acme/universal";
    let ledger_file = ledger_dir.join(format!("{}.jsonl", short_hash_12(repo)));
    let lines = [
        json!({"event": "tick", "at": "2026-04-15T16:15:00Z", "issue": 7, "prNumber": 70, "status": "pr-opened"}),
        json!({"event": "tick", "at": "2026-04-15T16:45:00Z", "issue": 7, "prNumber": 70, "stage": "land", "executed": true, "mergeAction": "merge-squash", "mergeSha": "1234567abcdef"}),
    ];
    fs::write(
        &ledger_file,
        lines
            .iter()
            .map(Value::to_string)
            .collect::<Vec<_>>()
            .join("\n")
            + "\n",
    )
    .unwrap();

    let now_ms = parse_timestamp_ms("2026-04-15T18:00:00Z").unwrap();
    let env = BTreeMap::new();

    // 1. Calling `run_metrics` with PR #3776 flags dispatches to universal `pdd.metrics.v1`!
    let out = run_metrics(
        &[
            "--repo".to_string(),
            repo.to_string(),
            "--tz".to_string(),
            "America/Los_Angeles".to_string(),
            "--day-start".to_string(),
            "09:00".to_string(),
            "--window".to_string(),
            "today".to_string(),
            "--json".to_string(),
        ],
        dir.path(),
        Some(&state_root),
        &env,
        Some(now_ms),
        true,
    );
    assert_eq!(out.exit_code, 0, "stderr={}", out.stderr);
    let parsed: Value = serde_json::from_str(&out.stdout).unwrap();
    assert_eq!(parsed["schema"], json!(METRICS_SCHEMA));
    assert_eq!(parsed["window"]["timezone"], json!("America/Los_Angeles"));
    assert_eq!(parsed["window"]["dayStart"], json!("09:00"));
    assert_eq!(parsed["window"]["label"], json!("today"));
    assert_eq!(parsed["totals"]["opened"], json!(1));
    assert_eq!(parsed["totals"]["merged"], json!(1));
    assert_eq!(parsed["sources"]["github"], json!("offline"));
    assert_eq!(parsed["sources"]["ledger"], json!("present"));

    // 2. Markdown mode via run_universal_metrics
    let md_out = run_universal_metrics(
        &[
            "--repo".to_string(),
            repo.to_string(),
            "--tz".to_string(),
            "UTC".to_string(),
            "--window".to_string(),
            "24h".to_string(),
            "--markdown".to_string(),
            "--offline".to_string(),
        ],
        dir.path(),
        Some(&state_root),
        &env,
        Some(now_ms),
    );
    assert_eq!(md_out.exit_code, 0, "stderr={}", md_out.stderr);
    assert!(md_out.stdout.contains("| **Total** | **1** | **1** |"));

    // 3. Conflicting --json and --markdown returns exit code 2
    let bad = run_universal_metrics(
        &[
            "--repo".to_string(),
            repo.to_string(),
            "--json".to_string(),
            "--markdown".to_string(),
            "--offline".to_string(),
        ],
        dir.path(),
        Some(&state_root),
        &env,
        Some(now_ms),
    );
    assert_eq!(bad.exit_code, 2);
}

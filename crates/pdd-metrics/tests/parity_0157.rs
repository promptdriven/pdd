//! Parity tests for universal `pdd metrics`:
//! - `--tz`, `--day-start`, `--days`, `--weeks`, `--by`, `--window` (today/yesterday/Nh/Nd/Nw), `--since`/`--until`, `--scope`, `--details`
//! - DST-exact wall-clock conversion, 9am-9am boundary, and Mon-Sun weekly 167h/169h DST transitions
//! - Historical issue Pool calculation (no double-counting on weekly/Total rows)
//! - Refusal exit code 2 for invalid inputs & conflicting selectors
//! - Autopilot PR detection, reopened-issue + revert regression detection, `outOfScope` / `eligible` / `prRateEligiblePct`
//! - `~/.config/pdd/machine.json` config loading & precedence + offline 20-char SHA ledger synthesis

use pdd_infra::fs_safe::short_hash;
use pdd_metrics::core::tz::parse_timestamp_ms;
use pdd_metrics::metrics::universal::{
    bucket_day_for_ms, calculate_universal_metrics_report,
    calculate_universal_metrics_report_with_scope, classify_ledger_run,
    format_universal_metrics_markdown, format_universal_metrics_text,
    format_universal_metrics_text_with_options, parse_day_start, resolve_time_window,
    run_universal_metrics, TimeWindowRequest, UniversalIssueInput, UniversalPrInput,
    UniversalRepoInput, METRICS_SCHEMA,
};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use tempfile::tempdir;

#[test]
fn universal_window_tz_day_start_weekly_dst_and_refusals() {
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
        ..Default::default()
    })
    .unwrap();
    assert_eq!(win_today.label, "today");
    assert_eq!(win_today.since_iso, "2026-04-14T16:00:00.000Z");
    assert_eq!(win_today.timezone_label, "PT");
    assert_eq!(win_today.day_boundary_label, "9am-9am");

    // --window yesterday is exclusive of today's day-start
    let win_yest = resolve_time_window(&TimeWindowRequest {
        now_ms,
        tz: "America/Los_Angeles",
        day_start: "09:00",
        window: Some("yesterday"),
        ..Default::default()
    })
    .unwrap();
    assert!(!win_yest.inclusive_end);
    assert_eq!(win_yest.since_iso, "2026-04-13T16:00:00.000Z");
    assert_eq!(win_yest.until_iso, "2026-04-14T16:00:00.000Z");

    // Weekly DST transitions: 167h spring-forward week & 169h fall-back week
    let sf_weeks = resolve_time_window(&TimeWindowRequest {
        now_ms: parse_timestamp_ms("2026-03-10T18:00:00Z").unwrap(),
        tz: "America/Los_Angeles",
        day_start: "09:00",
        weeks: Some("2"),
        ..Default::default()
    })
    .unwrap();
    assert_eq!(sf_weeks.group_by, "week");
    assert_eq!(sf_weeks.week_buckets.len(), 2);
    assert_eq!(sf_weeks.week_buckets[0].label, "Mar 2-8");
    assert_eq!(
        (sf_weeks.week_buckets[0].end_ms - sf_weeks.week_buckets[0].start_ms) / 3_600_000,
        167
    );

    let fb_weeks = resolve_time_window(&TimeWindowRequest {
        now_ms: parse_timestamp_ms("2026-11-03T18:00:00Z").unwrap(),
        tz: "America/Los_Angeles",
        day_start: "09:00",
        weeks: Some("2"),
        ..Default::default()
    })
    .unwrap();
    assert_eq!(fb_weeks.week_buckets[0].label, "Oct 26-Nov 1");
    assert_eq!(
        (fb_weeks.week_buckets[0].end_ms - fb_weeks.week_buckets[0].start_ms) / 3_600_000,
        169
    );

    // Custom --since / --until is half-open [since, until)
    let custom = resolve_time_window(&TimeWindowRequest {
        now_ms: parse_timestamp_ms("2026-12-02T20:00:00Z").unwrap(),
        tz: "America/Los_Angeles",
        day_start: "09:00",
        since: Some("2026-11-28"),
        until: Some("2026-12-02"),
        ..Default::default()
    })
    .unwrap();
    assert!(!custom.inclusive_end);
    let labels: Vec<&str> = custom.buckets.iter().map(|b| b.label.as_str()).collect();
    assert_eq!(
        labels,
        vec!["Sat Nov 28", "Sun Nov 29", "Mon Nov 30", "Tue Dec 1"]
    );

    // Refusals (exit code 2)
    let err_tz = resolve_time_window(&TimeWindowRequest {
        now_ms,
        tz: "Mars/Olympus_Mons",
        day_start: "00:00",
        window: Some("7d"),
        ..Default::default()
    })
    .unwrap_err();
    assert_eq!(err_tz.exit_code, 2);
    assert_eq!(err_tz.code, "invalid_timezone");

    let err_ds = resolve_time_window(&TimeWindowRequest {
        now_ms,
        tz: "UTC",
        day_start: "25:99",
        window: Some("7d"),
        ..Default::default()
    })
    .unwrap_err();
    assert_eq!(err_ds.code, "invalid_day_start");

    let err_conflict = resolve_time_window(&TimeWindowRequest {
        now_ms,
        tz: "UTC",
        day_start: "00:00",
        days: Some("7"),
        weeks: Some("2"),
        ..Default::default()
    })
    .unwrap_err();
    assert_eq!(err_conflict.code, "conflicting_window");

    let err_until = resolve_time_window(&TimeWindowRequest {
        now_ms,
        tz: "UTC",
        day_start: "00:00",
        until: Some("2026-04-15"),
        ..Default::default()
    })
    .unwrap_err();
    assert_eq!(err_until.code, "missing_since");
}

#[test]
fn universal_report_pool_reverts_reopened_out_of_scope_and_zero_targets() {
    assert_eq!(
        classify_ledger_run(&json!({"event": "tick", "status": "out-of-scope"})),
        Some("outOfScope")
    );
    assert_eq!(
        classify_ledger_run(&json!({"event": "tick", "outcome": "out_of_scope"})),
        Some("outOfScope")
    );

    let now_ms = parse_timestamp_ms("2026-04-15T18:00:00Z").unwrap();
    let win = resolve_time_window(&TimeWindowRequest {
        now_ms,
        tz: "America/Los_Angeles",
        day_start: "09:00",
        days: Some("2"),
        ..Default::default()
    })
    .unwrap();

    let repo_in = UniversalRepoInput {
        repo: "promptdriven/demo".to_string(),
        autopilot_label: "pdd:autopilot".to_string(),
        ledger_available: true,
        ledger_entries: vec![
            json!({"event": "tick", "at": "2026-04-15T16:10:00Z", "prNumber": 101, "status": "pr-opened"}),
            json!({"event": "tick", "at": "2026-04-15T16:20:00Z", "status": "already-fixed"}),
            json!({"event": "tick", "at": "2026-04-15T16:25:00Z", "status": "out-of-scope"}),
        ],
        github_status: "live".to_string(),
        warning: None,
        open_issues: Some(3),
        issues: Some(vec![
            UniversalIssueInput {
                number: 1,
                state: "OPEN".to_string(),
                created_at: Some("2026-04-10T00:00:00Z".to_string()),
                closed_at: None,
            },
            UniversalIssueInput {
                number: 2,
                state: "CLOSED".to_string(),
                created_at: Some("2026-04-10T00:00:00Z".to_string()),
                closed_at: Some("2026-04-14T20:00:00Z".to_string()),
            },
            UniversalIssueInput {
                number: 3,
                state: "OPEN".to_string(),
                created_at: Some("2026-04-15T17:00:00Z".to_string()),
                closed_at: None,
            },
        ]),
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
                closing_issue_reopened_at: vec![],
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
                closing_issue_reopened_at: vec![],
            },
            UniversalPrInput {
                number: 103,
                title: "Human PR ignored in autopilot scope".to_string(),
                state: "MERGED".to_string(),
                head_ref: "feat/human-work".to_string(),
                created_at: Some("2026-04-15T17:00:00Z".to_string()),
                merged_at: Some("2026-04-15T17:10:00Z".to_string()),
                closed_at: None,
                url: None,
                body: "Manual PR".to_string(),
                merge_commit_sha: None,
                labels: vec![],
                closing_issue_reopened_at: vec!["2026-04-15T17:30:00Z".to_string()],
            },
        ],
    };

    let report = calculate_universal_metrics_report(std::slice::from_ref(&repo_in), &win, now_ms);
    assert_eq!(report.schema, METRICS_SCHEMA);
    assert_eq!(report.totals.pool, Some(3)); // unique across both days
    assert_eq!(report.windows[0].counts.pool, Some(2)); // Apr 14: #1, #2
    assert_eq!(report.windows[1].counts.pool, Some(2)); // Apr 15: #1, #3
    assert_eq!(report.totals.opened, 2);
    assert_eq!(report.totals.merged, 2);
    assert_eq!(report.totals.taken, 3); // 2 PRs + 1 non-PR eligible (out-of-scope excluded)
    assert_eq!(report.totals.reverted, 1);
    assert_eq!(report.totals.out_of_scope, 1);
    assert_eq!(report.runs.counts.total, 3);
    assert_eq!(report.runs.counts.eligible, 2);
    assert_eq!(report.runs.counts.out_of_scope, 1);
    assert_eq!(report.runs.counts.pr_rate_eligible_pct, Some(50.0));

    let text = format_universal_metrics_text(&report);
    let text_details = format_universal_metrics_text_with_options(&report, true);
    let md = format_universal_metrics_markdown(&report);
    assert!(
        text.contains("PDD Metrics · promptdriven/demo · Wed, Apr 15 (9am-9am PT) · Open now: 3")
    );
    assert!(text.contains("Out of Scope"));
    assert!(text.contains("out-of-scope=1"));
    assert!(text.contains("PR rate (eligible):"));
    assert!(text_details.contains("[reverted]"));
    assert!(md.contains("| Window | Pool | Taken(%P) | PRs(%T) | Merged(%T) | In Review | Regressions | Out of Scope |"));
    assert!(md.contains("| **Total** |"));
    for out in [&text, &text_details, &md] {
        assert!(!out.to_ascii_lowercase().contains("target"));
    }

    // Scope = all includes #103 and detects its reopened closing issue as a regression
    let all_report = calculate_universal_metrics_report_with_scope(&[repo_in], &win, now_ms, "all");
    assert_eq!(all_report.totals.opened, 3);
    assert_eq!(all_report.totals.reverted, 2);
}

#[test]
fn universal_run_metrics_machine_json_and_20char_ledger() {
    let dir = tempdir().unwrap();
    let state_root = dir.path().join("ap-state");
    let ledger_dir = state_root.join("ledger");
    fs::create_dir_all(&ledger_dir).unwrap();

    let repo = "acme/universal";
    let ledger_file = ledger_dir.join(format!("{}.jsonl", short_hash(repo)));
    let lines = [
        json!({"event": "tick", "at": "2026-04-15T16:15:00Z", "issue": 7, "prNumber": 70, "status": "pr-opened"}),
        json!({"event": "tick", "at": "2026-04-15T16:45:00Z", "issue": 7, "prNumber": 70, "stage": "land", "executed": true, "mergeAction": "merge-squash", "mergeSha": "1234567abcdef"}),
        json!({"event": "tick", "at": "2026-04-15T17:00:00Z", "issue": 8, "status": "out-of-scope"}),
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

    let cfg_path = dir.path().join("machine.json");
    fs::write(
        &cfg_path,
        json!({
            "metrics": {
                "timezone": "America/Los_Angeles",
                "day_start": "09:00",
                "weeks": 3,
                "by": "week",
                "repos": [repo]
            }
        })
        .to_string(),
    )
    .unwrap();

    let now_ms = parse_timestamp_ms("2026-04-15T18:00:00Z").unwrap();
    let mut env = BTreeMap::new();
    env.insert(
        "PDD_MACHINE_CONFIG".to_string(),
        cfg_path.display().to_string(),
    );

    // 1. Machine config supplies timezone, day_start, weeks, by, and fallback repos!
    let cfg_out = run_universal_metrics(
        &["--offline".to_string(), "--json".to_string()],
        dir.path(),
        Some(&state_root),
        &env,
        Some(now_ms),
    );
    assert_eq!(cfg_out.exit_code, 0, "stderr={}", cfg_out.stderr);
    let parsed: Value = serde_json::from_str(&cfg_out.stdout).unwrap();
    assert_eq!(parsed["schema"], json!(METRICS_SCHEMA));
    assert_eq!(parsed["window"]["timezone"], json!("America/Los_Angeles"));
    assert_eq!(parsed["window"]["dayStart"], json!("09:00"));
    assert_eq!(parsed["window"]["groupBy"], json!("week"));
    assert_eq!(parsed["windows"].as_array().unwrap().len(), 3);
    assert_eq!(parsed["totals"]["opened"], json!(1));
    assert_eq!(parsed["totals"]["merged"], json!(1));
    assert_eq!(parsed["runs"]["outOfScope"], json!(1));
    assert_eq!(parsed["runs"]["eligible"], json!(2));
    assert_eq!(parsed["runs"]["other"], json!(1));
    assert_eq!(parsed["runs"]["prRateEligiblePct"], json!(50.0));

    // 2. Calling `run_universal_metrics` with explicit flags overrides machine config
    let out = run_universal_metrics(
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
            "--offline".to_string(),
        ],
        dir.path(),
        Some(&state_root),
        &env,
        Some(now_ms),
    );
    assert_eq!(out.exit_code, 0, "stderr={}", out.stderr);
    let p2: Value = serde_json::from_str(&out.stdout).unwrap();
    assert_eq!(p2["window"]["label"], json!("today"));
    assert_eq!(p2["totals"]["opened"], json!(1));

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

use pdd_metrics::core::tz::parse_timestamp_ms;
use pdd_metrics::metrics::universal::{
    calculate_universal_metrics_report, classify_ledger_run, format_universal_metrics_markdown,
    format_universal_metrics_text, resolve_time_window, TimeWindowRequest, UniversalRepoInput,
};
use serde_json::json;

#[test]
fn classify_ledger_run_handles_out_of_scope_variants_and_fallbacks() {
    assert_eq!(
        classify_ledger_run(&json!({
            "event": "tick",
            "issue": 11,
            "status": "out-of-scope",
            "reason": "Hosted ops task"
        })),
        Some("outOfScope")
    );
    assert_eq!(
        classify_ledger_run(&json!({ "event": "tick", "issue": 12, "status": "out_of_scope" })),
        Some("outOfScope")
    );
    assert_eq!(
        classify_ledger_run(&json!({ "event": "tick", "issue": 13, "outcome": "out-of-scope" })),
        Some("outOfScope")
    );
    assert_eq!(
        classify_ledger_run(
            &json!({ "event": "tick", "issue": 14, "status": "   ", "outcome": "out_of_scope" })
        ),
        Some("outOfScope")
    );
    assert_eq!(
        classify_ledger_run(&json!({ "event": "tick", "issue": 15, "status": "  OUT-OF-SCOPE  " })),
        Some("outOfScope")
    );
    assert_eq!(
        classify_ledger_run(&json!({ "event": "tick", "issue": 16, "status": "cross-repo" })),
        Some("other")
    );
    assert_eq!(
        classify_ledger_run(&json!({ "event": "tick", "issue": 18, "prNumber": 90 })),
        Some("prOpened")
    );
    assert_eq!(
        classify_ledger_run(&json!({
            "event": "tick",
            "stage": "land",
            "prNumber": 90,
            "status": "land-failed"
        })),
        Some("failed")
    );
    assert_eq!(
        classify_ledger_run(&json!({ "event": "tick", "status": "idle" })),
        None
    );
    assert_eq!(
        classify_ledger_run(&json!({ "event": "tick", "outcome": "SKIPPED" })),
        None
    );
    assert_eq!(
        classify_ledger_run(&json!({ "event": "tick-parallel", "completed": 2 })),
        None
    );
}

#[test]
fn out_of_scope_bucket_and_eligible_pr_rate_parity() {
    let now_ms = parse_timestamp_ms("2026-11-29T18:00:00Z").expect("ts");
    let win = resolve_time_window(&TimeWindowRequest {
        now_ms,
        tz: "UTC",
        day_start: "00:00",
        window: Some("48h"),
        since: None,
        until: None,
        ..Default::default()
    })
    .expect("window");

    // 1. Single repo with mixed outcomes including out-of-scope variants.
    let single = calculate_universal_metrics_report(
        &[UniversalRepoInput {
            repo: "acme/single".to_string(),
            open_issues: Some(4),
            ledger_available: true,
            github_status: "live".to_string(),
            warning: None,
            autopilot_label: "pdd:autopilot".to_string(),
            prs: vec![],
            issues: None,
            commit_messages: vec![],
            ledger_entries: vec![
                json!({ "event": "tick", "at": "2026-11-28T10:00:00Z", "issue": 1, "prNumber": 10 }),
                json!({ "event": "tick", "at": "2026-11-28T11:00:00Z", "issue": 2, "prNumber": 11 }),
                json!({ "event": "tick", "at": "2026-11-28T12:00:00Z", "issue": 3, "status": "already-fixed" }),
                json!({ "event": "tick", "at": "2026-11-28T13:00:00Z", "issue": 4, "status": "failed" }),
                json!({ "event": "tick", "at": "2026-11-28T14:00:00Z", "issue": 5, "status": "out-of-scope" }),
                json!({ "event": "tick", "at": "2026-11-28T15:00:00Z", "issue": 6, "status": "out_of_scope" }),
                json!({ "event": "tick", "at": "2026-11-28T16:00:00Z", "issue": 7, "outcome": "out-of-scope" }),
                json!({ "event": "tick", "at": "2026-11-28T17:00:00Z", "issue": 8, "status": "cross-repo" }),
                json!({ "event": "tick", "at": "2026-11-28T18:00:00Z", "status": "idle" }),
                json!({ "event": "tick", "at": "2026-11-20T00:00:00Z", "issue": 9, "status": "out-of-scope" }),
            ],
        }],
        &win,
        now_ms,
    );

    let r = &single.runs.counts;
    assert_eq!(r.total, 8);
    assert_eq!(r.out_of_scope, 3);
    assert_eq!(r.eligible, 5);
    assert_eq!(r.pr_opened, 2);
    assert_eq!(r.already_fixed, 1);
    assert_eq!(r.failed, 1);
    assert_eq!(r.other, 1);
    assert_eq!(r.pr_rate_eligible_pct, Some(40.0));
    assert_eq!(single.by_repo[0].runs.eligible, 5);
    assert_eq!(single.by_repo[0].runs.out_of_scope, 3);
    assert_eq!(single.by_repo[0].runs.pr_rate_eligible_pct, Some(40.0));

    let json_val = serde_json::to_value(&single).expect("serialize");
    assert_eq!(json_val["runs"]["outOfScope"], 3);
    assert_eq!(json_val["runs"]["eligible"], 5);
    assert_eq!(json_val["runs"]["prRateEligiblePct"], 40.0);

    let text = format_universal_metrics_text(&single);
    assert!(text.contains("Run Outcomes (local ledger · 8 runs · 5 eligible)"));
    assert!(text.contains("failed=1 · out-of-scope=3 · other=1"));
    assert!(text.contains("PR rate (eligible):    40.0% (2/5)"));

    let md = format_universal_metrics_markdown(&single);
    assert!(md.contains("**Runs (8, 5 eligible · PR rate 40.0% (2/5)):**"));
    assert!(md.contains("1 failed · 3 out-of-scope · 1 other"));

    // 2. Zero eligible runs (all out-of-scope): pr_rate_eligible_pct is None and renders n/a (0/0).
    let zero_eligible = calculate_universal_metrics_report(
        &[UniversalRepoInput {
            repo: "acme/oos".to_string(),
            open_issues: None,
            ledger_available: true,
            github_status: "live".to_string(),
            warning: None,
            autopilot_label: "pdd:autopilot".to_string(),
            prs: vec![],
            issues: None,
            commit_messages: vec![],
            ledger_entries: vec![
                json!({ "event": "tick", "at": "2026-11-28T14:00:00Z", "issue": 1, "status": "out-of-scope" }),
                json!({ "event": "tick", "at": "2026-11-28T15:00:00Z", "issue": 2, "status": "out_of_scope" }),
            ],
        }],
        &win,
        now_ms,
    );
    assert_eq!(zero_eligible.runs.counts.total, 2);
    assert_eq!(zero_eligible.runs.counts.out_of_scope, 2);
    assert_eq!(zero_eligible.runs.counts.eligible, 0);
    assert_eq!(zero_eligible.runs.counts.pr_rate_eligible_pct, None);
    let zero_text = format_universal_metrics_text(&zero_eligible);
    assert!(zero_text.contains("PR rate (eligible):    n/a (0/0)"));
    let zero_md = format_universal_metrics_markdown(&zero_eligible);
    assert!(zero_md.contains("**Runs (2, 0 eligible · PR rate n/a (0/0)):**"));
}

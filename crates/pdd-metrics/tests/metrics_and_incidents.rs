use pdd_metrics::core::cost::{
    apply_cost_measurement, capture_session_file, cost_report, cost_status_lines,
    read_github_call_count, record_cost_github, CostRunSummaryInput, RunCostRecord,
};
use pdd_metrics::core::funnel::{
    build_funnel_summary, compute_stage_funnel, evaluate_mature_cohort,
    extract_graphql_reopened_events, resolve_standup_window, DEFAULT_STANDUP_HOUR,
};
use pdd_metrics::core::telemetry::{
    build_tiered_agent_args, estimate_daily_capacity, extract_harness_tokens,
    resolve_step_model_tier, summarize_issue_phases, CapacityEstimateInput, PhaseSpan,
};
use pdd_metrics::core::tz::{local_anchor_utc_ms, parse_timestamp_ms, validate_timezone};
use pdd_metrics::incidents::investigator::{
    classify_incident_bucket, collect_core_local_incidents, defang_mentions, diagnose_stuck_cause,
    format_investigation_markdown, incident_fingerprint, investigate_incidents,
    load_investigation_ledger, persist_daily_investigation_report, read_latest_daily_investigation,
};
use pdd_metrics::incidents::regressions::{
    append_bounded_flake_entries, blames_merge_pr, evaluate_shard_flake_rerun,
    format_recurring_flakes_line, normalize_flake_entry, parse_flake_ledger, regression_scan,
    regression_scan_with_options, select_circuit_breaker_regression, summarize_recurring_flakes,
    RegressionScanOptions, RegressionScanRequest,
};
use pdd_metrics::incidents::reports::{
    classify_non_defect, list_report_drafts, report_fingerprint, save_report_draft,
    send_report_draft, summarize_conversion_drops, validate_report_draft,
};
use pdd_metrics::metrics::command::{build_merged_regression_candidates, run_metrics, PrMeta};
use pdd_metrics::metrics::model::{
    apply_metrics_toggle, calculate_autopilot_metrics, is_metrics_enabled, MetricsCalculationInput,
    MetricsConfig,
};
use pdd_metrics::metrics::render::{format_metrics_text, render_metrics_html};
use pdd_metrics::metrics::store::{record_autopilot_metric, set_autopilot_metrics_recording};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use tempfile::tempdir;

#[test]
fn tzif_dst_standup_windows_exact_23h_and_25h() {
    assert_eq!(
        validate_timezone(Some("America/Los_Angeles")).unwrap(),
        "America/Los_Angeles"
    );
    assert!(validate_timezone(Some("Not/A_Real_Zone")).is_err());

    // 2026-03-08 is US Spring Forward (PDT starts at 02:00 -> 03:00), so 9am Sat -> 9am Sun is 23h
    let spring = resolve_standup_window(
        0,
        Some("2026-03-08"),
        Some("America/Los_Angeles"),
        DEFAULT_STANDUP_HOUR,
    )
    .expect("spring window");
    assert!((spring.duration_hours() - 23.0).abs() < 1e-6);

    // 2026-11-01 is US Fall Back (PST resumes at 02:00 -> 01:00), so 9am Sat -> 9am Sun is 25h
    let fall = resolve_standup_window(
        0,
        Some("2026-11-01"),
        Some("America/Los_Angeles"),
        DEFAULT_STANDUP_HOUR,
    )
    .expect("fall window");
    assert!((fall.duration_hours() - 25.0).abs() < 1e-6);

    // Standard day is 24h
    let std_day = resolve_standup_window(
        0,
        Some("2026-04-15"),
        Some("America/Los_Angeles"),
        DEFAULT_STANDUP_HOUR,
    )
    .expect("std window");
    assert!((std_day.duration_hours() - 24.0).abs() < 1e-6);

    // Verify local_anchor_utc_ms matches exact PDT (-7h) vs PST (-8h)
    let winter = local_anchor_utc_ms(2026, 1, 15, 9, "America/Los_Angeles").unwrap();
    let winter_expected = parse_timestamp_ms("2026-01-15T17:00:00Z").unwrap();
    assert_eq!(winter, winter_expected);
    let summer = local_anchor_utc_ms(2026, 7, 15, 9, "America/Los_Angeles").unwrap();
    let summer_expected = parse_timestamp_ms("2026-07-15T16:00:00Z").unwrap();
    assert_eq!(summer, summer_expected);
}

#[test]
fn funnel_and_mature_7day_cohort_tracking() {
    let summary = build_funnel_summary(Some(10), "10", 5, 4, 3, 1, true);
    assert_eq!(summary.taken_pct, Some(50.0));
    assert_eq!(summary.pr_pct, Some(80.0));
    assert_eq!(summary.merged_of_pr_pct, Some(75.0));
    assert!(summary.line.contains("10 Pool -> 5 Taken (50.0%)"));

    let funnel = compute_stage_funnel(
        &[
            json!({ "repo": "acme/app", "issue": 1, "status": "ended", "at": 1000 }),
            json!({ "repo": "acme/app", "issue": 1, "status": "merged", "pr": 10, "at": 2000, "gates": { "suite": "pass", "review": "pass" } }),
            json!({ "repo": "acme/app", "issue": 2, "status": "needs-decision", "at": 1500 }),
        ],
        &["suite", "review"],
    );
    assert_eq!(funnel["counts"]["considered"], json!(2));
    assert_eq!(funnel["counts"]["attempts"], json!(3));
    assert_eq!(funnel["counts"]["merged"], json!(1));
    assert_eq!(funnel["counts"]["realHold"], json!(1));

    let gql = json!({
        "data": {
            "r0": {
                "nameWithOwner": "acme/app",
                "issues": {
                    "nodes": [
                        {
                            "number": 1,
                            "timelineItems": {
                                "nodes": [
                                    { "__typename": "ReopenedEvent", "createdAt": "2026-04-03T12:00:00Z", "actor": { "login": "alice" } }
                                ]
                            }
                        }
                    ]
                }
            }
        }
    });
    let reopens = extract_graphql_reopened_events(&gql, None);
    assert_eq!(reopens.len(), 1);

    let now_ms = parse_timestamp_ms("2026-04-15T00:00:00Z").unwrap();
    let cohort = evaluate_mature_cohort(
        &[
            json!({ "repo": "acme/app", "issue": 1, "pr": 10, "mergedAt": "2026-04-01T00:00:00Z" }),
            json!({ "repo": "acme/app", "issue": 2, "pr": 11, "mergedAt": "2026-04-12T00:00:00Z" }),
        ],
        now_ms,
        Some(7.0),
        &reopens,
        &[],
        &[],
    );
    assert_eq!(cohort["mature"]["total"], json!(1));
    assert_eq!(cohort["mature"]["reopened"], json!(1));
    assert_eq!(cohort["immature"]["total"], json!(1));
    assert_eq!(cohort["immature"]["clean"], json!(1));
}

#[test]
fn telemetry_phases_tokens_tiering_capacity_and_cost_ledger() {
    // Overlapping intervals merge wall-clock cleanly
    let phases = summarize_issue_phases(&[
        PhaseSpan {
            phase: "code".to_string(),
            started_at: Some(1000),
            ended_at: Some(61_000),
            duration_ms: 60_000,
            machine: Some("mac1".to_string()),
            agent: Some("codex".to_string()),
            step: None,
        },
        PhaseSpan {
            phase: "check".to_string(),
            started_at: Some(31_000),
            ended_at: Some(91_000),
            duration_ms: 60_000,
            machine: Some("mac1".to_string()),
            agent: Some("codex".to_string()),
            step: None,
        },
    ]);
    assert_eq!(phases["totalDurationMs"], json!(120_000));
    assert_eq!(phases["wallClockMs"], json!(90_000));

    // Codex + Claude token extraction
    let codex_log = concat!(
        r#"{"type":"turn.completed","usage":{"input_tokens":1000,"cached_input_tokens":800,"output_tokens":200,"total_tokens":1200}}"#,
        "\n"
    );
    let ctok = extract_harness_tokens(codex_log, None);
    assert!(ctok.observed);
    assert_eq!(ctok.agent.as_deref(), Some("codex"));
    assert_eq!(ctok.uncached_input_tokens, 200.0);
    assert_eq!(ctok.effective_tokens, 480.0);

    // Model tiering args
    let mut env = BTreeMap::new();
    env.insert("PDD_MODEL_TIERING".to_string(), "1".to_string());
    let worker_tier =
        resolve_step_model_tier("codex", Some("code"), None, None, None, &env).unwrap();
    assert!(worker_tier.enabled);
    assert_eq!(worker_tier.model.as_deref(), Some("gpt-5.4-mini"));
    let args = build_tiered_agent_args(&worker_tier);
    assert!(args.contains(&"--model".to_string()));
    assert!(args.contains(&"model_reasoning_effort=\"medium\"".to_string()));

    // Daily capacity estimation
    let cap = estimate_daily_capacity(&CapacityEstimateInput::default());
    assert_eq!(cap["rows"].as_array().unwrap().len(), 4);

    // Cost ledger session capture + measurement + report
    let dir = tempdir().unwrap();
    let sess = dir.path().join("rollout-test.jsonl");
    fs::write(
        &sess,
        "{\"type\":\"event_msg\",\"payload\":{\"type\":\"token_count\",\"info\":{\"total_token_usage\":{\"input_tokens\":500,\"cached_input_tokens\":100,\"output_tokens\":50,\"total_tokens\":550}}}}\n",
    )
    .unwrap();
    let mut cost = RunCostRecord::initial("merged", 10_000);
    capture_session_file(
        &mut cost,
        "codex",
        "0195f1b2-3c4d-7e8f-9a0b-1c2d3e4f5a6b",
        dir.path(),
        &sess,
        10_000,
    );
    assert_eq!(cost.tokens.len(), 1);
    apply_cost_measurement(
        &mut cost,
        "suite-1",
        Some(2.5),
        Some(1.0),
        Some("merged"),
        10_500,
    )
    .unwrap();
    // Idempotent repeat passes; conflicting repeat errors
    apply_cost_measurement(
        &mut cost,
        "suite-1",
        Some(2.5),
        Some(1.0),
        Some("merged"),
        10_500,
    )
    .unwrap();
    assert!(apply_cost_measurement(&mut cost, "suite-1", Some(9.0), None, None, 10_500).is_err());
    record_cost_github(dir.path(), 10_600);
    assert_eq!(read_github_call_count(dir.path()), 1);

    let rep = cost_report(
        &[CostRunSummaryInput {
            repo: "acme/app".to_string(),
            issue: 1,
            run_id: "r1".to_string(),
            started_at: 9000,
            cost,
        }],
        11_000,
    );
    let txt = cost_status_lines(&rep);
    assert!(txt.contains("Issue costs"));
    assert!(txt.contains("merged 1"));
}

#[test]
fn reports_regressions_flakes_and_investigator_4_buckets() {
    // Non-defect filter + draft validation + save/list
    let nd =
        classify_non_defect(&json!({ "code": "rate-limit", "text": "HTTP 429 quota exceeded" }))
            .expect("non-defect");
    assert_eq!(nd.category(), "quota_or_service");

    let dir = tempdir().unwrap();
    let reports_root = dir.path().join("reports");
    let (_, d1) = save_report_draft(
        &reports_root,
        &json!({ "kind": "pdd", "component": "core", "code": "tick-crash", "detail": "boom /Users/bob/secret" }),
        "build",
        Some("0.1.52"),
        Some("codex"),
        &["secret-repo".to_string()],
        1_000_000,
    )
    .unwrap();
    assert_eq!(
        d1["fingerprint"],
        json!(report_fingerprint(
            "pdd",
            "core",
            "tick-crash",
            Some("0.1.52")
        ))
    );
    assert!(!validate_report_draft(&d1, None, 0, 3).ok());
    let (_, d2) = save_report_draft(
        &reports_root,
        &json!({ "kind": "pdd", "component": "core", "code": "tick-crash", "detail": "boom again" }),
        "build",
        Some("0.1.52"),
        Some("codex"),
        &[],
        1_001_000,
    )
    .unwrap();
    assert!(validate_report_draft(&d2, None, 0, 3).ok());
    assert_eq!(list_report_drafts(&reports_root).len(), 1);

    let drops = summarize_conversion_drops(
        &[
            json!({ "outcome": "merged", "at": 1_000_000 }),
            json!({ "outcome": "needs-person", "at": 1_000_000 }),
        ],
        1_001_000,
        7,
    );
    assert_eq!(drops["zeroEditRatePct"], json!(50.0));

    // Flake ledger + recurring summary + shard rerun + circuit breaker
    let now_ms = parse_timestamp_ms("2026-04-15T12:00:00Z").unwrap();
    let raw = append_bounded_flake_entries(
        "",
        &[
            json!({ "repo": "acme/app", "target": "test/net.test.mjs", "outcome": "flaked-then-passed", "issue": 1, "ts": "2026-04-13T10:00:00Z" }),
            json!({ "repo": "acme/app", "target": "test/net.test.mjs", "outcome": "flaked-then-passed", "issue": 2, "ts": "2026-04-14T10:00:00Z" }),
            json!({ "repo": "acme/app", "target": "test/net.test.mjs", "outcome": "flaked-then-passed", "issue": 3, "ts": "2026-04-15T10:00:00Z" }),
        ],
        500,
        now_ms,
    );
    let parsed_flakes = parse_flake_ledger(&raw);
    assert_eq!(parsed_flakes.len(), 3);
    let fsum = summarize_recurring_flakes(&parsed_flakes, now_ms, 7, 3, None);
    assert_eq!(fsum.recurring.len(), 1);
    let fline = format_recurring_flakes_line(&fsum, true, 5).unwrap();
    assert!(fline.contains("test/net.test.mjs (3x"));

    let shard_res = evaluate_shard_flake_rerun(
        &[
            json!({ "id": 1, "name": "test (shard 1/4)", "status": "completed", "conclusion": "failure" }),
            json!({ "id": 2, "name": "test (shard 2/4)", "status": "completed", "conclusion": "success" }),
            json!({ "id": 3, "name": "test (shard 3/4)", "status": "completed", "conclusion": "success" }),
            json!({ "id": 4, "name": "test (shard 4/4)", "status": "completed", "conclusion": "success" }),
        ],
        &[],
        "abc1234",
        None,
    );
    assert_eq!(shard_res["action"], json!("rerun"));

    // Circuit breaker trips on 2 distinct reopened issues within 24h, not on 1
    let one_reopen = select_circuit_breaker_regression(
        &[json!({ "kind": "reopened", "pr": 10, "issue": 1, "at": "2026-04-15T10:00:00Z" })],
        None,
        now_ms,
        None,
        2,
        86_400_000,
    );
    assert!(one_reopen.is_none());
    let two_reopens = select_circuit_breaker_regression(
        &[
            json!({ "kind": "reopened", "pr": 10, "issue": 1, "at": "2026-04-15T10:00:00Z" }),
            json!({ "kind": "reopened", "pr": 11, "issue": 2, "at": "2026-04-15T11:00:00Z" }),
        ],
        None,
        now_ms,
        None,
        2,
        86_400_000,
    );
    assert_eq!(two_reopens.unwrap()["kind"], json!("reopened_cluster"));

    // Investigator 4-bucket classification + mention defanging + ledger persistence
    assert_eq!(defang_mentions("cc @alice please"), "cc `@alice` please");
    let cls = classify_incident_bucket(&json!({ "code": "lease-expired" }), &[]);
    assert_eq!(cls.bucket, "orchestrator");
    let fp1 = incident_fingerprint(
        &json!({ "repo": "acme/app", "code": "lease-expired", "target": "run #12 sha a1b2c3d" }),
        &cls,
        &[],
    );
    let fp2 = incident_fingerprint(
        &json!({ "repo": "acme/app", "code": "lease-expired", "target": "run #99 sha f9e8d7c" }),
        &cls,
        &[],
    );
    assert_eq!(fp1, fp2);

    let diag = diagnose_stuck_cause(
        &json!({ "code": "quota-exhausted", "detail": "token expired" }),
        &[],
        None,
        Some("/tmp/run.log"),
    );
    assert_eq!(diag["bucket"], json!("environment"));

    let inv_rep = investigate_incidents(
        &[
            json!({ "repo": "acme/app", "code": "lease-expired", "detail": "ping @bob at /home/alice/x" }),
            json!({ "repo": "acme/app", "code": "protected-path", "detail": "pdd.json" }),
        ],
        Some("acme/app"),
        Some("2026-04-15"),
        Some("UTC"),
        now_ms,
        &BTreeSet::new(),
        &[],
    );
    assert_eq!(inv_rep["summary"]["uniqueFindings"], json!(2));
    let md = format_investigation_markdown(&inv_rep, &[]);
    assert!(md.contains("Daily Autopilot Investigation (2026-04-15)"));
    assert!(!md.contains("/home/alice"));

    persist_daily_investigation_report(dir.path(), &inv_rep, now_ms).unwrap();
    let (seen, _) = load_investigation_ledger(dir.path());
    assert_eq!(seen.len(), 2);
    assert!(read_latest_daily_investigation(dir.path()).is_some());

    // Local core incident harvesting
    let core_dir = dir.path().join("demo-core");
    fs::create_dir_all(&core_dir).unwrap();
    fs::write(
        core_dir.join("history.jsonl"),
        "{\"outcome\":\"ended\",\"issue\":5,\"code\":\"suite-fail\",\"text\":\"tests red\"}\n",
    )
    .unwrap();
    let harvested = collect_core_local_incidents(&core_dir, Some("acme/app"), None);
    assert_eq!(harvested.len(), 1);
}

#[test]
fn metrics_model_store_and_cli_on_off_json_html() {
    let dir = tempdir().unwrap();
    let env = BTreeMap::new();
    let now_ms = parse_timestamp_ms("2026-04-15T17:00:00Z").unwrap();

    // Toggle off -> recording skipped; toggle on -> recording works
    let off_cfg = set_autopilot_metrics_recording(
        "off",
        Some("acme/app"),
        Some(dir.path()),
        &env,
        now_ms - 60_000,
    )
    .unwrap();
    assert!(!is_metrics_enabled(&off_cfg, Some("acme/app")));
    let (rec_skip, en_skip, _) = record_autopilot_metric(
        &json!({ "repo": "acme/app", "issue": 1, "status": "merged" }),
        Some(dir.path()),
        &env,
        now_ms - 30_000,
    );
    assert!(!rec_skip);
    assert!(!en_skip);

    let on_cfg = set_autopilot_metrics_recording(
        "on",
        Some("acme/app"),
        Some(dir.path()),
        &env,
        now_ms - 10_000,
    )
    .unwrap();
    assert!(is_metrics_enabled(&on_cfg, Some("acme/app")));
    let (rec_ok, en_ok, _) = record_autopilot_metric(
        &json!({ "repo": "acme/app", "issue": 2, "pr": 20, "status": "merged", "durationMinutes": 12.0, "at": now_ms - 5_000 }),
        Some(dir.path()),
        &env,
        now_ms - 5_000,
    );
    assert!(rec_ok && en_ok);

    // CLI text, JSON, HTML, invalid flags
    let text_out = run_metrics(
        &["full".to_string(), "--standup".to_string()],
        dir.path(),
        Some(dir.path()),
        &env,
        Some(now_ms),
        true,
    );
    assert_eq!(text_out.exit_code, 0);
    assert!(text_out.stdout.contains("PDD Autopilot Metrics"));
    assert!(text_out.stdout.contains("Work Mix"));

    let json_out = run_metrics(
        &["--json".to_string()],
        dir.path(),
        Some(dir.path()),
        &env,
        Some(now_ms),
        true,
    );
    assert_eq!(json_out.exit_code, 0);
    let parsed: serde_json::Value = serde_json::from_str(&json_out.stdout).unwrap();
    assert_eq!(parsed["schema"], json!("pdd.autopilot.metrics.v1"));

    let html_file = dir.path().join("dash.html");
    let html_out = run_metrics(
        &[
            "--html".to_string(),
            "--file".to_string(),
            html_file.to_string_lossy().into_owned(),
        ],
        dir.path(),
        Some(dir.path()),
        &env,
        Some(now_ms),
        true,
    );
    assert_eq!(html_out.exit_code, 0);
    let html = fs::read_to_string(&html_file).unwrap();
    assert!(html.contains("<!doctype html>"));

    // Invalid flags return exit code 2
    let bad = run_metrics(
        &["--json".to_string(), "--html".to_string()],
        dir.path(),
        Some(dir.path()),
        &env,
        Some(now_ms),
        true,
    );
    assert_eq!(bad.exit_code, 2);

    // Verify exact 0.1.54 `metrics off` / `metrics on` CLI wording (global and per-repo)
    let off_global = run_metrics(
        &["off".to_string()],
        dir.path(),
        Some(dir.path()),
        &env,
        Some(now_ms),
        true,
    );
    assert_eq!(off_global.exit_code, 0);
    assert_eq!(
        off_global.stdout,
        "Autopilot metrics recording is OFF (existing history preserved).\n"
    );
    let on_global = run_metrics(
        &["on".to_string()],
        dir.path(),
        Some(dir.path()),
        &env,
        Some(now_ms),
        true,
    );
    assert_eq!(on_global.exit_code, 0);
    assert_eq!(on_global.stdout, "Autopilot metrics recording is ON.\n");
    let off_repo = run_metrics(
        &[
            "off".to_string(),
            "--repo".to_string(),
            "acme/app".to_string(),
        ],
        dir.path(),
        Some(dir.path()),
        &env,
        Some(now_ms),
        true,
    );
    assert_eq!(off_repo.exit_code, 0);
    assert_eq!(
        off_repo.stdout,
        "Autopilot metrics recording is OFF for acme/app (existing history preserved).\n"
    );

    // Direct model toggle + text/html rendering sanity check
    let toggled = apply_metrics_toggle(&MetricsConfig::default(), "off", None, now_ms).unwrap();
    let calc = calculate_autopilot_metrics(&MetricsCalculationInput {
        now_ms,
        recording: toggled,
        regressions_complete: true,
        ..MetricsCalculationInput::default()
    })
    .unwrap();
    assert!(format_metrics_text(&calc, None).contains("Recording: OFF"));
    assert!(render_metrics_html(&calc).contains("Recording: OFF"));
}

struct MockGh {
    bin_dir: PathBuf,
    routes_path: PathBuf,
    calls_path: PathBuf,
    home_dir: PathBuf,
}

impl MockGh {
    fn setup(root: &Path, routes: Value) -> Self {
        let bin_dir = root.join("mock-bin");
        let home_dir = root.join("mock-home");
        fs::create_dir_all(&bin_dir).unwrap();
        fs::create_dir_all(&home_dir).unwrap();
        let routes_path = root.join("gh-routes.json");
        let calls_path = root.join("gh-calls.jsonl");
        fs::write(&routes_path, serde_json::to_string_pretty(&routes).unwrap()).unwrap();
        let script = format!(
            r#"#!/usr/bin/env python3
import json, os, sys

ROUTES_PATH = {routes:?}
CALLS_PATH = {calls:?}
args = sys.argv[1:]
stdin_text = sys.stdin.read() if not sys.stdin.isatty() else ""
with open(CALLS_PATH, "a", encoding="utf-8") as logf:
    logf.write(json.dumps({{"args": args, "stdin": stdin_text}}) + "\n")

with open(ROUTES_PATH, "r", encoding="utf-8") as rf:
    cfg = json.load(rf)

if len(args) >= 2 and args[0] == "api" and args[1] == "graphql":
    query = ""
    i = 2
    while i < len(args):
        if args[i] in ("-f", "-F") and i + 1 < len(args):
            if args[i + 1].startswith("query="):
                query = args[i + 1][len("query="):]
            i += 2
        else:
            i += 1
    for rule in cfg.get("graphql", []):
        if all(tok in query for tok in rule.get("contains", [])) and all(
            tok not in query for tok in rule.get("not_contains", [])
        ):
            sys.stdout.write(rule.get("stdout", ""))
            sys.stderr.write(rule.get("stderr", ""))
            sys.exit(int(rule.get("code", 0)))
    sys.stderr.write("unmatched graphql query: " + query[:200] + "\n")
    sys.exit(1)

method = "GET"
endpoint = ""
i = 1 if (args and args[0] == "api") else 0
while i < len(args):
    a = args[i]
    if a in ("--method", "-X") and i + 1 < len(args):
        method = args[i + 1].upper()
        i += 2
    elif a in ("--header", "-H", "--input", "-f", "-F") and i + 1 < len(args):
        i += 2
    elif a.startswith("-"):
        i += 1
    else:
        endpoint = a
        i += 1
        break

rest = cfg.get("rest", {{}})
reply = rest.get(f"{{method}} {{endpoint}}") or rest.get(endpoint)
if reply is None:
    sys.stdout.write("HTTP/2.0 404 Not Found\r\n\r\n{{}}")
    sys.stderr.write(f"no mock route for {{method}} {{endpoint}}\n")
    sys.exit(1)

sys.stdout.write(reply.get("stdout", ""))
sys.stderr.write(reply.get("stderr", ""))
sys.exit(int(reply.get("code", 0)))
"#,
            routes = routes_path.to_string_lossy(),
            calls = calls_path.to_string_lossy()
        );
        let gh_path = bin_dir.join("gh");
        fs::write(&gh_path, script).unwrap();
        fs::set_permissions(&gh_path, fs::Permissions::from_mode(0o755)).unwrap();
        Self {
            bin_dir,
            routes_path,
            calls_path,
            home_dir,
        }
    }

    fn set_routes(&self, routes: Value) {
        fs::write(
            &self.routes_path,
            serde_json::to_string_pretty(&routes).unwrap(),
        )
        .unwrap();
    }

    fn env(&self) -> BTreeMap<String, String> {
        let mut env = BTreeMap::new();
        env.insert(
            "PATH".to_string(),
            format!("{}:/usr/bin:/bin", self.bin_dir.display()),
        );
        env.insert("HOME".to_string(), self.home_dir.to_string_lossy().into());
        env
    }

    fn calls(&self) -> Vec<Value> {
        fs::read_to_string(&self.calls_path)
            .unwrap_or_default()
            .lines()
            .filter_map(|l| serde_json::from_str::<Value>(l).ok())
            .collect()
    }
}

fn http_ok(body: &Value) -> Value {
    json!({
        "code": 0,
        "stdout": format!(
            "HTTP/2.0 200 OK\r\nx-ratelimit-remaining: 4999\r\n\r\n{}",
            serde_json::to_string(body).unwrap()
        ),
        "stderr": ""
    })
}

fn http_ok_headers(headers: &str, body: &Value) -> Value {
    json!({
        "code": 0,
        "stdout": format!(
            "HTTP/2.0 200 OK\r\n{headers}\r\n\r\n{}",
            serde_json::to_string(body).unwrap()
        ),
        "stderr": ""
    })
}

#[test]
fn regression_scan_detects_reverts_blames_reopened_and_ignores_machine_reopen() {
    let dir = tempdir().unwrap();
    let core_dir = dir.path().join("core");
    fs::create_dir_all(&core_dir).unwrap();
    fs::write(
        core_dir.join("history.jsonl"),
        concat!(
            "{\"repo\":\"promptdriven/pdd\",\"outcome\":\"merged\",\"pr\":301,\"issue\":101}\n",
            "{\"repo\":\"promptdriven/pdd\",\"outcome\":\"would-merge\",\"pr\":302,\"issue\":102}\n",
            "{\"repo\":\"promptdriven/pdd\",\"outcome\":\"would-merge\",\"pr\":304,\"issue\":104}\n",
        ),
    )
    .unwrap();

    let sha = |d: &str| d.repeat(40);
    let par = |n: &str| format!("{}{n}", "0".repeat(39));

    let mut rest = serde_json::Map::new();
    for (pr, title, state, merged_at, digit) in [
        (
            301,
            "Add metrics v2",
            "closed",
            Some("2026-11-17T12:00:00.000Z"),
            Some("1"),
        ),
        (
            302,
            "Fix observe merge",
            "closed",
            Some("2026-11-18T22:00:00.000Z"),
            Some("2"),
        ),
        (
            303,
            "Cleanup after stop",
            "closed",
            Some("2026-11-19T00:00:00.000Z"),
            Some("3"),
        ),
        (304, "Still open observe PR", "open", None, None),
        (
            305,
            "Stopped PR with mention",
            "closed",
            Some("2026-11-19T01:00:00.000Z"),
            Some("5"),
        ),
        (
            306,
            "Blamed PR",
            "closed",
            Some("2026-11-19T01:30:00.000Z"),
            Some("6"),
        ),
    ] {
        let merge_sha = digit.map(&sha);
        rest.insert(
            format!("repos/promptdriven/pdd/pulls/{pr}"),
            http_ok(&json!({"number":pr,"title":title,"state":state,"merged_at":merged_at,"merge_commit_sha":merge_sha})),
        );
        if let Some(d) = digit {
            let msha = sha(d);
            let psha = par(d);
            rest.insert(
                format!("repos/promptdriven/pdd/commits/{msha}"),
                http_ok(&json!({"sha":msha,"parents":[{"sha":psha}]})),
            );
            for s in [&msha, &psha] {
                rest.insert(
                    format!(
                        "repos/promptdriven/pdd/commits/{s}/check-runs?filter=all&per_page=100"
                    ),
                    http_ok(&json!({"check_runs":[]})),
                );
                rest.insert(
                    format!("repos/promptdriven/pdd/commits/{s}/statuses?per_page=100"),
                    http_ok(&json!([])),
                );
            }
            rest.insert(
                format!("repos/promptdriven/pdd/issues/{pr}/timeline?per_page=100"),
                http_ok(&json!([])),
            );
        }
    }
    rest.insert(
        "repos/promptdriven/pdd/issues?state=all&since=2026-11-17T12%3A00%3A00.000Z&per_page=100"
            .to_string(),
        http_ok(&json!([
            {
                "number": 3528,
                "title": "Metrics regression after merge",
                "body": "Follow-up for #301",
                "created_at": "2026-11-18T10:00:00.000Z",
                "labels": [{"name": "regression"}],
                "html_url": "https://github.com/promptdriven/pdd/issues/3528",
                "repository_url": "https://api.github.com/repos/promptdriven/pdd"
            },
            {
                "number": 3531,
                "title": "Question about #305",
                "body": "See #305 for context",
                "created_at": "2026-11-19T06:00:00.000Z",
                "labels": [],
                "html_url": "https://github.com/promptdriven/pdd/issues/3531",
                "repository_url": "https://api.github.com/repos/promptdriven/pdd"
            },
            {
                "number": 3532,
                "title": "CLI broke after deploy",
                "body": "Regressed by PR #306 on startup",
                "created_at": "2026-11-19T07:00:00.000Z",
                "labels": [],
                "html_url": "https://github.com/promptdriven/pdd/issues/3532",
                "repository_url": "https://api.github.com/repos/promptdriven/pdd"
            }
        ])),
    );
    rest.insert(
        "repos/promptdriven/pdd/pulls?state=all&per_page=100".to_string(),
        http_ok(&json!([])),
    );
    rest.insert(
        "repos/promptdriven/pdd/commits?since=2026-11-17T12%3A00%3A00.000Z&per_page=100".to_string(),
        http_ok(&json!([
            {
                "sha": sha("9"),
                "html_url": format!("https://github.com/promptdriven/pdd/commit/{}", sha("9")),
                "commit": {
                    "message": format!("Revert \"Fix observe merge\"\n\nThis reverts commit {}.", sha("2")),
                    "committer": {"date": "2026-11-19T02:00:00.000Z"}
                }
            }
        ])),
    );
    rest.insert(
        "repos/promptdriven/pdd/issues/101/timeline?per_page=100".to_string(),
        http_ok(&json!([
            {"id":701,"event":"reopened","created_at":"2026-11-18T01:00:00.000Z","actor":{"login":"pdd-bot"},"body":"<!-- pdd:autopilot:reopen -->\nRetrying automatically"}
        ])),
    );
    rest.insert(
        "repos/promptdriven/pdd/issues/102/timeline?per_page=100".to_string(),
        http_ok(&json!([])),
    );
    rest.insert(
        "repos/promptdriven/pdd/issues/103/timeline?per_page=100".to_string(),
        http_ok(&json!([
            {"id":703,"event":"reopened","created_at":"2026-11-19T05:00:00.000Z","actor":{"login":"serhan"},"body":""}
        ])),
    );
    rest.insert(
        "repos/promptdriven/pdd/issues/105/timeline?per_page=100".to_string(),
        http_ok(&json!([])),
    );
    rest.insert(
        "repos/promptdriven/pdd/issues/106/timeline?per_page=100".to_string(),
        http_ok(&json!([])),
    );
    let routes = json!({ "rest": Value::Object(rest) });

    assert!(blames_merge_pr(
        "Regressed by PR #306 on startup",
        "promptdriven/pdd",
        306
    ));
    assert!(!blames_merge_pr(
        "See #305 for context",
        "promptdriven/pdd",
        305
    ));

    let mock = MockGh::setup(dir.path(), routes);
    let now_ms = parse_timestamp_ms("2026-11-20T18:00:00.000Z").unwrap();
    let scan = regression_scan(&RegressionScanRequest {
        root: Some(core_dir),
        repo: "promptdriven/pdd".to_string(),
        candidates: vec![
            json!({ "pr": 303, "issue": 103, "outcome": "stopped" }),
            json!({ "pr": 305, "issue": 105, "outcome": "stopped" }),
            json!({ "pr": 306, "issue": 106, "outcome": "stopped" }),
        ],
        include_ci: true,
        max_requests: 100,
        now_ms,
        env: mock.env(),
        cwd: dir.path().to_path_buf(),
    })
    .unwrap();

    assert_eq!(scan["schema"], json!("pdd.autopilot-regressions.v1"));
    assert_eq!(scan["complete"], json!(true));
    assert_eq!(scan["errors"], json!([]));
    assert_eq!(scan["merges"].as_array().unwrap().len(), 5);
    assert_eq!(
        scan["counts"],
        json!({ "ok": 0, "suspect": 1, "proven": 4 })
    );

    // #301: proven via regression label #3528; machine reopen ignored (1 signal only)
    assert_eq!(scan["merges"][0]["pr"], json!(301));
    assert_eq!(scan["merges"][0]["parent"], json!(par("1")));
    assert_eq!(scan["merges"][0]["classification"], json!("proven"));
    assert_eq!(
        scan["merges"][0]["provenAt"],
        json!("2026-11-18T10:00:00.000Z")
    );
    assert_eq!(scan["merges"][0]["signals"].as_array().unwrap().len(), 1);
    assert_eq!(scan["merges"][0]["signals"][0]["kind"], json!("reference"));
    assert_eq!(scan["merges"][0]["signals"][0]["level"], json!("proven"));

    // #302: proven revert commit on default branch
    assert_eq!(scan["merges"][1]["pr"], json!(302));
    assert_eq!(scan["merges"][1]["classification"], json!("proven"));
    assert_eq!(scan["merges"][1]["signals"][0]["kind"], json!("revert"));
    assert_eq!(scan["merges"][1]["signals"][0]["level"], json!("proven"));

    // #303: proven human reopen on #103
    assert_eq!(scan["merges"][2]["pr"], json!(303));
    assert_eq!(scan["merges"][2]["classification"], json!("proven"));
    assert_eq!(scan["merges"][2]["signals"][0]["kind"], json!("reopened"));

    // #305: unlabeled neutral mention stays suspect
    assert_eq!(scan["merges"][3]["pr"], json!(305));
    assert_eq!(scan["merges"][3]["classification"], json!("suspect"));
    assert_eq!(scan["merges"][3]["signals"][0]["level"], json!("suspect"));

    // #306: unlabeled issue explicitly blaming PR #306 via blames_merge_pr -> proven
    assert_eq!(scan["merges"][4]["pr"], json!(306));
    assert_eq!(scan["merges"][4]["classification"], json!("proven"));
    assert_eq!(scan["merges"][4]["signals"][0]["kind"], json!("reference"));
    assert_eq!(scan["merges"][4]["signals"][0]["level"], json!("proven"));

    assert_eq!(
        scan["days"],
        json!([
            { "date": "2026-11-18", "proven": 1 },
            { "date": "2026-11-19", "proven": 3 }
        ])
    );

    // Circuit breaker trips live directly on regression_scan()["merges"] array
    let breaker =
        select_circuit_breaker_regression(&[], Some(&scan["merges"]), now_ms, None, 2, 86_400_000)
            .expect("circuit breaker must trip on proven revert");
    assert_eq!(breaker["kind"], json!("reverted"));
    assert_eq!(breaker["pr"], json!(302));
}

#[test]
fn regression_scan_detects_parent_pass_merge_fail_ci_and_rate_limit_safety() {
    let dir = tempdir().unwrap();
    let sha = |d: &str| d.repeat(40);
    let par = |n: &str| format!("{}{n}", "a".repeat(39));
    let now_ms = parse_timestamp_ms("2026-11-20T18:00:00.000Z").unwrap();

    // Part 1: parent-pass/merge-fail CI check-runs & commit statuses + rerun clearing
    let mut ci_rest = serde_json::Map::new();
    for (pr, title, merged_at, digit) in [
        (401, "Break CI check", "2026-11-19T10:00:00.000Z", "1"),
        (402, "Inherited red", "2026-11-19T11:00:00.000Z", "2"),
        (403, "Rerun green", "2026-11-19T12:00:00.000Z", "3"),
        (404, "Break status", "2026-11-19T13:00:00.000Z", "4"),
    ] {
        let msha = sha(digit);
        let psha = par(digit);
        ci_rest.insert(
            format!("repos/acme/app/pulls/{pr}"),
            http_ok(&json!({"number":pr,"title":title,"state":"closed","merged_at":merged_at,"merge_commit_sha":msha})),
        );
        ci_rest.insert(
            format!("repos/acme/app/commits/{msha}"),
            http_ok(&json!({"sha":msha,"parents":[{"sha":psha}]})),
        );
        for s in [&msha, &psha] {
            ci_rest.insert(
                format!("repos/acme/app/commits/{s}/check-runs?filter=all&per_page=100"),
                http_ok(&json!({"check_runs":[]})),
            );
            ci_rest.insert(
                format!("repos/acme/app/commits/{s}/statuses?per_page=100"),
                http_ok(&json!([])),
            );
        }
        ci_rest.insert(
            format!("repos/acme/app/issues/{pr}/timeline?per_page=100"),
            http_ok(&json!([])),
        );
    }
    // PR 401: parent success -> merge failure => proven CI regression
    ci_rest.insert(
        format!("repos/acme/app/commits/{}/check-runs?filter=all&per_page=100", sha("1")),
        http_ok(&json!({
            "check_runs": [{"id":101,"name":"ci/unit","status":"completed","conclusion":"failure","completed_at":"2026-11-19T10:15:00.000Z","html_url":"https://github.com/acme/app/runs/101","app":{"id":15368,"slug":"github-actions"}}]
        })),
    );
    ci_rest.insert(
        format!("repos/acme/app/commits/{}/check-runs?filter=all&per_page=100", par("1")),
        http_ok(&json!({
            "check_runs": [{"id":91,"name":"ci/unit","status":"completed","conclusion":"success","completed_at":"2026-11-19T09:50:00.000Z","html_url":"https://github.com/acme/app/runs/91","app":{"id":15368,"slug":"github-actions"}}]
        })),
    );
    // PR 402: parent failure -> merge failure => suspect only
    ci_rest.insert(
        format!("repos/acme/app/commits/{}/check-runs?filter=all&per_page=100", sha("2")),
        http_ok(&json!({
            "check_runs": [{"id":102,"name":"ci/unit","status":"completed","conclusion":"failure","completed_at":"2026-11-19T11:15:00.000Z","html_url":"https://github.com/acme/app/runs/102","app":{"id":15368,"slug":"github-actions"}}]
        })),
    );
    ci_rest.insert(
        format!("repos/acme/app/commits/{}/check-runs?filter=all&per_page=100", par("2")),
        http_ok(&json!({
            "check_runs": [{"id":92,"name":"ci/unit","status":"completed","conclusion":"failure","completed_at":"2026-11-19T10:50:00.000Z","html_url":"https://github.com/acme/app/runs/92","app":{"id":15368,"slug":"github-actions"}}]
        })),
    );
    // PR 403: older failure cleared by newer success rerun => ok
    ci_rest.insert(
        format!("repos/acme/app/commits/{}/check-runs?filter=all&per_page=100", sha("3")),
        http_ok(&json!({
            "check_runs": [
                {"id":10,"name":"ci/unit","status":"completed","conclusion":"failure","completed_at":"2026-11-19T12:10:00.000Z","app":{"id":15368,"slug":"github-actions"}},
                {"id":20,"name":"ci/unit","status":"completed","conclusion":"success","completed_at":"2026-11-19T12:20:00.000Z","app":{"id":15368,"slug":"github-actions"}}
            ]
        })),
    );
    // PR 404: commit status success on parent -> failure on merge => proven
    ci_rest.insert(
        format!("repos/acme/app/commits/{}/statuses?per_page=100", sha("4")),
        http_ok(&json!([
            {"id":204,"context":"deploy/smoke","state":"failure","created_at":"2026-11-19T13:15:00.000Z","updated_at":"2026-11-19T13:15:00.000Z","target_url":"https://ci.example/smoke/204"}
        ])),
    );
    ci_rest.insert(
        format!("repos/acme/app/commits/{}/statuses?per_page=100", par("4")),
        http_ok(&json!([
            {"id":194,"context":"deploy/smoke","state":"success","created_at":"2026-11-19T12:50:00.000Z","updated_at":"2026-11-19T12:50:00.000Z","target_url":"https://ci.example/smoke/194"}
        ])),
    );
    ci_rest.insert(
        "repos/acme/app/issues?state=all&since=2026-11-19T10%3A00%3A00.000Z&per_page=100"
            .to_string(),
        http_ok(&json!([])),
    );
    ci_rest.insert(
        "repos/acme/app/pulls?state=all&per_page=100".to_string(),
        http_ok(&json!([])),
    );
    ci_rest.insert(
        "repos/acme/app/commits?since=2026-11-19T10%3A00%3A00.000Z&per_page=100".to_string(),
        http_ok(&json!([])),
    );
    let ci_routes = json!({ "rest": Value::Object(ci_rest) });

    let mock = MockGh::setup(dir.path(), ci_routes);
    let scan = regression_scan(&RegressionScanRequest {
        root: None,
        repo: "acme/app".to_string(),
        candidates: vec![
            json!({ "pr": 401, "outcome": "merged" }),
            json!({ "pr": 402, "outcome": "merged" }),
            json!({ "pr": 403, "outcome": "merged" }),
            json!({ "pr": 404, "outcome": "merged" }),
        ],
        include_ci: true,
        max_requests: 100,
        now_ms,
        env: mock.env(),
        cwd: dir.path().to_path_buf(),
    })
    .unwrap();

    assert_eq!(scan["complete"], json!(true));
    assert_eq!(
        scan["counts"],
        json!({ "ok": 1, "suspect": 1, "proven": 2 })
    );
    assert_eq!(scan["merges"][0]["classification"], json!("proven"));
    assert_eq!(scan["merges"][0]["signals"][0]["kind"], json!("ci"));
    assert_eq!(
        scan["merges"][0]["signals"][0]["parentUrl"],
        json!("https://github.com/acme/app/runs/91")
    );
    assert_eq!(scan["merges"][1]["classification"], json!("suspect"));
    assert_eq!(scan["merges"][2]["classification"], json!("ok"));
    assert_eq!(scan["merges"][3]["classification"], json!("proven"));
    assert_eq!(scan["merges"][3]["signals"][0]["kind"], json!("ci"));

    let ci_trip =
        select_circuit_breaker_regression(&[], Some(&scan["merges"]), now_ms, None, 2, 86_400_000)
            .expect("proven CI break trips circuit breaker");
    assert_eq!(ci_trip["kind"], json!("ci_broken"));
    // cleared_after_ms after both breaks suppresses older regressions
    let cleared = select_circuit_breaker_regression(
        &[],
        Some(&scan["merges"]),
        now_ms,
        Some(parse_timestamp_ms("2026-11-19T14:00:00.000Z").unwrap()),
        2,
        86_400_000,
    );
    assert!(cleared.is_none());

    // Part 2: Rate limit (429 + Retry-After) stops immediately without leaking stderr secrets,
    // and foreign Link rel="next" URL is rejected while /repositories/<id>/issues is accepted.
    let rl_dir = tempdir().unwrap();
    let rl_routes = json!({
        "rest": {
            "repos/acme/app/pulls/501": http_ok(&json!({"number":501,"title":"First","state":"closed","merged_at":"2026-11-19T10:00:00.000Z","merge_commit_sha":sha("1")})),
            "repos/acme/app/pulls/502": {
                "code": 1,
                "stdout": "HTTP/2.0 429 Too Many Requests\r\nretry-after: 60\r\nx-ratelimit-remaining: 0\r\n\r\n{\"message\":\"API rate limit exceeded\"}",
                "stderr": "Authorization: Bearer ghp_secretToken123"
            },
            "repos/acme/app/pulls/503": http_ok(&json!({"number":503,"title":"Should not be called","state":"closed","merged_at":"2026-11-19T11:00:00.000Z","merge_commit_sha":sha("3")})),
        }
    });
    let rl_mock = MockGh::setup(rl_dir.path(), rl_routes);
    let rl_scan = regression_scan_with_options(
        &RegressionScanRequest {
            root: None,
            repo: "acme/app".to_string(),
            candidates: vec![
                json!({ "pr": 501, "outcome": "merged" }),
                json!({ "pr": 502, "outcome": "merged" }),
                json!({ "pr": 503, "outcome": "merged" }),
            ],
            include_ci: false,
            max_requests: 50,
            now_ms,
            env: rl_mock.env(),
            cwd: rl_dir.path().to_path_buf(),
        },
        &RegressionScanOptions::default(),
    )
    .unwrap();
    assert_eq!(rl_scan["complete"], json!(false));
    let rl_text = serde_json::to_string(&rl_scan).unwrap();
    assert!(!rl_text.contains("ghp_secretToken123"));
    assert!(
        !rl_mock
            .calls()
            .iter()
            .any(|c| c.to_string().contains("pulls/503")),
        "must stop immediately after HTTP 429 without fetching PR #503"
    );

    // Safe Link pagination: follows /repositories/42/issues?page=2, rejects evil.example
    let link_dir = tempdir().unwrap();
    let link_routes = json!({
        "rest": {
            "repos/acme/app/pulls/601": http_ok(&json!({"number":601,"title":"Ship","state":"closed","merged_at":"2026-11-19T10:00:00.000Z","merge_commit_sha":sha("1")})),
            "repos/acme/app/issues?state=all&since=2026-11-19T10%3A00%3A00.000Z&per_page=100": http_ok_headers(
                "x-ratelimit-remaining: 4990\r\nlink: <https://api.github.com/repositories/42/issues?state=all&page=2>; rel=\"next\"",
                &json!([])
            ),
            "repos/acme/app/issues?state=all&page=2": http_ok_headers(
                "x-ratelimit-remaining: 4989\r\nlink: <https://evil.example/repos/acme/app/issues?page=3>; rel=\"next\"",
                &json!([
                    {"number":999,"title":"Regression on #601","body":"Broke #601","created_at":"2026-11-19T12:00:00.000Z","labels":[{"name":"regression"}],"html_url":"https://github.com/acme/app/issues/999","repository_url":"https://api.github.com/repos/acme/app"}
                ])
            ),
            "repos/acme/app/pulls?state=all&per_page=100": http_ok(&json!([])),
            "repos/acme/app/commits?since=2026-11-19T10%3A00%3A00.000Z&per_page=100": http_ok(&json!([])),
            "repos/acme/app/issues/601/timeline?per_page=100": http_ok(&json!([])),
        }
    });
    let link_mock = MockGh::setup(link_dir.path(), link_routes);
    let link_scan = regression_scan(&RegressionScanRequest {
        root: None,
        repo: "acme/app".to_string(),
        candidates: vec![json!({ "pr": 601, "outcome": "merged" })],
        include_ci: false,
        max_requests: 50,
        now_ms,
        env: link_mock.env(),
        cwd: link_dir.path().to_path_buf(),
    })
    .unwrap();
    // Preserved proven signal from valid page 2, rejected evil.example page 3 (complete: false)
    assert_eq!(link_scan["counts"]["proven"], json!(1));
    assert_eq!(link_scan["complete"], json!(false));
    assert!(!link_mock
        .calls()
        .iter()
        .any(|c| c.to_string().contains("evil.example")));
}

#[test]
fn shard_flake_rerun_and_flake_ledger_exports() {
    let now_ms = parse_timestamp_ms("2026-04-15T12:00:00Z").unwrap();
    // Wait when a sibling shard in the same workflow is still running
    let waiting = evaluate_shard_flake_rerun(
        &[
            json!({ "id": 11, "name": "test (shard 1/4)", "status": "completed", "conclusion": "failure", "details_url": "https://github.com/acme/app/actions/runs/9001/job/11" }),
            json!({ "id": 12, "name": "test (shard 2/4)", "status": "in_progress", "conclusion": null, "details_url": "https://github.com/acme/app/actions/runs/9001/job/12" }),
            json!({ "id": 13, "name": "test (shard 3/4)", "status": "completed", "conclusion": "success", "details_url": "https://github.com/acme/app/actions/runs/9001/job/13" }),
            json!({ "id": 14, "name": "test (shard 4/4)", "status": "completed", "conclusion": "success", "details_url": "https://github.com/acme/app/actions/runs/9001/job/14" }),
        ],
        &[],
        "deadbeef",
        None,
    );
    assert_eq!(waiting["action"], json!("wait-siblings"));

    // Rerun returns runIds, checkIds, failedNames, staleTokens, shards
    let rerun = evaluate_shard_flake_rerun(
        &[
            json!({ "id": 21, "name": "test (shard 1/4)", "status": "completed", "conclusion": "failure", "details_url": "https://github.com/acme/app/actions/runs/9002/job/21" }),
            json!({ "id": 22, "name": "test (shard 2/4)", "status": "completed", "conclusion": "success", "details_url": "https://github.com/acme/app/actions/runs/9002/job/22" }),
            json!({ "id": 23, "name": "test (shard 3/4)", "status": "completed", "conclusion": "success", "details_url": "https://github.com/acme/app/actions/runs/9002/job/23" }),
            json!({ "id": 24, "name": "test (shard 4/4)", "status": "completed", "conclusion": "success", "details_url": "https://github.com/acme/app/actions/runs/9002/job/24" }),
        ],
        &[],
        "deadbeef",
        None,
    );
    assert_eq!(rerun["action"], json!("rerun"));
    assert_eq!(rerun["runIds"], json!([9002]));
    assert_eq!(rerun["checkIds"], json!([21]));
    assert_eq!(rerun["failedNames"], json!(["test (shard 1/4)"]));
    assert_eq!(rerun["shards"].as_array().unwrap().len(), 1);
    assert_eq!(rerun["shards"][0]["runId"], json!(9002));
    assert_eq!(rerun["shards"][0]["checkId"], json!(21));

    // Same head already retried -> none
    let retried = evaluate_shard_flake_rerun(
        &[
            json!({ "id": 21, "name": "test (shard 1/4)", "status": "completed", "conclusion": "failure" }),
            json!({ "id": 22, "name": "test (shard 2/4)", "status": "completed", "conclusion": "success" }),
            json!({ "id": 23, "name": "test (shard 3/4)", "status": "completed", "conclusion": "success" }),
            json!({ "id": 24, "name": "test (shard 4/4)", "status": "completed", "conclusion": "success" }),
        ],
        &[],
        "deadbeef",
        Some("deadbeef"),
    );
    assert_eq!(retried["action"], json!("none"));

    // Bounded flake ledger keeps only the latest N valid entries
    assert!(normalize_flake_entry(
        &json!({ "target": "t.rs", "outcome": "flaked-then-passed", "ts": "2026-04-15T10:00:00Z" }),
        now_ms,
        true
    )
    .is_some());
    let bounded = append_bounded_flake_entries(
        "",
        &[
            json!({ "repo": "acme/app", "target": "a.rs", "outcome": "flaked-then-passed", "issue": 1, "ts": "2026-04-14T10:00:00Z" }),
            json!({ "repo": "acme/app", "target": "b.rs", "outcome": "flaked-then-passed", "issue": 2, "ts": "2026-04-15T10:00:00Z" }),
            json!({ "repo": "acme/app", "target": "b.rs", "outcome": "flaked-then-passed", "issue": 3, "ts": "2026-04-15T11:00:00Z" }),
        ],
        2,
        now_ms,
    );
    let parsed = parse_flake_ledger(&bounded);
    assert_eq!(parsed.len(), 2);
    let summary = summarize_recurring_flakes(&parsed, now_ms, 7, 2, Some("acme/app"));
    assert_eq!(summary.recurring.len(), 1);
    assert!(format_recurring_flakes_line(&summary, true, 5)
        .unwrap()
        .contains("b.rs (2x"));
}

#[test]
fn pdd_metrics_paginates_graphql_past_100_and_survives_partial_errors() {
    let dir = tempdir().unwrap();
    let metrics_root = dir.path().join("metrics-state");
    let now_ms = parse_timestamp_ms("2026-04-15T17:00:00Z").unwrap();
    let sha1 = "1".repeat(40);

    let base_env = BTreeMap::new();
    record_autopilot_metric(
        &json!({
            "repo": "acme/app",
            "issue": 1,
            "pr": 501,
            "status": "merged",
            "mergedAt": "2026-04-15T10:00:00.000Z",
            "at": parse_timestamp_ms("2026-04-15T10:00:00Z").unwrap()
        }),
        Some(&metrics_root),
        &base_env,
        now_ms - 60_000,
    );
    record_autopilot_metric(
        &json!({
            "repo": "acme/app",
            "issue": 2,
            "pr": 99999,
            "status": "ended",
            "at": parse_timestamp_ms("2026-04-15T11:00:00Z").unwrap()
        }),
        Some(&metrics_root),
        &base_env,
        now_ms - 30_000,
    );

    let open_p1: Vec<Value> = (1..=100)
        .map(|n| json!({ "number": n, "timelineItems": { "nodes": [] } }))
        .collect();
    let open_p2: Vec<Value> = (101..=125)
        .map(|n| json!({ "number": n, "timelineItems": { "nodes": [] } }))
        .collect();
    let closed_p1: Vec<Value> = (201..=300)
        .map(|n| json!({ "number": n, "closedAt": "2026-04-15T12:00:00Z", "timelineItems": { "nodes": [] } }))
        .collect();
    let closed_p2: Vec<Value> = (301..=315)
        .map(|n| json!({ "number": n, "closedAt": "2026-04-15T12:30:00Z", "timelineItems": { "nodes": [] } }))
        .collect();

    let routes = json!({
        "graphql": [
            {
                "contains": ["after: \"open-p1\"", "states: OPEN"],
                "code": 0,
                "stdout": serde_json::to_string(&json!({
                    "data": {
                        "repo": {
                            "issues": {
                                "pageInfo": { "hasNextPage": false, "endCursor": "open-p2" },
                                "nodes": open_p2
                            }
                        }
                    }
                })).unwrap()
            },
            {
                "contains": ["after: \"closed-p1\"", "states: CLOSED"],
                "code": 0,
                "stdout": serde_json::to_string(&json!({
                    "data": {
                        "repo": {
                            "issues": {
                                "pageInfo": { "hasNextPage": false, "endCursor": "closed-p2" },
                                "nodes": closed_p2
                            }
                        }
                    }
                })).unwrap()
            },
            {
                "contains": ["r0: repository", "UPDATED_AT", "REOPENED_EVENT"],
                "not_contains": ["after:"],
                // Exit code 1 with partial GraphQL error on pr_99999 must still survive!
                "code": 1,
                "stdout": serde_json::to_string(&json!({
                    "data": {
                        "r0": {
                            "issues": {
                                "totalCount": 125,
                                "pageInfo": { "hasNextPage": true, "endCursor": "open-p1" },
                                "nodes": open_p1
                            },
                            "closedIssues": {
                                "pageInfo": { "hasNextPage": true, "endCursor": "closed-p1" },
                                "nodes": closed_p1
                            },
                            "pr_501": {
                                "number": 501,
                                "state": "MERGED",
                                "merged": true,
                                "mergedAt": "2026-04-15T10:00:00.000Z",
                                "title": "Fix core",
                                "mergeCommit": { "oid": sha1 }
                            },
                            "pr_99999": null
                        }
                    },
                    "errors": [{ "type": "NOT_FOUND", "path": ["r0", "pr_99999"], "message": "Could not resolve PR" }]
                })).unwrap(),
                "stderr": "gh: Could not resolve PR"
            }
        ],
        "rest": {
            "repos/acme/app/issues?state=all&since=2026-04-15T10%3A00%3A00.000Z&per_page=100": http_ok(&json!([])),
            "repos/acme/app/pulls?state=all&sort=updated&direction=desc&per_page=100": http_ok(&json!([])),
            "repos/acme/app/commits?since=2026-04-15T10%3A00%3A00.000Z&per_page=100": http_ok(&json!([])),
            "repos/acme/app/issues/501/timeline?per_page=100": http_ok(&json!([])),
            "repos/acme/app/issues/1/timeline?per_page=100": http_ok(&json!([])),
        }
    });

    let mock = MockGh::setup(dir.path(), routes);
    let out = run_metrics(
        &["--json".to_string()],
        dir.path(),
        Some(&metrics_root),
        &mock.env(),
        Some(now_ms),
        false,
    );
    assert_eq!(out.exit_code, 0, "stderr: {}", out.stderr);
    let parsed: Value = serde_json::from_str(&out.stdout).unwrap();
    assert_eq!(parsed["openNow"], json!(125));
    assert_eq!(parsed["regressionsComplete"], json!(true));
    // Pool for last24h window = 125 open + 115 closed today = 240
    let today_win = parsed["overview"]["windows"]
        .as_array()
        .unwrap()
        .iter()
        .find(|w| w["key"] == "last24h")
        .unwrap();
    assert_eq!(today_win["funnel"]["pool"], json!(240));

    // Confirm cursor pagination queries were actually sent past page 1
    let calls_str = serde_json::to_string(&mock.calls()).unwrap();
    assert!(calls_str.contains("open-p1"));
    assert!(calls_str.contains("closed-p1"));
}

#[test]
fn pdd_metrics_online_surfaces_regressions_excludes_sandbox_and_backfills_shared_pr() {
    let dir = tempdir().unwrap();
    let metrics_root = dir.path().join("metrics-state");
    let now_ms = parse_timestamp_ms("2026-04-15T17:00:00Z").unwrap();
    let sha601 = "6".repeat(40);
    let sha602 = "7".repeat(40);
    let sha802 = "8".repeat(40);
    let rev_sha = "f".repeat(40);
    let base_env = BTreeMap::new();

    // Seed acme/alpha: auto-merged PR #601 + observe would-merge PR #602 (merged on GitHub)
    record_autopilot_metric(
        &json!({
            "repo": "acme/alpha",
            "issue": 10,
            "pr": 601,
            "status": "merged",
            "mergedAt": "2026-04-15T09:00:00.000Z",
            "at": parse_timestamp_ms("2026-04-15T09:00:00Z").unwrap()
        }),
        Some(&metrics_root),
        &base_env,
        now_ms - 8 * 3_600_000,
    );
    record_autopilot_metric(
        &json!({
            "repo": "acme/alpha",
            "issue": 11,
            "pr": 602,
            "status": "would-merge",
            "at": parse_timestamp_ms("2026-04-15T09:30:00Z").unwrap()
        }),
        Some(&metrics_root),
        &base_env,
        now_ms - 7 * 3_600_000,
    );
    // Seed acme/beta: shared PR #802 where only second run carries mergedAt (#3530)
    record_autopilot_metric(
        &json!({
            "repo": "acme/beta",
            "issue": 702,
            "pr": 802,
            "status": "ended",
            "at": parse_timestamp_ms("2026-04-15T10:00:00Z").unwrap()
        }),
        Some(&metrics_root),
        &base_env,
        now_ms - 6 * 3_600_000,
    );
    record_autopilot_metric(
        &json!({
            "repo": "acme/beta",
            "issue": 703,
            "pr": 802,
            "status": "merged",
            "mergedAt": "2026-04-15T10:30:00.000Z",
            "at": parse_timestamp_ms("2026-04-15T10:30:00Z").unwrap()
        }),
        Some(&metrics_root),
        &base_env,
        now_ms - 5 * 3_600_000,
    );
    // Seed acme/sandbox then turn it OFF (#3530)
    record_autopilot_metric(
        &json!({
            "repo": "acme/sandbox",
            "issue": 99,
            "pr": 901,
            "status": "merged",
            "mergedAt": "2026-04-15T08:00:00.000Z",
            "at": parse_timestamp_ms("2026-04-15T08:00:00Z").unwrap()
        }),
        Some(&metrics_root),
        &base_env,
        now_ms - 9 * 3_600_000,
    );
    set_autopilot_metrics_recording(
        "off",
        Some("acme/sandbox"),
        Some(&metrics_root),
        &base_env,
        now_ms - 4 * 3_600_000,
    )
    .unwrap();

    // Direct check of shared-PR mergedAt backfill (#3530)
    let cands = build_merged_regression_candidates(
        &["acme/beta".to_string()],
        &[
            json!({"repo":"acme/beta","issue":702,"pr":802,"status":"ended","at":"2026-04-15T10:00:00.000Z"}),
            json!({"repo":"acme/beta","issue":703,"pr":802,"status":"merged","mergedAt":"2026-04-15T10:30:00.000Z","at":"2026-04-15T10:30:00.000Z"}),
        ],
        &[],
        &BTreeMap::from([(
            "acme/beta#802".to_string(),
            PrMeta {
                merged: true,
                merged_at: Some("2026-04-15T10:30:00.000Z".to_string()),
                merge_commit: Some(sha802.clone()),
                title: Some("Shared fix".to_string()),
            },
        )]),
        parse_timestamp_ms("2026-04-15T00:00:00Z").unwrap(),
        now_ms,
    );
    let shared = &cands["acme/beta"][&802];
    assert_eq!(shared.issues, vec![702, 703]);
    assert_eq!(
        shared.merged_at.as_deref(),
        Some("2026-04-15T10:30:00.000Z")
    );

    let routes = json!({
        "graphql": [
            {
                "contains": ["acme", "alpha", "beta"],
                "not_contains": ["sandbox"],
                "code": 0,
                "stdout": serde_json::to_string(&json!({
                    "data": {
                        "r0": {
                            "issues": {
                                "totalCount": 2,
                                "pageInfo": { "hasNextPage": false, "endCursor": null },
                                "nodes": [
                                    {
                                        "number": 11,
                                        "timelineItems": {
                                            "nodes": [
                                                { "__typename": "ReopenedEvent", "createdAt": "2026-04-15T13:00:00.000Z" }
                                            ]
                                        }
                                    }
                                ]
                            },
                            "closedIssues": {
                                "pageInfo": { "hasNextPage": false, "endCursor": null },
                                "nodes": [
                                    { "number": 10, "closedAt": "2026-04-15T09:00:00.000Z", "timelineItems": { "nodes": [] } }
                                ]
                            },
                            "pr_601": { "number": 601, "state": "MERGED", "merged": true, "mergedAt": "2026-04-15T09:00:00.000Z", "title": "Alpha fix", "mergeCommit": { "oid": sha601 } },
                            "pr_602": { "number": 602, "state": "MERGED", "merged": true, "mergedAt": "2026-04-15T10:00:00.000Z", "title": "Observe fix", "mergeCommit": { "oid": sha602 } }
                        },
                        "r1": {
                            "issues": { "totalCount": 1, "pageInfo": { "hasNextPage": false, "endCursor": null }, "nodes": [] },
                            "closedIssues": { "pageInfo": { "hasNextPage": false, "endCursor": null }, "nodes": [] },
                            "pr_802": { "number": 802, "state": "MERGED", "merged": true, "mergedAt": "2026-04-15T10:30:00.000Z", "title": "Shared fix", "mergeCommit": { "oid": sha802 } }
                        }
                    }
                })).unwrap()
            }
        ],
        "rest": {
            "repos/acme/alpha/issues?state=all&since=2026-04-15T09%3A00%3A00.000Z&per_page=100": http_ok(&json!([
                {
                    "number": 650,
                    "title": "Regression from #601",
                    "body": "Follow-up for #601",
                    "created_at": "2026-04-15T12:00:00.000Z",
                    "labels": [{"name": "regression"}],
                    "html_url": "https://github.com/acme/alpha/issues/650",
                    "repository_url": "https://api.github.com/repos/acme/alpha"
                }
            ])),
            "repos/acme/alpha/pulls?state=all&sort=updated&direction=desc&per_page=100": http_ok(&json!([])),
            "repos/acme/alpha/commits?since=2026-04-15T09%3A00%3A00.000Z&per_page=100": http_ok(&json!([
                {
                    "sha": rev_sha,
                    "html_url": format!("https://github.com/acme/alpha/commit/{rev_sha}"),
                    "commit": {
                        "message": format!("Revert \"Alpha fix\"\n\nThis reverts commit {sha601}."),
                        "committer": {"date": "2026-04-15T11:30:00.000Z"}
                    }
                }
            ])),
            "repos/acme/alpha/issues/601/timeline?per_page=100": http_ok(&json!([])),
            "repos/acme/alpha/issues/10/timeline?per_page=100": http_ok(&json!([])),
            "repos/acme/alpha/issues/602/timeline?per_page=100": http_ok(&json!([])),
            "repos/acme/alpha/issues/11/timeline?per_page=100": http_ok(&json!([])),
            "repos/acme/beta/issues?state=all&since=2026-04-15T10%3A30%3A00.000Z&per_page=100": http_ok(&json!([])),
            "repos/acme/beta/pulls?state=all&sort=updated&direction=desc&per_page=100": http_ok(&json!([])),
            "repos/acme/beta/commits?since=2026-04-15T10%3A30%3A00.000Z&per_page=100": http_ok(&json!([])),
            "repos/acme/beta/issues/802/timeline?per_page=100": http_ok(&json!([])),
            "repos/acme/beta/issues/702/timeline?per_page=100": http_ok(&json!([])),
            "repos/acme/beta/issues/703/timeline?per_page=100": http_ok(&json!([])),
        }
    });

    let mock = MockGh::setup(dir.path(), routes);
    let out = run_metrics(
        &["--json".to_string()],
        dir.path(),
        Some(&metrics_root),
        &mock.env(),
        Some(now_ms),
        false,
    );
    assert_eq!(out.exit_code, 0, "stderr: {}", out.stderr);
    let parsed: Value = serde_json::from_str(&out.stdout).unwrap();
    assert_eq!(parsed["regressionsComplete"], json!(true));
    assert_eq!(parsed["stages"]["regressions"]["total"], json!(2));
    assert_eq!(parsed["stages"]["regressions"]["reverted"], json!(1));
    assert_eq!(parsed["stages"]["regressions"]["reopened"], json!(1));
    assert_eq!(
        parsed["stages"]["regressions"]["regressionIssueCount"],
        json!(1)
    );
    assert_eq!(
        parsed["stages"]["regressions"]["events"]
            .as_array()
            .unwrap()
            .len(),
        2
    );

    // Turned-off sandbox repo was never queried on GitHub
    let calls_str = serde_json::to_string(&mock.calls()).unwrap();
    assert!(!calls_str.contains("sandbox"));

    // Explicit --repo acme/sandbox still displays pre-pause history with Recording: OFF
    let sandbox_out = run_metrics(
        &[
            "--repo".to_string(),
            "acme/sandbox".to_string(),
            "--json".to_string(),
        ],
        dir.path(),
        Some(&metrics_root),
        &mock.env(),
        Some(now_ms),
        true,
    );
    assert_eq!(sandbox_out.exit_code, 0);
    let sandbox_json: Value = serde_json::from_str(&sandbox_out.stdout).unwrap();
    assert_eq!(sandbox_json["recording"]["enabled"], json!(false));
    assert_eq!(sandbox_json["stages"]["merged"], json!(1));
}

#[test]
fn pdd_metrics_honest_regressions_complete_on_incomplete_scan_graphql_failure_and_offline() {
    let dir = tempdir().unwrap();
    let metrics_root = dir.path().join("metrics-state");
    let now_ms = parse_timestamp_ms("2026-04-15T17:00:00Z").unwrap();
    let sha1 = "3".repeat(40);
    let base_env = BTreeMap::new();

    record_autopilot_metric(
        &json!({
            "repo": "acme/app",
            "issue": 42,
            "pr": 420,
            "status": "merged",
            "mergedAt": "2026-04-15T10:00:00.000Z",
            "at": parse_timestamp_ms("2026-04-15T10:00:00Z").unwrap()
        }),
        Some(&metrics_root),
        &base_env,
        now_ms - 60_000,
    );

    // Case A: GraphQL succeeds, REST regression scan returns HTTP 500 -> regressionsComplete: false
    let partial_routes = json!({
        "graphql": [
            {
                "contains": ["r0: repository"],
                "code": 0,
                "stdout": serde_json::to_string(&json!({
                    "data": {
                        "r0": {
                            "issues": { "totalCount": 5, "pageInfo": { "hasNextPage": false, "endCursor": null }, "nodes": [] },
                            "closedIssues": { "pageInfo": { "hasNextPage": false, "endCursor": null }, "nodes": [] },
                            "pr_420": { "number": 420, "state": "MERGED", "merged": true, "mergedAt": "2026-04-15T10:00:00.000Z", "title": "Fix", "mergeCommit": { "oid": sha1 } }
                        }
                    }
                })).unwrap()
            }
        ],
        "rest": {
            "repos/acme/app/issues?state=all&since=2026-04-15T10%3A00%3A00.000Z&per_page=100": {
                "code": 1,
                "stdout": "HTTP/2.0 500 Internal Server Error\r\n\r\n{}",
                "stderr": "server error"
            },
            "repos/acme/app/pulls?state=all&sort=updated&direction=desc&per_page=100": http_ok(&json!([])),
            "repos/acme/app/commits?since=2026-04-15T10%3A00%3A00.000Z&per_page=100": http_ok(&json!([])),
            "repos/acme/app/issues/420/timeline?per_page=100": http_ok(&json!([])),
            "repos/acme/app/issues/42/timeline?per_page=100": http_ok(&json!([])),
        }
    });
    let mock = MockGh::setup(dir.path(), partial_routes);
    let partial_out = run_metrics(
        &["--json".to_string()],
        dir.path(),
        Some(&metrics_root),
        &mock.env(),
        Some(now_ms),
        false,
    );
    assert_eq!(partial_out.exit_code, 0);
    let partial_json: Value = serde_json::from_str(&partial_out.stdout).unwrap();
    assert_eq!(partial_json["openNow"], json!(5));
    assert_eq!(partial_json["regressionsComplete"], json!(false));
    assert_eq!(
        partial_json["stages"]["regressions"]["complete"],
        json!(false)
    );
    assert!(partial_json["stages"]["regressions"]["summary"]
        .as_str()
        .unwrap_or("")
        .contains("scan incomplete"));

    // Case B: GraphQL fails completely -> regressionsComplete: false and openNowDisplay == "?"
    mock.set_routes(json!({
        "graphql": [{ "contains": ["query"], "code": 1, "stdout": "", "stderr": "network unreachable" }],
        "rest": {}
    }));
    let fail_out = run_metrics(
        &["--json".to_string()],
        dir.path(),
        Some(&metrics_root),
        &mock.env(),
        Some(now_ms),
        false,
    );
    assert_eq!(fail_out.exit_code, 0);
    let fail_json: Value = serde_json::from_str(&fail_out.stdout).unwrap();
    assert_eq!(fail_json["regressionsComplete"], json!(false));
    assert_eq!(fail_json["openNowDisplay"], json!("?"));

    // Case C: Offline mode passes 100%, never invokes gh, and reports regressionsComplete: false
    let before_calls = mock.calls().len();
    let offline_out = run_metrics(
        &["--json".to_string()],
        dir.path(),
        Some(&metrics_root),
        &mock.env(),
        Some(now_ms),
        true,
    );
    assert_eq!(offline_out.exit_code, 0);
    assert_eq!(mock.calls().len(), before_calls);
    let offline_json: Value = serde_json::from_str(&offline_out.stdout).unwrap();
    assert_eq!(offline_json["regressionsComplete"], json!(false));
    assert_eq!(offline_json["openNowDisplay"], json!("?"));
}

#[test]
fn cost_report_per_account_percentiles_and_send_report_draft_lifecycle() {
    let dir = tempdir().unwrap();
    let sess = dir.path().join("rollout-account.jsonl");
    fs::write(
        &sess,
        "{\"type\":\"event_msg\",\"payload\":{\"type\":\"token_count\",\"info\":{\"total_token_usage\":{\"input_tokens\":2000,\"cached_input_tokens\":500,\"output_tokens\":300,\"total_tokens\":2300}}}}\n",
    )
    .unwrap();
    let mut cost = RunCostRecord::initial("merged", 10_000);
    assert!(cost.coverage.contains(&"not-captured".to_string()));
    capture_session_file(
        &mut cost,
        "codex",
        "0195f1b2-3c4d-7e8f-9a0b-1c2d3e4f5a6b",
        dir.path(),
        &sess,
        10_000,
    );
    assert!(!cost.coverage.contains(&"not-captured".to_string()));
    assert!(cost.coverage.is_empty());
    let rep = cost_report(
        &[CostRunSummaryInput {
            repo: "acme/app".to_string(),
            issue: 1,
            run_id: "r1".to_string(),
            started_at: 9_000,
            cost,
        }],
        11_000,
    );
    let per_acct = rep["day"]["p50"]["tokens"]
        .as_array()
        .expect("per-account token percentiles populated");
    assert_eq!(per_acct.len(), 1);
    assert!(per_acct[0]["total"].as_f64().unwrap_or(0.0) > 0.0);
    let status = cost_status_lines(&rep);
    assert!(status.contains("analytical effective @ 0.1x cached"));
    assert!(status.contains("codex"));

    // Report draft merging + send_report_draft (file, reopen, count, refuse rejected)
    let reports_root = dir.path().join("reports");
    let (_, d1) = save_report_draft(
        &reports_root,
        &json!({ "kind": "pdd", "component": "core", "code": "loop-bug", "issue": 10, "head": "1111111", "detail": "first" }),
        "check",
        Some("0.1.54"),
        Some("codex"),
        &[],
        1_000_000,
    )
    .unwrap();
    let (_, d2) = save_report_draft(
        &reports_root,
        &json!({ "kind": "pdd", "component": "core", "code": "loop-bug", "issue": 20, "head": "2222222", "detail": "second" }),
        "check",
        Some("0.1.54"),
        Some("codex"),
        &[],
        1_001_000,
    )
    .unwrap();
    assert_eq!(d1["fingerprint"], d2["fingerprint"]);
    assert_eq!(d2["issues"], json!([10, 20]));
    assert_eq!(d2["heads"], json!(["1111111", "2222222"]));
    assert_eq!(d2["occurrences"].as_array().unwrap().len(), 2);
    let fp = d2["fingerprint"].as_str().unwrap().to_string();

    // 1. File new issue when no match exists
    let mock = MockGh::setup(
        dir.path(),
        json!({
            "rest": {
                "GET repos/promptdriven/pdd/issues?state=all&labels=pdd%3Aautopilot-report&per_page=100": http_ok(&json!([])),
                "POST repos/promptdriven/pdd/issues": http_ok(&json!({"number": 77})),
            }
        }),
    );
    let (code, msg) =
        send_report_draft(&reports_root, &fp, None, dir.path(), &mock.env(), 2_000_000);
    assert_eq!(code, 0, "{msg}");
    assert_eq!(msg, "Filed promptdriven/pdd#77.");
    assert!(list_report_drafts(&reports_root).is_empty());

    // 2. Reopen closed matching issue
    save_report_draft(
        &reports_root,
        &json!({ "kind": "pdd", "component": "core", "code": "loop-bug", "issue": 30, "detail": "again" }),
        "check",
        Some("0.1.54"),
        Some("codex"),
        &[],
        3_000_000,
    )
    .unwrap();
    mock.set_routes(json!({
        "rest": {
            "GET repos/promptdriven/pdd/issues?state=all&labels=pdd%3Aautopilot-report&per_page=100": http_ok(&json!([
                {
                    "number": 77,
                    "state": "closed",
                    "state_reason": "completed",
                    "labels": [{"name": "pdd:autopilot-report"}],
                    "body": "- Kind: pdd\n- Component: core\n- Error code: loop-bug\n"
                }
            ])),
            "PATCH repos/promptdriven/pdd/issues/77": http_ok(&json!({"number": 77, "state": "open"})),
            "POST repos/promptdriven/pdd/issues/77/comments": http_ok(&json!({"id": 1})),
        }
    }));
    let (code2, msg2) =
        send_report_draft(&reports_root, &fp, None, dir.path(), &mock.env(), 3_000_000);
    assert_eq!(code2, 0, "{msg2}");
    assert_eq!(msg2, "Reopened promptdriven/pdd#77.");

    // 3. Refuse closed not_planned issue and keep draft on disk
    save_report_draft(
        &reports_root,
        &json!({ "kind": "pdd", "component": "core", "code": "loop-bug", "issue": 40, "detail": "rejected" }),
        "check",
        Some("0.1.54"),
        Some("codex"),
        &[],
        4_000_000,
    )
    .unwrap();
    mock.set_routes(json!({
        "rest": {
            "GET repos/promptdriven/pdd/issues?state=all&labels=pdd%3Aautopilot-report&per_page=100": http_ok(&json!([
                {
                    "number": 77,
                    "state": "closed",
                    "state_reason": "not_planned",
                    "labels": [{"name": "pdd:autopilot-report"}],
                    "body": "- Kind: pdd\n- Component: core\n- Error code: loop-bug\n"
                }
            ])),
        }
    }));
    let (code3, msg3) =
        send_report_draft(&reports_root, &fp, None, dir.path(), &mock.env(), 4_000_000);
    assert_eq!(code3, 1);
    assert!(msg3.contains("not planned"));
    assert_eq!(list_report_drafts(&reports_root).len(), 1);
}

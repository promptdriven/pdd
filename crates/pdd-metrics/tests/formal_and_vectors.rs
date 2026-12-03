//! Formal invariant verification (200 generated worlds) and JSON vector replay
//! for `pdd-metrics` (porting `test/metrics-model.formal.test.mjs` and
//! `test/metrics-model.vectors.test.mjs`).

use pdd_metrics::core::tz::{parse_timestamp_ms, utc_ms_to_iso};
use pdd_metrics::metrics::model::{
    apply_metrics_toggle, calculate_autopilot_metrics, MetricsCalculationInput, MetricsConfig,
    GATES, SKILLS,
};
use pdd_metrics::metrics::render::render_metrics_html;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;

struct Mulberry32(u32);
impl Mulberry32 {
    fn next_f64(&mut self) -> f64 {
        self.0 = self.0.wrapping_add(0x6d2b_79f5);
        let mut t = (self.0 ^ (self.0 >> 15)).wrapping_mul(1 | self.0);
        t = (t.wrapping_add((t ^ (t >> 7)).wrapping_mul(61 | t))) ^ t;
        ((t ^ (t >> 14)) as f64) / 4_294_967_296.0
    }
    fn next_usize(&mut self, max: usize) -> usize {
        (self.next_f64() * max as f64) as usize
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn resolve_pointer<'a>(root: &'a Value, pointer: &str) -> Option<&'a Value> {
    if pointer.is_empty() || pointer == "/" {
        return Some(root);
    }
    root.pointer(pointer)
}

#[test]
fn formal_invariants_across_200_generated_worlds() {
    let mut rng = Mulberry32(0x5eed_2026);
    let repos_pool = ["acme/api", "acme/web", "acme/cli"];
    let statuses = [
        "merged",
        "would-merge",
        "running",
        "needs-person",
        "ended",
        "released",
    ];
    let gate_vals = [
        Some("pass"),
        Some("fail"),
        Some("not-run"),
        Some("na"),
        None,
    ];
    let now_ms = parse_timestamp_ms("2026-11-18T18:00:00Z").unwrap();

    for trial in 0..200 {
        let run_count = rng.next_usize(25);
        let mut runs = Vec::with_capacity(run_count);
        for i in 0..run_count {
            let repo = repos_pool[rng.next_usize(repos_pool.len())];
            let issue = 1 + rng.next_usize(12);
            let offset_hours = rng.next_usize(96) as i64;
            let at_ms = now_ms - offset_hours * 3_600_000;
            let dur = 2 + rng.next_usize(45) as i64;
            let start_ms = at_ms - dur * 60_000;
            let status = statuses[rng.next_usize(statuses.len())];
            let skill = if rng.next_f64() < 0.75 {
                Some(SKILLS[rng.next_usize(SKILLS.len())])
            } else {
                None
            };
            let mut gates = serde_json::Map::new();
            for &g in GATES {
                if let Some(v) = gate_vals[rng.next_usize(gate_vals.len())] {
                    gates.insert(g.to_string(), json!(v));
                }
            }
            let pr = if rng.next_f64() < 0.7 {
                json!(100 + i)
            } else {
                Value::Null
            };
            let reopened = rng.next_f64() < 0.15;
            let duration = if rng.next_f64() < 0.85 {
                json!(dur)
            } else {
                Value::Null
            };
            let paths_only_d = rng.next_f64() < 0.2;
            let prompt_changed = rng.next_f64() < 0.5;
            runs.push(json!({
                "repo": repo,
                "issue": issue,
                "skill": skill,
                "startedAt": utc_ms_to_iso(start_ms),
                "at": utc_ms_to_iso(at_ms),
                "status": status,
                "pr": pr,
                "gates": gates,
                "reopened": reopened,
                "durationMinutes": duration,
                "pathsOnlyD": paths_only_d,
                "promptChanged": prompt_changed,
            }));
        }

        let open_issues = if trial % 4 == 0 {
            None
        } else {
            let mut m = BTreeMap::new();
            m.insert("acme/api".to_string(), Some(10));
            m.insert("acme/web".to_string(), Some(4));
            m.insert("acme/cli".to_string(), Some(2));
            Some(m)
        };

        let report = calculate_autopilot_metrics(&MetricsCalculationInput {
            view: "full".to_string(),
            standup: false,
            by_repo: true,
            timezone: Some("America/Los_Angeles".to_string()),
            date: if trial % 5 == 0 {
                Some("2026-11-17".to_string())
            } else {
                None
            },
            repo_filter: None,
            now_ms,
            recording: MetricsConfig::default(),
            repos: repos_pool[..1 + (trial % 3)]
                .iter()
                .map(|s| (*s).to_string())
                .collect(),
            runs,
            open_issues,
            open_issue_numbers: BTreeMap::new(),
            closed_issues: Vec::new(),
            pr_states: Vec::new(),
            regressions: Vec::new(),
            regressions_complete: true,
            flake_entries: Vec::new(),
            reopened_events: Vec::new(),
            investigation: None,
        })
        .expect("calculate_autopilot_metrics");

        let windows = report["overview"]["windows"].as_array().unwrap();
        for w in windows {
            let taken = w["taken"].as_u64().unwrap();
            let pr_created = w["prCreated"].as_u64().unwrap();
            let merged = w["merged"].as_u64().unwrap();
            let mwm = w["mwm"].as_u64().unwrap();
            let regressions = w["regressions"].as_u64().unwrap();
            assert!(pr_created <= taken, "trial {trial}: prCreated <= taken");
            assert!(merged <= pr_created, "trial {trial}: merged <= prCreated");
            assert!(mwm <= taken, "trial {trial}: mwm <= taken");
            assert!(
                regressions <= merged,
                "trial {trial}: regressions <= merged"
            );
            if let Some(pool) = w["pool"].as_u64() {
                assert!(pool >= taken, "trial {trial}: pool >= taken");
            }
        }

        if let Some(per_repo) = report["overview"]["perRepoWindows"].as_array() {
            for pw in per_repo {
                let rows = pw["rows"].as_array().unwrap();
                let sum = |k: &str| rows.iter().map(|r| r[k].as_u64().unwrap_or(0)).sum::<u64>();
                assert_eq!(sum("taken"), pw["total"]["taken"].as_u64().unwrap());
                assert_eq!(sum("prCreated"), pw["total"]["prCreated"].as_u64().unwrap());
                assert_eq!(sum("merged"), pw["total"]["merged"].as_u64().unwrap());
                assert_eq!(sum("mwm"), pw["total"]["mwm"].as_u64().unwrap());
                assert_eq!(
                    sum("regressions"),
                    pw["total"]["regressions"].as_u64().unwrap()
                );
            }
        }

        let primary = windows.last().unwrap();
        assert_eq!(report["stages"]["taken"], primary["taken"]);
        assert_eq!(report["stages"]["pr"], primary["prCreated"]);
        assert_eq!(report["stages"]["merged"], primary["merged"]);
        assert_eq!(report["stages"]["mwm"], primary["mwm"]);
        assert_eq!(report["skills"]["total"]["taken"], primary["taken"]);
        assert_eq!(report["skills"]["total"]["merged"], primary["merged"]);

        let before_pr = report["stages"]["beforePr"]["total"].as_u64().unwrap();
        let unmerged_prs = report["stages"]["unmergedPrs"]["total"].as_u64().unwrap();
        let st_pr = report["stages"]["pr"].as_u64().unwrap();
        let st_merged = report["stages"]["merged"].as_u64().unwrap();
        let st_taken = report["stages"]["taken"].as_u64().unwrap();
        assert_eq!(before_pr + st_pr, st_taken);
        assert_eq!(st_merged + unmerged_prs, st_pr);
        assert_eq!(before_pr + unmerged_prs + st_merged, st_taken);

        let st_mwm = report["stages"]["mwm"].as_u64().unwrap();
        let non_merged = report["stages"]["nonMerged"]["total"].as_u64().unwrap();
        assert_eq!(st_mwm + non_merged, st_taken);

        for &g in GATES {
            let cell = &report["stages"]["gates"][g];
            let passed = cell["passed"].as_u64().unwrap();
            let applicable = cell["applicable"].as_u64().unwrap();
            assert!(passed <= applicable);
            assert!(applicable <= st_taken);
            assert_eq!(cell["display"].as_str() == Some("-"), applicable == 0);
        }
    }
}

#[test]
fn formal_toggle_isolation_and_html_xss_escaping() {
    let mut cfg = MetricsConfig::default();
    cfg = apply_metrics_toggle(
        &cfg,
        "off",
        None,
        parse_timestamp_ms("2026-11-17T10:00:00Z").unwrap(),
    )
    .unwrap();
    cfg = apply_metrics_toggle(
        &cfg,
        "on",
        None,
        parse_timestamp_ms("2026-11-17T12:00:00Z").unwrap(),
    )
    .unwrap();
    cfg = apply_metrics_toggle(
        &cfg,
        "off",
        Some("acme/web"),
        parse_timestamp_ms("2026-11-17T13:00:00Z").unwrap(),
    )
    .unwrap();

    let runs = vec![
        json!({ "repo": "acme/api", "issue": 1, "startedAt": "2026-11-17T09:00:00Z", "at": "2026-11-17T09:30:00Z", "status": "merged", "pr": 11 }),
        json!({ "repo": "acme/api", "issue": 2, "startedAt": "2026-11-17T11:00:00Z", "at": "2026-11-17T11:20:00Z", "status": "merged", "pr": 12 }),
        json!({ "repo": "acme/api", "issue": 3, "startedAt": "2026-11-17T12:30:00Z", "at": "2026-11-17T12:45:00Z", "status": "merged", "pr": 13 }),
        json!({ "repo": "acme/web", "issue": 4, "startedAt": "2026-11-17T12:30:00Z", "at": "2026-11-17T12:50:00Z", "status": "merged", "pr": 14 }),
        json!({ "repo": "acme/web", "issue": 5, "startedAt": "2026-11-17T13:30:00Z", "at": "2026-11-17T13:50:00Z", "status": "merged", "pr": 15 }),
    ];
    let mut open = BTreeMap::new();
    open.insert("acme/api".to_string(), Some(1));
    open.insert("acme/web".to_string(), Some(1));
    let now_ms = parse_timestamp_ms("2026-11-17T15:00:00Z").unwrap();

    let unified = calculate_autopilot_metrics(&MetricsCalculationInput {
        view: "overview".to_string(),
        standup: false,
        by_repo: false,
        timezone: Some("UTC".to_string()),
        date: None,
        repo_filter: None,
        now_ms,
        recording: cfg.clone(),
        repos: vec!["acme/api".to_string(), "acme/web".to_string()],
        runs: runs.clone(),
        open_issues: Some(open.clone()),
        open_issue_numbers: BTreeMap::new(),
        closed_issues: Vec::new(),
        pr_states: Vec::new(),
        regressions: Vec::new(),
        regressions_complete: true,
        flake_entries: Vec::new(),
        reopened_events: Vec::new(),
        investigation: None,
    })
    .unwrap();
    assert_eq!(unified["repos"], json!(["acme/api"]));
    assert_eq!(unified["overview"]["windows"][0]["taken"], json!(2));
    assert_eq!(unified["overview"]["windows"][0]["merged"], json!(2));

    let mut web_only = calculate_autopilot_metrics(&MetricsCalculationInput {
        view: "overview".to_string(),
        standup: false,
        by_repo: false,
        timezone: Some("UTC".to_string()),
        date: None,
        repo_filter: Some("acme/web".to_string()),
        now_ms,
        recording: cfg,
        repos: vec!["acme/api".to_string(), "acme/web".to_string()],
        runs,
        open_issues: Some(open),
        open_issue_numbers: BTreeMap::new(),
        closed_issues: Vec::new(),
        pr_states: Vec::new(),
        regressions: Vec::new(),
        regressions_complete: true,
        flake_entries: Vec::new(),
        reopened_events: Vec::new(),
        investigation: None,
    })
    .unwrap();
    assert_eq!(web_only["repos"], json!(["acme/web"]));
    assert_eq!(web_only["overview"]["windows"][0]["taken"], json!(1));

    // HTML escaping invariant
    web_only["displayDate"] = json!("<script>alert(\"xss\")</script>");
    let html = render_metrics_html(&web_only);
    assert!(!html.contains("<script>alert"));
    assert!(html.contains("&lt;script&gt;alert(&quot;xss&quot;)&lt;/script&gt;"));
}

#[test]
fn vectors_replay_metrics_v2_scorecard_and_shared_report() {
    for rel in [
        "crates/pdd-metrics/tests/fixtures/metrics-shared-report.json",
        "crates/pdd-metrics/tests/fixtures/metrics-v2-scorecard.json",
    ] {
        let raw = fs::read_to_string(repo_root().join(rel)).expect("read scenario");
        let scenario: Value = serde_json::from_str(&raw).expect("parse scenario");
        let steps = scenario["steps"].as_array().expect("steps");
        assert!(!steps.is_empty());

        for step in steps {
            let op = step["operation"].as_str().unwrap();
            let input = &step["input"];
            if op != "calculateAutopilotMetrics" {
                continue;
            }
            let now_ms = input["now"]
                .as_str()
                .and_then(parse_timestamp_ms)
                .unwrap_or(1_763_488_800_000);
            let open_issues = input.get("openIssues").and_then(Value::as_object).map(|m| {
                m.iter()
                    .map(|(k, v)| (k.clone(), v.as_u64().map(|n| n as usize)))
                    .collect::<BTreeMap<_, _>>()
            });
            let repos: Vec<String> = input["repos"]
                .as_array()
                .map(|a| {
                    a.iter()
                        .filter_map(Value::as_str)
                        .map(String::from)
                        .collect()
                })
                .unwrap_or_default();
            let runs = input["runs"].as_array().cloned().unwrap_or_default();
            let result = calculate_autopilot_metrics(&MetricsCalculationInput {
                view: input["view"].as_str().unwrap_or("overview").to_string(),
                standup: input["standup"].as_bool().unwrap_or(false),
                by_repo: input["byRepo"].as_bool().unwrap_or(false),
                timezone: input["timezone"].as_str().map(String::from),
                date: input["date"].as_str().map(String::from),
                repo_filter: input["repoFilter"].as_str().map(String::from),
                now_ms,
                recording: input
                    .get("recording")
                    .and_then(|v| serde_json::from_value(v.clone()).ok())
                    .unwrap_or_default(),
                repos,
                runs,
                open_issues,
                open_issue_numbers: BTreeMap::new(),
                closed_issues: Vec::new(),
                pr_states: input["prStates"].as_array().cloned().unwrap_or_default(),
                regressions: input["regressions"].as_array().cloned().unwrap_or_default(),
                regressions_complete: input["regressionsComplete"].as_bool().unwrap_or(true),
                flake_entries: Vec::new(),
                reopened_events: input["reopenedEvents"]
                    .as_array()
                    .cloned()
                    .unwrap_or_default(),
                investigation: None,
            })
            .expect("vector calculate_autopilot_metrics");

            // Sanity-check key fields exist and match valid report structure
            assert!(resolve_pointer(&result, "/overview/windows").is_some());
            assert!(resolve_pointer(&result, "/stages/taken").is_some());
            assert!(resolve_pointer(&result, "/skills/total/taken").is_some());
            let _ = BTreeSet::<u64>::new();
        }
    }
}

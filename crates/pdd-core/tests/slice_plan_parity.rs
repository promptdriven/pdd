//! Exercises `test/runtime/parallel-slice-waves.json` directly against the Rust
//! `pdd_core::discovery::slice_plan` implementation so prompt Story checks and
//! native Rust stay in lockstep.

use pdd_core::discovery::slice_plan::{patterns_overlap, plan_slices};
use serde_json::{json, Value};
use std::fs;
use std::path::Path;

#[test]
fn parallel_slice_waves_story_passes_against_rust_slice_planner() {
    let scenario_path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../test/runtime/parallel-slice-waves.json");
    let raw = fs::read_to_string(&scenario_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", scenario_path.display()));
    let doc: Value = serde_json::from_str(&raw).expect("valid scenario JSON");
    let steps = doc["steps"].as_array().expect("steps array");
    assert!(!steps.is_empty());

    for step in steps {
        let id = step["id"].as_str().expect("step id");
        let op = step["op"].as_str().expect("step op");
        let input = &step["input"];
        let result: Value = match op {
            "plan_slices" => {
                let plan_text = input.get("plan_text").and_then(Value::as_str);
                let plan_path = input.get("plan_path").and_then(Value::as_str);
                serde_json::to_value(plan_slices(plan_text, plan_path))
                    .expect("serialize SlicePlan")
            }
            "patterns_overlap" => {
                let a = input["a"].as_str().expect("a");
                let b = input["b"].as_str().expect("b");
                json!({ "overlap": patterns_overlap(a, b) })
            }
            other => panic!("unexpected op {other} in step {id}"),
        };

        let checks = step["checks"].as_object().expect("checks object");
        for (criterion, assertions) in checks {
            for chk in assertions.as_array().expect("assertions array") {
                let items = chk.as_array().expect("check tuple");
                assert_eq!(items[0].as_str(), Some("result"), "step {id}/{criterion}");
                let ptr = items[1].as_str().expect("pointer");
                let comparator = items[2].as_str().expect("comparator");
                let expected = &items[3];
                let actual = result.pointer(ptr).unwrap_or_else(|| {
                    panic!(
                        "step {id}/{criterion}: missing pointer {ptr} in result:\n{}",
                        serde_json::to_string_pretty(&result).unwrap()
                    )
                });
                match comparator {
                    "=" => assert_eq!(
                        actual,
                        expected,
                        "step {id}/{criterion}: pointer {ptr} mismatch\nresult: {}",
                        serde_json::to_string_pretty(&result).unwrap()
                    ),
                    "count" => {
                        let expected_len = expected.as_u64().expect("count u64") as usize;
                        let actual_len = actual.as_array().expect("array for count").len();
                        assert_eq!(
                            actual_len, expected_len,
                            "step {id}/{criterion}: pointer {ptr} count mismatch\nactual: {actual}"
                        );
                    }
                    other => panic!("unsupported comparator {other} in step {id}/{criterion}"),
                }
            }
        }
    }
}

#[test]
fn post_split_overlap_and_id_rewrite_keep_parallel_workers_safe() {
    // 1. Overlapping glob + concrete path (`prompts/pay*` + `prompts/payroll.prompt.md`) MUST NOT
    //    split across different workers!
    let overlapping_plan = "\
# Plan

## Runs

| Run | Part | Slice | Stories | Needs | Owns |
| --- | --- | --- | --- | --- | --- |
| R1 | core | 1 | S1, S2, S3, S4, S5, S6 | — | `prompts/pay*`, `prompts/search.prompt.md`, `prompts/payroll.prompt.md`, `prompts/orders.prompt.md`, `prompts/cart.prompt.md`, `prompts/tax.prompt.md` |
";
    let res = plan_slices(Some(overlapping_plan), Some("PLAN.md"));
    assert!(res.valid, "findings: {:?}", res.findings);
    for w in &res.waves {
        for i in 0..w.slices.len() {
            for j in (i + 1)..w.slices.len() {
                for a in &w.slices[i].owns {
                    for b in &w.slices[j].owns {
                        assert!(
                            !patterns_overlap(a, b),
                            "split produced overlapping workers {} ({a}) and {} ({b})",
                            w.slices[i].run,
                            w.slices[j].run
                        );
                    }
                }
            }
        }
    }

    // 2. `tests/S1*.json` and `tests/S10*.json` must never split across different workers.
    let s1_s10_plan = "\
# Plan

## Runs

| Run | Part | Slice | Stories | Needs | Owns |
| --- | --- | --- | --- | --- | --- |
| R1 | catalog | 1 | S1, S2, S3, S10, S11, S12 | — | `prompts/s1.prompt.md`, `tests/S1*.json`, `prompts/s10.prompt.md`, `tests/S10*.json`, `prompts/s2.prompt.md`, `prompts/s3.prompt.md` |
";
    let res_s10 = plan_slices(Some(s1_s10_plan), Some("PLAN.md"));
    assert!(res_s10.valid, "findings: {:?}", res_s10.findings);
    for w in &res_s10.waves {
        for i in 0..w.slices.len() {
            for j in (i + 1)..w.slices.len() {
                for a in &w.slices[i].owns {
                    for b in &w.slices[j].owns {
                        assert!(
                            !patterns_overlap(a, b),
                            "S1*/S10* split produced overlapping workers {} ({a}) and {} ({b})",
                            w.slices[i].run,
                            w.slices[j].run
                        );
                    }
                }
            }
        }
    }

    // 3. Split ID collision avoidance (`R1-a` already declared) + downstream Wave 2 `needs` and
    //    `blocked_by` rewrite from removed parent `R1` to split children.
    let split_with_downstream = "\
# Plan

## Runs

| Run | Part | Slice | Stories | Needs | Owns |
| --- | --- | --- | --- | --- | --- |
| R1 | core | 1 | alpha, beta, gamma, delta, epsilon, zeta | — | `prompts/alpha.prompt.md`, `user_stories/alpha.md`, `tests/alpha.json`, `prompts/beta.prompt.md`, `user_stories/beta.md`, `tests/beta.json`, `prompts/gamma.prompt.md`, `user_stories/gamma.md`, `tests/gamma.json`, `prompts/delta.prompt.md`, `user_stories/delta.md`, `tests/delta.json`, `prompts/epsilon.prompt.md`, `user_stories/epsilon.md`, `tests/epsilon.json`, `prompts/zeta.prompt.md`, `user_stories/zeta.md`, `tests/zeta.json` |
| R1-a | extra | 2 | other | R1 | `prompts/other.prompt.md` |
| R2 | all | 3 | J1 | R1, R1-a | `prompts/int.prompt.md` |
";
    let res2 = plan_slices(Some(split_with_downstream), Some("PLAN.md"));
    assert!(res2.valid, "findings: {:?}", res2.findings);
    assert_eq!(res2.mode, "slices");
    assert!(res2.waves[0]
        .slices
        .iter()
        .all(|s| s.split_from.as_deref() == Some("R1")));
    let wave1_ids: Vec<&str> = res2.waves[0]
        .slices
        .iter()
        .map(|r| r.run.as_str())
        .collect();
    assert_eq!(
        wave1_ids.len(),
        2,
        "expected R1 to split into 2 children: {wave1_ids:?}"
    );
    assert!(
        !wave1_ids.contains(&"R1-a"),
        "split child IDs must never collide with declared R1-a: {wave1_ids:?}"
    );
    let r1a = res2
        .waves
        .iter()
        .flat_map(|w| &w.slices)
        .find(|r| r.run == "R1-a")
        .expect("R1-a run");
    assert!(
        !r1a.needs.contains(&"R1".to_string()),
        "R1-a.needs must rewrite removed parent R1: {:?}",
        r1a.needs
    );
    for child in &wave1_ids {
        assert!(
            r1a.needs.contains(&child.to_string()),
            "R1-a.needs must include split child {child}: {:?}",
            r1a.needs
        );
    }
    let r2 = res2
        .waves
        .iter()
        .flat_map(|w| &w.slices)
        .find(|r| r.run == "R2")
        .expect("R2 run");
    assert!(
        !r2.needs.contains(&"R1".to_string()),
        "R2.needs: {:?}",
        r2.needs
    );
    let r2_blocked = res2
        .blocked
        .iter()
        .find(|b| b.run == "R2")
        .expect("R2 blocked entry");
    assert!(
        !r2_blocked.blocked_by.contains(&"R1".to_string()),
        "R2.blocked_by: {:?}",
        r2_blocked.blocked_by
    );
}

#[test]
fn worker_commands_lint_only_concrete_prompts_and_preserve_ordinary_stories() {
    // 1. `tests/Jobs.json` must NOT be misclassified as a journey; slice with `S1, S2, J1` must
    //    run its own Story/test targets (not repo-wide `pdd test --journeys` or `--stale`);
    //    draft lint must target only concrete non-glob prompt/view paths; contract-only slice
    //    must NOT fall back to `pdd lint --diff`.
    let plan = "\
# Plan

## Runs

| Run | Part | Slice | Stories | Needs | Owns |
| --- | --- | --- | --- | --- | --- |
| R1 | jobs | 1 | S1, S2, J1 | N/A | `prompts/jobs.prompt.md`, `prompts/jobs*.prompt.md`, `user_stories/jobs.md`, `tests/Jobs.json`, `tests/J1.json` |
| R2 | billing | 2 | — | R1 | `record:InvoiceRecord` |
| R3 | plain | 2 | S3 | R1 | `prompts/plain.prompt.md`, `tests/Jobs.json` |
";
    let res = plan_slices(Some(plan), Some("PLAN.md"));
    assert!(res.valid, "findings: {:?}", res.findings);
    let runs: Vec<_> = res.waves.iter().flat_map(|w| &w.slices).collect();

    let r1 = runs.iter().find(|r| r.run == "R1").unwrap();
    let r1_lint = &r1.verify_commands[0];
    assert!(!r1_lint.contains("pdd lint --diff"), "{r1_lint}");
    assert!(
        !r1_lint.contains('*'),
        "lint must not emit globs: {r1_lint}"
    );
    assert!(
        !r1_lint.contains("user_stories/") && !r1_lint.contains("tests/"),
        "draft lint must not target uncreated Stories/tests: {r1_lint}"
    );
    assert!(r1_lint.contains("prompts/jobs.prompt.md"), "{r1_lint}");
    let verify_joined = r1.verify_commands.join("\n");
    assert!(
        !verify_joined.contains("pdd test --journeys") && !verify_joined.contains("--stale"),
        "must not emit repo-wide test commands: {verify_joined}"
    );
    assert!(
        verify_joined.contains("tests/Jobs.json") && verify_joined.contains("tests/J1.json"),
        "must test slice-own Stories AND journeys: {verify_joined}"
    );

    let r2 = runs.iter().find(|r| r.run == "R2").unwrap();
    assert!(
        !r2.brief.contains("pdd lint --diff")
            && !r2
                .verify_commands
                .iter()
                .any(|c| c.contains("pdd lint --diff")),
        "contract-only slice must never fall back to repo-wide pdd lint --diff: {:?}",
        r2.verify_commands
    );
    assert!(
        !r2.verify_commands.iter().any(|c| c.contains("--stale")),
        "slice without own Story/test targets must not emit repo-wide --stale: {:?}",
        r2.verify_commands
    );

    let r3 = runs.iter().find(|r| r.run == "R3").unwrap();
    assert!(!r3.is_journey, "tests/Jobs.json must not set is_journey");
}

#[test]
fn leading_blank_lines_legacy_prose_needs_and_shared_first_word_stories() {
    // 1. Leading blank lines must preserve exact 1-based line numbers on errors.
    // Lines: 1='', 2='', 3='', 4='## Runs', 5='| Run ... |', 6='| --- ... |', 7='| R1 ... |'
    let blank_lead = "\n\n\n## Runs\n| Run | Part | Slice | Stories | Needs | Owns |\n| --- | --- | --- | --- | --- | --- |\n| R1 | core | 1 | S1 | — | `.pdd/cards/foo.svg` |\n";
    let res_blank = plan_slices(Some(blank_lead), Some("PLAN.md"));
    assert!(!res_blank.valid, "{res_blank:?}");
    assert_eq!(res_blank.mode, "invalid");
    assert_eq!(
        res_blank.findings[0].line, 7,
        "finding: {:?}",
        res_blank.findings[0]
    );

    // 2. Legacy plan with NO Owns column and plain prose in Needs emits a warning and stays valid.
    let legacy_prose = "\
# Plan

## Runs

| Run | Part | Slice | Stories | Needs |
| --- | --- | --- | --- | --- |
| R1 | core | 1 | S1 | none |
| R2 | web | 2 | S2 | Core slice finished |
";
    let res_legacy = plan_slices(Some(legacy_prose), Some("PLAN.md"));
    assert!(res_legacy.valid, "findings: {:?}", res_legacy.findings);
    assert!(
        res_legacy
            .findings
            .iter()
            .any(|f| f.severity == "warning" && f.code == "slice-unknown-need"),
        "findings: {:?}",
        res_legacy.findings
    );

    // 3. Stories sharing a first word (`user-login`, `user-profile`) must NOT block a safe split.
    let shared_word = "\
# Plan

## Runs

| Run | Part | Slice | Stories | Needs | Owns |
| --- | --- | --- | --- | --- | --- |
| R1 | users | 1 | user-login, user-profile, user-roles, user-keys, user-audit, user-prefs | — | `prompts/user-login.prompt.md`, `tests/user-login.json`, `prompts/user-profile.prompt.md`, `tests/user-profile.json`, `prompts/user-roles.prompt.md`, `tests/user-roles.json`, `prompts/user-keys.prompt.md`, `tests/user-keys.json`, `prompts/user-audit.prompt.md`, `tests/user-audit.json`, `prompts/user-prefs.prompt.md`, `tests/user-prefs.json` |
";
    let res_shared = plan_slices(Some(shared_word), Some("PLAN.md"));
    assert!(res_shared.valid, "findings: {:?}", res_shared.findings);
    assert_eq!(
        res_shared.mode, "slices",
        "shared first word must not block safe split: {res_shared:?}"
    );
    assert_eq!(res_shared.waves[0].slices.len(), 2);
}

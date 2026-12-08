//! Code-bound formal/property and unit regression tests for split-Story
//! capture-time `check_exemptions`, Story-scoped criterion identity, and
//! Story-level reconciliation (#3987).

use pdd_core::discovery::discover_project;
use pdd_core::discovery::preflight::{
    compute_criterion_plan, criterion_plan_valid, is_exact_check_obj,
};
use pdd_runtime::check::ergonomics::compute_eligible_targeted_slices;
use pdd_runtime::check::outcome::{
    maybe_promote_targeted_slice, reconcile_story_check_rows, reconcile_story_lint_rows,
};
use pdd_runtime::client::archive::{capture_source, CaptureSourceOptions};
use pdd_runtime::client::state::BatchRow;
use pdd_runtime::compiled_test::checks::SUPPORTED_CHECK_OPS;
use serde_json::{json, Value};
use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::path::Path;
use std::process::Command;

fn write_file(root: &Path, rel: &str, content: &str) {
    let path = root.join(rel);
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, content).unwrap();
}

fn init_git(dir: &Path) {
    for args in [
        &["init", "-q", "-b", "main"][..],
        &["config", "user.email", "test@example.com"],
        &["config", "user.name", "Test"],
    ] {
        let st = Command::new("git")
            .args(args)
            .current_dir(dir)
            .status()
            .expect("git");
        assert!(st.success(), "git {args:?} failed");
    }
}

fn commit_all(dir: &Path) {
    for args in [&["add", "-A"][..], &["commit", "-q", "-m", "commit"]] {
        let st = Command::new("git")
            .args(args)
            .current_dir(dir)
            .status()
            .expect("git");
        assert!(st.success(), "git {args:?} failed");
    }
}

fn make_row(test: &str, story_path: &str, state: &str, reason_code: Option<&str>) -> BatchRow {
    serde_json::from_value(json!({
        "test": test,
        "story": "echo",
        "story_path": story_path,
        "state": state,
        "reason_code": reason_code,
        "request_ids": ["req-1"],
        "calls": 1,
        "accounting_complete": true
    }))
    .expect("valid BatchRow")
}

#[test]
fn formal_grid_exact_check_and_criterion_plan_invariants() {
    let story = vec![
        "First criterion".to_string(),
        "Second criterion".to_string(),
    ];

    // 1. Exhaustive operator grid over SUPPORTED_CHECK_OPS + unknown operators + HTML exists.
    for &op in SUPPORTED_CHECK_OPS {
        let chk = json!({
            "criterion_id": "ac-1",
            "target": "result",
            "path": "/val",
            "op": op,
            "value": 1
        });
        let expected_exact = !matches!(op, "exists" | "contains");
        assert_eq!(
            is_exact_check_obj(chk.as_object().unwrap()),
            expected_exact,
            "operator {op} exactness mismatch"
        );

        let doc = json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": "user_stories/s.md",
            "criteria": [
                { "id": "ac-1", "text": "First criterion" },
                { "id": "ac-2", "text": "Second criterion" }
            ],
            "initial_world": {},
            "steps": [{
                "step_id": "s1",
                "entry_path": "prompts/p.prompt.md",
                "operation": "run",
                "input": {},
                "checks": [chk]
            }]
        });
        let plan = compute_criterion_plan(doc.as_object().unwrap(), &story)
            .unwrap_or_else(|| panic!("expected valid plan for op={op}"));
        assert!(criterion_plan_valid(doc.as_object().unwrap(), &story));
        if expected_exact {
            assert_eq!(plan.checked, 1, "op={op}");
            assert_eq!(plan.not_checked.len(), 1, "op={op}");
            assert_eq!(plan.not_checked[0].criterion_id, "ac-2");
        } else {
            assert_eq!(plan.checked, 0, "inexact op={op} must leave checked == 0");
            assert_eq!(plan.not_checked.len(), 2);
            assert_eq!(plan.not_checked[0].reason, "no exact check is assigned");
        }
    }

    // 2. HTML `exists` counts as an exact check; plain `exists` does not.
    let html_chk = json!({
        "criterion_id": "ac-1",
        "target": "result",
        "path": "/html",
        "op": "exists",
        "html": "main"
    });
    assert!(is_exact_check_obj(html_chk.as_object().unwrap()));
    let plain_exists = json!({
        "criterion_id": "ac-1",
        "target": "result",
        "path": "/html",
        "op": "exists"
    });
    assert!(!is_exact_check_obj(plain_exists.as_object().unwrap()));

    // 3. Unknown operators, invalid pointers, and missing `contains.value` fail closed (None).
    for (label, bad_chk) in [
        (
            "unknown_op",
            json!({ "criterion_id": "ac-1", "target": "result", "path": "/v", "op": "regex", "value": ".*" }),
        ),
        (
            "invalid_pointer",
            json!({ "criterion_id": "ac-1", "target": "result", "path": "no-slash", "op": "exists" }),
        ),
        (
            "bad_escape_pointer",
            json!({ "criterion_id": "ac-1", "target": "result", "path": "/a~2b", "op": "exists" }),
        ),
        (
            "contains_missing_value",
            json!({ "criterion_id": "ac-1", "target": "result", "path": "/v", "op": "contains" }),
        ),
        (
            "unknown_target",
            json!({ "criterion_id": "ac-1", "target": "output", "path": "/v", "op": "exists" }),
        ),
        (
            "unknown_criterion_id",
            json!({ "criterion_id": "ac-999", "target": "result", "path": "/v", "op": "equals", "value": 1 }),
        ),
    ] {
        let doc = json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": "user_stories/s.md",
            "criteria": [
                { "id": "ac-1", "text": "First criterion" },
                { "id": "ac-2", "text": "Second criterion" }
            ],
            "initial_world": {},
            "steps": [{
                "step_id": "s1",
                "entry_path": "prompts/p.prompt.md",
                "operation": "run",
                "input": {},
                "checks": [bad_chk]
            }]
        });
        assert!(
            compute_criterion_plan(doc.as_object().unwrap(), &story).is_none(),
            "malformed/unknown check `{label}` must return None"
        );
    }
}

#[test]
fn capture_source_generates_exemptions_cleanly_and_enforces_authored_and_zero_exact_guards() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    init_git(root);
    write_file(
        root,
        "prompts/echo.prompt.md",
        "# Echo\n\n`echo` accepts `{label}` and returns `{label}`.\n",
    );
    write_file(
        root,
        "user_stories/echo.md",
        "# Echo\n\n## Acceptance criteria\n\n1. Red returns red.\n2. Blue returns blue.\n",
    );
    write_file(
        root,
        "tests/echo.red.json",
        r#"{"entry_path":"prompts/echo.prompt.md","initial_world":{},"steps":[{"id":"r","op":"echo","input":{"label":"red"},"checks":{"1":[["result","/label","=","red"]]}}]}"#,
    );
    write_file(
        root,
        "tests/echo.blue.json",
        r#"{"entry_path":"prompts/echo.prompt.md","initial_world":{},"steps":[{"id":"b","op":"echo","input":{"label":"blue"},"checks":{"2":[["result","/label","=","blue"]]}}]}"#,
    );
    commit_all(root);

    let captured = capture_source(root, &CaptureSourceOptions::default()).unwrap();
    assert!(
        !captured.source_dirty(),
        "captured split files must stay git-clean"
    );
    for path in ["tests/echo.red.json", "tests/echo.blue.json"] {
        let raw = captured
            .sources()
            .iter()
            .find(|f| f.path() == path)
            .expect("captured scenario");
        let doc: Value = serde_json::from_slice(raw.bytes()).unwrap();
        let ex = doc["check_exemptions"]
            .as_array()
            .expect("generated check_exemptions");
        assert_eq!(ex.len(), 1);
        assert_eq!(ex[0]["reason"], json!("out-of-scope"));
    }

    // Zero-exact-check scenario must NOT receive generated check_exemptions.
    let dir_zero = tempfile::tempdir().unwrap();
    let root_zero = dir_zero.path();
    init_git(root_zero);
    write_file(
        root_zero,
        "prompts/echo.prompt.md",
        "# Echo\n\n`echo` returns `{label}`.\n",
    );
    write_file(
        root_zero,
        "user_stories/echo.md",
        "# Echo\n\n## Acceptance criteria\n\n1. Red returns red.\n2. Blue returns blue.\n",
    );
    write_file(
        root_zero,
        "tests/echo.red.json",
        r#"{"entry_path":"prompts/echo.prompt.md","initial_world":{},"steps":[{"id":"r","op":"echo","input":{"label":"red"},"checks":{"1":[["result","/label","exists"]]}}]}"#,
    );
    commit_all(root_zero);
    let cap_zero = capture_source(root_zero, &CaptureSourceOptions::default()).unwrap();
    let doc_zero: Value = serde_json::from_slice(
        cap_zero
            .sources()
            .iter()
            .find(|f| f.path() == "tests/echo.red.json")
            .unwrap()
            .bytes(),
    )
    .unwrap();
    assert!(
        doc_zero.get("check_exemptions").is_none(),
        "zero-exact-check scenario must not get generated check_exemptions"
    );

    // User-authored check_exemptions must fail locally with exit 4.
    let dir_auth = tempfile::tempdir().unwrap();
    let root_auth = dir_auth.path();
    init_git(root_auth);
    write_file(
        root_auth,
        "prompts/echo.prompt.md",
        "# Echo\n\n`echo` returns `{label}`.\n",
    );
    write_file(
        root_auth,
        "user_stories/echo.md",
        "# Echo\n\n## Acceptance criteria\n\n1. Red returns red.\n",
    );
    write_file(
        root_auth,
        "tests/echo.json",
        &serde_json::to_string_pretty(&json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": "user_stories/echo.md",
            "criteria": [{ "id": "ac-1", "text": "Red returns red." }],
            "check_exemptions": [{ "criterion_id": "ac-1", "reason": "out-of-scope" }],
            "initial_world": {},
            "steps": []
        }))
        .unwrap(),
    );
    commit_all(root_auth);
    let err = capture_source(root_auth, &CaptureSourceOptions::default()).unwrap_err();
    assert_eq!(err.exit_code(), 4);
    assert_eq!(err.code(), "pdd-partial-test");
}

#[test]
fn duplicate_criterion_text_never_collapses_in_targeting_or_reconciliation() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    init_git(root);
    write_file(
        root,
        "prompts/p.prompt.md",
        "# P\n\n`run` returns `{ok: true}`.\n",
    );
    // Two distinct criteria with IDENTICAL text!
    write_file(
        root,
        "user_stories/dup.md",
        "# Dup\n\n## Acceptance criteria\n\n1. Returns ok.\n2. Returns ok.\n",
    );
    // Both target and sibling check ONLY `ac-1` (neither checks `ac-2`!).
    let v1_only_ac1 = serde_json::to_string_pretty(&json!({
        "schema_version": "prompt-runtime.program-scenario.v1",
        "story_path": "user_stories/dup.md",
        "criteria": [
            { "id": "ac-1", "text": "Returns ok." },
            { "id": "ac-2", "text": "Returns ok." }
        ],
        "initial_world": {},
        "steps": [{
            "step_id": "s1",
            "entry_path": "prompts/p.prompt.md",
            "operation": "run",
            "input": {},
            "checks": [{ "criterion_id": "ac-1", "target": "result", "path": "/ok", "op": "equals", "value": true }]
        }]
    }))
    .unwrap();
    write_file(root, "tests/dup.a.json", &v1_only_ac1);
    write_file(root, "tests/dup.b.json", &v1_only_ac1);
    commit_all(root);

    let found = discover_project(root, true).unwrap();
    let target_a = found
        .tests()
        .iter()
        .find(|t| t.path() == "tests/dup.a.json")
        .unwrap()
        .clone();
    let eligible =
        compute_eligible_targeted_slices(&found, &["tests/dup.a.json".to_string()], &[target_a]);
    assert!(
        eligible.is_empty(),
        "sibling checking ac-1 must NOT satisfy distinct ac-2 with identical text: {eligible:?}"
    );

    let cap = capture_source(root, &CaptureSourceOptions::default()).unwrap();
    let lint_rem = reconcile_story_lint_rows(found.tests(), cap.criterion_plans());
    assert!(
        lint_rem
            .iter()
            .all(|r| r.len() == 1 && r[0].criterion_id == "ac-2"),
        "reconciliation must keep ac-2 uncovered when both siblings only check ac-1: {lint_rem:?}"
    );
}

#[test]
fn reconciliation_requires_executed_evidence_on_failed_siblings_and_checks_receipt_not_checked() {
    let story = vec!["C1".to_string(), "C2".to_string(), "C3".to_string()];
    let plan_red = compute_criterion_plan(
        json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": "user_stories/echo.md",
            "criteria": [
                { "id": "c1", "text": "C1" },
                { "id": "c2", "text": "C2" },
                { "id": "c3", "text": "C3" }
            ],
            "initial_world": {},
            "steps": [{
                "step_id": "s1",
                "entry_path": "prompts/echo.prompt.md",
                "operation": "echo",
                "input": {},
                "checks": [{ "criterion_id": "c1", "target": "result", "path": "/v", "op": "equals", "value": 1 }]
            }]
        })
        .as_object()
        .unwrap(),
        &story,
    )
    .unwrap();
    let plan_blue = compute_criterion_plan(
        json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": "user_stories/echo.md",
            "criteria": [
                { "id": "c1", "text": "C1" },
                { "id": "c2", "text": "C2" },
                { "id": "c3", "text": "C3" }
            ],
            "initial_world": {},
            "steps": [
                {
                    "step_id": "s1",
                    "entry_path": "prompts/echo.prompt.md",
                    "operation": "echo",
                    "input": {},
                    "checks": [{ "criterion_id": "c2", "target": "result", "path": "/v", "op": "equals", "value": 2 }]
                },
                {
                    "step_id": "s2",
                    "entry_path": "prompts/echo.prompt.md",
                    "operation": "echo",
                    "input": {},
                    "checks": [{ "criterion_id": "c3", "target": "result", "path": "/v", "op": "equals", "value": 3 }]
                }
            ]
        })
        .as_object()
        .unwrap(),
        &story,
    )
    .unwrap();

    let mut plans = BTreeMap::new();
    plans.insert("tests/echo.red.json".to_string(), plan_red);
    plans.insert("tests/echo.blue.json".to_string(), plan_blue);

    // Case 1: Early-terminating failed sibling (`blue` failed on c2 before c3 executed).
    // `blue` must stay `failed` and must NOT credit unexecuted `c3` to `red`!
    let mut rows = vec![
        make_row(
            "tests/echo.red.json",
            "user_stories/echo.md",
            "passed",
            None,
        ),
        make_row(
            "tests/echo.blue.json",
            "user_stories/echo.md",
            "failed",
            None,
        ),
    ];
    rows[1].failed_checks = Some(vec![json!({ "criterion_id": "c2", "passed": false })]);
    let mut jobs = HashMap::new();
    jobs.insert(
        "tests/echo.red.json".to_string(),
        json!({ "result": { "report": { "criterion_results": [{ "criterion_id": "c1", "status": "passed" }] } } }),
    );
    jobs.insert(
        "tests/echo.blue.json".to_string(),
        json!({ "result": { "report": { "criterion_results": [{ "criterion_id": "c2", "status": "failed" }, { "criterion_id": "c3", "status": "not_run" }] } } }),
    );
    let rem = reconcile_story_check_rows(&mut rows, &jobs, &plans);
    assert_eq!(
        rows[1].state, "failed",
        "failed sibling keeps failed verdict"
    );
    assert_eq!(
        rows[0].state, "not_run",
        "red must not pass when failed sibling never executed c3"
    );
    assert_eq!(rem[0].len(), 1);
    assert_eq!(rem[0][0].criterion_id, "c3");

    // Case 2: Receipt `result.not_checked` disagrees with local plan by reporting an extra
    // unchecked criterion (`c-server-only`) not covered by any sibling -> MUST NOT promote!
    let mut rows2 = vec![
        make_row(
            "tests/echo.red.json",
            "user_stories/echo.md",
            "not_run",
            Some("criteria-not-checked"),
        ),
        make_row(
            "tests/echo.blue.json",
            "user_stories/echo.md",
            "passed",
            None,
        ),
    ];
    let mut jobs2 = HashMap::new();
    jobs2.insert(
        "tests/echo.red.json".to_string(),
        json!({
            "result": {
                "not_checked": [
                    { "criterion_id": "c2", "reason": "omitted" },
                    { "criterion_id": "c3", "reason": "omitted" },
                    { "criterion_id": "c-server-only", "reason": "server saw extra unchecked" }
                ],
                "report": { "criterion_results": [{ "criterion_id": "c1", "status": "passed" }] }
            }
        }),
    );
    jobs2.insert(
        "tests/echo.blue.json".to_string(),
        json!({
            "result": {
                "report": {
                    "criterion_results": [
                        { "criterion_id": "c2", "status": "passed" },
                        { "criterion_id": "c3", "status": "passed" }
                    ]
                }
            }
        }),
    );
    let rem2 = reconcile_story_check_rows(&mut rows2, &jobs2, &plans);
    assert_eq!(
        rows2[0].state, "not_run",
        "must not promote when receipt result.not_checked has uncovered criterion"
    );
    assert!(
        rem2[0].iter().any(|nc| nc.criterion_id == "c-server-only"),
        "uncovered receipt criterion must be surfaced: {rem2:?}"
    );

    // Case 3 (P0-2a): Receipt `result.not_checked` with blank or missing `criterion_id` MUST
    // be preserved (never silently dropped) and block promotion.
    let mut rows3 = vec![
        make_row(
            "tests/echo.red.json",
            "user_stories/echo.md",
            "not_run",
            Some("criteria-not-checked"),
        ),
        make_row(
            "tests/echo.blue.json",
            "user_stories/echo.md",
            "passed",
            None,
        ),
    ];
    let mut jobs3 = HashMap::new();
    jobs3.insert(
        "tests/echo.red.json".to_string(),
        json!({
            "result": {
                "not_checked": [
                    { "criterion_id": "c2", "reason": "omitted" },
                    { "criterion_id": "c3", "reason": "omitted" },
                    { "criterion_id": "   ", "reason": "blank server omission" },
                    { "reason": "missing criterion_id" }
                ],
                "report": { "criterion_results": [{ "criterion_id": "c1", "status": "passed" }] }
            }
        }),
    );
    jobs3.insert(
        "tests/echo.blue.json".to_string(),
        json!({
            "result": {
                "report": {
                    "criterion_results": [
                        { "criterion_id": "c2", "status": "passed" },
                        { "criterion_id": "c3", "status": "passed" }
                    ]
                }
            }
        }),
    );
    let rem3 = reconcile_story_check_rows(&mut rows3, &jobs3, &plans);
    assert_eq!(
        rows3[0].state, "not_run",
        "blank/missing-ID receipt omissions must block promotion"
    );
    assert_eq!(
        rem3[0].len(),
        2,
        "both unresolved blank/missing-ID receipt entries must be preserved: {rem3:?}"
    );

    // Case 4 (P0-2b): Row whose receipt lists `c2` in `result.not_checked` MUST NOT contribute
    // `c2` to batch coverage even when `row.state == "passed"` with no `criterion_results`.
    let mut rows4 = vec![
        make_row(
            "tests/echo.red.json",
            "user_stories/echo.md",
            "not_run",
            Some("criteria-not-checked"),
        ),
        make_row(
            "tests/echo.blue.json",
            "user_stories/echo.md",
            "passed",
            None,
        ),
    ];
    let mut jobs4 = HashMap::new();
    jobs4.insert(
        "tests/echo.red.json".to_string(),
        json!({ "result": { "report": { "criterion_results": [{ "criterion_id": "c1", "status": "passed" }] } } }),
    );
    jobs4.insert(
        "tests/echo.blue.json".to_string(),
        json!({ "result": { "not_checked": [{ "criterion_id": "c2", "reason": "skipped at runtime" }] } }),
    );
    let rem4 = reconcile_story_check_rows(&mut rows4, &jobs4, &plans);
    assert_eq!(
        rows4[0].state, "not_run",
        "sibling cannot contribute criterion its own receipt listed as not_checked"
    );
    assert!(
        rem4[0].iter().any(|nc| nc.criterion_id == "c2"),
        "c2 must remain uncovered on red: {rem4:?}"
    );
    assert_eq!(
        rows4[1].state, "not_run",
        "blue itself must also downgrade because c2 is uncovered across the batch"
    );
}

#[test]
fn story_scoped_identity_prevents_local_id_spoofing_and_supports_duplicate_text_splits() {
    // Part A (P0-1a): Target binds `ac-1 -> blue`, `ac-2 -> red` (checks ONLY `ac-2` red).
    // Sibling binds local `ac-1 -> red` (checks ONLY red). Sibling MUST map to Story slot 1
    // (red), NEVER falsely covering slot 0 (blue) just because its local ID is `ac-1`!
    let td = tempfile::tempdir().unwrap();
    let root = td.path();
    init_git(root);
    write_file(root, "prompts/p.prompt.md", "# P\n\n`run` echoes color.\n");
    write_file(
        root,
        "user_stories/colors.md",
        "# Colors\n\n## Acceptance criteria\n\n1. Blue returns blue.\n2. Red returns red.\n",
    );
    write_file(
        root,
        "tests/colors.target.json",
        &serde_json::to_string_pretty(&json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": "user_stories/colors.md",
            "criteria": [
                { "id": "ac-1", "text": "Blue returns blue." },
                { "id": "ac-2", "text": "Red returns red." }
            ],
            "initial_world": {},
            "steps": [{
                "step_id": "s1",
                "entry_path": "prompts/p.prompt.md",
                "operation": "run",
                "input": { "c": "red" },
                "checks": [{ "criterion_id": "ac-2", "target": "result", "path": "/c", "op": "equals", "value": "red" }]
            }]
        }))
        .unwrap(),
    );
    write_file(
        root,
        "tests/colors.sibling.json",
        &serde_json::to_string_pretty(&json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": "user_stories/colors.md",
            "criteria": [
                { "id": "ac-1", "text": "Red returns red." }
            ],
            "initial_world": {},
            "steps": [{
                "step_id": "s1",
                "entry_path": "prompts/p.prompt.md",
                "operation": "run",
                "input": { "c": "red" },
                "checks": [{ "criterion_id": "ac-1", "target": "result", "path": "/c", "op": "equals", "value": "red" }]
            }]
        }))
        .unwrap(),
    );
    commit_all(root);

    let found = discover_project(root, true).unwrap();
    let target = found
        .tests()
        .iter()
        .find(|t| t.path() == "tests/colors.target.json")
        .unwrap()
        .clone();
    let eligible = compute_eligible_targeted_slices(
        &found,
        &["tests/colors.target.json".to_string()],
        &[target],
    );
    assert!(
        eligible.is_empty(),
        "sibling binding local ac-1 to red must NEVER falsely cover target's ac-1 (blue): {eligible:?}"
    );
    let cap = capture_source(root, &CaptureSourceOptions::default()).unwrap();
    let lint_rem = reconcile_story_lint_rows(found.tests(), cap.criterion_plans());
    assert!(
        lint_rem
            .iter()
            .all(|r| r.len() == 1 && r[0].text == "Blue returns blue."),
        "Blue criterion (slot 0) must remain uncovered across both files: {lint_rem:?}"
    );

    // Part B (P0-1b): Duplicate Story text `["Returns ok.", "Returns ok."]`, File A declares
    // ONLY `ac-1`, File B declares ONLY `ac-2`. Capture MUST synthesize `ac-2` for A and
    // `ac-1` (NEVER `ac-2-2`) for B, and complete split MUST pass reconciliation!
    let td2 = tempfile::tempdir().unwrap();
    let r2 = td2.path();
    init_git(r2);
    write_file(r2, "prompts/p.prompt.md", "# P\n\n`run` returns ok.\n");
    write_file(
        r2,
        "user_stories/dup2.md",
        "# Dup2\n\n## Acceptance criteria\n\n1. Returns ok.\n2. Returns ok.\n",
    );
    write_file(
        r2,
        "tests/dup2.a.json",
        &serde_json::to_string_pretty(&json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": "user_stories/dup2.md",
            "criteria": [{ "id": "ac-1", "text": "Returns ok." }],
            "initial_world": {},
            "steps": [{
                "step_id": "s1",
                "entry_path": "prompts/p.prompt.md",
                "operation": "run",
                "input": {},
                "checks": [{ "criterion_id": "ac-1", "target": "result", "path": "/ok", "op": "equals", "value": true }]
            }]
        }))
        .unwrap(),
    );
    write_file(
        r2,
        "tests/dup2.b.json",
        &serde_json::to_string_pretty(&json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": "user_stories/dup2.md",
            "criteria": [{ "id": "ac-2", "text": "Returns ok." }],
            "initial_world": {},
            "steps": [{
                "step_id": "s1",
                "entry_path": "prompts/p.prompt.md",
                "operation": "run",
                "input": {},
                "checks": [{ "criterion_id": "ac-2", "target": "result", "path": "/ok", "op": "equals", "value": true }]
            }]
        }))
        .unwrap(),
    );
    commit_all(r2);

    let found2 = discover_project(r2, true).unwrap();
    let cap2 = capture_source(r2, &CaptureSourceOptions::default()).unwrap();
    let plan_b = cap2.criterion_plans().get("tests/dup2.b.json").unwrap();
    assert_eq!(plan_b.not_checked.len(), 1);
    assert_eq!(
        plan_b.not_checked[0].criterion_id, "ac-1",
        "file declaring only ac-2 for duplicate text must synthesize ac-1 (not ac-2-2): {:?}",
        plan_b.not_checked
    );
    assert_eq!(plan_b.story_key_for("ac-2"), Some("slot:1"));
    assert_eq!(plan_b.story_key_for("ac-1"), Some("slot:0"));
    let lint_rem2 = reconcile_story_lint_rows(found2.tests(), cap2.criterion_plans());
    assert!(
        lint_rem2.iter().all(Vec::is_empty),
        "complete duplicate-text split (ac-1 + ac-2) must reconcile cleanly: {lint_rem2:?}"
    );
}

#[test]
fn failed_sibling_early_inexact_check_never_credits_unexecuted_exact_check() {
    // P0-3: Sibling B has Step 1 (`op: "exists"` inexact check on `c3`, fails on `c2`)
    // and Step 2 (`op: "equals"` exact check on `c3`, NEVER executed).
    let story = vec!["C1".to_string(), "C2".to_string(), "C3".to_string()];
    let plan_a = compute_criterion_plan(
        json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": "user_stories/s.md",
            "criteria": [{ "id": "c1", "text": "C1" }],
            "initial_world": {},
            "steps": [{
                "step_id": "s1",
                "entry_path": "prompts/p.prompt.md",
                "operation": "op",
                "input": {},
                "checks": [{ "criterion_id": "c1", "target": "result", "path": "/v", "op": "equals", "value": 1 }]
            }]
        })
        .as_object()
        .unwrap(),
        &story,
    )
    .unwrap();
    let plan_b = compute_criterion_plan(
        json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": "user_stories/s.md",
            "criteria": [
                { "id": "c2", "text": "C2" },
                { "id": "c3", "text": "C3" }
            ],
            "initial_world": {},
            "steps": [
                {
                    "step_id": "s1",
                    "entry_path": "prompts/p.prompt.md",
                    "operation": "op",
                    "input": {},
                    "checks": [
                        { "criterion_id": "c3", "target": "result", "path": "/v", "op": "exists" },
                        { "criterion_id": "c2", "target": "result", "path": "/v", "op": "equals", "value": 2 }
                    ]
                },
                {
                    "step_id": "s2",
                    "entry_path": "prompts/p.prompt.md",
                    "operation": "op",
                    "input": {},
                    "checks": [
                        { "criterion_id": "c3", "target": "result", "path": "/v", "op": "equals", "value": 3 }
                    ]
                }
            ]
        })
        .as_object()
        .unwrap(),
        &story,
    )
    .unwrap();

    let mut plans = BTreeMap::new();
    plans.insert("tests/s.a.json".to_string(), plan_a);
    plans.insert("tests/s.b.json".to_string(), plan_b);

    // Three receipt shapes where ONLY the Step 1 inexact check for c3 executed:
    let inexact_receipts = [
        (
            "explicit_op_exists",
            json!({
                "result": {
                    "step_results": [{
                        "step_id": "s1",
                        "checks": [
                            { "criterion_id": "c3", "op": "exists", "status": "passed" },
                            { "criterion_id": "c2", "op": "equals", "status": "failed" }
                        ]
                    }]
                }
            }),
        ),
        (
            "step_id_only_inexact_step",
            json!({
                "result": {
                    "step_results": [{
                        "step_id": "s1",
                        "checks": [
                            { "criterion_id": "c3", "status": "passed" },
                            { "criterion_id": "c2", "status": "failed" }
                        ]
                    }]
                }
            }),
        ),
        (
            "minimal_check_without_op_or_step",
            json!({
                "result": {
                    "step_results": [{
                        "checks": [
                            { "criterion_id": "c3", "status": "passed" },
                            { "criterion_id": "c2", "op": "equals", "status": "failed" }
                        ]
                    }]
                }
            }),
        ),
    ];

    for (label, receipt_b) in inexact_receipts {
        let mut rows = vec![
            make_row("tests/s.a.json", "user_stories/s.md", "passed", None),
            make_row("tests/s.b.json", "user_stories/s.md", "failed", None),
        ];
        rows[1].failed_checks = Some(vec![
            json!({ "criterion_id": "c2", "op": "equals", "passed": false }),
        ]);
        let mut jobs = HashMap::new();
        jobs.insert(
            "tests/s.a.json".to_string(),
            json!({ "result": { "report": { "criterion_results": [{ "criterion_id": "c1", "status": "passed" }] } } }),
        );
        jobs.insert("tests/s.b.json".to_string(), receipt_b);
        let rem = reconcile_story_check_rows(&mut rows, &jobs, &plans);
        assert_eq!(
            rows[0].state, "not_run",
            "{label}: inexact check execution on c3 must NEVER credit unexecuted exact check"
        );
        assert!(
            rem[0].iter().any(|nc| nc.text == "C3"),
            "{label}: C3 must remain uncovered: {rem:?}"
        );
    }

    // Control: when Step 2's exact check (`op: "equals"`) DID execute on c3, c3 IS credited!
    let mut rows_ok = vec![
        make_row("tests/s.a.json", "user_stories/s.md", "passed", None),
        make_row("tests/s.b.json", "user_stories/s.md", "failed", None),
    ];
    rows_ok[1].failed_checks = Some(vec![
        json!({ "criterion_id": "c2", "op": "equals", "passed": false }),
    ]);
    let mut jobs_ok = HashMap::new();
    jobs_ok.insert(
        "tests/s.a.json".to_string(),
        json!({ "result": { "report": { "criterion_results": [{ "criterion_id": "c1", "status": "passed" }] } } }),
    );
    jobs_ok.insert(
        "tests/s.b.json".to_string(),
        json!({
            "result": {
                "step_results": [
                    { "step_id": "s1", "checks": [{ "criterion_id": "c2", "op": "equals", "status": "failed" }] },
                    { "step_id": "s2", "checks": [{ "criterion_id": "c3", "op": "equals", "status": "passed" }] }
                ]
            }
        }),
    );
    let rem_ok = reconcile_story_check_rows(&mut rows_ok, &jobs_ok, &plans);
    assert_eq!(
        rows_ok[0].state, "passed",
        "when exact check on c3 actually executed, row A passes: {rem_ok:?}"
    );
    assert!(rem_ok[0].is_empty());
}

#[test]
fn targeted_fallback_uses_only_unselected_siblings_and_never_credits_failed_selected_sibling() {
    // P0-4: 3-file Story {A (ac-1), B (ac-2), C (ac-3)}.
    // Select A and B; leave C unselected.
    let td = tempfile::tempdir().unwrap();
    let root = td.path();
    init_git(root);
    write_file(root, "prompts/p.prompt.md", "# P\n\n`run` returns `{n}`.\n");
    write_file(
        root,
        "user_stories/tri.md",
        "# Tri\n\n## Acceptance criteria\n\n1. One.\n2. Two.\n3. Three.\n",
    );
    for (suffix, cid, text, n) in [
        ("a", "ac-1", "One.", 1),
        ("b", "ac-2", "Two.", 2),
        ("c", "ac-3", "Three.", 3),
    ] {
        write_file(
            root,
            &format!("tests/tri.{suffix}.json"),
            &serde_json::to_string_pretty(&json!({
                "schema_version": "prompt-runtime.program-scenario.v1",
                "story_path": "user_stories/tri.md",
                "criteria": [{ "id": cid, "text": text }],
                "initial_world": {},
                "steps": [{
                    "step_id": "s1",
                    "entry_path": "prompts/p.prompt.md",
                    "operation": "run",
                    "input": { "n": n },
                    "checks": [{ "criterion_id": cid, "target": "result", "path": "/n", "op": "equals", "value": n }]
                }]
            }))
            .unwrap(),
        );
    }
    commit_all(root);

    let found = discover_project(root, true).unwrap();
    let explicit = vec![
        "tests/tri.a.json".to_string(),
        "tests/tri.b.json".to_string(),
    ];
    let selected: Vec<_> = found
        .tests()
        .iter()
        .filter(|t| explicit.iter().any(|p| p == t.path()))
        .cloned()
        .collect();
    let eligible = compute_eligible_targeted_slices(&found, &explicit, &selected);
    assert!(
        eligible.contains_key("tests/tri.a.json"),
        "A is a partial targeted slice because C is unselected: {eligible:?}"
    );
    assert_eq!(
        eligible["tests/tri.a.json"].unselected_sibling_covered_keys,
        std::collections::HashSet::from(["slot:2".to_string()]),
        "unselected coverage for A must contain ONLY C (slot:2), NEVER selected B (slot:1)"
    );

    let cap = capture_source(root, &CaptureSourceOptions::default()).unwrap();

    // Case 1: Selected sibling B FAILS BEFORE executing `ac-2`.
    // Batch reconciliation leaves `ac-2` and `ac-3` uncovered on A; targeted fallback MUST NOT
    // promote A using selected sibling B's unexecuted on-disk check!
    let mut rows_fail = vec![
        make_row("tests/tri.a.json", "user_stories/tri.md", "passed", None),
        make_row("tests/tri.b.json", "user_stories/tri.md", "failed", None),
    ];
    let mut jobs_fail = HashMap::new();
    jobs_fail.insert(
        "tests/tri.a.json".to_string(),
        json!({ "result": { "report": { "criterion_results": [{ "criterion_id": "ac-1", "status": "passed" }] } } }),
    );
    jobs_fail.insert(
        "tests/tri.b.json".to_string(),
        json!({ "result": { "report": { "criterion_results": [{ "criterion_id": "ac-2", "status": "not_run" }] } } }),
    );
    let rem_fail = reconcile_story_check_rows(&mut rows_fail, &jobs_fail, cap.criterion_plans());
    assert_eq!(rows_fail[0].state, "not_run");
    assert!(
        !maybe_promote_targeted_slice(&mut rows_fail[0], &rem_fail[0], &eligible),
        "A must NOT be promoted when selected sibling B failed before executing ac-2"
    );
    assert_eq!(rows_fail[0].state, "not_run");

    // Case 2: Selected sibling B PASSES `ac-2`; only unselected C (`ac-3`) remains.
    // Targeted fallback MUST promote A using unselected C!
    let mut rows_ok = vec![
        make_row("tests/tri.a.json", "user_stories/tri.md", "passed", None),
        make_row("tests/tri.b.json", "user_stories/tri.md", "passed", None),
    ];
    let mut jobs_ok = HashMap::new();
    jobs_ok.insert(
        "tests/tri.a.json".to_string(),
        json!({ "result": { "report": { "criterion_results": [{ "criterion_id": "ac-1", "status": "passed" }] } } }),
    );
    jobs_ok.insert(
        "tests/tri.b.json".to_string(),
        json!({ "result": { "report": { "criterion_results": [{ "criterion_id": "ac-2", "status": "passed" }] } } }),
    );
    let rem_ok = reconcile_story_check_rows(&mut rows_ok, &jobs_ok, cap.criterion_plans());
    assert_eq!(rows_ok[0].state, "not_run");
    assert_eq!(rem_ok[0].len(), 1);
    assert_eq!(rem_ok[0][0].criterion_id, "ac-3");
    assert!(
        maybe_promote_targeted_slice(&mut rows_ok[0], &rem_ok[0], &eligible),
        "A must promote when selected sibling B passed ac-2 and only unselected C (ac-3) remains"
    );
    assert_eq!(rows_ok[0].state, "passed");
    assert_eq!(rows_ok[0].targeted_scenario, Some(true));
}

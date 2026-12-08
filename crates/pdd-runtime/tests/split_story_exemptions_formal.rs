//! Code-bound formal/property and unit regression tests for split-Story
//! capture-time `check_exemptions`, Story-scoped criterion identity, and
//! Story-level reconciliation (#3987).

use pdd_core::discovery::discover_project;
use pdd_core::discovery::preflight::{
    compute_criterion_plan, criterion_plan_valid, is_exact_check_obj,
};
use pdd_runtime::check::ergonomics::compute_eligible_targeted_slices;
use pdd_runtime::check::outcome::{reconcile_story_check_rows, reconcile_story_lint_rows};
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
}

use pdd_lint::runner::{run_local_lint_buffered, LocalLintRequest};
use serde_json::{json, Value};
use std::fs;
use std::path::Path;
use tempfile::tempdir;

fn write(root: &Path, rel: &str, body: &str) {
    let full = root.join(rel);
    if let Some(parent) = full.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(full, body).unwrap();
}

fn lint_json(root: &Path) -> (i32, Value) {
    let mut req = LocalLintRequest::new(root, &[]);
    req.json = true;
    let mut stdout = String::new();
    let mut stderr = String::new();
    let exit_code = run_local_lint_buffered(&req, &mut stdout, &mut stderr);
    let doc: Value = serde_json::from_str(&stdout)
        .unwrap_or_else(|e| panic!("invalid lint json: {e}\nstdout={stdout}\nstderr={stderr}"));
    (exit_code, doc)
}

#[test]
fn offline_lint_accepts_forgiving_kv_defaults_shorthands_and_setup_steps_without_checks() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    write(
        root,
        "prompts/app.prompt.md",
        "# App\n\n## Operations\n\n- `steer`: records next direction.\n- `tick`: advances state.\n",
    );
    write(
        root,
        "user_stories/play.md",
        "# Play\n\n## Acceptance criteria\n\n1. Steering then ticking keeps the snake alive.\n",
    );
    let scenario = json!({
        "entry_path": "prompts/app.prompt.md",
        "initial_world": {"board": {}},
        "simulation": {
            "store.get": {
                "action": "key-value.get",
                "world_pointer": "",
                "key_argument_pointer": "/key",
                "value_argument_pointer": null,
                "item_key_pointer": null,
                "result_template": {"value": null},
                "result_value_pointer": "/value"
            },
            "store.put": "kv.put(key=/key, value=/value)",
            "board.read": "world.read(/board)",
            "board.write": "world.write(/board, value=/next)"
        },
        "steps": [
            {"id": "setup-steer", "op": "steer", "input": {"dir": "up"}},
            {
                "id": "verify-tick",
                "op": "tick",
                "input": {},
                "checks": {"1": [["result", "/alive", "=", true]]}
            }
        ]
    });
    write(
        root,
        "tests/play.json",
        &serde_json::to_string_pretty(&scenario).unwrap(),
    );

    let (code, doc) = lint_json(root);
    assert_eq!(code, 0, "expected 0 errors: {doc}");
    assert_eq!(doc["problems"], json!([]), "{doc}");
}

#[test]
fn offline_lint_still_enforces_unchecked_criteria_when_setup_steps_omit_checks() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    write(
        root,
        "prompts/snake.prompt.md",
        "# Snake\n\n## Operations\n\n- `steer`: records next direction.\n- `tick`: advances state.\n",
    );
    write(
        root,
        "user_stories/snake.md",
        "# Snake\n\n## Acceptance criteria\n\n1. Steering works.\n2. Eating food grows the snake.\n",
    );
    let scenario = json!({
        "entry_path": "prompts/snake.prompt.md",
        "steps": [
            {"id": "setup-steer", "op": "steer", "input": {"dir": "up"}},
            {
                "id": "verify-tick",
                "op": "tick",
                "input": {},
                "checks": {"1": [["result", "/alive", "=", true]]}
            }
        ]
    });
    write(
        root,
        "tests/snake.json",
        &serde_json::to_string_pretty(&scenario).unwrap(),
    );

    let (code, doc) = lint_json(root);
    assert_ne!(code, 0, "expected unchecked-criteria error: {doc}");
    let findings = doc["findings"].as_array().unwrap();
    assert!(
        findings.iter().any(|f| f["code"] == "unchecked-criteria"),
        "expected unchecked-criteria finding: {doc}"
    );
    assert!(
        !findings
            .iter()
            .any(|f| f["code"] == "invalid-check" || f["code"] == "compact-scenario-compile"),
        "omitted checks on setup step must not trigger invalid-check: {doc}"
    );
}

#[test]
fn offline_lint_catches_invalid_simulation_action_unknown_key_and_broken_result_pointer() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    write(
        root,
        "prompts/app.prompt.md",
        "# App\n\n## Operations\n\n- `run`: runs.\n",
    );
    write(
        root,
        "user_stories/app.md",
        "# App\n\n## Acceptance criteria\n\n1. Runs cleanly.\n",
    );
    let scenario = json!({
        "entry_path": "prompts/app.prompt.md",
        "simulation": {
            "bad.action": {
                "action": "totally.bogus",
                "world_pointer": ""
            },
            "bad.key": {
                "action": "key-value.get",
                "world_pointer": "",
                "key_argument_pointer": "/key",
                "result_template": {"value": null},
                "result_value_pointer": "/value",
                "extra_typo": 1
            },
            "bad.pointer": {
                "action": "world.read",
                "world_pointer": "no-slash",
                "result_template": {"value": null},
                "result_value_pointer": "/value"
            },
            "bad.result_ptr": {
                "action": "key-value.get",
                "world_pointer": "",
                "key_argument_pointer": "/key",
                "result_template": {"ok": true},
                "result_value_pointer": "/value"
            }
        },
        "steps": [
            {
                "id": "s1",
                "op": "run",
                "input": {},
                "checks": {"1": [["result", "/ok", "=", true]]}
            }
        ]
    });
    write(
        root,
        "tests/app.json",
        &serde_json::to_string_pretty(&scenario).unwrap(),
    );

    let (code, doc) = lint_json(root);
    assert_ne!(code, 0, "expected offline lint failure: {doc}");
    let findings = doc["findings"].as_array().unwrap();
    let codes: Vec<&str> = findings.iter().filter_map(|f| f["code"].as_str()).collect();
    assert!(
        codes.contains(&"invalid-simulation-binding"),
        "expected invalid-simulation-binding in {codes:?}\n{doc}"
    );
    assert!(
        codes.contains(&"invalid-pointer"),
        "expected invalid-pointer in {codes:?}\n{doc}"
    );
    assert!(
        codes.contains(&"impossible-result-value-pointer"),
        "expected impossible-result-value-pointer in {codes:?}\n{doc}"
    );
}

#[test]
fn offline_lint_admits_html_layout_checks_and_catches_world_shapes_and_scalar_input() {
    // 1. UI html.kind = "layout" (max_header_viewport_ratio) passes offline lint as exact check.
    let ui_dir = tempdir().unwrap();
    let ui_root = ui_dir.path();
    write(
        ui_root,
        "prompts/page.prompt.md",
        "# Page\n\n## Operations\n\n- `render`: renders HTML.\n",
    );
    write(
        ui_root,
        "user_stories/page.md",
        "# Page\n\n## Acceptance criteria\n\n1. Header fits cleanly in the viewport.\n",
    );
    let ui_scenario = json!({
        "entry_path": "prompts/page.prompt.md",
        "steps": [{
            "id": "render",
            "op": "render",
            "input": {},
            "checks": [{
                "criterion_id": "1",
                "target": "result",
                "path": "/html",
                "op": "max_header_viewport_ratio",
                "value": {"selector": "header", "max_ratio": 0.25},
                "html": {"kind": "layout"}
            }]
        }]
    });
    write(
        ui_root,
        "tests/page.json",
        &serde_json::to_string_pretty(&ui_scenario).unwrap(),
    );
    let (ui_code, ui_doc) = lint_json(ui_root);
    assert_eq!(
        ui_code, 0,
        "layout check should pass offline lint: {ui_doc}"
    );

    // 2. Bad initial_world container shapes + bare {"$step": ...} whole step input caught offline!
    let bad_dir = tempdir().unwrap();
    let bad_root = bad_dir.path();
    write(
        bad_root,
        "prompts/worker.prompt.md",
        "# Worker\n\n## Operations\n\n- `step1`: first.\n- `step2`: second.\n",
    );
    write(
        bad_root,
        "user_stories/worker.md",
        "# Worker\n\n## Acceptance criteria\n\n1. Runs pipeline.\n",
    );
    let bad_scenario = json!({
        "entry_path": "prompts/worker.prompt.md",
        "initial_world": {
            "files": [],
            "events": {},
            "counter": "not-an-int",
            "db": {"bad": true},
            "clock": {"now": "not-a-timestamp"}
        },
        "simulation": {
            "fs.read": "blob.read(/files)",
            "audit.write": "port.write(/events)",
            "code.next": {
                "action": "fixture.lookup",
                "world_pointer": "/counter",
                "cases": [{"args": {}, "result": {"code": "1"}}]
            },
            "db.query": "sql.rows(/db)",
            "time.now": "clock.now"
        },
        "steps": [
            {"id": "s1", "op": "step1", "input": {}},
            {
                "id": "s2",
                "op": "step2",
                "input": {"$step": "s1#/id"},
                "checks": {"1": [["result", "/ok", "=", true]]}
            }
        ]
    });
    write(
        bad_root,
        "tests/worker.json",
        &serde_json::to_string_pretty(&bad_scenario).unwrap(),
    );
    let (bad_code, bad_doc) = lint_json(bad_root);
    assert_ne!(bad_code, 0, "expected offline errors: {bad_doc}");
    let findings = bad_doc["findings"].as_array().unwrap();
    let codes: Vec<&str> = findings.iter().filter_map(|f| f["code"].as_str()).collect();
    assert!(
        codes.contains(&"scalar-input"),
        "expected scalar-input error in {codes:?}\n{bad_doc}"
    );
    let sim_binding_count = codes
        .iter()
        .filter(|&&c| c == "invalid-simulation-binding")
        .count();
    assert!(
        sim_binding_count >= 5,
        "expected all 5 bad initial_world containers (blob, port, fixture counter, sql, clock) caught offline, got {sim_binding_count}: {bad_doc}"
    );
}

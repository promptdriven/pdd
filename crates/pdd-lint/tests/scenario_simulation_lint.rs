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
                "cases": [{"call_index": 1, "args": {}, "result": {"code": "1"}}]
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

#[test]
fn offline_lint_closes_codex_audit_false_greens_adapter_fixture_bypass_and_sql_paths() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    write(
        root,
        "prompts/app.prompt.md",
        "# App\n\n## Operations\n\n- `run`: runs.\n",
    );
    write(
        root,
        "prompts/peer.prompt.md",
        "# Peer\n\n## Operations\n\n- `fetch`: fetches.\n",
    );
    write(root, "db/schema.sql", "CREATE TABLE items (id TEXT);\n");
    write(
        root,
        "user_stories/app.md",
        "# App\n\n## Acceptance criteria\n\n1. Runs.\n",
    );
    let scenario = json!({
        "entry_path": "prompts/app.prompt.md",
        "initial_world": {
            "log": [],
            "db_dup": {"schema_paths": ["db/schema.sql", "db/schema.sql"], "rows": {"items": []}},
            "db_bad": {"schema_paths": ["../outside.sql"], "rows": {"items": []}}
        },
        "simulation": {
            "a.null_transform": {
                "action": "fake.prompt",
                "target": "prompts/peer.prompt.md",
                "operation": "fetch",
                "max_calls": 5,
                "request_template": {"x": null},
                "request_mapping": [{"from": "", "to": "/x", "transform": null}],
                "response_template": null,
                "response_mapping": [{"from": "", "to": ""}]
            },
            "b.missing_target": "fake.prompt(prompts/does_not_exist.prompt.md#fetch)",
            "c.missing_op": "fake.prompt(prompts/peer.prompt.md#wrong_op)",
            "d.overlap": {
                "action": "http.prompt",
                "target": "prompts/peer.prompt.md",
                "operation": "fetch",
                "max_calls": 5,
                "request_template": {"a": {"b": null}},
                "request_mapping": [
                    {"from": "/x", "to": "/a"},
                    {"from": "/y", "to": "/a/b"}
                ],
                "response_template": null,
                "response_mapping": [{"from": "", "to": ""}]
            },
            "e.bool_case": {
                "action": "fixture.lookup",
                "cases": [true],
                "result_template": null,
                "result_value_pointer": ""
            },
            "f.global_bypass": {
                "action": "port.write",
                "world_pointer": "/log",
                "result_template": {"ok": true},
                "bypass_reason": "should not be allowed globally"
            },
            "g.sql_dup": "sql.rows(/db_dup)",
            "h.sql_bad": "sql.rows(/db_bad)"
        },
        "steps": [{
            "id": "s1",
            "op": "run",
            "input": {},
            "checks": {"1": [["result", "/ok", "=", true]]}
        }]
    });
    write(
        root,
        "tests/app.json",
        &serde_json::to_string_pretty(&scenario).unwrap(),
    );

    let (code, doc) = lint_json(root);
    assert_ne!(code, 0, "expected offline lint failures: {doc}");
    let findings = doc["findings"].as_array().unwrap();
    let messages: Vec<&str> = findings
        .iter()
        .filter(|f| f["code"] == "invalid-simulation-binding")
        .filter_map(|f| f["message"].as_str())
        .collect();
    for needle in [
        "a.null_transform",
        "b.missing_target",
        "c.missing_op",
        "d.overlap",
        "e.bool_case",
        "f.global_bypass",
        "g.sql_dup",
        "h.sql_bad",
    ] {
        assert!(
            messages.iter().any(|m| m.contains(needle)),
            "missing offline refusal for {needle} in {messages:?}"
        );
    }
}

#[test]
fn offline_lint_closes_p1_10_adapter_sql_ddl_deps_snapshot_entries_decode_and_caps() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    write(
        root,
        "prompts/app.prompt.md",
        "# App\n\n## Operations\n\n- `run`: runs.\n\n## Dependencies\n\n- [Empty](./empty.prompt.md)\n- [Peer](./peer.prompt.md)\n- [Empty SQL](../db/empty.sql)\n- [Garbage SQL](../db/garbage.sql)\n",
    );
    write(
        root,
        "prompts/empty.prompt.md",
        "# Empty\n\nThis prompt declares zero operations.\n",
    );
    write(
        root,
        "prompts/peer.prompt.md",
        "# Peer\n\n## Operations\n\n- `fetch`: fetches.\n",
    );
    write(root, "README.md", "# Readme\n");
    write(root, "db/empty.sql", "-- comments only\n");
    write(
        root,
        "db/garbage.sql",
        "CREATE TABLE items (id TEXT);\nDROP TABLE items;\n",
    );
    write(
        root,
        "db/undeclared.sql",
        "CREATE TABLE items (id TEXT PRIMARY KEY);\n",
    );
    write(
        root,
        "user_stories/app.md",
        "# App\n\n## Acceptance criteria\n\n1. Runs.\n",
    );

    let too_many_keys: Vec<String> = (0..129).map(|i| format!("k{i}")).collect();
    let huge_pad = "z".repeat(1024 * 1024 + 32);

    let scenario = json!({
        "entry_path": "prompts/app.prompt.md",
        "initial_world": {
            "db_empty_file": {"schema_paths": ["db/empty.sql"], "rows": {"items": []}},
            "db_garbage_file": {"schema_paths": ["db/garbage.sql"], "rows": {"items": []}},
            "db_undeclared": {"schema_paths": ["db/undeclared.sql"], "rows": {"items": []}},
            "db_multi_stmt": {"schema": ["CREATE TABLE items (id TEXT); DROP TABLE items"], "rows": {"items": []}},
            "db_truncated": {"schema": ["CREATE TABLE"], "rows": {"items": []}},
            "db_bad_snap": "not-a-valid-sqlite-snapshot"
        },
        "simulation": {
            "a.zero_op_prompt": "fake.prompt(prompts/empty.prompt.md#bogus)",
            "b.non_prompt_target": "fake.prompt(README.md#bogus)",
            "c.dot_slash_target": "fake.prompt(./prompts/peer.prompt.md#fetch)",
            "d.sql_empty_file": "sql.rows(/db_empty_file)",
            "e.sql_garbage_file": "sql.rows(/db_garbage_file)",
            "f.sql_undeclared": "sql.rows(/db_undeclared)",
            "g.sql_multi_stmt": "sql.rows(/db_multi_stmt)",
            "h.sql_truncated": "sql.rows(/db_truncated)",
            "i.sql_bad_snap": "sql.rows(/db_bad_snap)",
            "j.entries_dup": {
                "action": "fake.prompt",
                "target": "prompts/peer.prompt.md",
                "operation": "fetch",
                "max_calls": 3,
                "request_template": {"out": null},
                "request_mapping": [{"from": "", "to": "/out", "transform": "object.entries", "keys": ["a", "a"]}],
                "response_template": null,
                "response_mapping": [{"from": "", "to": ""}]
            },
            "k.entries_129": {
                "action": "fake.prompt",
                "target": "prompts/peer.prompt.md",
                "operation": "fetch",
                "max_calls": 3,
                "request_template": {"out": null},
                "request_mapping": [{"from": "", "to": "/out", "transform": "object.entries", "keys": too_many_keys}],
                "response_template": null,
                "response_mapping": [{"from": "", "to": ""}]
            },
            "l.entries_513": {
                "action": "fake.prompt",
                "target": "prompts/peer.prompt.md",
                "operation": "fetch",
                "max_calls": 3,
                "request_template": {"out": null},
                "request_mapping": [{"from": "", "to": "/out", "transform": "object.entries", "keys": ["a".repeat(513)]}],
                "response_template": null,
                "response_mapping": [{"from": "", "to": ""}]
            },
            "m.decode_bad_schema": {
                "action": "fake.prompt",
                "target": "prompts/peer.prompt.md",
                "operation": "fetch",
                "max_calls": 3,
                "request_template": {"out": null},
                "request_mapping": [{
                    "from": "/raw",
                    "to": "/out",
                    "transform": "json.decode",
                    "decoded_schema": {},
                    "select": ""
                }],
                "response_template": null,
                "response_mapping": [{"from": "", "to": ""}]
            },
            "n.decode_bad_select": {
                "action": "fake.prompt",
                "target": "prompts/peer.prompt.md",
                "operation": "fetch",
                "max_calls": 3,
                "request_template": {"out": null},
                "request_mapping": [{
                    "from": "/raw",
                    "to": "/out",
                    "transform": "json.decode",
                    "decoded_schema": {"type": "object", "properties": {"id": {"type": "string"}}},
                    "select": "/missing"
                }],
                "response_template": null,
                "response_mapping": [{"from": "", "to": ""}]
            },
            "o.huge_template": {
                "action": "fake.prompt",
                "target": "prompts/peer.prompt.md",
                "operation": "fetch",
                "max_calls": 3,
                "request_template": {"out": null, "blob": huge_pad},
                "request_mapping": [{"from": "", "to": "/out"}],
                "response_template": null,
                "response_mapping": [{"from": "", "to": ""}]
            }
        },
        "steps": [{
            "id": "s1",
            "op": "run",
            "input": {},
            "checks": {"1": [["result", "/ok", "=", true]]}
        }]
    });
    write(
        root,
        "tests/app.json",
        &serde_json::to_string_pretty(&scenario).unwrap(),
    );

    let (code, doc) = lint_json(root);
    assert_ne!(code, 0, "expected offline lint failures: {doc}");
    let findings = doc["findings"].as_array().unwrap();
    let messages: Vec<&str> = findings
        .iter()
        .filter(|f| f["code"] == "invalid-simulation-binding")
        .filter_map(|f| f["message"].as_str())
        .collect();
    for needle in [
        "a.zero_op_prompt",
        "b.non_prompt_target",
        "c.dot_slash_target",
        "d.sql_empty_file",
        "e.sql_garbage_file",
        "f.sql_undeclared",
        "g.sql_multi_stmt",
        "h.sql_truncated",
        "i.sql_bad_snap",
        "j.entries_dup",
        "k.entries_129",
        "l.entries_513",
        "m.decode_bad_schema",
        "n.decode_bad_select",
        "o.huge_template",
    ] {
        assert!(
            messages.iter().any(|m| m.contains(needle)),
            "missing offline refusal for {needle} in {messages:?}"
        );
    }
    assert!(
        messages
            .iter()
            .any(|m| m.contains("f.sql_undeclared") && m.contains("## Dependencies")),
        "expected ## Dependencies refusal for f.sql_undeclared: {messages:?}"
    );
}

#[test]
fn offline_lint_accepts_valid_sql_schema_path_in_transitive_prompt_dependencies() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    write(
        root,
        "prompts/app.prompt.md",
        "# App\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Operations\n\n- `run`: runs.\n\n## Dependencies\n\n- [Store](./store.prompt.md)\n\n</details>\n",
    );
    write(
        root,
        "prompts/store.prompt.md",
        "# Store\n\n## Operations\n\n- `list`: lists items.\n\n## Dependencies\n\n- [Schema](../db/schema.sql)\n",
    );
    write(
        root,
        "db/schema.sql",
        "CREATE TABLE IF NOT EXISTS items (id TEXT PRIMARY KEY, name TEXT NOT NULL);\nCREATE INDEX idx_items_name ON items (name);\n",
    );
    write(
        root,
        "user_stories/app.md",
        "# App\n\n## Acceptance criteria\n\n1. Lists items cleanly.\n",
    );
    let scenario = json!({
        "entry_path": "prompts/app.prompt.md",
        "initial_world": {
            "db": {
                "schema_paths": ["db/schema.sql"],
                "rows": {"items": [{"id": "1", "name": "Alpha"}]}
            }
        },
        "simulation": {
            "db.query": "sql.rows(/db)",
            "store.list": {
                "action": "fake.prompt",
                "target": "prompts/store.prompt.md",
                "operation": "list",
                "max_calls": 4,
                "request_template": {"name": null},
                "request_mapping": [{
                    "from": "/raw",
                    "to": "/name",
                    "transform": "json.decode",
                    "decoded_schema": {"type": "object", "properties": {"name": {"type": "string"}}},
                    "select": "/name"
                }],
                "response_template": {"entries": null},
                "response_mapping": [{
                    "from": "/map",
                    "to": "/entries",
                    "transform": "object.entries",
                    "keys": ["a", "b"]
                }]
            }
        },
        "steps": [{
            "id": "s1",
            "op": "run",
            "input": {},
            "checks": {"1": [["result", "/ok", "=", true]]}
        }]
    });
    write(
        root,
        "tests/app.json",
        &serde_json::to_string_pretty(&scenario).unwrap(),
    );

    let (code, doc) = lint_json(root);
    assert_eq!(
        code, 0,
        "valid transitive ## Dependencies SQL + json.decode + object.entries should pass: {doc}"
    );
    assert_eq!(doc["problems"], json!([]), "{doc}");
}

#[test]
fn offline_lint_accepts_legacy_v1_and_rejects_broken_references() {
    use pdd_core::scenario::criterion_content_id;

    let story_path = "user_stories/orders.md";
    let ac1_text = "Placing an order returns status \"Ordered\".";
    let ac2_text = "Marking an order ready returns status \"Ready\".";
    let story_md = format!(
        "# Orders\n\nAs a barista, I want orders tracked, so that the kitchen cooks them.\n\n## Acceptance criteria\n\n1. {ac1_text}\n2. {ac2_text}\n"
    );
    let prompt_md = "# Orders\n\n## Operations\n\n- `place`: places an order.\n- `ready`: marks an order ready.\n";
    let ac1_bound = criterion_content_id(ac1_text, story_path);
    let ac2_bound = criterion_content_id(ac2_text, story_path);

    // (a) Full compiled v1 scenario with legacy "AC1"/"AC2" gets one migration warning.
    let legacy_dir = tempdir().unwrap();
    write(legacy_dir.path(), "prompts/orders.prompt.md", prompt_md);
    write(legacy_dir.path(), story_path, &story_md);
    let legacy_v1 = json!({
        "schema_version": "prompt-runtime.program-scenario.v1",
        "story_path": story_path,
        "criteria": [
            {"id": "AC1", "text": ac1_text},
            {"id": "AC2", "text": ac2_text}
        ],
        "initial_world": {},
        "steps": [
            {
                "step_id": "place",
                "entry_path": "prompts/orders.prompt.md",
                "operation": "place",
                "input": {},
                "checks": [{"criterion_id": "AC1", "target": "result", "path": "/status", "op": "equals", "value": "Ordered"}]
            },
            {
                "step_id": "ready",
                "entry_path": "prompts/orders.prompt.md",
                "operation": "ready",
                "input": {},
                "checks": [{"criterion_id": "AC2", "target": "result", "path": "/status", "op": "equals", "value": "Ready"}]
            }
        ]
    });
    write(
        legacy_dir.path(),
        "tests/orders.json",
        &serde_json::to_string_pretty(&legacy_v1).unwrap(),
    );
    let (legacy_code, legacy_doc) = lint_json(legacy_dir.path());
    assert_eq!(legacy_code, 0, "{legacy_doc}");
    assert_eq!(
        legacy_doc["warnings"],
        json!(["Warning: Switch Story criteria and tests to named criteria"])
    );
    write(
        legacy_dir.path(),
        "pdd.json",
        r#"{"lint":{"disable":["legacy-criteria"]}}"#,
    );
    let (code, suppressed) = lint_json(legacy_dir.path());
    assert_eq!(code, 0, "{suppressed}");
    assert_eq!(suppressed["warnings"], json!([]));
    std::fs::remove_file(legacy_dir.path().join("pdd.json")).unwrap();
    let mut refused_v1 = legacy_v1.clone();
    refused_v1["steps"][0]["checks"][0]["criterion_id"] = json!("missing");
    write(
        legacy_dir.path(),
        "tests/orders.bad.json",
        &serde_json::to_string_pretty(&refused_v1).unwrap(),
    );
    let (mixed_code, mixed_doc) = lint_json(legacy_dir.path());
    assert_eq!(mixed_code, 1, "{mixed_doc}");
    let warnings: Vec<_> = mixed_doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|finding| finding["code"] == "legacy-criteria")
        .map(|finding| &finding["path"])
        .collect();
    assert_eq!(warnings, vec![&json!("tests/orders.json")], "{mixed_doc}");

    // (a2) Full compiled v1 scenario with bound criteria but unbound step check ("1" / "AC1" / `criterion`) fails with `story-criterion-mismatch`.
    let bad_step_dir = tempdir().unwrap();
    write(bad_step_dir.path(), "prompts/orders.prompt.md", prompt_md);
    write(bad_step_dir.path(), story_path, &story_md);
    let bad_step_v1 = json!({
        "schema_version": "prompt-runtime.program-scenario.v1",
        "story_path": story_path,
        "criteria": [
            {"id": ac1_bound, "text": ac1_text},
            {"id": ac2_bound, "text": ac2_text}
        ],
        "initial_world": {},
        "steps": [
            {
                "step_id": "place",
                "entry_path": "prompts/orders.prompt.md",
                "operation": "place",
                "input": {},
                "checks": [{"criterion_id": "1", "target": "result", "path": "/status", "op": "equals", "value": "Ordered"}]
            },
            {
                "step_id": "ready",
                "entry_path": "prompts/orders.prompt.md",
                "operation": "ready",
                "input": {},
                "checks": [{"criterion": "AC2", "target": "result", "path": "/status", "op": "equals", "value": "Ready"}]
            }
        ]
    });
    write(
        bad_step_dir.path(),
        "tests/orders.json",
        &serde_json::to_string_pretty(&bad_step_v1).unwrap(),
    );
    let (bad_step_code, bad_step_doc) = lint_json(bad_step_dir.path());
    assert_eq!(
        bad_step_code, 1,
        "expected exit 1 on unbound step check criterion ID: {bad_step_doc}"
    );
    assert!(
        bad_step_doc["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["severity"] == "error"),
        "expected an error on invalid check reference: {bad_step_doc}"
    );

    // (a3) Full compiled v1 scenario with stale `ac-sha256-*` hash fails with `story-criterion-mismatch`.
    let stale_dir = tempdir().unwrap();
    write(stale_dir.path(), "prompts/orders.prompt.md", prompt_md);
    write(stale_dir.path(), story_path, &story_md);
    let stale_id = "ac-sha256-000000000000000000000000000000000000000000000000";
    let stale_v1 = json!({
        "schema_version": "prompt-runtime.program-scenario.v1",
        "story_path": story_path,
        "criteria": [
            {"id": stale_id, "text": ac1_text},
            {"id": ac2_bound, "text": ac2_text}
        ],
        "initial_world": {},
        "steps": [
            {
                "step_id": "place",
                "entry_path": "prompts/orders.prompt.md",
                "operation": "place",
                "input": {},
                "checks": [{"criterion_id": stale_id, "target": "result", "path": "/status", "op": "equals", "value": "Ordered"}]
            },
            {
                "step_id": "ready",
                "entry_path": "prompts/orders.prompt.md",
                "operation": "ready",
                "input": {},
                "checks": [{"criterion_id": ac2_bound, "target": "result", "path": "/status", "op": "equals", "value": "Ready"}]
            }
        ]
    });
    write(
        stale_dir.path(),
        "tests/orders.json",
        &serde_json::to_string_pretty(&stale_v1).unwrap(),
    );
    let (stale_code, stale_doc) = lint_json(stale_dir.path());
    assert_eq!(
        stale_code, 1,
        "expected exit 1 on stale ac-sha256-*: {stale_doc}"
    );
    assert!(
        stale_doc["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "story-criterion-mismatch" && f["severity"] == "error"),
        "expected story-criterion-mismatch on stale ac-sha256-*: {stale_doc}"
    );

    // (b) Full compiled v1 scenario with exact matching `ac-sha256-*` content IDs passes with 0 errors.
    let bound_dir = tempdir().unwrap();
    write(bound_dir.path(), "prompts/orders.prompt.md", prompt_md);
    write(bound_dir.path(), story_path, &story_md);
    let bound_v1 = json!({
        "schema_version": "prompt-runtime.program-scenario.v1",
        "story_path": story_path,
        "criteria": [
            {"id": ac1_bound, "text": ac1_text},
            {"id": ac2_bound, "text": ac2_text}
        ],
        "initial_world": {},
        "steps": [
            {
                "step_id": "place",
                "entry_path": "prompts/orders.prompt.md",
                "operation": "place",
                "input": {},
                "checks": [{"criterion_id": ac1_bound, "target": "result", "path": "/status", "op": "equals", "value": "Ordered"}]
            },
            {
                "step_id": "ready",
                "entry_path": "prompts/orders.prompt.md",
                "operation": "ready",
                "input": {},
                "checks": [{"criterion_id": ac2_bound, "target": "result", "path": "/status", "op": "equals", "value": "Ready"}]
            }
        ]
    });
    write(
        bound_dir.path(),
        "tests/orders.json",
        &serde_json::to_string_pretty(&bound_v1).unwrap(),
    );
    let (bound_code, bound_doc) = lint_json(bound_dir.path());
    assert_eq!(
        bound_code, 0,
        "exact ac-sha256-* v1 scenario must pass: {bound_doc}"
    );
    assert_eq!(bound_doc["problems"], json!([]), "{bound_doc}");

    // (c) Compact Short-JSON scenario with `"checks": {"1": [...]}` and `["AC2", ...]` passes with 0 errors.
    let compact_dir = tempdir().unwrap();
    write(compact_dir.path(), "prompts/orders.prompt.md", prompt_md);
    write(compact_dir.path(), story_path, &story_md);
    let compact_short = json!({
        "entry_path": "prompts/orders.prompt.md",
        "steps": [
            {
                "id": "place",
                "op": "place",
                "input": {},
                "checks": {"1": [["result", "/status", "=", "Ordered"]]}
            },
            {
                "id": "ready",
                "op": "ready",
                "input": {},
                "checks": [["AC2", "result", "/status", "=", "Ready"]]
            }
        ]
    });
    write(
        compact_dir.path(),
        "tests/orders.json",
        &serde_json::to_string_pretty(&compact_short).unwrap(),
    );
    let (compact_code, compact_doc) = lint_json(compact_dir.path());
    assert_eq!(
        compact_code, 0,
        "compact Short-JSON scenario must remain 100% valid: {compact_doc}"
    );
    assert_eq!(compact_doc["problems"], json!([]), "{compact_doc}");
}

fn git_run(root: &Path, args: &[&str]) {
    let out = std::process::Command::new("git")
        .args(args)
        .current_dir(root)
        .env("GIT_AUTHOR_NAME", "Test")
        .env("GIT_AUTHOR_EMAIL", "test@example.com")
        .env("GIT_COMMITTER_NAME", "Test")
        .env("GIT_COMMITTER_EMAIL", "test@example.com")
        .output()
        .expect("git");
    assert!(
        out.status.success(),
        "git {args:?}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

fn lint_diff_json(root: &Path, base: &str) -> (i32, Value) {
    let mut req = LocalLintRequest::new(root, &[]);
    req.json = true;
    req.diff = Some(Some(base));
    let mut stdout = String::new();
    let mut stderr = String::new();
    let exit_code = run_local_lint_buffered(&req, &mut stdout, &mut stderr);
    let doc: Value = serde_json::from_str(&stdout)
        .unwrap_or_else(|e| panic!("invalid lint json: {e}\nstdout={stdout}\nstderr={stderr}"));
    (exit_code, doc)
}

#[test]
fn diff_lint_warns_untouched_legacy_unbound_scenario_and_errors_when_edited() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    git_run(root, &["init", "-q", "-b", "main"]);

    let story_path = "user_stories/orders.md";
    let ac1_text = "Placing an order returns status \"Ordered\".";
    let ac2_text = "Marking an order ready returns status \"Ready\".";
    write(
        root,
        "prompts/orders.prompt.md",
        "# Orders\n\n## Operations\n\n- `place`: places an order.\n- `ready`: marks an order ready.\n",
    );
    write(
        root,
        story_path,
        &format!(
            "# Orders\n\nAs a barista, I want orders tracked, so that the kitchen cooks them.\n\n## Acceptance criteria\n\n1. {ac1_text}\n2. {ac2_text}\n"
        ),
    );
    let legacy_v1 = json!({
        "schema_version": "prompt-runtime.program-scenario.v1",
        "story_path": story_path,
        "criteria": [
            {"id": "AC1", "text": ac1_text},
            {"id": "AC2", "text": ac2_text}
        ],
        "initial_world": {},
        "steps": [
            {
                "step_id": "place",
                "entry_path": "prompts/orders.prompt.md",
                "operation": "place",
                "input": {},
                "checks": [{"criterion_id": "AC1", "target": "result", "path": "/status", "op": "equals", "value": "Ordered"}]
            },
            {
                "step_id": "ready",
                "entry_path": "prompts/orders.prompt.md",
                "operation": "ready",
                "input": {},
                "checks": [{"criterion_id": "AC2", "target": "result", "path": "/status", "op": "equals", "value": "Ready"}]
            }
        ]
    });
    let legacy_text = serde_json::to_string_pretty(&legacy_v1).unwrap();
    write(root, "tests/orders.json", &legacy_text);
    git_run(root, &["add", "-A"]);
    git_run(root, &["commit", "-q", "-m", "base"]);

    write(
        root,
        "prompts/orders.prompt.md",
        "# Orders\n\nTracks active shop orders.\n\n## Operations\n\n- `place`: places an order.\n- `ready`: marks an order ready.\n",
    );
    let (diff_rc, diff_doc) = lint_diff_json(root, "main");
    assert_eq!(diff_rc, 0, "{diff_doc}");
    assert_eq!(diff_doc["problems"], json!([]), "{diff_doc}");
    assert_eq!(
        diff_doc["warnings"],
        json!(["Warning: Switch Story criteria and tests to named criteria"])
    );
    let (full_rc, full_doc) = lint_json(root);
    assert_eq!(full_rc, 0, "{full_doc}");
    assert_eq!(full_doc["warnings"], diff_doc["warnings"]);
    write(root, "tests/orders.json", &format!("{legacy_text}\n"));
    let (edited_rc, edited_doc) = lint_diff_json(root, "main");
    assert_eq!(edited_rc, 0, "{edited_doc}");
    assert_eq!(edited_doc["warnings"], diff_doc["warnings"]);
}

#[test]
fn offline_lint_validates_file_seed_paths_and_rejects_v1_top_level_entry_path() {
    use pdd_core::scenario::criterion_content_id;

    let story_path = "user_stories/orders.md";
    let ac1_text = "Placing an order returns status \"Ordered\".";
    let story_md = format!("# Orders\n\n## Acceptance criteria\n\n1. {ac1_text}\n");
    let prompt_md = "# Orders\n\n## Operations\n\n- `place`: places an order.\n";
    let ac1_bound = criterion_content_id(ac1_text, story_path);

    // 1. Missing initial_world.$seed, nested seed, and escaping path emit `seed-file-missing` error.
    let missing_seed_dir = tempdir().unwrap();
    write(
        missing_seed_dir.path(),
        "prompts/orders.prompt.md",
        prompt_md,
    );
    write(missing_seed_dir.path(), story_path, &story_md);
    write(
        missing_seed_dir.path(),
        "tests/orders.json",
        &serde_json::to_string_pretty(&json!({
            "entry_path": "prompts/orders.prompt.md",
            "initial_world": {"$seed": "contracts/missing.json"},
            "steps": [{
                "id": "place",
                "op": "place",
                "input": {
                    "nested": {"$seed": "../contracts/also-missing.json"},
                    "escape": {"$seed": "../../outside.json"}
                },
                "checks": {"1": [["result", "/status", "=", "Ordered"]]}
            }]
        }))
        .unwrap(),
    );
    let (missing_rc, missing_doc) = lint_json(missing_seed_dir.path());
    assert_eq!(missing_rc, 1, "missing $seed must fail lint: {missing_doc}");
    let missing_findings: Vec<&str> = missing_doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "seed-file-missing" && f["severity"] == "error")
        .filter_map(|f| f["message"].as_str())
        .collect();
    for needle in [
        "contracts/missing.json",
        "../contracts/also-missing.json",
        "../../outside.json",
    ] {
        assert!(
            missing_findings.iter().any(|m| m.contains(needle)),
            "expected seed-file-missing for {needle}: {missing_doc}"
        );
    }

    // 2. Existing repo-root and scenario-relative $seed files pass cleanly.
    let ok_seed_dir = tempdir().unwrap();
    write(ok_seed_dir.path(), "prompts/orders.prompt.md", prompt_md);
    write(ok_seed_dir.path(), story_path, &story_md);
    write(
        ok_seed_dir.path(),
        "contracts/seed-world.json",
        r#"{"orders": []}"#,
    );
    write(
        ok_seed_dir.path(),
        "tests/orders.json",
        &serde_json::to_string_pretty(&json!({
            "entry_path": "prompts/orders.prompt.md",
            "initial_world": {"$seed": "contracts/seed-world.json"},
            "steps": [{
                "id": "place",
                "op": "place",
                "input": {"rel": {"$seed": "../contracts/seed-world.json"}},
                "checks": {"1": [["result", "/status", "=", "Ordered"]]}
            }]
        }))
        .unwrap(),
    );
    let (ok_seed_rc, ok_seed_doc) = lint_json(ok_seed_dir.path());
    assert_eq!(ok_seed_rc, 0, "valid $seed files must pass: {ok_seed_doc}");
    assert_eq!(ok_seed_doc["problems"], json!([]), "{ok_seed_doc}");

    // 3. Bound full-v1 scenario with accidental compact-only top-level `entry_path` fails with `invalid-document`.
    let v1_entry_dir = tempdir().unwrap();
    write(v1_entry_dir.path(), "prompts/orders.prompt.md", prompt_md);
    write(v1_entry_dir.path(), story_path, &story_md);
    write(
        v1_entry_dir.path(),
        "tests/orders.json",
        &serde_json::to_string_pretty(&json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": story_path,
            "entry_path": "prompts/orders.prompt.md",
            "criteria": [{"id": ac1_bound, "text": ac1_text}],
            "initial_world": {},
            "steps": [{
                "step_id": "place",
                "entry_path": "prompts/orders.prompt.md",
                "operation": "place",
                "input": {},
                "checks": [{"criterion_id": ac1_bound, "target": "result", "path": "/status", "op": "equals", "value": "Ordered"}]
            }]
        }))
        .unwrap(),
    );
    let (v1_rc, v1_doc) = lint_json(v1_entry_dir.path());
    assert_eq!(
        v1_rc, 1,
        "full-v1 scenario with top-level entry_path must fail: {v1_doc}"
    );
    assert!(
        v1_doc["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "invalid-document" && f["severity"] == "error"),
        "expected invalid-document error on full-v1 top-level entry_path: {v1_doc}"
    );

    // 4. Compact Short JSON with top-level `entry_path` passes cleanly.
    let short_dir = tempdir().unwrap();
    write(short_dir.path(), "prompts/orders.prompt.md", prompt_md);
    write(short_dir.path(), story_path, &story_md);
    write(
        short_dir.path(),
        "tests/orders.json",
        &serde_json::to_string_pretty(&json!({
            "schema_version": "pdd.scenario.short.v1",
            "entry_path": "prompts/orders.prompt.md",
            "steps": [{
                "id": "place",
                "op": "place",
                "input": {},
                "checks": {"1": [["result", "/status", "=", "Ordered"]]}
            }]
        }))
        .unwrap(),
    );
    let (short_rc, short_doc) = lint_json(short_dir.path());
    assert_eq!(
        short_rc, 0,
        "compact Short JSON with top-level entry_path must pass: {short_doc}"
    );
    assert_eq!(short_doc["problems"], json!([]), "{short_doc}");
}

#[test]
fn indexed_fixture_lint_locates_single_and_partial_omissions() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    write(
        root,
        "prompts/worker.prompt.md",
        "# Worker\n\n## Operations\n\n- `run`: read clock.\n",
    );
    let story: Value =
        serde_json::from_str(include_str!("../../../test/runtime/indexed-fixture.json")).unwrap();
    for step in story["steps"].as_array().unwrap() {
        let Some(source) = step["input"]["storySource"].as_str() else {
            continue;
        };
        write(root, "user_stories/worker.md", source);
        write(root, "tests/worker.json", &step["input"]["doc"].to_string());
        let (code, report) = lint_json(root);
        let id = step["id"].as_str().unwrap();
        if matches!(id, "explicit-calls" | "repeatable") {
            assert_eq!(code, 0, "{report}");
            continue;
        }
        assert_ne!(code, 0, "{id} accepted missing call_index: {report}");
        let section = step["checks"][id][1][3].as_str().unwrap();
        assert!(
            report["findings"].as_array().unwrap().iter().any(|f| {
                let message = f["message"].as_str().unwrap_or_default();
                f["code"] == "invalid-simulation-binding"
                    && message.contains(section)
                    && message.contains("world_pointer")
            }),
            "{report}"
        );
    }
}

#[test]
fn mixed_simulation_binding_lint_accepts_indexed_and_guides_unindexed_conflicts() {
    let story: Value = serde_json::from_str(include_str!(
        "../../../test/runtime/mixed-simulation-binding.json"
    ))
    .unwrap();

    for step in story["steps"].as_array().unwrap() {
        let dir = tempdir().unwrap();
        let root = dir.path();
        let id = step["id"].as_str().unwrap();
        let doc = &step["input"]["doc"];
        let story_source = step["input"]["storySource"].as_str().unwrap_or(
            "# Shared store\n\n## Acceptance criteria\n\n1. Reads plan doc-1 and revokes tokens.\n",
        );
        let router_port = if id == "allow-separate-prefixes-unindexed" {
            "remote_docs.read_doc"
        } else {
            "remote_store.read_doc"
        };
        write(
            root,
            "prompts/router.prompt.md",
            &format!(
                "# Router\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `invoke_read` | `{{ doc_id: text }}` | `{{ status: text, body: text }}` | `{router_port}` |\n\n## External ports\n\n- `{router_port}`\n"
            ),
        );
        write(
            root,
            "prompts/gate.prompt.md",
            "# Gate\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `activate_brake` | `{ reason: text }` | `{ status: text, count: int }` | `remote_store.revoke_tokens` |\n\n## External ports\n\n- `remote_store.revoke_tokens`\n",
        );
        write(root, "user_stories/mixed-store.md", story_source);
        write(root, "tests/mixed-store.json", &doc.to_string());

        let (code, report) = lint_json(root);
        let findings = report["findings"].as_array().unwrap();
        match id {
            "mixed-indexed-and-port-write" | "allow-separate-prefixes-unindexed" => {
                assert_eq!(code, 0, "{id} should pass offline lint: {report}");
                assert!(findings.is_empty(), "{id} should have 0 findings: {report}");
            }
            "refuse-unindexed-fixture-with-port-write" | "canonical-v1-mixed-conflict" => {
                assert_ne!(code, 0, "{id} should fail offline lint: {report}");
                assert!(
                    findings.iter().any(|f| {
                        let msg = f["message"].as_str().unwrap_or_default();
                        f["code"] == "invalid-simulation-binding"
                            && msg.contains("simulation.remote_store.read_doc")
                            && msg.contains("remote_store.revoke_tokens")
                            && msg.contains("remote_store")
                            && msg.contains("world_pointer")
                            && msg.contains("call_index")
                    }),
                    "{id}: expected actionable indexed fixture.lookup guidance, got {report}"
                );
            }
            "refuse-disjoint-non-fixture-kinds" => {
                assert_ne!(code, 0, "{id} should fail offline lint: {report}");
                assert!(
                    findings.iter().any(|f| {
                        let msg = f["message"].as_str().unwrap_or_default();
                        f["code"] == "invalid-simulation-binding"
                            && msg.contains("simulation.remote_store.read_doc")
                            && msg.contains("remote_store.revoke_tokens")
                            && msg.contains("blob.read")
                            && msg.contains("port.write")
                            && msg.contains("remote_store")
                            && msg.contains("separate resource prefixes")
                            && !msg.contains("call_index")
                    }),
                    "{id}: expected non-fixture conflict without call_index advice, got {report}"
                );
            }
            other => panic!("unhandled story step {other}"),
        }
    }
}

use pdd_core::scenario::{
    compile_scenario, compile_scenario_text, needs_scenario_compile, validate_scenario_simulation,
    STATE_FIELDS, V1_SCENARIO_SCHEMA,
};
use serde_json::{json, Value};

fn assert_exact_state_fields(binding: &Value, expected_action: &str) {
    let obj = binding.as_object().expect("binding must be an object");
    let keys: Vec<&str> = obj.keys().map(String::as_str).collect();
    for field in STATE_FIELDS {
        assert!(
            obj.contains_key(*field),
            "missing STATE_FIELDS key {field:?} in {binding}"
        );
    }
    assert_eq!(
        keys.len(),
        STATE_FIELDS.len(),
        "expected exact 8 STATE_FIELDS keys, got {keys:?}"
    );
    assert_eq!(obj["action"], expected_action);
}

#[test]
fn task_manager_repro_auto_fills_omitted_null_state_fields_and_normalizes_port_write() {
    let raw = json!({
        "entry_path": "prompts/tasks.prompt.md",
        "initial_world": {"tasks": {}, "events": []},
        "simulation": {
            "store.get": {
                "action": "key-value.get",
                "world_pointer": "/tasks",
                "key_argument_pointer": "/id",
                "value_argument_pointer": null,
                "item_key_pointer": null,
                "result_template": {"value": null},
                "result_value_pointer": "/value"
            },
            "store.put": {
                "action": "key-value.put",
                "world_pointer": "/tasks",
                "key_argument_pointer": "/id",
                "value_argument_pointer": "/task",
                "result_template": {"ok": true}
            },
            "state.read": {
                "action": "world.read",
                "world_pointer": "/tasks",
                "result_template": {"value": null},
                "result_value_pointer": "/value"
            },
            "state.write": {
                "action": "world.write",
                "world_pointer": "/tasks",
                "result_template": {"ok": true}
            },
            "items.get": {
                "action": "collection.get",
                "world_pointer": "/items",
                "key_argument_pointer": "/id",
                "item_key_pointer": "/id",
                "result_template": {"value": null},
                "result_value_pointer": "/value"
            },
            "items.merge": {
                "action": "collection.merge",
                "world_pointer": "/items",
                "key_argument_pointer": "/id",
                "value_argument_pointer": "/patch",
                "item_key_pointer": "/id",
                "result_template": {"ok": true}
            },
            "audit.write": {
                "action": "port.write",
                "world_pointer": "/events",
                "key_argument_pointer": null,
                "value_argument_pointer": null,
                "item_key_pointer": null,
                "item_value_pointer": null,
                "result_template": {"logged": true},
                "result_value_pointer": null
            }
        },
        "steps": [
            {
                "id": "create",
                "op": "create_task",
                "input": {"id": "t1", "title": "Ship"},
                "checks": {"1": [["result", "/ok", "=", true]]}
            }
        ]
    });

    let compiled = compile_scenario(
        &raw,
        "tests/tasks.json",
        Some("user_stories/tasks.md"),
        Some("# Tasks\n\n## Acceptance criteria\n\n1. Creates a task.\n"),
    );
    assert!(compiled.refusal().is_none(), "{:?}", compiled.refusal());
    let doc = compiled.doc();

    assert_exact_state_fields(&doc["simulation"]["store.get"], "key-value.get");
    assert_eq!(
        doc["simulation"]["store.get"]["item_value_pointer"],
        json!(null)
    );
    assert_exact_state_fields(&doc["simulation"]["store.put"], "key-value.put");
    assert_eq!(
        doc["simulation"]["store.put"]["item_key_pointer"],
        json!(null)
    );
    assert_eq!(
        doc["simulation"]["store.put"]["item_value_pointer"],
        json!(null)
    );
    assert_eq!(
        doc["simulation"]["store.put"]["result_value_pointer"],
        json!(null)
    );
    assert_exact_state_fields(&doc["simulation"]["state.read"], "world.read");
    assert_exact_state_fields(&doc["simulation"]["state.write"], "world.write");
    assert_exact_state_fields(&doc["simulation"]["items.get"], "collection.get");
    assert_exact_state_fields(&doc["simulation"]["items.merge"], "collection.merge");

    // port.write strips unused null pointers cleanly.
    assert_eq!(
        doc["simulation"]["audit.write"],
        json!({
            "action": "port.write",
            "world_pointer": "/events",
            "result_template": {"logged": true}
        })
    );

    let sim_errors = validate_scenario_simulation(doc);
    assert!(
        sim_errors.is_empty(),
        "expected 0 simulation errors, got {sim_errors:?}"
    );

    // Canonical v1 scenarios omitting item_value_pointer also auto-fill while preserving AC1 IDs.
    let v1_raw = json!({
        "schema_version": V1_SCENARIO_SCHEMA,
        "story_path": "user_stories/tasks.md",
        "criteria": [{"id": "AC1", "text": "Creates a task."}],
        "initial_world": {},
        "simulation": {
            "store.get": {
                "action": "key-value.get",
                "world_pointer": "",
                "key_argument_pointer": "/key",
                "result_template": {"value": null},
                "result_value_pointer": "/value"
            }
        },
        "steps": [
            {
                "step_id": "s1",
                "entry_path": "prompts/tasks.prompt.md",
                "operation": "create_task",
                "input": {},
                "checks": [
                    {"criterion_id": "AC1", "target": "result", "path": "/ok", "op": "equals", "value": true}
                ]
            }
        ]
    });
    assert!(needs_scenario_compile(&v1_raw));
    let v1_compiled = compile_scenario(&v1_raw, "tests/tasks.json", None, None);
    assert!(
        v1_compiled.refusal().is_none(),
        "{:?}",
        v1_compiled.refusal()
    );
    assert!(v1_compiled.changed());
    assert_eq!(v1_compiled.doc()["criteria"][0]["id"], "AC1");
    assert_exact_state_fields(
        &v1_compiled.doc()["simulation"]["store.get"],
        "key-value.get",
    );
    assert!(validate_scenario_simulation(v1_compiled.doc()).is_empty());
}

#[test]
fn snake_repro_omitted_checks_compiles_to_empty_array_on_setup_steps() {
    let raw = json!({
        "entry_path": "prompts/snake.prompt.md",
        "steps": [
            {"id": "steer-up", "op": "steer", "input": {"dir": "up"}},
            {"id": "tick-1", "op": "tick", "input": {}},
            {
                "id": "tick-2",
                "op": "tick",
                "input": {},
                "checks": {"1": [["result", "/alive", "=", true]]}
            }
        ]
    });

    let compiled = compile_scenario(
        &raw,
        "tests/snake.json",
        Some("user_stories/snake.md"),
        Some("# Snake\n\n## Acceptance criteria\n\n1. Snake stays alive after steering.\n"),
    );
    assert!(compiled.refusal().is_none(), "{:?}", compiled.refusal());
    let doc = compiled.doc();
    assert_eq!(doc["steps"][0]["checks"], json!([]));
    assert_eq!(doc["steps"][1]["checks"], json!([]));
    assert_eq!(doc["steps"][2]["checks"].as_array().map(Vec::len), Some(1));

    // Explicit non-array/non-object checks still fail with invalid-check.
    let bad = json!({
        "entry_path": "prompts/snake.prompt.md",
        "steps": [{"id": "s1", "op": "tick", "input": {}, "checks": null}]
    });
    let bad_res = compile_scenario(&bad, "tests/snake.json", None, None);
    assert_eq!(bad_res.refusal().map(|r| r.code()), Some("invalid-check"));
}

#[test]
fn compact_one_line_simulation_shorthands_expand_to_exact_state_fields() {
    let raw = json!({
        "entry_path": "prompts/app.prompt.md",
        "simulation": {
            "root_kv.get": "kv.get(key=/key)",
            "scoped_kv.get": "kv.get(/tasks, key=/id)",
            "root_kv.put": "kv.put(key=/key, value=/value)",
            "scoped_kv.put": "kv.put(/tasks, key=/id, value=/item)",
            "board.read": "world.read(/board)",
            "board.write": "world.write(/board, value=/next)"
        },
        "steps": [
            {
                "id": "s1",
                "op": "run",
                "input": {},
                "checks": {"1": [["result", "/ok", "=", true]]}
            }
        ]
    })
    .to_string();

    let res = compile_scenario_text(
        &raw,
        "tests/app.json",
        Some("user_stories/app.md"),
        Some("# App\n\n## Acceptance criteria\n\n1. Runs cleanly.\n"),
    )
    .unwrap();
    assert!(res.refusal().is_none(), "{:?}", res.refusal());
    let sim = &res.doc()["simulation"];

    assert_eq!(
        sim["root_kv.get"],
        json!({
            "action": "key-value.get",
            "world_pointer": "",
            "key_argument_pointer": "/key",
            "value_argument_pointer": null,
            "item_key_pointer": null,
            "item_value_pointer": null,
            "result_template": {"value": null},
            "result_value_pointer": "/value"
        })
    );
    assert_eq!(
        sim["scoped_kv.get"],
        json!({
            "action": "key-value.get",
            "world_pointer": "/tasks",
            "key_argument_pointer": "/id",
            "value_argument_pointer": null,
            "item_key_pointer": null,
            "item_value_pointer": null,
            "result_template": {"value": null},
            "result_value_pointer": "/value"
        })
    );
    assert_eq!(
        sim["root_kv.put"],
        json!({
            "action": "key-value.put",
            "world_pointer": "",
            "key_argument_pointer": "/key",
            "value_argument_pointer": "/value",
            "item_key_pointer": null,
            "item_value_pointer": null,
            "result_template": {"value": null},
            "result_value_pointer": "/value"
        })
    );
    assert_eq!(
        sim["scoped_kv.put"],
        json!({
            "action": "key-value.put",
            "world_pointer": "/tasks",
            "key_argument_pointer": "/id",
            "value_argument_pointer": "/item",
            "item_key_pointer": null,
            "item_value_pointer": null,
            "result_template": {"value": null},
            "result_value_pointer": "/value"
        })
    );
    assert_eq!(
        sim["board.read"],
        json!({
            "action": "world.read",
            "world_pointer": "/board",
            "key_argument_pointer": null,
            "value_argument_pointer": null,
            "item_key_pointer": null,
            "item_value_pointer": null,
            "result_template": {"value": null},
            "result_value_pointer": "/value"
        })
    );
    assert_eq!(
        sim["board.write"],
        json!({
            "action": "world.write",
            "world_pointer": "/board",
            "key_argument_pointer": null,
            "value_argument_pointer": "/next",
            "item_key_pointer": null,
            "item_value_pointer": null,
            "result_template": {"value": null},
            "result_value_pointer": "/value"
        })
    );
    assert!(validate_scenario_simulation(res.doc()).is_empty());
}

#[test]
fn offline_simulation_validator_catches_bad_actions_keys_pointers_and_overrides() {
    let bad_doc = json!({
        "schema_version": V1_SCENARIO_SCHEMA,
        "simulation": {
            "a.unknown": {
                "action": "kv.magic",
                "world_pointer": ""
            },
            "b.extra_key": {
                "action": "key-value.get",
                "world_pointer": "",
                "key_argument_pointer": "/key",
                "value_argument_pointer": null,
                "item_key_pointer": null,
                "item_value_pointer": null,
                "result_template": {"value": null},
                "result_value_pointer": "/value",
                "unexpected_flag": true
            },
            "c.bad_ptr": {
                "action": "world.read",
                "world_pointer": "missing_leading_slash",
                "key_argument_pointer": null,
                "value_argument_pointer": null,
                "item_key_pointer": null,
                "item_value_pointer": null,
                "result_template": {"value": null},
                "result_value_pointer": "/value"
            },
            "d.broken_result_ptr": {
                "action": "key-value.get",
                "world_pointer": "",
                "key_argument_pointer": "/key",
                "value_argument_pointer": null,
                "item_key_pointer": null,
                "item_value_pointer": null,
                "result_template": {"ok": true},
                "result_value_pointer": "/value"
            }
        },
        "steps": [
            {
                "step_id": "s1",
                "entry_path": "prompts/app.prompt.md",
                "operation": "run",
                "input": {},
                "simulation_overrides": [
                    {
                        "operation": "net.fetch",
                        "criterion_id": "AC1",
                        "failure_quote": "fails when offline",
                        "reason": "simulate outage",
                        "binding": {
                            "action": "fixture.lookup",
                            "cases": [],
                            "result_template": {"status": "err"},
                            "result_value_pointer": "/missing"
                        }
                    }
                ],
                "checks": []
            }
        ]
    });

    let errs = validate_scenario_simulation(&bad_doc);
    let pairs: Vec<(&str, &str)> = errs.iter().map(|e| (e.section(), e.code())).collect();
    assert!(
        pairs.contains(&("simulation.a.unknown.action", "invalid-simulation-binding")),
        "missing unknown action error: {pairs:?}"
    );
    assert!(
        pairs.contains(&("simulation.b.extra_key", "invalid-simulation-binding")),
        "missing extra key error: {pairs:?}"
    );
    assert!(
        pairs.contains(&("simulation.c.bad_ptr.world_pointer", "invalid-pointer")),
        "missing invalid pointer error: {pairs:?}"
    );
    assert!(
        pairs.contains(&(
            "simulation.d.broken_result_ptr.result_value_pointer",
            "impossible-result-value-pointer"
        )),
        "missing broken result_value_pointer error: {pairs:?}"
    );
    assert!(
        pairs.contains(&(
            "steps[0].simulation_overrides[0].binding.result_value_pointer",
            "impossible-result-value-pointer"
        )),
        "missing override binding error: {pairs:?}"
    );
}

#[test]
fn all_10_binding_families_auto_fill_defaults_and_universal_shorthands() {
    let raw = json!({
        "entry_path": "prompts/app.prompt.md",
        "initial_world": {
            "items": [],
            "files": {},
            "db": {"schema": ["CREATE TABLE orders (id TEXT)"], "rows": {"orders": []}},
            "log": [],
            "counter": 0,
            "clock": {"now": "2026-06-01T12:00:00Z"}
        },
        "simulation": {
            "col.get": {"action": "collection.get", "world_pointer": "/items", "key_argument_pointer": "/id", "result_template": {"value": null}, "result_value_pointer": "/value"},
            "col.get_short": "collection.get(/items)",
            "col.opt_short": "collection.get-or-null(/items)",
            "col.merge_short": "collection.merge(/items)",
            "fs.read": {"action": "blob.read", "world_pointer": "/files"},
            "fs.write": {"action": "blob.write", "world_pointer": "/files"},
            "fs.stat_short": "blob.stat(/files)",
            "fs.read_short": "blob.read(/files)",
            "fs.write_short": "blob.write(/files)",
            "fix.indexed": {
                "action": "fixture.lookup",
                "world_pointer": "/counter",
                "cases": [
                    {"args": {}, "result": {"code": "A"}},
                    {"args": {}, "result": {"code": "B"}}
                ]
            },
            "db.dyn": {"action": "sql.execute", "world_pointer": "/db", "statement_argument_pointer": "/sql"},
            "db.empty": {"action": "sql.execute", "world_pointer": "/db", "statement": "DELETE FROM orders", "result_mode": "empty"},
            "db.rows_short": "sql.rows(/db)",
            "db.exec_short": "sql.exec(/db)",
            "time.now": {"action": "clock.now"},
            "time.short": "clock.now",
            "compute.score": {"action": "compute"},
            "audit.write": {"action": "port.write", "world_pointer": "/log"},
            "audit.short": "port.write(/log)",
            "svc.fake": {"action": "fake.prompt", "target": "prompts/svc.prompt.md", "operation": "run"},
            "api.http_short": "http.prompt(prompts/api.prompt.md#fetch)",
            "bus.port_short": "port.prompt(prompts/bus.prompt.md#emit)"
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

    let compiled = compile_scenario(
        &raw,
        "tests/all10.json",
        Some("user_stories/all10.md"),
        Some("# All 10\n\n## Acceptance criteria\n\n1. All 10 families compile.\n"),
    );
    assert!(compiled.refusal().is_none(), "{:?}", compiled.refusal());
    let doc = compiled.doc();
    let sim = &doc["simulation"];

    assert_eq!(sim["col.get"]["item_key_pointer"], "/id");
    assert_eq!(sim["col.get_short"]["action"], "collection.get");
    assert_eq!(sim["col.opt_short"]["action"], "collection.get-or-null");
    assert_eq!(sim["col.merge_short"]["action"], "collection.merge");

    assert_eq!(sim["fs.read"]["path_argument_pointer"], "/path");
    assert_eq!(sim["fs.read"]["content_argument_pointer"], json!(null));
    assert_eq!(sim["fs.write"]["content_argument_pointer"], "/content");
    assert_eq!(sim["fs.write"]["result_template"], json!({"ok": true}));
    assert_eq!(sim["fs.write"]["result_value_pointer"], json!(null));
    assert_eq!(sim["fs.stat_short"]["action"], "blob.stat");
    assert_eq!(sim["fs.read_short"]["action"], "blob.read");
    assert_eq!(sim["fs.write_short"]["action"], "blob.write");

    assert_eq!(sim["fix.indexed"]["result_template"], json!(null));
    assert_eq!(sim["fix.indexed"]["result_value_pointer"], "");
    assert_eq!(sim["fix.indexed"]["cases"][0]["call_index"], 1);
    assert_eq!(sim["fix.indexed"]["cases"][1]["call_index"], 2);

    assert_eq!(sim["db.dyn"]["parameters_argument_pointer"], json!(null));
    assert_eq!(sim["db.dyn"]["result_mode"], "native");
    assert_eq!(sim["db.empty"]["result_value_pointer"], json!(null));
    assert_eq!(sim["db.rows_short"]["result_mode"], "rows");
    assert_eq!(sim["db.exec_short"]["result_mode"], "empty");

    assert_eq!(sim["time.now"]["result_template"], json!({"now": null}));
    assert_eq!(sim["time.now"]["result_value_pointer"], "/now");
    assert_eq!(sim["time.short"]["result_value_pointer"], "/now");
    assert_eq!(
        sim["compute.score"]["result_template"],
        json!({"value": null})
    );
    assert_eq!(sim["compute.score"]["result_value_pointer"], "/value");

    assert_eq!(sim["audit.write"]["result_template"], json!({"ok": true}));
    assert_eq!(sim["audit.short"]["world_pointer"], "/log");

    assert_eq!(sim["svc.fake"]["max_calls"], 10);
    assert_eq!(
        sim["svc.fake"]["request_mapping"],
        json!([{"from": "", "to": ""}])
    );
    assert_eq!(sim["api.http_short"]["action"], "http.prompt");
    assert_eq!(sim["api.http_short"]["target"], "prompts/api.prompt.md");
    assert_eq!(sim["api.http_short"]["operation"], "fetch");
    assert_eq!(sim["bus.port_short"]["action"], "port.prompt");

    let errs = validate_scenario_simulation(doc);
    assert!(
        errs.is_empty(),
        "expected 0 errors across all 10 families, got {errs:?}"
    );
}

#[test]
fn check_tuples_support_html_count_json_path_and_two_way_integer_relation_parity() {
    let raw = json!({
        "entry_path": "prompts/web.prompt.md",
        "steps": [
            {
                "id": "render",
                "op": "render",
                "input": {},
                "checks": {
                    "1": [
                        ["html_count", ".card", "=", 3],
                        ["html_count", "ul > li", ">=", 1, "/body_html"],
                        ["result", "/body#json:/id", "=", "ord-1"]
                    ]
                }
            }
        ]
    });
    let compiled = compile_scenario(
        &raw,
        "tests/web.json",
        Some("user_stories/web.md"),
        Some("# Web\n\n## Acceptance criteria\n\n1. Renders cards and JSON body.\n"),
    );
    assert!(compiled.refusal().is_none(), "{:?}", compiled.refusal());
    let checks = compiled.doc()["steps"][0]["checks"].as_array().unwrap();
    assert_eq!(checks[0]["op"], "count");
    assert_eq!(checks[0]["value"], 3);
    assert_eq!(
        checks[0]["html"],
        json!({"selector": ".card", "kind": "element"})
    );
    assert_eq!(checks[1]["op"], "at_least");
    assert_eq!(checks[1]["measure"], "value");
    assert_eq!(checks[1]["path"], "/body_html");
    assert_eq!(checks[2]["path"], "/body");
    assert_eq!(checks[2]["json_path"], "/id");
    assert_eq!(checks[2]["value"], "ord-1");

    // 2-way integer_relation fix: root "" is allowed, ref_json_path is rejected.
    let ok_root = json!({
        "entry_path": "prompts/math.prompt.md",
        "steps": [{
            "id": "s1",
            "op": "calc",
            "input": {},
            "checks": [{
                "criterion_id": "1",
                "target": "result",
                "path": "/total",
                "op": "integer_relation",
                "value": {
                    "compare": "eq",
                    "left": {"field": ""},
                    "right": {"ref_target": "input", "ref_path": ""}
                }
            }]
        }]
    });
    let ok_res = compile_scenario(
        &ok_root,
        "tests/math.json",
        Some("user_stories/math.md"),
        Some("# Math\n\n## Acceptance criteria\n\n1. Matches root.\n"),
    );
    assert!(ok_res.refusal().is_none(), "{:?}", ok_res.refusal());

    let bad_ref_jp = json!({
        "entry_path": "prompts/math.prompt.md",
        "steps": [{
            "id": "s1",
            "op": "calc",
            "input": {},
            "checks": [{
                "criterion_id": "1",
                "target": "result",
                "path": "/total",
                "op": "integer_relation",
                "value": {
                    "compare": "eq",
                    "left": {"field": "/total"},
                    "right": {"ref_target": "input", "ref_path": "/body", "ref_json_path": "/n"}
                }
            }]
        }]
    });
    let bad_res = compile_scenario(&bad_ref_jp, "tests/math.json", None, None);
    assert_eq!(
        bad_res.refusal().map(|r| r.code()),
        Some("invalid-predicate")
    );
}

use pdd_core::scenario::simulation::validate_scenario_simulation_with_context;
use pdd_core::scenario::{
    compile_scenario, compile_scenario_text, needs_scenario_compile, validate_scenario_simulation,
    validate_scenario_simulation_with_files, STATE_FIELDS, V1_SCENARIO_SCHEMA,
};
use serde_json::{json, Value};
use std::collections::BTreeSet;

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
                    {"call_index": 1, "args": {}, "result": {"code": "A"}},
                    {"call_index": 2, "args": {}, "result": {"code": "B"}}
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
    assert_eq!(bad_res.refusal().map(|r| r.code()), Some("invalid-check"));
}

fn valid_sqlite3_b64() -> String {
    // 102 bytes (divisible by 3 -> clean unpadded base64) starting with the 16-byte SQLite 3 header.
    let mut raw = Vec::with_capacity(102);
    raw.extend_from_slice(b"SQLite format 3\0");
    raw.resize(102, 0u8);
    const TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity((raw.len() / 3) * 4);
    let (chunks, _) = raw.as_chunks::<3>();
    for chunk in chunks {
        let n = ((chunk[0] as u32) << 16) | ((chunk[1] as u32) << 8) | (chunk[2] as u32);
        out.push(TABLE[((n >> 18) & 0x3f) as usize] as char);
        out.push(TABLE[((n >> 12) & 0x3f) as usize] as char);
        out.push(TABLE[((n >> 6) & 0x3f) as usize] as char);
        out.push(TABLE[(n & 0x3f) as usize] as char);
    }
    out
}

fn base_adapter(
    target: &str,
    operation: &str,
    request_template: Value,
    request_mapping: Value,
    response_template: Value,
    response_mapping: Value,
) -> Value {
    json!({
        "action": "fake.prompt",
        "target": target,
        "operation": operation,
        "max_calls": 5,
        "request_template": request_template,
        "request_mapping": request_mapping,
        "response_template": response_template,
        "response_mapping": response_mapping
    })
}

fn single_sim_doc(world: Value, op: &str, binding: Value) -> Value {
    json!({
        "schema_version": V1_SCENARIO_SCHEMA,
        "initial_world": world,
        "simulation": { op: binding },
        "steps": [{
            "step_id": "s1",
            "entry_path": "prompts/app.prompt.md",
            "operation": "run",
            "input": {},
            "checks": []
        }]
    })
}

#[test]
fn adapter_target_and_zero_op_prompt_validation_rejects_false_greens() {
    // 1. Non-.prompt.md target and leading "./" target fail even without file resolution.
    let bad_ext = single_sim_doc(
        json!({}),
        "svc.call",
        base_adapter(
            "README.md",
            "fetch",
            json!(null),
            json!([{"from": "", "to": ""}]),
            json!(null),
            json!([{"from": "", "to": ""}]),
        ),
    );
    let errs = validate_scenario_simulation(&bad_ext);
    assert!(
        errs.iter()
            .any(|e| e.section() == "simulation.svc.call.target"
                && e.code() == "invalid-simulation-binding"),
        "expected non-.prompt.md refusal: {errs:?}"
    );

    let dot_slash = single_sim_doc(
        json!({}),
        "svc.call",
        base_adapter(
            "./prompts/peer.prompt.md",
            "fetch",
            json!(null),
            json!([{"from": "", "to": ""}]),
            json!(null),
            json!([{"from": "", "to": ""}]),
        ),
    );
    let errs = validate_scenario_simulation(&dot_slash);
    assert!(
        errs.iter()
            .any(|e| e.section() == "simulation.svc.call.target"
                && e.code() == "invalid-simulation-binding"),
        "expected ./ target refusal: {errs:?}"
    );

    // 2. 0-op prompt MUST fail (must not bypass when declared_ops is empty).
    let zero_op_doc = single_sim_doc(
        json!({}),
        "svc.call",
        base_adapter(
            "prompts/empty.prompt.md",
            "bogus_op",
            json!(null),
            json!([{"from": "", "to": ""}]),
            json!(null),
            json!([{"from": "", "to": ""}]),
        ),
    );
    let errs = validate_scenario_simulation_with_files(
        &zero_op_doc,
        |p| (p == "prompts/empty.prompt.md").then(|| "# Empty\n\nJust notes.\n".to_string()),
        |_src| BTreeSet::new(),
    );
    assert!(
        errs.iter().any(|e| {
            e.section() == "simulation.svc.call.operation"
                && e.code() == "invalid-simulation-binding"
                && e.message().contains("declares no operations")
        }),
        "expected 0-op prompt refusal: {errs:?}"
    );

    // 3. Valid target + declared operation passes cleanly.
    let good_doc = single_sim_doc(
        json!({}),
        "svc.call",
        base_adapter(
            "prompts/peer.prompt.md",
            "fetch",
            json!(null),
            json!([{"from": "", "to": ""}]),
            json!(null),
            json!([{"from": "", "to": ""}]),
        ),
    );
    let errs = validate_scenario_simulation_with_files(
        &good_doc,
        |p| (p == "prompts/peer.prompt.md").then(|| "# Peer\n".to_string()),
        |_src| BTreeSet::from(["fetch".to_string()]),
    );
    assert!(errs.is_empty(), "expected valid adapter to pass: {errs:?}");
}

#[test]
fn sql_ddl_seed_files_dependencies_and_snapshots_enforce_strict_validation() {
    let sql_binding = json!({
        "action": "sql.execute",
        "world_pointer": "/db",
        "statement_argument_pointer": "/sql",
        "parameters_argument_pointer": null,
        "result_mode": "rows",
        "result_template": {"rows": null},
        "result_value_pointer": "/rows"
    });

    // 1. Multi-statement injection and truncated DDL rejected in inline schema.
    for bad_ddl in [
        "CREATE TABLE items (id TEXT); DROP TABLE items",
        "CREATE TABLE a (id TEXT); CREATE TABLE b (id TEXT)",
        "CREATE TABLE",
        "CREATE TABLE items",
        "CREATE TABLE items ()",
        "CREATE INDEX",
        "CREATE INDEX idx",
        "CREATE INDEX idx ON items",
        "CREATE INDEX idx ON items ()",
        "CREATE UNIQUE INDEX idx ON items",
        "CREATE TABLE items AS SELECT 1",
        "DROP TABLE items",
        "INSERT INTO items VALUES ('a')",
    ] {
        let doc = single_sim_doc(
            json!({"db": {"schema": [bad_ddl], "rows": {"items": []}}}),
            "db.query",
            sql_binding.clone(),
        );
        let errs = validate_scenario_simulation(&doc);
        assert!(
            !errs.is_empty(),
            "expected bad DDL to be rejected: {bad_ddl:?}"
        );
    }

    // 2. Valid inline DDL (including ';' inside string literal, STRICT, partial index) passes.
    let valid_ddl_doc = single_sim_doc(
        json!({
            "db": {
                "schema": [
                    "-- header\nCREATE TABLE IF NOT EXISTS items (id TEXT PRIMARY KEY, note TEXT DEFAULT 'a;b') STRICT;",
                    "CREATE UNIQUE INDEX IF NOT EXISTS idx_items_id ON items (id) WHERE id IS NOT NULL;"
                ],
                "rows": {"items": [{"id": "1", "note": "ok"}]}
            }
        }),
        "db.query",
        sql_binding.clone(),
    );
    assert!(
        validate_scenario_simulation(&valid_ddl_doc).is_empty(),
        "valid inline DDL should pass"
    );

    // 3. schema_paths: empty, comment-only, garbage, and non-DDL .sql files rejected.
    for (label, content) in [
        ("empty", ""),
        ("comments_only", "-- just a comment\n/* nothing here */\n"),
        ("garbage", "not valid sql at all"),
        ("non_ddl", "INSERT INTO items VALUES ('x');\n"),
        (
            "mixed_drop",
            "CREATE TABLE items (id TEXT);\nDROP TABLE items;\n",
        ),
        ("truncated", "CREATE TABLE items;\n"),
    ] {
        let doc = single_sim_doc(
            json!({"db": {"schema_paths": ["db/schema.sql"], "rows": {"items": []}}}),
            "db.query",
            sql_binding.clone(),
        );
        let deps = BTreeSet::from(["db/schema.sql".to_string()]);
        let errs = validate_scenario_simulation_with_context(
            &doc,
            |p| (p == "db/schema.sql").then(|| content.to_string()),
            |_| BTreeSet::new(),
            Some(&deps),
        );
        assert!(
            !errs.is_empty(),
            "expected .sql file ({label}) to be rejected"
        );
    }

    // 4. schema_paths missing from declared ## Dependencies rejected; declared valid .sql passes.
    let path_doc = single_sim_doc(
        json!({"db": {"schema_paths": ["db/schema.sql"], "rows": {"items": []}}}),
        "db.query",
        sql_binding.clone(),
    );
    let empty_deps = BTreeSet::new();
    let undeclared_errs = validate_scenario_simulation_with_context(
        &path_doc,
        |p| (p == "db/schema.sql").then(|| "CREATE TABLE items (id TEXT);\n".to_string()),
        |_| BTreeSet::new(),
        Some(&empty_deps),
    );
    assert!(
        undeclared_errs
            .iter()
            .any(|e| e.message().contains("## Dependencies")),
        "expected undeclared ## Dependencies error: {undeclared_errs:?}"
    );

    let declared_deps = BTreeSet::from(["db/schema.sql".to_string()]);
    let declared_errs = validate_scenario_simulation_with_context(
        &path_doc,
        |p| {
            (p == "db/schema.sql").then(|| {
                "CREATE TABLE items (id TEXT PRIMARY KEY);\nCREATE INDEX idx_id ON items (id);\n"
                    .to_string()
            })
        },
        |_| BTreeSet::new(),
        Some(&declared_deps),
    );
    assert!(
        declared_errs.is_empty(),
        "expected valid declared .sql file to pass: {declared_errs:?}"
    );

    // 5. Snapshots: arbitrary strings and invalid projections rejected; valid SQLite 3 b64 passes.
    for bad_snap in [
        json!("arbitrary-string-snapshot"),
        json!(""),
        json!("SGVsbG8gd29ybGQ="),
        json!({"snapshot": "not-sqlite-b64", "rows": {}}),
        json!({"snapshot": null, "rows": {"items": [{"id": "1"}]}}),
        json!({"snapshot": null, "rows": {"bad table": "nope"}}),
    ] {
        let doc = single_sim_doc(json!({"db": bad_snap}), "db.query", sql_binding.clone());
        let errs = validate_scenario_simulation(&doc);
        assert!(
            !errs.is_empty(),
            "expected bad snapshot to be rejected: {bad_snap}"
        );
    }

    let valid_b64 = valid_sqlite3_b64();
    for ok_snap in [
        json!(null),
        json!({"snapshot": null, "rows": {}}),
        json!(valid_b64),
        json!({"snapshot": valid_b64, "rows": {"items": [{"id": "1"}]}}),
    ] {
        let doc = single_sim_doc(json!({"db": ok_snap}), "db.query", sql_binding.clone());
        let errs = validate_scenario_simulation(&doc);
        assert!(
            errs.is_empty(),
            "expected valid snapshot to pass ({ok_snap}): {errs:?}"
        );
    }
}

#[test]
fn adapter_object_entries_json_decode_and_template_caps_are_enforced() {
    // 1. object.entries: duplicate keys, >128 keys, and >512-byte key rejected.
    let dup_keys = single_sim_doc(
        json!({}),
        "svc.call",
        base_adapter(
            "prompts/peer.prompt.md",
            "run",
            json!({"entries": null}),
            json!([{"from": "/obj", "to": "/entries", "transform": "object.entries", "keys": ["a", "a"]}]),
            json!(null),
            json!([{"from": "", "to": ""}]),
        ),
    );
    assert!(
        validate_scenario_simulation(&dup_keys)
            .iter()
            .any(|e| e.message().contains("duplicate key")),
        "duplicate object.entries keys must fail"
    );

    let too_many_keys: Vec<String> = (0..129).map(|i| format!("k{i}")).collect();
    let over_128 = single_sim_doc(
        json!({}),
        "svc.call",
        base_adapter(
            "prompts/peer.prompt.md",
            "run",
            json!({"entries": null}),
            json!([{"from": "/obj", "to": "/entries", "transform": "object.entries", "keys": too_many_keys}]),
            json!(null),
            json!([{"from": "", "to": ""}]),
        ),
    );
    assert!(
        validate_scenario_simulation(&over_128)
            .iter()
            .any(|e| e.message().contains("at most 128")),
        ">128 object.entries keys must fail"
    );

    let over_512 = single_sim_doc(
        json!({}),
        "svc.call",
        base_adapter(
            "prompts/peer.prompt.md",
            "run",
            json!({"entries": null}),
            json!([{"from": "/obj", "to": "/entries", "transform": "object.entries", "keys": ["x".repeat(513)]}]),
            json!(null),
            json!([{"from": "", "to": ""}]),
        ),
    );
    assert!(
        validate_scenario_simulation(&over_512)
            .iter()
            .any(|e| e.message().contains("512")),
        ">512-byte object.entries key must fail"
    );

    let max_valid_keys: Vec<String> = (0..128)
        .map(|i| {
            if i == 0 {
                "k".repeat(512)
            } else {
                format!("k{i}")
            }
        })
        .collect();
    let ok_entries = single_sim_doc(
        json!({}),
        "svc.call",
        base_adapter(
            "prompts/peer.prompt.md",
            "run",
            json!({"entries": null}),
            json!([{"from": "/obj", "to": "/entries", "transform": "object.entries", "keys": max_valid_keys}]),
            json!(null),
            json!([{"from": "", "to": ""}]),
        ),
    );
    assert!(
        validate_scenario_simulation(&ok_entries).is_empty(),
        "boundary 128 unique keys up to 512 bytes must pass"
    );

    // 2. json.decode: invalid decoded_schema and unresolved select rejected; valid passes.
    for (label, schema, select) in [
        ("empty_schema", json!({}), ""),
        ("missing_type", json!({"foo": "bar"}), ""),
        ("unknown_type", json!({"type": "nonsense"}), ""),
        ("forbidden_ref", json!({"$ref": "#/defs/a"}), ""),
        ("array_no_items", json!({"type": "array"}), "/0"),
        (
            "undeclared_required",
            json!({"type": "object", "properties": {"id": {"type": "string"}}, "required": ["missing"]}),
            "/id",
        ),
        (
            "select_missing_prop",
            json!({"type": "object", "properties": {"id": {"type": "string"}}}),
            "/missing",
        ),
        (
            "select_into_scalar",
            json!({"type": "object", "properties": {"id": {"type": "string"}}}),
            "/id/nested",
        ),
        (
            "select_bad_array_idx",
            json!({"type": "object", "properties": {"items": {"type": "array", "items": {"type": "string"}}}}),
            "/items/not_an_index",
        ),
    ] {
        let doc = single_sim_doc(
            json!({}),
            "svc.call",
            base_adapter(
                "prompts/peer.prompt.md",
                "run",
                json!({"out": null}),
                json!([{
                    "from": "/body",
                    "to": "/out",
                    "transform": "json.decode",
                    "decoded_schema": schema,
                    "select": select
                }]),
                json!(null),
                json!([{"from": "", "to": ""}]),
            ),
        );
        let errs = validate_scenario_simulation(&doc);
        assert!(
            !errs.is_empty(),
            "expected json.decode case {label} to fail"
        );
    }

    let ok_decode = single_sim_doc(
        json!({}),
        "svc.call",
        base_adapter(
            "prompts/peer.prompt.md",
            "run",
            json!({"name": null}),
            json!([{
                "from": "/body",
                "to": "/name",
                "transform": "json.decode",
                "decoded_schema": {
                    "type": "object",
                    "properties": {
                        "items": {
                            "type": "array",
                            "items": {
                                "type": "object",
                                "properties": {"name": {"type": "string"}},
                                "required": ["name"],
                                "additionalProperties": false
                            }
                        }
                    },
                    "required": ["items"],
                    "additionalProperties": false
                },
                "select": "/items/0/name"
            }]),
            json!(null),
            json!([{"from": "", "to": ""}]),
        ),
    );
    assert!(
        validate_scenario_simulation(&ok_decode).is_empty(),
        "valid json.decode with matching select must pass"
    );

    // 3. Adapter template > 1 MiB cap on request_template and response_template + non-finite float.
    let huge_payload = "a".repeat(1024 * 1024 + 64);
    let huge_req = single_sim_doc(
        json!({}),
        "svc.call",
        base_adapter(
            "prompts/peer.prompt.md",
            "run",
            json!({"x": null, "pad": huge_payload}),
            json!([{"from": "", "to": "/x"}]),
            json!(null),
            json!([{"from": "", "to": ""}]),
        ),
    );
    assert!(
        validate_scenario_simulation(&huge_req).iter().any(|e| {
            e.section() == "simulation.svc.call.request_template" && e.message().contains("1 MiB")
        }),
        "oversized adapter request_template must fail"
    );

    let huge_resp = single_sim_doc(
        json!({}),
        "svc.call",
        base_adapter(
            "prompts/peer.prompt.md",
            "run",
            json!(null),
            json!([{"from": "", "to": ""}]),
            json!({"y": null, "pad": huge_payload}),
            json!([{"from": "", "to": "/y"}]),
        ),
    );
    assert!(
        validate_scenario_simulation(&huge_resp).iter().any(|e| {
            e.section() == "simulation.svc.call.response_template" && e.message().contains("1 MiB")
        }),
        "oversized adapter response_template must fail"
    );

    let nonfinite_raw = r#"{
        "entry_path": "prompts/app.prompt.md",
        "simulation": {
            "svc.call": {
                "action": "fake.prompt",
                "target": "prompts/peer.prompt.md",
                "operation": "run",
                "max_calls": 5,
                "request_template": {"n": 1e400},
                "request_mapping": [{"from": "", "to": "/n"}],
                "response_template": null,
                "response_mapping": [{"from": "", "to": ""}]
            }
        },
        "steps": [{"id": "s1", "op": "run", "input": {}, "checks": {"1": [["result", "/ok", "=", true]]}}]
    }"#;
    assert!(
        compile_scenario_text(nonfinite_raw, "tests/nf.json", None, None).is_err(),
        "non-finite float in adapter request_template must be rejected"
    );
}

#[test]
fn html_text_and_html_attr_emit_measure_and_validate_integer_relation() {
    let valid_rel = json!({
        "compare": "eq",
        "left": {"field": ""},
        "right": {"ref_target": "input", "ref_path": "/expected"}
    });
    let raw = json!({
        "entry_path": "prompts/ui.prompt.md",
        "steps": [{
            "id": "render",
            "op": "render",
            "input": {"expected": 42},
            "checks": {
                "1": [
                    ["html_text", "span#title", "len>=", 3],
                    ["html_text", "span#score", ">=", 10],
                    ["html_text", "span#total", "integer_relation", valid_rel],
                    ["html_attr", "input#email", "placeholder", "len<=", 40],
                    ["html_attr", "div#box", "data-min", "at_least", 1, "/body_html"],
                    ["html_attr", "div#box", "data-total", "integer_relation", valid_rel, "/body_html"]
                ]
            }
        }]
    });
    let compiled = compile_scenario(
        &raw,
        "tests/ui.json",
        Some("user_stories/ui.md"),
        Some("# UI\n\n## Acceptance criteria\n\n1. HTML checks preserve measure and relation.\n"),
    );
    assert!(compiled.refusal().is_none(), "{:?}", compiled.refusal());
    let checks = compiled.doc()["steps"][0]["checks"].as_array().unwrap();
    assert_eq!(checks[0]["op"], "at_least");
    assert_eq!(checks[0]["measure"], "length");
    assert_eq!(checks[0]["html"]["kind"], "text");

    assert_eq!(checks[1]["op"], "at_least");
    assert_eq!(checks[1]["measure"], "value");
    assert_eq!(checks[1]["html"]["kind"], "text");

    assert_eq!(checks[2]["op"], "integer_relation");
    assert_eq!(checks[2]["value"], valid_rel);
    assert_eq!(checks[2]["html"]["kind"], "text");

    assert_eq!(checks[3]["op"], "at_most");
    assert_eq!(checks[3]["measure"], "length");
    assert_eq!(checks[3]["html"]["kind"], "attribute");
    assert_eq!(checks[3]["html"]["attribute"], "placeholder");

    assert_eq!(checks[4]["op"], "at_least");
    assert_eq!(checks[4]["measure"], "value");
    assert_eq!(checks[4]["path"], "/body_html");
    assert_eq!(checks[4]["html"]["kind"], "attribute");

    assert_eq!(checks[5]["op"], "integer_relation");
    assert_eq!(checks[5]["value"], valid_rel);
    assert_eq!(checks[5]["path"], "/body_html");

    let bad_rel = json!({
        "compare": "neq",
        "left": {"field": ""},
        "right": {"const": "1"}
    });
    for (label, tuple) in [
        (
            "html_text invalid compare",
            json!(["html_text", "span#total", "integer_relation", bad_rel]),
        ),
        (
            "html_text omitted value",
            json!(["html_text", "span#total", "integer_relation"]),
        ),
        (
            "html_attr invalid compare",
            json!([
                "html_attr",
                "div#box",
                "data-total",
                "integer_relation",
                bad_rel
            ]),
        ),
        (
            "html_attr non-object value",
            json!(["html_attr", "div#box", "data-total", "integer_relation", 99]),
        ),
    ] {
        let bad_doc = json!({
            "entry_path": "prompts/ui.prompt.md",
            "steps": [{
                "id": "render",
                "op": "render",
                "input": {},
                "checks": {"1": [tuple]}
            }]
        });
        let res = compile_scenario(&bad_doc, "tests/ui.json", None, None);
        assert_eq!(
            res.refusal().map(|r| r.code()),
            Some("invalid-check"),
            "{label}: expected invalid-check refusal, got {:?}",
            res.refusal()
        );
    }
}

#[test]
fn simulation_shorthands_accept_sql_result_mode_and_key_value_prefix() {
    let raw = json!({
        "entry_path": "prompts/store.prompt.md",
        "initial_world": {
            "kv": {"a": 1},
            "db": {"schema": ["CREATE TABLE items (id INTEGER)"], "rows": {}}
        },
        "simulation": {
            "db.json_rows": "sql.rows(/db, result_mode=json-rows)",
            "db.exec_mode": "sql.exec(/db, result_mode=empty, statement=/query, params=/args)",
            "kv_scoped.get": "key-value.get(/kv, key=/key)",
            "kv_root.get": "key-value.get(key=/key)",
            "kv_scoped.put": "key-value.put(/kv, key=/key, value=/value)",
            "kv_void.put": "key-value.put(/kv, key=/key, value=/value, result=null)"
        },
        "steps": [{
            "id": "s1",
            "op": "run",
            "input": {},
            "checks": {"1": [["result", "/ok", "=", true]]}
        }]
    });
    assert!(needs_scenario_compile(&raw));

    let compiled = compile_scenario(
        &raw,
        "tests/store.json",
        Some("user_stories/store.md"),
        Some("# Store\n\n## Acceptance criteria\n\n1. Store shorthands compile.\n"),
    );
    assert!(compiled.refusal().is_none(), "{:?}", compiled.refusal());
    let doc = compiled.doc();
    let sim = &doc["simulation"];

    assert_eq!(sim["db.json_rows"]["action"], "sql.execute");
    assert_eq!(sim["db.json_rows"]["world_pointer"], "/db");
    assert_eq!(sim["db.json_rows"]["result_mode"], "json-rows");
    assert_eq!(sim["db.json_rows"]["result_value_pointer"], "");

    assert_eq!(sim["db.exec_mode"]["action"], "sql.execute");
    assert_eq!(sim["db.exec_mode"]["statement_argument_pointer"], "/query");
    assert_eq!(sim["db.exec_mode"]["parameters_argument_pointer"], "/args");
    assert_eq!(sim["db.exec_mode"]["result_mode"], "empty");
    assert_eq!(sim["db.exec_mode"]["result_template"], json!({"ok": true}));
    assert_eq!(sim["db.exec_mode"]["result_value_pointer"], json!(null));

    assert_exact_state_fields(&sim["kv_scoped.get"], "key-value.get");
    assert_eq!(sim["kv_scoped.get"]["world_pointer"], "/kv");
    assert_eq!(sim["kv_scoped.get"]["key_argument_pointer"], "/key");

    assert_exact_state_fields(&sim["kv_root.get"], "key-value.get");
    assert_eq!(sim["kv_root.get"]["world_pointer"], "");

    assert_exact_state_fields(&sim["kv_scoped.put"], "key-value.put");
    assert_eq!(sim["kv_scoped.put"]["world_pointer"], "/kv");
    assert_eq!(sim["kv_scoped.put"]["key_argument_pointer"], "/key");
    assert_eq!(sim["kv_scoped.put"]["value_argument_pointer"], "/value");

    assert_exact_state_fields(&sim["kv_void.put"], "key-value.put");
    assert_eq!(sim["kv_void.put"]["result_template"], json!({"ok": true}));
    assert_eq!(sim["kv_void.put"]["result_value_pointer"], json!(null));

    let errs = validate_scenario_simulation(doc);
    assert!(
        errs.is_empty(),
        "expected 0 validation errors, got {errs:?}"
    );

    // Bare "key-value.get" without parens must be detected as a shorthand candidate and refused.
    let bad_kv = json!({
        "entry_path": "prompts/store.prompt.md",
        "simulation": {"store.get": "key-value.get"},
        "steps": [{"id": "s1", "op": "run", "input": {}, "checks": {"1": [["result", "/ok", "=", true]]}}]
    });
    assert!(needs_scenario_compile(&bad_kv));
    let bad_kv_res = compile_scenario(&bad_kv, "tests/store.json", None, None);
    assert_eq!(
        bad_kv_res.refusal().map(|r| r.code()),
        Some("invalid-simulation-binding")
    );

    // Duplicate mode= + result_mode= must be refused cleanly.
    let dup_mode = json!({
        "entry_path": "prompts/store.prompt.md",
        "simulation": {"db.q": "sql.rows(/db, mode=rows, result_mode=json-rows)"},
        "steps": [{"id": "s1", "op": "run", "input": {}, "checks": {"1": [["result", "/ok", "=", true]]}}]
    });
    let dup_res = compile_scenario(&dup_mode, "tests/store.json", None, None);
    assert_eq!(
        dup_res.refusal().map(|r| r.code()),
        Some("invalid-simulation-binding")
    );
}

#[test]
fn indexed_fixture_story_preserves_authored_cases_and_rejects_missing_numbers() {
    let story: Value =
        serde_json::from_str(include_str!("../../../test/runtime/indexed-fixture.json")).unwrap();
    for step in story["steps"].as_array().unwrap() {
        let doc = &step["input"]["doc"];
        let source = step["input"]["storySource"].as_str();
        let compiled =
            compile_scenario_text(&doc.to_string(), "tests/worker.json", None, source).unwrap();
        let id = step["id"].as_str().unwrap();
        match id {
            "repeatable" | "explicit-calls" => {
                assert!(compiled.refusal().is_none(), "{:?}", compiled.refusal());
                assert_eq!(
                    compiled.doc()["simulation"]["clock.now_ms"]["cases"],
                    doc["simulation"]["clock.now_ms"]["cases"]
                );
            }
            _ => {
                let refusal = compiled.refusal().unwrap_or_else(|| {
                    panic!("{id} accepted missing call_index: {:?}", compiled.doc())
                });
                assert_eq!(refusal.code(), "invalid-simulation-binding");
                assert_eq!(refusal.section(), step["checks"][id][1][3]);
                assert!(refusal.message().contains("world_pointer"));
                assert!(!compiled.changed());
                assert_eq!(compiled.doc(), doc);
                let value = compile_scenario(doc, "tests/worker.json", None, source);
                assert_eq!(value.refusal().unwrap().section(), refusal.section());
            }
        }
    }
}

#[test]
fn mixed_simulation_binding_story_enforces_shared_prefix_resource_kind_rules() {
    let story: Value = serde_json::from_str(include_str!(
        "../../../test/runtime/mixed-simulation-binding.json"
    ))
    .unwrap();
    for step in story["steps"].as_array().unwrap() {
        let id = step["id"].as_str().unwrap();
        let doc = &step["input"]["doc"];
        let source = step["input"]["storySource"].as_str();
        let compiled =
            compile_scenario_text(&doc.to_string(), "tests/mixed-store.json", None, source)
                .unwrap();
        let value_compiled = compile_scenario(doc, "tests/mixed-store.json", None, source);
        match id {
            "mixed-indexed-and-port-write" => {
                assert!(compiled.refusal().is_none(), "{:?}", compiled.refusal());
                assert!(compiled.changed());
                assert!(value_compiled.refusal().is_none());
                assert_eq!(
                    compiled.doc()["simulation"]["remote_store.read_doc"]["world_pointer"],
                    "/read_doc_calls"
                );
                assert_eq!(
                    compiled.doc()["simulation"]["remote_store.read_doc"]["cases"],
                    doc["simulation"]["remote_store.read_doc"]["cases"]
                );
                assert_eq!(
                    compiled.doc()["simulation"]["remote_store.revoke_tokens"]["action"],
                    "port.write"
                );
                assert_eq!(
                    compiled.doc()["simulation"]["remote_store.revoke_tokens"]["world_pointer"],
                    "/revocation_log"
                );
                assert_eq!(
                    compiled.doc()["steps"][0]["entry_path"],
                    "prompts/router.prompt.md"
                );
                assert_eq!(compiled.doc()["steps"][0]["checks"][1]["target"], "calls");
                assert_eq!(
                    compiled.doc()["steps"][0]["checks"][1]["path"],
                    "/resources/router-remote_store-revoke_tokens"
                );
                assert_eq!(compiled.doc()["steps"][0]["checks"][1]["op"], "equals");
                assert_eq!(compiled.doc()["steps"][0]["checks"][1]["value"], 0);
                assert_eq!(
                    compiled.doc()["steps"][1]["entry_path"],
                    "prompts/gate.prompt.md"
                );
                let sim_errs = validate_scenario_simulation(compiled.doc());
                assert!(
                    sim_errs.is_empty(),
                    "expected 0 validation errors for indexed fixture + port.write, got {sim_errs:?}"
                );
            }
            "allow-separate-prefixes-unindexed" => {
                assert!(compiled.refusal().is_none(), "{:?}", compiled.refusal());
                assert!(compiled.changed());
                assert!(value_compiled.refusal().is_none());
                assert_eq!(
                    compiled.doc()["simulation"]["remote_docs.read_doc"]["action"],
                    "fixture.lookup"
                );
                assert_eq!(
                    compiled.doc()["simulation"]["remote_store.revoke_tokens"]["action"],
                    "port.write"
                );
                let sim_errs = validate_scenario_simulation(compiled.doc());
                assert!(sim_errs.is_empty(), "unexpected errs: {sim_errs:?}");
            }
            "refuse-unindexed-fixture-with-port-write" | "canonical-v1-mixed-conflict" => {
                let refusal = compiled
                    .refusal()
                    .unwrap_or_else(|| panic!("{id} unexpectedly compiled: {:?}", compiled.doc()));
                assert!(!compiled.changed());
                assert_eq!(compiled.doc(), doc);
                assert_eq!(refusal.code(), "invalid-simulation-binding");
                assert_eq!(refusal.section(), "simulation.remote_store.read_doc");
                assert!(
                    refusal.message().contains("remote_store.revoke_tokens")
                        && refusal.message().contains("remote_store")
                        && refusal.message().contains("world_pointer")
                        && refusal.message().contains("call_index"),
                    "{id}: unexpected refusal message: {}",
                    refusal.message()
                );
                assert_eq!(
                    value_compiled.refusal().map(|r| r.section()),
                    Some(refusal.section())
                );
                let sim_errs = validate_scenario_simulation(doc);
                assert!(
                    sim_errs.iter().any(|e| {
                        e.code() == "invalid-simulation-binding"
                            && e.section() == "simulation.remote_store.read_doc"
                            && e.message().contains("world_pointer")
                            && e.message().contains("call_index")
                    }),
                    "{id}: expected validate_scenario_simulation refusal, got {sim_errs:?}"
                );
            }
            "refuse-disjoint-non-fixture-kinds" => {
                let refusal = compiled
                    .refusal()
                    .unwrap_or_else(|| panic!("{id} unexpectedly compiled: {:?}", compiled.doc()));
                assert!(!compiled.changed());
                assert_eq!(compiled.doc(), doc);
                assert_eq!(refusal.code(), "invalid-simulation-binding");
                assert_eq!(refusal.section(), "simulation.remote_store.read_doc");
                assert!(
                    refusal.message().contains("remote_store")
                        && refusal.message().contains("remote_store.revoke_tokens")
                        && refusal.message().contains("blob.read")
                        && refusal.message().contains("port.write")
                        && refusal.message().contains("separate resource prefixes"),
                    "{id}: incomplete non-fixture refusal message: {}",
                    refusal.message()
                );
                assert!(
                    !refusal.message().contains("call_index"),
                    "{id}: must not suggest call_index for non-fixture conflict: {}",
                    refusal.message()
                );
                assert_eq!(
                    value_compiled.refusal().map(|r| r.section()),
                    Some(refusal.section())
                );
            }
            other => panic!("unhandled story step {other}"),
        }
    }
}

#[test]
fn mixed_simulation_binding_precedence_reverse_order_and_full_kind_grid() {
    // 1. Reverse alphabetical order: port.write op sorts before unindexed fixture.lookup op,
    //    yet indexed-fixture guidance still points specifically at the fixture.lookup operation.
    let reverse = json!({
        "entry_path": "prompts/router.prompt.md",
        "initial_world": {"revocation_log": []},
        "simulation": {
            "remote_store.audit_write": {
                "action": "port.write",
                "world_pointer": "/revocation_log",
                "result_template": {"ok": true}
            },
            "remote_store.read_doc": {
                "action": "fixture.lookup",
                "cases": [{"args": {"doc_id": "doc-1"}, "result": {"status": "ok"}}],
                "result_template": null,
                "result_value_pointer": ""
            }
        },
        "steps": [{"id": "s1", "op": "run", "input": {}, "checks": {"1": [["result", "/ok", "=", true]]}}]
    });
    let rev_res = compile_scenario(&reverse, "tests/reverse.json", None, None);
    let rev_ref = rev_res.refusal().expect("reverse conflict refusal");
    assert_eq!(rev_ref.code(), "invalid-simulation-binding");
    assert_eq!(rev_ref.section(), "simulation.remote_store.audit_write");
    assert!(
        rev_ref
            .message()
            .contains("use indexed fixture.lookup on simulation.remote_store.read_doc")
            && rev_ref.message().contains("world_pointer")
            && rev_ref.message().contains("call_index"),
        "unexpected reverse message: {}",
        rev_ref.message()
    );

    // 2. Missing call_index precedence: fires BEFORE cross-op resource-kind conflicts.
    let missing_idx_and_conflict = json!({
        "entry_path": "prompts/router.prompt.md",
        "initial_world": {"files": {"a": "b"}, "read_doc_calls": 0},
        "simulation": {
            "remote_store.a_blob": "blob.read(/files)",
            "remote_store.z_read": {
                "action": "fixture.lookup",
                "world_pointer": "/read_doc_calls",
                "cases": [{"args": {"doc_id": "doc-1"}, "result": {"status": "ok"}}],
                "result_template": null,
                "result_value_pointer": ""
            }
        },
        "steps": [{"id": "s1", "op": "run", "input": {}, "checks": {"1": [["result", "/ok", "=", true]]}}]
    });
    let prec_res = compile_scenario(&missing_idx_and_conflict, "tests/prec.json", None, None);
    let prec_ref = prec_res.refusal().expect("missing call_index refusal");
    assert_eq!(prec_ref.code(), "invalid-simulation-binding");
    assert_eq!(
        prec_ref.section(),
        "simulation.remote_store.z_read.cases[0].call_index"
    );

    // 3. Valid canonical v1 scenario mixing indexed fixture.lookup + port.write passes unchanged.
    let valid_v1 = json!({
        "schema_version": V1_SCENARIO_SCHEMA,
        "criteria": [{"id": "AC1", "text": "Reads doc and revokes tokens."}],
        "initial_world": {"revocation_log": [], "read_doc_calls": 0},
        "simulation": {
            "remote_store.read_doc": {
                "action": "fixture.lookup",
                "world_pointer": "/read_doc_calls",
                "cases": [{"call_index": 1, "args": {"doc_id": "doc-1"}, "result": {"status": "ok"}}],
                "result_template": null,
                "result_value_pointer": ""
            },
            "remote_store.revoke_tokens": {
                "action": "port.write",
                "world_pointer": "/revocation_log",
                "result_template": {"status": "revoked", "count": 1}
            }
        },
        "steps": [{
            "step_id": "read-plan-ok",
            "entry_path": "prompts/router.prompt.md",
            "operation": "invoke_read",
            "input": {"doc_id": "doc-1"},
            "checks": []
        }]
    });
    assert!(!needs_scenario_compile(&valid_v1));
    let v1_res = compile_scenario(&valid_v1, "tests/valid-v1.json", None, None);
    assert!(v1_res.refusal().is_none(), "{:?}", v1_res.refusal());
    assert!(!v1_res.changed());
    assert!(validate_scenario_simulation(&valid_v1).is_empty());

    // 4. Exhaustive 12x12 finite-domain formal grid across all resource-kind action families:
    //    verifies compile_scenario and validate_scenario_simulation agree 100% on every pair,
    //    overlapping kinds pass, disjoint kinds fail with invalid-simulation-binding, and
    //    call_index advice is emitted iff unindexed fixture.lookup conflicts with a port-only op.
    let families: Vec<(&str, &[&str], bool, bool, Value)> = vec![
        (
            "world.read",
            &["key-value"],
            false,
            false,
            json!({
                "action": "world.read",
                "world_pointer": "/kv",
                "key_argument_pointer": null,
                "value_argument_pointer": null,
                "item_key_pointer": null,
                "item_value_pointer": null,
                "result_template": null,
                "result_value_pointer": ""
            }),
        ),
        (
            "world.write",
            &["key-value"],
            false,
            false,
            json!({
                "action": "world.write",
                "world_pointer": "/kv",
                "key_argument_pointer": null,
                "value_argument_pointer": null,
                "item_key_pointer": null,
                "item_value_pointer": null,
                "result_template": {"ok": true},
                "result_value_pointer": null
            }),
        ),
        (
            "clock.now",
            &["port"],
            false,
            true,
            json!({
                "action": "clock.now",
                "result_template": {"now": null},
                "result_value_pointer": "/now"
            }),
        ),
        (
            "port.write",
            &["port"],
            false,
            true,
            json!({
                "action": "port.write",
                "world_pointer": "/events",
                "result_template": {"ok": true}
            }),
        ),
        (
            "port.prompt",
            &["port"],
            false,
            true,
            base_adapter(
                "prompts/peer.prompt.md",
                "op",
                json!(null),
                json!([{"from": "", "to": ""}]),
                json!(null),
                json!([{"from": "", "to": ""}]),
            )
            .as_object()
            .map(|o| {
                let mut m = o.clone();
                m.insert("action".into(), json!("port.prompt"));
                Value::Object(m)
            })
            .unwrap(),
        ),
        (
            "blob.read",
            &["blob"],
            false,
            false,
            json!({
                "action": "blob.read",
                "world_pointer": "/files",
                "path_argument_pointer": "/path",
                "content_argument_pointer": null,
                "result_template": null,
                "result_value_pointer": ""
            }),
        ),
        (
            "sql.execute",
            &["sql"],
            false,
            false,
            json!({
                "action": "sql.execute",
                "world_pointer": "/db",
                "statement": "SELECT 1",
                "result_template": null,
                "result_value_pointer": ""
            }),
        ),
        (
            "http.prompt",
            &["http"],
            false,
            false,
            base_adapter(
                "prompts/peer.prompt.md",
                "op",
                json!(null),
                json!([{"from": "", "to": ""}]),
                json!(null),
                json!([{"from": "", "to": ""}]),
            )
            .as_object()
            .map(|o| {
                let mut m = o.clone();
                m.insert("action".into(), json!("http.prompt"));
                Value::Object(m)
            })
            .unwrap(),
        ),
        (
            "service.prompt",
            &["command", "http", "model", "port"],
            false,
            false,
            json!({
                "action": "service.prompt"
            }),
        ),
        (
            "prompt.mapping-required",
            &["http", "port"],
            false,
            false,
            json!({
                "action": "prompt.mapping-required",
                "message": "Explicit mapping required."
            }),
        ),
        (
            "fixture.lookup(indexed)",
            &["command", "port"],
            false,
            false,
            json!({
                "action": "fixture.lookup",
                "world_pointer": "/counter",
                "cases": [{"call_index": 1, "args": {}, "result": {"ok": true}}],
                "result_template": null,
                "result_value_pointer": ""
            }),
        ),
        (
            "fixture.lookup(unindexed)",
            &["blob", "command", "http", "model"],
            true,
            false,
            json!({
                "action": "fixture.lookup",
                "cases": [{"args": {}, "result": {"ok": true}}],
                "result_template": null,
                "result_value_pointer": ""
            }),
        ),
    ];

    let world = json!({
        "kv": {},
        "clock": {"now": "2026-01-01T00:00:00Z"},
        "events": [],
        "files": {},
        "db": {"schema": ["CREATE TABLE t(id INTEGER PRIMARY KEY);"], "rows": {"t": []}},
        "counter": 0
    });

    for (left_name, left_kinds, left_unidx, left_port_only, left_binding) in &families {
        for (right_name, right_kinds, right_unidx, right_port_only, right_binding) in &families {
            let doc = json!({
                "schema_version": V1_SCENARIO_SCHEMA,
                "criteria": [{"id": "AC1", "text": "Grid check."}],
                "initial_world": world,
                "simulation": {
                    "shared.a_op": left_binding,
                    "shared.b_op": right_binding
                },
                "steps": [{
                    "step_id": "s1",
                    "entry_path": "prompts/router.prompt.md",
                    "operation": "run",
                    "input": {},
                    "checks": []
                }]
            });
            let overlaps = left_kinds.iter().any(|k| right_kinds.contains(k));
            let expect_fixture_port_advice =
                (*left_unidx && *right_port_only) || (*right_unidx && *left_port_only);
            let comp = compile_scenario(&doc, "tests/grid.json", None, None);
            let val_errs = validate_scenario_simulation(&doc);
            if overlaps {
                assert!(
                    comp.refusal().is_none(),
                    "pair ({left_name}, {right_name}) should pass compile, got {:?}",
                    comp.refusal()
                );
                assert!(
                    val_errs.is_empty(),
                    "pair ({left_name}, {right_name}) should pass validate, got {val_errs:?}"
                );
            } else {
                let comp_ref = comp.refusal().unwrap_or_else(|| {
                    panic!("pair ({left_name}, {right_name}) should fail compile")
                });
                assert!(!comp.changed());
                assert_eq!(comp.doc(), &doc);
                assert_eq!(comp_ref.code(), "invalid-simulation-binding");
                assert_eq!(comp_ref.section(), "simulation.shared.a_op");
                assert_eq!(
                    comp_ref.message().contains("call_index"),
                    expect_fixture_port_advice,
                    "pair ({left_name}, {right_name}) advice mismatch: {}",
                    comp_ref.message()
                );
                assert_eq!(
                    val_errs.len(),
                    1,
                    "pair ({left_name}, {right_name}) expected 1 validate error, got {val_errs:?}"
                );
                assert_eq!(val_errs[0].code(), comp_ref.code());
                assert_eq!(val_errs[0].section(), comp_ref.section());
                assert_eq!(val_errs[0].message(), comp_ref.message());
            }
        }
    }
}

#[test]
fn mixed_simulation_binding_edge_cases_null_pointer_override_precedence_3way_and_seeds() {
    // 1. P1 #1: fixture.lookup with "world_pointer": null must NOT be misclassified as unindexed.
    //    With call_index present, compile_scenario does not emit a misleading unindexed-fixture
    //    conflict and validate_scenario_simulation reports the real invalid-pointer error.
    let null_wp_with_index = json!({
        "schema_version": V1_SCENARIO_SCHEMA,
        "criteria": [{"id": "AC1", "text": "Reads doc and revokes tokens."}],
        "initial_world": {"revocation_log": []},
        "simulation": {
            "remote_store.read_doc": {
                "action": "fixture.lookup",
                "world_pointer": null,
                "cases": [{"call_index": 1, "args": {"doc_id": "doc-1"}, "result": {"status": "ok"}}],
                "result_template": null,
                "result_value_pointer": ""
            },
            "remote_store.revoke_tokens": {
                "action": "port.write",
                "world_pointer": "/revocation_log",
                "result_template": {"status": "revoked", "count": 1}
            }
        },
        "steps": [{
            "step_id": "s1",
            "entry_path": "prompts/router.prompt.md",
            "operation": "invoke_read",
            "input": {"doc_id": "doc-1"},
            "checks": []
        }]
    });
    let comp_null = compile_scenario(&null_wp_with_index, "tests/null-wp.json", None, None);
    assert!(
        comp_null.refusal().is_none(),
        "world_pointer: null must not be misclassified as unindexed conflict: {:?}",
        comp_null.refusal()
    );
    let val_null = validate_scenario_simulation(&null_wp_with_index);
    assert!(
        val_null.iter().any(|e| {
            e.code() == "invalid-pointer"
                && e.section() == "simulation.remote_store.read_doc.world_pointer"
        }),
        "expected invalid-pointer on world_pointer: null, got {val_null:?}"
    );
    assert!(
        !val_null
            .iter()
            .any(|e| e.message().contains("conflicts with")),
        "must not emit bogus conflict on world_pointer: null, got {val_null:?}"
    );

    // Without call_index, missing_call_index still fires on world_pointer: null.
    let null_wp_no_index = json!({
        "entry_path": "prompts/router.prompt.md",
        "initial_world": {"revocation_log": []},
        "simulation": {
            "remote_store.read_doc": {
                "action": "fixture.lookup",
                "world_pointer": null,
                "cases": [{"args": {"doc_id": "doc-1"}, "result": {"status": "ok"}}],
                "result_template": null,
                "result_value_pointer": ""
            },
            "remote_store.revoke_tokens": {
                "action": "port.write",
                "world_pointer": "/revocation_log",
                "result_template": {"status": "revoked", "count": 1}
            }
        },
        "steps": [{"id": "s1", "op": "invoke_read", "input": {}, "checks": {"1": [["result", "/ok", "=", true]]}}]
    });
    let comp_null_no_idx = compile_scenario(&null_wp_no_index, "tests/null-wp2.json", None, None);
    assert_eq!(
        comp_null_no_idx.refusal().map(|r| r.section()),
        Some("simulation.remote_store.read_doc.cases[0].call_index")
    );

    // 2. P1 #2: Step-level simulation_overrides missing call_index fires BEFORE top-level
    //    resource-kind conflict in BOTH Short JSON and canonical v1 (even when simulation precedes steps).
    let short_override_prec = json!({
        "entry_path": "prompts/router.prompt.md",
        "initial_world": {"revocation_log": [], "clock_calls": 0},
        "simulation": {
            "remote_store.read_doc": {
                "action": "fixture.lookup",
                "cases": [{"args": {"doc_id": "doc-1"}, "result": {"status": "ok"}}],
                "result_template": null,
                "result_value_pointer": ""
            },
            "remote_store.revoke_tokens": {
                "action": "port.write",
                "world_pointer": "/revocation_log",
                "result_template": {"status": "revoked", "count": 1}
            }
        },
        "steps": [{
            "id": "s1",
            "op": "invoke_read",
            "input": {},
            "simulation_overrides": [{
                "operation": "clock.now_ms",
                "criterion_id": "1",
                "failure_quote": "Reads clock.",
                "reason": "test",
                "binding": {
                    "action": "fixture.lookup",
                    "world_pointer": "/clock_calls",
                    "cases": [{"args": {}, "result": {"now_ms": 100}}]
                }
            }],
            "checks": {"1": [["result", "/ok", "=", true]]}
        }]
    });
    let short_ov_res = compile_scenario(
        &short_override_prec,
        "tests/short-ov.json",
        None,
        Some("# Test\n\n## Acceptance criteria\n\n1. Reads clock.\n"),
    );
    assert_eq!(
        short_ov_res.refusal().map(|r| r.section()),
        Some("steps[0].simulation_overrides[0].binding.cases[0].call_index")
    );

    let v1_override_prec = json!({
        "schema_version": V1_SCENARIO_SCHEMA,
        "criteria": [{"id": "AC1", "text": "Reads clock."}],
        "initial_world": {"revocation_log": [], "clock_calls": 0},
        "simulation": {
            "remote_store.read_doc": {
                "action": "fixture.lookup",
                "cases": [{"args": {"doc_id": "doc-1"}, "result": {"status": "ok"}}],
                "result_template": null,
                "result_value_pointer": ""
            },
            "remote_store.revoke_tokens": {
                "action": "port.write",
                "world_pointer": "/revocation_log",
                "result_template": {"status": "revoked", "count": 1}
            }
        },
        "steps": [{
            "step_id": "s1",
            "entry_path": "prompts/router.prompt.md",
            "operation": "invoke_read",
            "input": {},
            "simulation_overrides": [{
                "operation": "clock.now_ms",
                "criterion_id": "AC1",
                "failure_quote": "Reads clock.",
                "reason": "test",
                "binding": {
                    "action": "fixture.lookup",
                    "world_pointer": "/clock_calls",
                    "cases": [{"args": {}, "result": {"now_ms": 100}}],
                    "result_template": null,
                    "result_value_pointer": ""
                }
            }],
            "checks": []
        }]
    });
    let v1_ov_res = compile_scenario(&v1_override_prec, "tests/v1-ov.json", None, None);
    assert_eq!(
        v1_ov_res.refusal().map(|r| r.section()),
        Some("steps[0].simulation_overrides[0].binding.cases[0].call_index")
    );

    // 3. P2 #5: 3-way conflict mixing unindexed fixture.lookup + port.write + blob.stat must NOT
    //    suggest impossible indexed fixture.lookup advice because blob.stat cannot share kind 'port'.
    let three_way = json!({
        "entry_path": "prompts/router.prompt.md",
        "initial_world": {"files": {}, "revocation_log": []},
        "simulation": {
            "remote_store.a_read": {
                "action": "fixture.lookup",
                "cases": [{"args": {}, "result": {"ok": true}}],
                "result_template": null,
                "result_value_pointer": ""
            },
            "remote_store.b_revoke": {
                "action": "port.write",
                "world_pointer": "/revocation_log",
                "result_template": {"ok": true}
            },
            "remote_store.c_stat": "blob.stat(/files)"
        },
        "steps": [{"id": "s1", "op": "run", "input": {}, "checks": {"1": [["result", "/ok", "=", true]]}}]
    });
    let tw_res = compile_scenario(&three_way, "tests/three-way.json", None, None);
    let tw_ref = tw_res.refusal().expect("3-way conflict refusal");
    assert_eq!(tw_ref.code(), "invalid-simulation-binding");
    assert!(
        !tw_ref.message().contains("call_index"),
        "3-way conflict with blob.stat must not give impossible call_index advice: {}",
        tw_ref.message()
    );

    // 4. P2 #6: seeds/$use inside simulation expands before conflict validation, and canonical v1
    //    combining a compact shorthand with a conflicting port.write refuses cleanly.
    let seeded_ok = json!({
        "entry_path": "prompts/router.prompt.md",
        "seeds": {
            "read_binding": {
                "action": "fixture.lookup",
                "world_pointer": "/read_doc_calls",
                "cases": [{"call_index": 1, "args": {"doc_id": "doc-1"}, "result": {"status": "ok"}}]
            }
        },
        "initial_world": {"revocation_log": [], "read_doc_calls": 0},
        "simulation": {
            "remote_store.read_doc": {"$use": "read_binding"},
            "remote_store.revoke_tokens": "port.write(/revocation_log)"
        },
        "steps": [{"id": "s1", "op": "invoke_read", "input": {}, "checks": {"1": [["result", "/ok", "=", true]]}}]
    });
    let seeded_ok_res = compile_scenario(&seeded_ok, "tests/seeded-ok.json", None, None);
    assert!(
        seeded_ok_res.refusal().is_none(),
        "seeded indexed fixture + port.write should pass: {:?}",
        seeded_ok_res.refusal()
    );

    let seeded_conflict = json!({
        "entry_path": "prompts/router.prompt.md",
        "seeds": {
            "read_binding": {
                "action": "fixture.lookup",
                "cases": [{"args": {"doc_id": "doc-1"}, "result": {"status": "ok"}}]
            }
        },
        "initial_world": {"revocation_log": []},
        "simulation": {
            "remote_store.read_doc": {"$use": "read_binding"},
            "remote_store.revoke_tokens": "port.write(/revocation_log)"
        },
        "steps": [{"id": "s1", "op": "invoke_read", "input": {}, "checks": {"1": [["result", "/ok", "=", true]]}}]
    });
    let seeded_bad_res = compile_scenario(&seeded_conflict, "tests/seeded-bad.json", None, None);
    let seeded_bad_ref = seeded_bad_res.refusal().expect("seeded conflict refusal");
    assert_eq!(seeded_bad_ref.code(), "invalid-simulation-binding");
    assert!(seeded_bad_ref.message().contains("world_pointer"));
    assert!(seeded_bad_ref.message().contains("call_index"));

    let v1_shorthand_conflict = json!({
        "schema_version": V1_SCENARIO_SCHEMA,
        "criteria": [{"id": "AC1", "text": "Reads plan."}],
        "initial_world": {"files": {"plan.md": "# Plan"}, "revocation_log": []},
        "simulation": {
            "remote_store.read_doc": "blob.read(/files)",
            "remote_store.revoke_tokens": {
                "action": "port.write",
                "world_pointer": "/revocation_log",
                "result_template": {"status": "revoked", "count": 1}
            }
        },
        "steps": [{
            "step_id": "s1",
            "entry_path": "prompts/router.prompt.md",
            "operation": "invoke_read",
            "input": {},
            "checks": []
        }]
    });
    let v1_sh_res = compile_scenario(&v1_shorthand_conflict, "tests/v1-sh.json", None, None);
    let v1_sh_ref = v1_sh_res.refusal().expect("v1 shorthand conflict refusal");
    assert_eq!(v1_sh_ref.code(), "invalid-simulation-binding");
    assert_eq!(v1_sh_ref.section(), "simulation.remote_store.read_doc");
    assert!(!v1_sh_ref.message().contains("call_index"));
    assert!(!v1_sh_res.changed());
}

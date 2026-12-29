//! Regression tests for simulation step-override resource-kind validation,
//! RFC 6901 JSON Pointer escaping/root semantics, execution-order world mutation tracking,
//! real 1-based JSON line numbers, and specific non-redundant fix hints.

use pdd_core::scenario::simulation::validate_scenario_simulation;
use pdd_lint::rules::scenario_parity::{
    collect_scenario_parity_findings, CODE_UNBACKED_WORLD_MUTATION, CODE_UNBACKED_WORLD_SEED,
};
use pdd_lint::runner::{run_local_lint_buffered_with_opts, LocalLintOptions, LocalLintRequest};
use serde_json::{json, Value};
use std::collections::HashSet;
use std::fs;
use std::path::Path;
use std::process::Command;

fn git(dir: &Path, args: &[&str]) {
    let out = Command::new("git")
        .args(args)
        .current_dir(dir)
        .output()
        .expect("git");
    assert!(
        out.status.success(),
        "git {args:?} failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn step_override_resource_kind_conflict_is_detected_with_actionable_hint() {
    let doc = json!({
        "initial_world": {
            "events": []
        },
        "simulation": {
            "payments.charge": {
                "action": "port.write",
                "world_pointer": "/events",
                "result_template": null
            }
        },
        "steps": [
            {
                "id": "s1",
                "op": "checkout",
                "input": {},
                "simulation_overrides": [
                    {
                        "operation": "payments.lookup",
                        "criterion_id": "1",
                        "failure_quote": "lookup fails",
                        "reason": "test fault",
                        "binding": {
                            "action": "fixture.lookup",
                            "result_template": null,
                            "result_value_pointer": "",
                            "cases": [
                                { "args": { "id": "1" }, "result": { "ok": true } }
                            ]
                        }
                    }
                ]
            }
        ]
    });

    let errs = validate_scenario_simulation(&doc);
    let conflict = errs
        .iter()
        .find(|e| {
            e.code() == "invalid-simulation-binding" && e.message().contains("conflicts with")
        })
        .unwrap_or_else(|| panic!("expected step-override resource conflict, got: {errs:?}"));
    assert_eq!(conflict.step(), Some(1));
    assert!(
        conflict
            .section()
            .contains("steps[0].simulation_overrides[0]"),
        "expected override section, got: {}",
        conflict.section()
    );
    assert!(
        conflict.hint().contains("world_pointer") && conflict.hint().contains("call_index"),
        "expected actionable indexed-port vs stateless-fixture hint, got: {}",
        conflict.hint()
    );

    // Replacing the ONLY operation on `payments` in a step override does not conflict with itself.
    let self_override = json!({
        "initial_world": { "events": [] },
        "simulation": {
            "payments.charge": {
                "action": "port.write",
                "world_pointer": "/events",
                "result_template": null
            }
        },
        "steps": [
            {
                "id": "s1",
                "op": "checkout",
                "input": {},
                "simulation_overrides": [
                    {
                        "operation": "payments.charge",
                        "criterion_id": "1",
                        "failure_quote": "charge mocked",
                        "reason": "override same op",
                        "binding": {
                            "action": "fixture.lookup",
                            "result_template": null,
                            "result_value_pointer": "",
                            "cases": [
                                { "args": { "amount": 10 }, "result": { "ok": false } }
                            ]
                        }
                    }
                ]
            }
        ]
    });
    let ok_errs = validate_scenario_simulation(&self_override);
    assert!(
        ok_errs.is_empty(),
        "overriding the sole op on a resource must not conflict: {ok_errs:?}"
    );
}

#[test]
fn scenario_parity_handles_rfc6901_escaping_root_vs_empty_key_and_execution_order() {
    // 1. Escaped seed keys `a/b` -> `/a~1b` and `a~b` -> `/a~0b` are properly recognized as backed.
    let escaped_doc = json!({
        "entry_path": "prompts/app.prompt.md",
        "initial_world": {
            "a/b": { "x": 1 },
            "a~b": { "y": 2 }
        },
        "simulation": {
            "store.getSlash": "world.read(/a~1b)",
            "store.getTilde": "world.read(/a~0b)"
        },
        "steps": [
            { "id": "s1", "op": "run", "input": {} }
        ]
    });
    let mut findings = Vec::new();
    collect_scenario_parity_findings(
        &escaped_doc,
        "tests/escaped.json",
        &HashSet::new(),
        None,
        &mut |_| None,
        &mut findings,
    );
    assert!(
        findings
            .iter()
            .all(|f| f.code() != CODE_UNBACKED_WORLD_SEED),
        "RFC 6901 escaped seed pointers must back a/b and a~b: {findings:?}"
    );

    // 2. Binding `"/"` addresses only empty-string key `""`, NOT `"accounts"`.
    let empty_key_doc = json!({
        "entry_path": "prompts/app.prompt.md",
        "initial_world": {
            "accounts": { "id": "a1" }
        },
        "simulation": {
            "store.getEmptyKey": { "action": "world.read", "world_pointer": "/" }
        },
        "steps": [
            { "id": "s1", "op": "run", "input": {} }
        ]
    });
    let mut findings2 = Vec::new();
    collect_scenario_parity_findings(
        &empty_key_doc,
        "tests/empty_key.json",
        &HashSet::new(),
        None,
        &mut |_| None,
        &mut findings2,
    );
    assert!(
        findings2
            .iter()
            .any(|f| f.code() == CODE_UNBACKED_WORLD_SEED),
        "pointer \"/\" must NOT cover initial_world.accounts: {findings2:?}"
    );

    // 3. Binding `""` (document root) DOES cover `"accounts"`.
    let root_doc = json!({
        "entry_path": "prompts/app.prompt.md",
        "initial_world": {
            "accounts": { "id": "a1" }
        },
        "simulation": {
            "store.getRoot": { "action": "world.read", "world_pointer": "" }
        },
        "steps": [
            { "id": "s1", "op": "run", "input": {} }
        ]
    });
    let mut findings3 = Vec::new();
    collect_scenario_parity_findings(
        &root_doc,
        "tests/root.json",
        &HashSet::new(),
        None,
        &mut |_| None,
        &mut findings3,
    );
    assert!(
        findings3
            .iter()
            .all(|f| f.code() != CODE_UNBACKED_WORLD_SEED),
        "document root \"\" must cover initial_world.accounts: {findings3:?}"
    );

    // 4. Trailing slash `/a/` addresses empty key under `a`, NOT `/a/b`, and a later step's
    //    write override must NOT retroactively justify a mutation asserted in step 0.
    let order_doc = json!({
        "entry_path": "prompts/app.prompt.md",
        "initial_world": {
            "a": { "b": 1 }
        },
        "simulation": {
            "store.writeTrailing": { "action": "world.write", "world_pointer": "/a/" }
        },
        "steps": [
            {
                "id": "early",
                "op": "run",
                "input": {},
                "checks": { "1": [["world", "/a/b", "=", 2]] }
            },
            {
                "id": "late",
                "op": "run",
                "input": {},
                "simulation_overrides": [
                    {
                        "operation": "store.writeReal",
                        "criterion_id": "1",
                        "failure_quote": "writes later",
                        "reason": "later step",
                        "binding": { "action": "world.write", "world_pointer": "/a/b" }
                    }
                ]
            }
        ]
    });
    let mut findings4 = Vec::new();
    collect_scenario_parity_findings(
        &order_doc,
        "tests/order.json",
        &HashSet::new(),
        None,
        &mut |_| None,
        &mut findings4,
    );
    assert!(
        findings4
            .iter()
            .any(|f| f.code() == CODE_UNBACKED_WORLD_MUTATION),
        "trailing slash `/a/` and future-step write override must not justify step 0 mutation on /a/b: {findings4:?}"
    );
}

#[test]
fn scenario_lint_reports_real_json_line_numbers_and_specific_hints() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    git(root, &["init", "-q"]);
    fs::create_dir_all(root.join("prompts")).unwrap();
    fs::create_dir_all(root.join("user_stories")).unwrap();
    fs::create_dir_all(root.join("tests")).unwrap();
    fs::create_dir_all(root.join("fixtures")).unwrap();

    fs::write(
        root.join("prompts/orders.prompt.md"),
        "# Orders\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| create | `{}` | `{ ok: bool }` |\n",
    )
    .unwrap();
    fs::write(root.join("fixtures/world.json"), r#"{"accounts":{}}"#).unwrap();

    // Case 1: Invalid seed pointer `"accounts"` on line 6 (missing leading `/`).
    fs::write(
        root.join("user_stories/seed_ptr.md"),
        "# Seed ptr\n\n## Acceptance criteria\n\n1. Runs.\n",
    )
    .unwrap();
    let seed_ptr_json = "{\n  \"entry_path\": \"prompts/orders.prompt.md\",\n  \"initial_world\": {\n    \"$seed\": \"fixtures/world.json\",\n    \"set\": {\n      \"accounts\": { \"id\": 1 }\n    }\n  },\n  \"steps\": [\n    {\n      \"id\": \"s1\",\n      \"op\": \"create\",\n      \"input\": {},\n      \"checks\": {\n        \"1\": [[\"result\", \"/ok\", \"=\", true]]\n      }\n    }\n  ]\n}\n";
    fs::write(root.join("tests/seed_ptr.json"), seed_ptr_json).unwrap();

    // Case 2: `entry-missing` on line 4 with typo `prompts/ordrs.prompt.md` (nearest match `prompts/orders.prompt.md`).
    fs::write(
        root.join("user_stories/typo.md"),
        "# Typo\n\n## Acceptance criteria\n\n1. Runs.\n",
    )
    .unwrap();
    let typo_json = "{\n  \"steps\": [\n    {\n      \"entry_path\": \"prompts/ordrs.prompt.md\",\n      \"id\": \"s1\",\n      \"op\": \"create\",\n      \"input\": {},\n      \"checks\": {\n        \"1\": [[\"result\", \"/ok\", \"=\", true]]\n      }\n    }\n  ]\n}\n";
    fs::write(root.join("tests/typo.json"), typo_json).unwrap();

    // Case 3: Multi-line simulation binding error on line 7 (bad fixture.lookup row shape).
    fs::write(
        root.join("user_stories/bad_sim.md"),
        "# Bad sim\n\n## Acceptance criteria\n\n1. Runs.\n",
    )
    .unwrap();
    let bad_sim_json = "{\n  \"entry_path\": \"prompts/orders.prompt.md\",\n  \"simulation\": {\n    \"api.fetch\": {\n      \"action\": \"fixture.lookup\",\n      \"cases\": [\n        {\n          \"bad_field\": 1\n        }\n      ]\n    }\n  },\n  \"steps\": [\n    {\n      \"id\": \"s1\",\n      \"op\": \"create\",\n      \"input\": {},\n      \"checks\": {\n        \"1\": [[\"result\", \"/ok\", \"=\", true]]\n      }\n    }\n  ]\n}\n";
    fs::write(root.join("tests/bad_sim.json"), bad_sim_json).unwrap();

    let run_lint_json = |target: &str| -> Value {
        let mut stdout = String::new();
        let mut stderr = String::new();
        let words = vec![target.to_string()];
        let req = LocalLintRequest {
            cwd: root,
            words: &words,
            json: true,
            diff: None,
            base_ref: None,
            include_svg: false,
        };
        let _ = run_local_lint_buffered_with_opts(
            &req,
            LocalLintOptions {
                no_git: true,
                no_fix: true,
                ..LocalLintOptions::default()
            },
            &mut stdout,
            &mut stderr,
        );
        serde_json::from_str(&stdout).unwrap_or_else(|e| {
            panic!("invalid lint json for {target}: {e}\nstdout={stdout}\nstderr={stderr}")
        })
    };

    // Assert Case 1: line 6 and specific `"/accounts"` fix hint.
    let seed_doc = run_lint_json("tests/seed_ptr.json");
    let seed_finding = seed_doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["code"] == "invalid-pointer")
        .unwrap_or_else(|| panic!("expected invalid-pointer finding: {seed_doc}"));
    assert_eq!(seed_finding["line"], json!(6), "{seed_finding}");
    let seed_problems = seed_doc["problems"].to_string();
    assert!(
        seed_problems.contains("/accounts"),
        "expected leading-/ suggestion in seed pointer fix: {seed_problems}"
    );
    assert!(
        !seed_problems.contains("Fix: Fix"),
        "redundant Fix: Fix must never appear: {seed_problems}"
    );

    // Assert Case 2: line 4 and nearest match `prompts/orders.prompt.md` in `entry-missing` hint.
    let typo_doc = run_lint_json("tests/typo.json");
    let typo_finding = typo_doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["code"] == "entry-missing")
        .unwrap_or_else(|| panic!("expected entry-missing finding: {typo_doc}"));
    assert_eq!(typo_finding["line"], json!(4), "{typo_finding}");
    let typo_problems = typo_doc["problems"].to_string();
    assert!(
        typo_problems.contains("prompts/orders.prompt.md"),
        "expected nearest match prompt in entry-missing fix: {typo_problems}"
    );

    // Assert Case 3: line 7 and specific fixture.lookup hint (never redundant Fix: Fix or compact syntax fallback).
    let sim_doc = run_lint_json("tests/bad_sim.json");
    let sim_finding = sim_doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["code"] == "invalid-simulation-binding")
        .unwrap_or_else(|| panic!("expected invalid-simulation-binding finding: {sim_doc}"));
    assert_eq!(sim_finding["line"], json!(7), "{sim_finding}");
    let sim_problems = sim_doc["problems"].to_string();
    assert!(
        sim_problems.contains("args") && sim_problems.contains("result"),
        "expected specific fixture.lookup row shape hint: {sim_problems}"
    );
    assert!(
        !sim_problems.contains("Fix: Fix") && !sim_problems.contains("compact scenario syntax"),
        "must never emit redundant generic fallback hint: {sim_problems}"
    );
}

#[test]
fn three_way_empty_group_intersection_and_kv_collection_conflicts_are_rejected() {
    // 1. 3-way pairwise-overlapping bindings with EMPTY 3-way intersection:
    //    - prompt.mapping-required: HTTP, port
    //    - stateless fixture.lookup: blob, command, HTTP, model
    //    - indexed fixture.lookup: command, port
    let three_way = json!({
        "initial_world": {
            "calls": 0
        },
        "simulation": {
            "ext.a": { "action": "prompt.mapping-required", "message": "mapping required" },
            "ext.b": {
                "action": "fixture.lookup",
                "cases": [{ "args": {}, "result": { "ok": true } }],
                "result_template": null,
                "result_value_pointer": ""
            }
        },
        "steps": [
            {
                "id": "s1",
                "op": "run",
                "input": {},
                "simulation_overrides": [
                    {
                        "operation": "ext.c",
                        "criterion_id": "1",
                        "failure_quote": "indexed call",
                        "reason": "test 3-way resource intersection",
                        "binding": {
                            "action": "fixture.lookup",
                            "world_pointer": "/calls",
                            "cases": [{ "args": {}, "call_index": 1, "result": { "ok": true } }],
                            "result_template": null,
                            "result_value_pointer": ""
                        }
                    }
                ],
                "checks": { "1": [["result", "/ok", "=", true]] }
            }
        ]
    });
    let errs = validate_scenario_simulation(&three_way);
    assert!(
        !errs.is_empty(),
        "3-way empty resource-kind intersection must be rejected"
    );
    assert!(
        errs.iter()
            .any(|e| e.message().contains("ext.a") && e.message().contains("ext.c")),
        "expected 3-way conflict listing bindings on ext: {errs:?}"
    );

    // 2. `key-value.*` vs `sql.execute` and `collection.*` vs `world.read` MUST be rejected,
    //    while `key-value.*` + `port.write` remains valid.
    let kv_binding = |wp: &str| {
        json!({
            "action": "key-value.get",
            "world_pointer": wp,
            "key_argument_pointer": "/key",
            "value_argument_pointer": null,
            "item_key_pointer": null,
            "item_value_pointer": null,
            "result_template": null,
            "result_value_pointer": ""
        })
    };
    let kv_vs_sql = json!({
        "initial_world": { "store": {}, "db": { "schema": ["CREATE TABLE t (id INTEGER)"], "rows": {} } },
        "simulation": {
            "db.get": kv_binding("/store"),
            "db.query": {
                "action": "sql.execute",
                "world_pointer": "/db",
                "statement": "SELECT 1",
                "result_template": null,
                "result_value_pointer": ""
            }
        },
        "steps": [
            { "id": "s1", "op": "run", "input": {}, "checks": { "1": [["result", "/ok", "=", true]] } }
        ]
    });
    let errs_kv = validate_scenario_simulation(&kv_vs_sql);
    assert!(
        errs_kv
            .iter()
            .any(|e| e.message().contains("db.get") && e.message().contains("conflicts with")),
        "key-value.* vs sql.execute on same root must be rejected: {errs_kv:?}"
    );

    let col_vs_world = json!({
        "initial_world": { "items": [], "raw": {} },
        "simulation": {
            "store.list": {
                "action": "collection.get",
                "world_pointer": "/items",
                "key_argument_pointer": "/id",
                "value_argument_pointer": null,
                "item_key_pointer": "/id",
                "item_value_pointer": null,
                "result_template": null,
                "result_value_pointer": ""
            },
            "store.raw": {
                "action": "world.read",
                "world_pointer": "/raw",
                "key_argument_pointer": null,
                "value_argument_pointer": null,
                "item_key_pointer": null,
                "item_value_pointer": null,
                "result_template": null,
                "result_value_pointer": ""
            }
        },
        "steps": [
            { "id": "s1", "op": "run", "input": {}, "checks": { "1": [["result", "/ok", "=", true]] } }
        ]
    });
    let errs_col = validate_scenario_simulation(&col_vs_world);
    assert!(
        errs_col
            .iter()
            .any(|e| e.message().contains("store.list") && e.message().contains("conflicts with")),
        "collection.* vs world.read on same root must be rejected: {errs_col:?}"
    );

    let kv_with_port = json!({
        "initial_world": { "kv": {}, "log": [] },
        "simulation": {
            "fs.read": kv_binding("/kv"),
            "fs.write": { "action": "port.write", "world_pointer": "/log", "result_template": null }
        },
        "steps": [
            { "id": "s1", "op": "run", "input": {}, "checks": { "1": [["result", "/ok", "=", true]] } }
        ]
    });
    let errs_ok = validate_scenario_simulation(&kv_with_port);
    assert!(
        errs_ok.is_empty(),
        "key-value.* + port.write on external port must remain valid: {errs_ok:?}"
    );
}

#[test]
fn null_step_override_in_parity_matches_validator_and_retains_top_level_binding() {
    // A `null` step override is structurally invalid and MUST NOT erase the top-level
    // `port.write` binding in `scenario_parity`.
    let doc = json!({
        "initial_world": { "events": [] },
        "simulation": {
            "audit.log": {
                "action": "port.write",
                "world_pointer": "/events",
                "result_template": null
            }
        },
        "steps": [
            {
                "id": "s1",
                "op": "emit",
                "input": {},
                "simulation_overrides": [
                    {
                        "operation": "audit.log",
                        "criterion_id": "1",
                        "failure_quote": "null override",
                        "reason": "test null override retention",
                        "binding": null
                    }
                ],
                "checks": {
                    "1": [["world", "/events", "count", 1]]
                }
            }
        ]
    });
    let mut findings = Vec::new();
    collect_scenario_parity_findings(
        &doc,
        "tests/null_override.json",
        &HashSet::new(),
        None,
        &mut |_| None,
        &mut findings,
    );
    assert!(
        !findings
            .iter()
            .any(|f| f.code() == CODE_UNBACKED_WORLD_MUTATION),
        "null override must not strip top-level port.write in parity: {findings:?}"
    );
}

#[test]
fn json_line_map_section_scoping_dotted_keys_compile_failure_and_entry_missing_hints() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    git(root, &["init", "-q"]);
    fs::create_dir_all(root.join("prompts")).unwrap();
    fs::create_dir_all(root.join("user_stories")).unwrap();
    fs::create_dir_all(root.join("tests")).unwrap();
    fs::write(
        root.join("prompts/orders.prompt.md"),
        "# Orders\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| create | `{}` | `{ ok: bool }` |\n",
    )
    .unwrap();

    // Case A: Step `input` contains the same bad pointer string `"bad/ptr"` on line 7, while
    // `checks` uses `"bad/ptr"` on line 10. Lint MUST report line 10 (inside `checks`), NOT line 7!
    fs::write(
        root.join("user_stories/section_scope.md"),
        "# Section Scope\n\n## Acceptance criteria\n\n1. Runs.\n",
    )
    .unwrap();
    let section_json = "{\n  \"entry_path\": \"prompts/orders.prompt.md\",\n  \"steps\": [\n    {\n      \"id\": \"s1\",\n      \"op\": \"create\",\n      \"input\": { \"sample\": \"bad/ptr\" },\n      \"checks\": {\n        \"1\": [\n          [\"result\", \"bad/ptr\", \"=\", true]\n        ]\n      }\n    }\n  ]\n}\n";
    fs::write(root.join("tests/section_scope.json"), section_json).unwrap();

    // Case B: Literal dotted key `"a.b"` on line 4 must NOT collide with nested `a -> b` on line 8!
    fs::write(
        root.join("user_stories/dotted_key.md"),
        "# Dotted Key\n\n## Acceptance criteria\n\n1. Runs.\n",
    )
    .unwrap();
    let dotted_json = "{\n  \"entry_path\": \"prompts/orders.prompt.md\",\n  \"simulation\": {\n    \"a.b\": {\n      \"action\": \"world.read\",\n      \"world_pointer\": \"/ok\",\n      \"result_template\": { \"v\": null },\n      \"result_value_pointer\": \"/v\"\n    },\n    \"a\": {\n      \"b\": 1\n    }\n  },\n  \"steps\": [\n    {\n      \"id\": \"s1\",\n      \"op\": \"create\",\n      \"input\": {},\n      \"checks\": {\n        \"1\": [[\"result\", \"/ok\", \"=\", true]]\n      }\n    }\n  ]\n}\n";
    fs::write(root.join("tests/dotted_key.json"), dotted_json).unwrap();

    // Case C: Top-level `entry_path` typo on line 2 (NOT step line 5) AND non-`.prompt.md` path
    // `prompts/app.md` must NOT suggest `Create "prompts/app.md"` or an unrelated prompt.
    fs::write(
        root.join("user_stories/top_entry.md"),
        "# Top Entry\n\n## Acceptance criteria\n\n1. Runs.\n",
    )
    .unwrap();
    let top_entry_json = "{\n  \"entry_path\": \"prompts/app.md\",\n  \"steps\": [\n    {\n      \"id\": \"s1\",\n      \"op\": \"create\",\n      \"input\": {},\n      \"checks\": {\n        \"1\": [[\"result\", \"/ok\", \"=\", true]]\n      }\n    }\n  ]\n}\n";
    fs::write(root.join("tests/top_entry.json"), top_entry_json).unwrap();

    // Case D: Authored text preserved on compile failure (invalid pointer on line 8 -> real line, not 1)
    // and `ScenarioRefusal` hint propagated through preflight `preflight_test_problems`.
    fs::write(
        root.join("user_stories/compile_fail.md"),
        "# Compile Fail\n\n## Acceptance criteria\n\n1. Runs.\n",
    )
    .unwrap();
    let compile_fail_json = "{\n  \"entry_path\": \"prompts/orders.prompt.md\",\n  \"steps\": [\n    {\n      \"id\": \"s1\",\n      \"op\": \"create\",\n      \"checks\": {\n        \"1\": [[\"result\", \"no_leading_slash\", \"=\", true]]\n      }\n    }\n  ]\n}\n";
    fs::write(root.join("tests/compile_fail.json"), compile_fail_json).unwrap();

    let run_lint_json = |target: &str| -> Value {
        let mut stdout = String::new();
        let mut stderr = String::new();
        let words = vec![target.to_string()];
        let req = LocalLintRequest {
            cwd: root,
            words: &words,
            json: true,
            diff: None,
            base_ref: None,
            include_svg: false,
        };
        let _ = run_local_lint_buffered_with_opts(
            &req,
            LocalLintOptions {
                no_git: true,
                no_fix: true,
                ..LocalLintOptions::default()
            },
            &mut stdout,
            &mut stderr,
        );
        serde_json::from_str(&stdout).unwrap_or_else(|e| panic!("{e}\nstdout={stdout}"))
    };

    // Assert Case A: line 10 (inside checks), NOT line 7 (inside input).
    let sec_doc = run_lint_json("tests/section_scope.json");
    let sec_finding = sec_doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["code"] == "invalid-check")
        .unwrap_or_else(|| panic!("expected invalid-check: {sec_doc}"));
    assert_eq!(sec_finding["line"], json!(10), "{sec_finding}");

    // Assert Case B: `simulation.a` invalid binding points to line 8 (key `"a"`), NOT line 4 (`"a.b"`).
    let dot_doc = run_lint_json("tests/dotted_key.json");
    let dot_finding = dot_doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["code"] == "invalid-simulation-binding")
        .unwrap_or_else(|| panic!("expected invalid-simulation-binding: {dot_doc}"));
    assert_eq!(dot_finding["line"], json!(10), "{dot_finding}");

    // Assert Case C: top-level `entry_path` reported on line 2 (NOT line 5), and hint does not say
    // `Create "prompts/app.md"` or suggest unrelated `prompts/orders.prompt.md`.
    let top_doc = run_lint_json("tests/top_entry.json");
    let top_finding = top_doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["code"] == "entry-missing")
        .unwrap_or_else(|| panic!("expected entry-missing: {top_doc}"));
    assert_eq!(top_finding["line"], json!(2), "{top_finding}");
    let top_problems = top_doc["problems"].to_string();
    assert!(
        !top_problems.contains("Create \"prompts/app.md\""),
        "non-.prompt.md path must not suggest creating .md: {top_problems}"
    );
    assert!(
        top_problems.contains(".prompt.md"),
        "expected .prompt.md suffix guidance: {top_problems}"
    );
    assert!(
        !top_problems.contains("prompts/orders.prompt.md"),
        "unrelated prompt must not be suggested for app.md: {top_problems}"
    );

    // Assert Case D: compile-failing scenario retains authored text so line is 8 (not 1), and
    // preflight `preflight_test_problems` preserves the refusal hint.
    let cf_doc = run_lint_json("tests/compile_fail.json");
    let cf_finding = cf_doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["code"] == "invalid-check")
        .unwrap_or_else(|| panic!("expected invalid-check: {cf_doc}"));
    assert_eq!(cf_finding["line"], json!(8), "{cf_finding}");

    let found = pdd_core::discovery::discover_project(root, true).unwrap();
    let test = found
        .tests()
        .iter()
        .find(|t| t.path() == "tests/compile_fail.json")
        .expect("compile_fail test");
    let (problems, _warnings) = pdd_core::discovery::preflight_test_problems(&found, test);
    assert!(
        problems.iter().any(|p| p.hint().is_some()),
        "preflight must preserve ScenarioRefusal hint: {problems:?}"
    );
}

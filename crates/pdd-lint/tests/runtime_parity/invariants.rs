//! P2 Automated Anti-Regression Invariant Suites for `pdd-lint`:
//! 1. Differential `CheckOp` test across ALL 16 canonical operators (`pdd-core` evaluator vs `pdd-lint`).
//! 2. Docs, skills & `pdd vector export` as fixtures (zero false errors).
//! 3. Fix-loop & `lint_suppress` / `<!-- pdd-lint-disable -->` end-to-end test (including wire strip!).
//! 4. Warning-limit / `--fail-on-warning` & `$seed` diff-scope invariants.

use pdd_core::discovery::{
    discover_project_with_files,
    story_plan::{plan_for_lint, PlanOptions},
};
use pdd_core::scenario::criterion_content_id;
use pdd_core::scenario::evaluate::{
    evaluate_code_check, evaluate_world_check_static, CheckOp, StaticVerdict, StepObservation,
};
use pdd_core::scenario::exact_json::{parse_exact_json, ExactValue};
use pdd_lint::runner::{run_local_lint_buffered_with_warning_limit, LocalLintRequest};
use pdd_lint::vector_export::{export_formal_vectors, VectorExportOptions};
use serde_json::{json, Value};
use std::fs;
use std::path::Path;

fn write(root: &Path, rel: &str, content: &str) {
    let full = root.join(rel);
    fs::create_dir_all(full.parent().unwrap()).unwrap();
    fs::write(full, content).unwrap();
}

fn run_lint(root: &Path, max_warnings: Option<usize>) -> (i32, Value) {
    let mut req = LocalLintRequest::new(root, &[]);
    req.json = true;
    let (mut out, mut err) = (String::new(), String::new());
    let code = run_local_lint_buffered_with_warning_limit(&req, max_warnings, &mut out, &mut err);
    let doc: Value = serde_json::from_str(&out)
        .unwrap_or_else(|e| panic!("invalid lint json: {e}\nout={out}\nerr={err}"));
    (code, doc)
}

/// Suite 1: Differential `CheckOp` invariant across ALL 16 canonical operators + modifiers.
/// Invariant: whenever `pdd_core::scenario::evaluate::evaluate_code_check` returns `"passed"`
/// on an unchanged world, `evaluate_world_check_static` returns `Holds` AND offline `pdd lint`
/// emits 0 `unbacked-world-mutation` findings.
#[test]
fn suite1_differential_all_16_check_ops_never_false_positive_on_unchanged_world() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    let world_json = r#"{
        "n": 5,
        "whole_float": 5.0,
        "big": 18446744073709551616,
        "other_n": 5,
        "text": "Hello café",
        "arr": [1, 2],
        "empty": [],
        "json_blob": "{\"version\":\"1.0.0\",\"n\":2}",
        "rel": {"a": 3, "b": 4, "total": 7}
    }"#;
    let world_exact = parse_exact_json(world_json).unwrap();
    let empty_input = ExactValue::Object(Vec::new());

    // One passing check for EVERY ONE of the 16 canonical CheckOp variants (plus modifiers).
    let checks: Vec<(CheckOp, Value)> = vec![
        (
            CheckOp::Equals,
            json!({"target": "world", "path": "/whole_float", "op": "equals", "value": 5}),
        ),
        (
            CheckOp::Equals,
            json!({"target": "world", "path": "/json_blob", "json_path": "/version", "op": "equals", "value": "1.0.0"}),
        ),
        (
            CheckOp::Equals,
            json!({"target": "world", "path": "/n", "op": "equals", "ref_target": "world", "ref_path": "/other_n"}),
        ),
        (
            CheckOp::NotEquals,
            json!({"target": "world", "path": "/n", "op": "not_equals", "value": 9}),
        ),
        (
            CheckOp::OneOf,
            json!({"target": "world", "path": "/n", "op": "one_of", "value": [3, 5, 7]}),
        ),
        (
            CheckOp::AllIn,
            json!({"target": "world", "path": "/arr", "op": "all_in", "value": [1, 2, 3]}),
        ),
        (
            CheckOp::Contains,
            json!({"target": "world", "path": "/text", "op": "contains", "value": "café"}),
        ),
        (
            CheckOp::NotContains,
            json!({"target": "world", "path": "/text", "op": "not_contains", "value": "secret"}),
        ),
        (
            CheckOp::EqualsIgnoreCase,
            json!({"target": "world", "path": "/text", "op": "equals_ignore_case", "value": "HELLO CAFÉ"}),
        ),
        (
            CheckOp::Exists,
            json!({"target": "world", "path": "/n", "op": "exists", "value": true}),
        ),
        (
            CheckOp::Exists,
            json!({"target": "world", "path": "/absent", "op": "exists", "value": false}),
        ),
        (
            CheckOp::Count,
            json!({"target": "world", "path": "/empty", "op": "count", "value": 0}),
        ),
        (
            CheckOp::Count,
            json!({"target": "world", "path": "/text", "op": "count", "value": 10}),
        ),
        (
            CheckOp::AtLeast,
            json!({"target": "world", "path": "/arr", "op": "at_least", "measure": "length", "value": 2}),
        ),
        (
            CheckOp::AtMost,
            json!({"target": "world", "path": "/arr", "op": "at_most", "measure": "length", "value": 2}),
        ),
        (
            CheckOp::Lt,
            json!({"target": "world", "path": "/n", "op": "lt", "value": 6}),
        ),
        (
            CheckOp::Lte,
            json!({"target": "world", "path": "/n", "op": "lte", "value": 5}),
        ),
        (
            CheckOp::Gt,
            json!({"target": "world", "path": "/n", "op": "gt", "value": 4}),
        ),
        (
            CheckOp::Gte,
            json!({"target": "world", "path": "/n", "op": "gte", "value": 5}),
        ),
        (
            CheckOp::IntegerRelation,
            json!({
                "target": "world",
                "path": "/rel",
                "op": "integer_relation",
                "value": {
                    "compare": "eq",
                    "left": {"field": "/total"},
                    "right": {"sum": [{"field": "/a"}, {"field": "/b"}]}
                }
            }),
        ),
    ];

    // Verify we covered ALL 16 canonical operators!
    for op in CheckOp::ALL {
        assert!(
            checks.iter().any(|(c, _)| c == op),
            "differential test missing operator {:?}",
            op
        );
    }

    let story_path = "user_stories/all-ops.md";
    let story_text = "All 16 operators pass on an unchanged world.";
    let cid = criterion_content_id(story_text, story_path);
    let mut compiled_checks = Vec::new();
    for (expected_op, mut chk) in checks {
        assert_eq!(
            chk["op"].as_str(),
            Some(expected_op.as_str()),
            "differential check JSON op must match its CheckOp variant"
        );
        chk["criterion_id"] = json!(cid);
        let exact_chk = parse_exact_json(&chk.to_string()).unwrap();
        let obs = StepObservation {
            result: None,
            error: None,
            has_error: false,
            input: &empty_input,
            world: Some(&world_exact),
            calls: None,
            world_available: true,
            calls_available: false,
        };
        let eval_res = evaluate_code_check(&exact_chk, &obs);
        assert_eq!(eval_res.status, "passed", "runtime eval failed for {chk}");
        assert_eq!(
            evaluate_world_check_static(&exact_chk, &world_exact, Some(&empty_input)),
            StaticVerdict::Holds,
            "static verdict disagreed with runtime evaluator for {chk}"
        );
        compiled_checks.push(chk);
    }

    // Also include arbitrary-precision integer > u64::MAX check via raw text!
    write(
        root,
        "prompts/app.prompt.md",
        "# App\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `check` | `{}` | `{ ok: bool }` |\n",
    );
    write(
        root,
        story_path,
        &format!("# All Ops\n\n## Acceptance criteria\n\n1. {story_text}\n"),
    );
    write(root, "contracts/seed-world.json", world_json);

    let checks_json = serde_json::to_string(&compiled_checks).unwrap();
    let big_check = format!(
        r#"{{"criterion_id":"{cid}","target":"world","path":"/big","op":"equals","value":18446744073709551616}}"#
    );
    let all_checks_raw = format!("{},{big_check}]", &checks_json[..checks_json.len() - 1]);
    let v1_raw = format!(
        r#"{{
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": "{story_path}",
            "initial_world": {{"$seed": "contracts/seed-world.json"}},
            "criteria": [{{"id": "{cid}", "text": "{story_text}"}}],
            "simulation": {{"clock.now": {{"action": "clock.now", "result_template": null, "result_value_pointer": ""}}}},
            "steps": [{{
                "step_id": "all-16",
                "entry_path": "prompts/app.prompt.md",
                "operation": "check",
                "input": {{}},
                "checks": {all_checks_raw}
            }}]
        }}"#
    );
    write(root, "tests/all-ops.json", &v1_raw);

    let (status, doc) = run_lint(root, Some(0));
    assert_eq!(
        status, 0,
        "all 16 unchanged ops must exit 0 even with --fail-on-warning: {doc:#}"
    );
    let muts: Vec<&Value> = doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "unbacked-world-mutation")
        .collect();
    assert!(
        muts.is_empty(),
        "expected 0 unbacked-world-mutation findings: {muts:#?}"
    );

    // Negative control: every single one of the 16 canonical CheckOp variants MUST evaluate to
    // runtime `failed` AND static `StaticVerdict::CannotHold` AND trigger `unbacked-world-mutation`
    // when contradicted against the same initial world!
    let failing_checks: Vec<(CheckOp, Value)> = vec![
        (
            CheckOp::Equals,
            json!({"target": "world", "path": "/n", "op": "equals", "value": 999}),
        ),
        (
            CheckOp::NotEquals,
            json!({"target": "world", "path": "/n", "op": "not_equals", "value": 5}),
        ),
        (
            CheckOp::OneOf,
            json!({"target": "world", "path": "/n", "op": "one_of", "value": [1, 2, 3]}),
        ),
        (
            CheckOp::AllIn,
            json!({"target": "world", "path": "/arr", "op": "all_in", "value": [1, 99]}),
        ),
        (
            CheckOp::Contains,
            json!({"target": "world", "path": "/text", "op": "contains", "value": "missing"}),
        ),
        (
            CheckOp::NotContains,
            json!({"target": "world", "path": "/text", "op": "not_contains", "value": "café"}),
        ),
        (
            CheckOp::EqualsIgnoreCase,
            json!({"target": "world", "path": "/text", "op": "equals_ignore_case", "value": "DIFFERENT"}),
        ),
        (
            CheckOp::Exists,
            json!({"target": "world", "path": "/absent", "op": "exists", "value": true}),
        ),
        (
            CheckOp::Count,
            json!({"target": "world", "path": "/empty", "op": "count", "value": 99}),
        ),
        (
            CheckOp::AtLeast,
            json!({"target": "world", "path": "/arr", "op": "at_least", "measure": "length", "value": 99}),
        ),
        (
            CheckOp::AtMost,
            json!({"target": "world", "path": "/arr", "op": "at_most", "measure": "length", "value": 1}),
        ),
        (
            CheckOp::Lt,
            json!({"target": "world", "path": "/n", "op": "lt", "value": 1}),
        ),
        (
            CheckOp::Lte,
            json!({"target": "world", "path": "/n", "op": "lte", "value": 1}),
        ),
        (
            CheckOp::Gt,
            json!({"target": "world", "path": "/n", "op": "gt", "value": 99}),
        ),
        (
            CheckOp::Gte,
            json!({"target": "world", "path": "/n", "op": "gte", "value": 99}),
        ),
        (
            CheckOp::IntegerRelation,
            json!({
                "target": "world",
                "path": "/rel",
                "op": "integer_relation",
                "value": {
                    "compare": "eq",
                    "left": {"field": "/total"},
                    "right": {"integer": "999"}
                }
            }),
        ),
    ];
    for op in CheckOp::ALL {
        assert!(
            failing_checks.iter().any(|(c, _)| c == op),
            "failing differential control missing operator {:?}",
            op
        );
    }
    let mut failing_compiled = Vec::new();
    for (expected_op, mut chk) in failing_checks {
        assert_eq!(chk["op"].as_str(), Some(expected_op.as_str()));
        chk["criterion_id"] = json!(cid);
        let exact_chk = parse_exact_json(&chk.to_string()).unwrap();
        let obs = StepObservation {
            result: None,
            error: None,
            has_error: false,
            input: &empty_input,
            world: Some(&world_exact),
            calls: None,
            world_available: true,
            calls_available: false,
        };
        let eval_res = evaluate_code_check(&exact_chk, &obs);
        assert_eq!(
            eval_res.status, "failed",
            "negative runtime eval should fail for {chk}"
        );
        assert!(
            matches!(
                evaluate_world_check_static(&exact_chk, &world_exact, Some(&empty_input)),
                StaticVerdict::CannotHold { .. }
            ),
            "negative static verdict must be CannotHold for {chk}"
        );
        failing_compiled.push(chk);
    }
    let fail_steps: Vec<Value> = failing_compiled
        .into_iter()
        .enumerate()
        .map(|(i, chk)| {
            json!({
                "step_id": format!("fail-op-{i}"),
                "entry_path": "prompts/app.prompt.md",
                "operation": "check",
                "input": {},
                "checks": [chk]
            })
        })
        .collect();
    let (fail_steps_a, fail_steps_b) = fail_steps.split_at(8);
    for (name, chunk) in [
        ("tests/all-ops-fail-a.json", fail_steps_a),
        ("tests/all-ops-fail-b.json", fail_steps_b),
    ] {
        let v1_fail = json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": story_path,
            "initial_world": {"$seed": "contracts/seed-world.json"},
            "criteria": [{"id": cid, "text": story_text}],
            "simulation": {"clock.now": {"action": "clock.now", "result_template": null, "result_value_pointer": ""}},
            "steps": chunk
        });
        write(root, name, &v1_fail.to_string());
    }
    let (fail_status, fail_doc) = run_lint(root, Some(0));
    assert_eq!(
        fail_status, 0,
        "preview findings must not break --fail-on-warning: {fail_doc:#}"
    );
    let fail_muts: Vec<&Value> = fail_doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "unbacked-world-mutation")
        .collect();
    assert_eq!(
        fail_muts.len(),
        16,
        "every single one of the 16 contradicted CheckOp variants must emit unbacked-world-mutation: {fail_muts:#?}"
    );
}

/// Suite 2: Docs, skills & `pdd vector export` output must lint cleanly with zero errors.
#[test]
fn suite2_docs_examples_and_vector_export_output_lint_clean() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    // 2a. `pdd vector export` output with `expect_world` and omitted `simulation`
    let prompt = "# Counter\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `inc` | `{}` | `{ count: int }` |\n";
    let story = "# Counter\n\n## Acceptance criteria\n\n1. Incrementing raises count to 1.\n";
    write(root, "prompts/counter.prompt.md", prompt);
    write(root, "user_stories/counter.md", story);

    let formal = json!({
        "schema_version": "pdd.formal-vectors.v1",
        "story_path": "user_stories/counter.md",
        "entry_path": "prompts/counter.prompt.md",
        "initial_world": {"count": 0},
        "cases": [{
            "id": "inc-1",
            "op": "inc",
            "criterion": "1",
            "input": {},
            "expect": {"/count": 1},
            "expect_world": {"/count": 1}
        }]
    });
    let exported = export_formal_vectors(
        &formal,
        &VectorExportOptions {
            output_base_path: "tests/counter.json",
            story_source: Some(story),
            ..VectorExportOptions::default()
        },
    )
    .expect("vector export should succeed");
    assert_eq!(exported.files().len(), 1);
    write(root, exported.files()[0].path(), exported.files()[0].text());

    // 2b. `story-harnesses.md` zero-call negative probe with inline seeded state
    write(
        root,
        "prompts/orders.prompt.md",
        "# Orders\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `cancel` | `{ id: text }` | `{ ok: bool }` | `orders_store.put` |\n\n## External ports\n\n- `orders_store.put`\n",
    );
    write(
        root,
        "user_stories/orders.md",
        "# Orders\n\n## Acceptance criteria\n\n1. **refuse-guest** Guests cannot cancel.\n",
    );
    write(
        root,
        "tests/orders.json",
        &json!({
            "entry_path": "prompts/orders.prompt.md",
            "initial_world": {"orders": {"o1": {"status": "open"}}},
            "simulation": {"clock.now": "clock.now"},
            "steps": [{
                "id": "deny-guest",
                "op": "cancel",
                "input": {"id": "o1"},
                "checks": {
                    "refuse-guest": [
                        ["error", "/code", "=", "unauthorized"],
                        ["calls", "orders_store.put", "=", 0],
                        ["world", "/orders/o1/status", "=", "open"]
                    ]
                }
            }]
        })
        .to_string(),
    );

    // 2c. Real `skills/pdd/references/ui-and-screens.md` Controls range row
    let ws_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let ui_ref = fs::read_to_string(ws_root.join("skills/pdd/references/ui-and-screens.md"))
        .expect("read skills/pdd/references/ui-and-screens.md");
    let board_row = ui_ref
        .lines()
        .find(|line| line.contains("button#cell-0") && line.contains("button#cell-8"))
        .expect(
            "skills/pdd/references/ui-and-screens.md must document button#cell-0 .. button#cell-8",
        );
    write(
        root,
        "prompts/ttt.prompt.md",
        &format!(
            "# TicTacToe\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `render` | `{{}}` | `{{ html: text }}` |\n| `handle_event` | `{{ event: object }}` | `{{ html: text }}` |\n\n## Controls\n\n| Control | Element | Event | Reads | Notes |\n|---|---|---|---|---|\n{board_row}\n"
        ),
    );
    write(
        root,
        "user_stories/ttt.md",
        "# TicTacToe\n\n## Acceptance criteria\n\n1. **click-center** Center cell works.\n",
    );
    write(
        root,
        "tests/ttt.json",
        &json!({
            "entry_path": "prompts/ttt.prompt.md",
            "steps": [
                {
                    "id": "open",
                    "op": "render",
                    "input": {"state": {}},
                    "checks": {
                        "click-center": [["html_exists", "button#cell-0", true]]
                    }
                },
                {
                    "id": "click-4",
                    "op": "handle_event",
                    "input": {"event": {"kind": "button", "target": "cell-4"}},
                    "checks": {
                        "click-center": [["html_exists", "button#cell-4", true]]
                    }
                }
            ]
        })
        .to_string(),
    );

    let (status, doc) = run_lint(root, Some(0));
    assert_eq!(
        status, 0,
        "docs/skills/vector-export fixtures must exit 0 even with --fail-on-warning: {doc:#}"
    );
    let non_legacy: Vec<&Value> = doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] != "legacy-criteria")
        .collect();
    assert!(
        non_legacy.is_empty(),
        "expected 0 non-legacy findings on docs/skills/vector-export fixtures: {non_legacy:#?}"
    );

    // 2d. Parse, compile, AND lint EVERY real scenario JSON block straight out of
    //     `skills/pdd/references/story-harnesses.md` so live documentation drifts cannot
    //     silently introduce malformed JSON, invalid operators, or blocking parity regressions.
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let harnesses_doc =
        std::fs::read_to_string(repo_root.join("skills/pdd/references/story-harnesses.md"))
            .expect("read story-harnesses.md");
    let mut linted_scenario_blocks = 0usize;
    let mut in_json_fence = false;
    let mut buf = String::new();
    for line in harnesses_doc.lines() {
        let trimmed = line.trim();
        if !in_json_fence {
            if trimmed == "```json" {
                in_json_fence = true;
                buf.clear();
            }
        } else if trimmed == "```" {
            in_json_fence = false;
            let val: Value = serde_json::from_str(&buf).unwrap_or_else(|err| {
                panic!(
                    "malformed ```json block in skills/pdd/references/story-harnesses.md: {err}\n{buf}"
                )
            });
            if val.get("steps").and_then(Value::as_array).is_some()
                || val.get("schema_version").and_then(Value::as_str)
                    == Some("prompt-runtime.program-scenario.v1")
            {
                linted_scenario_blocks += 1;
                let doc_dir = tempfile::tempdir().unwrap();
                let dr = doc_dir.path();
                let entry_path = val
                    .get("entry_path")
                    .and_then(Value::as_str)
                    .unwrap_or("prompts/app.prompt.md");
                // Synthesize matching prompt & Story from the real doc block's steps/criteria/ports.
                let mut ops = std::collections::BTreeSet::new();
                let mut criteria = std::collections::BTreeSet::new();
                if let Some(steps) = val.get("steps").and_then(Value::as_array) {
                    for s in steps {
                        if let Some(op) = s
                            .get("op")
                            .or_else(|| s.get("operation"))
                            .and_then(Value::as_str)
                        {
                            ops.insert(op.to_string());
                        }
                        if let Some(chk_map) = s.get("checks").and_then(Value::as_object) {
                            for k in chk_map.keys() {
                                criteria.insert(k.clone());
                            }
                        }
                    }
                }
                let mut ports = Vec::new();
                if let Some(sim) = val.get("simulation").and_then(Value::as_object) {
                    for k in sim.keys() {
                        ports.push(format!("`{k}`"));
                    }
                }
                let calls_cell = if ports.is_empty() {
                    "—".to_string()
                } else {
                    ports.join(", ")
                };
                let mut prompt_md = String::from(
                    "# Doc Example\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n",
                );
                for op in &ops {
                    prompt_md.push_str(&format!("| `{op}` | Object | Object | {calls_cell} |\n"));
                }
                if !ports.is_empty() {
                    prompt_md.push_str("\n## External ports\n\n");
                    for p in &ports {
                        prompt_md.push_str(&format!("- {p}\n"));
                    }
                }
                let mut story_md =
                    String::from("# Doc Example Story\n\n## Acceptance criteria\n\n");
                for (i, cid) in criteria.iter().enumerate() {
                    story_md.push_str(&format!("{}. **{cid}** Passes doc check.\n", i + 1));
                }
                write(dr, entry_path, &prompt_md);
                write(dr, "user_stories/doc-example.md", &story_md);
                write(dr, "tests/doc-example.json", &buf);
                let (doc_status, doc_json) = run_lint(dr, Some(0));
                assert_eq!(
                    doc_status, 0,
                    "published doc scenario block #{linted_scenario_blocks} from story-harnesses.md must compile & pass offline lint with --fail-on-warning: {doc_json:#}"
                );
            }
        } else {
            buf.push_str(line);
            buf.push('\n');
        }
    }
    assert!(
        linted_scenario_blocks >= 2,
        "expected >= 2 real scenario JSON blocks compiled & linted from skills/pdd/references/story-harnesses.md, got {linted_scenario_blocks}"
    );
}

/// Suite 3: Fix-loop & `lint_suppress` / `<!-- pdd-lint-disable -->` end-to-end test.
/// Proves `lint_suppress` compiles cleanly in BOTH Short JSON and canonical v1, strips from
/// compiled/hosted wire documents, and `<!-- pdd-lint-disable -->` ignores fenced code blocks.
#[test]
fn suite3_lint_suppress_and_markdown_directives_work_end_to_end_and_strip_wire_metadata() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    // Prompt with fenced `<!-- pdd-lint-disable all -->` that MUST NOT suppress real findings!
    let fenced_prompt = "# Work\n\n```html\n<!-- pdd-lint-disable all -->\n```\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{}` | `{ ok: bool }` |\n";
    let story_text = "Work completes.";
    write(root, "prompts/work.prompt.md", fenced_prompt);
    write(
        root,
        "user_stories/work.md",
        &format!("# Work\n\n## Acceptance criteria\n\n1. **work-done** {story_text}\n"),
    );

    // Trigger `unbacked-world-mutation` without suppression -> fenced directive MUST NOT hide it!
    let unsuppressed_short = json!({
        "entry_path": "prompts/work.prompt.md",
        "initial_world": {"items": []},
        "simulation": {"clock.now": "clock.now"},
        "steps": [{
            "id": "mutate",
            "op": "run",
            "input": {},
            "checks": {"work-done": [["world", "/items", "count", 1]]}
        }]
    });
    write(root, "tests/work.json", &unsuppressed_short.to_string());
    let (s_raw, d_raw) = run_lint(root, Some(0));
    assert_eq!(
        s_raw, 0,
        "preview warning must not fail --fail-on-warning: {d_raw:#}"
    );
    assert!(
        d_raw["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "unbacked-world-mutation"),
        "fenced <!-- pdd-lint-disable all --> MUST NOT silence unbacked-world-mutation: {d_raw:#}"
    );

    // Now apply scenario-level `lint_suppress` in Short JSON -> compiles cleanly, suppresses finding,
    // AND is stripped from `compiled` and `hosted_document()`!
    let mut suppressed_short = unsuppressed_short.clone();
    suppressed_short["lint_suppress"] = json!(["unbacked-world-mutation"]);
    write(root, "tests/work.json", &suppressed_short.to_string());
    let (s_sup, d_sup) = run_lint(root, Some(0));
    assert_eq!(s_sup, 0, "{d_sup:#}");
    assert!(
        d_sup["findings"].as_array().unwrap().is_empty(),
        "Short JSON lint_suppress must compile cleanly and suppress finding: {d_sup:#}"
    );

    // Inspect story plan directly to prove `lint_suppress` NEVER leaks to compiled / hosted wire doc!
    let vis_files = vec![
        "prompts/work.prompt.md".to_string(),
        "user_stories/work.md".to_string(),
        "tests/work.json".to_string(),
    ];
    let found = discover_project_with_files(root, Some(&vis_files), true).unwrap();
    let selected: Vec<_> = found.tests().iter().collect();
    let plan = plan_for_lint(
        &found,
        &selected,
        PlanOptions {
            include_documents: true,
            ..PlanOptions::default()
        },
    );
    let planned = plan.files.get("tests/work.json").unwrap();
    assert_eq!(planned.lint_suppress(), vec!["unbacked-world-mutation"]);
    let compiled_str = planned.compiled.as_deref().unwrap();
    assert!(
        !compiled_str.contains("lint_suppress"),
        "compiled v1 must strip lint_suppress: {compiled_str}"
    );
    let hosted_str = planned.hosted_document().unwrap();
    assert!(
        !hosted_str.contains("lint_suppress"),
        "hosted wire document must NEVER contain lint_suppress: {hosted_str}"
    );

    // Now test `pdd_lint_suppress` in canonical v1 (`step_id`)!
    write(
        root,
        "user_stories/work.md",
        &format!("# Work\n\n## Acceptance criteria\n\n1. {story_text}\n"),
    );
    let cid = criterion_content_id(story_text, "user_stories/work.md");
    let suppressed_v1 = json!({
        "schema_version": "prompt-runtime.program-scenario.v1",
        "story_path": "user_stories/work.md",
        "pdd_lint_suppress": ["unbacked-world-mutation"],
        "initial_world": {"items": []},
        "criteria": [{"id": cid, "text": story_text}],
        "simulation": {
            "clock.now": {"action": "clock.now", "result_template": null, "result_value_pointer": ""}
        },
        "steps": [{
            "step_id": "mutate-v1",
            "entry_path": "prompts/work.prompt.md",
            "operation": "run",
            "input": {},
            "checks": [{
                "criterion_id": cid,
                "target": "world",
                "path": "/items",
                "op": "count",
                "value": 1
            }]
        }]
    });
    write(root, "tests/work.json", &suppressed_v1.to_string());
    let (s_v1, d_v1) = run_lint(root, Some(0));
    assert_eq!(s_v1, 0, "{d_v1:#}");
    let v1_non_legacy: Vec<&Value> = d_v1["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] != "legacy-criteria")
        .collect();
    assert!(
        v1_non_legacy.is_empty(),
        "canonical v1 pdd_lint_suppress must compile and suppress finding: {v1_non_legacy:#?}"
    );
    let found_v1 = discover_project_with_files(root, Some(&vis_files), true).unwrap();
    let sel_v1: Vec<_> = found_v1.tests().iter().collect();
    let plan_v1 = plan_for_lint(
        &found_v1,
        &sel_v1,
        PlanOptions {
            include_documents: true,
            ..PlanOptions::default()
        },
    );
    let hosted_v1 = plan_v1
        .files
        .get("tests/work.json")
        .unwrap()
        .hosted_document()
        .unwrap();
    assert!(
        !hosted_v1.contains("pdd_lint_suppress"),
        "hosted v1 wire doc must strip pdd_lint_suppress: {hosted_v1}"
    );

    // Real (non-fenced) `<!-- pdd-lint-disable unbacked-world-mutation -->` on step's entry prompt silences it!
    write(
        root,
        "user_stories/work.md",
        &format!("# Work\n\n## Acceptance criteria\n\n1. **work-done** {story_text}\n"),
    );
    write(
        root,
        "prompts/work.prompt.md",
        "<!-- pdd-lint-disable unbacked-world-mutation -->\n# Work\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{}` | `{ ok: bool }` |\n",
    );
    write(root, "tests/work.json", &unsuppressed_short.to_string());
    let (s_dir, d_dir) = run_lint(root, Some(0));
    assert_eq!(s_dir, 0, "{d_dir:#}");
    assert!(
        d_dir["findings"].as_array().unwrap().is_empty(),
        "non-fenced <!-- pdd-lint-disable --> must silence finding: {d_dir:#}"
    );
}

/// Suite 4: Preview rules never break `--fail-on-warning`, opt-in `"error"` works,
/// and editing an external `$seed` file selects dependent scenarios in `--diff` scope.
#[test]
fn suite4_preview_warning_limit_and_seed_diff_scope() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    assert!(std::process::Command::new("git")
        .args(["init", "-q"])
        .current_dir(root)
        .status()
        .unwrap()
        .success());
    assert!(std::process::Command::new("git")
        .args(["config", "user.email", "test@example.com"])
        .current_dir(root)
        .status()
        .unwrap()
        .success());
    assert!(std::process::Command::new("git")
        .args(["config", "user.name", "Test"])
        .current_dir(root)
        .status()
        .unwrap()
        .success());

    write(
        root,
        "prompts/app.prompt.md",
        "# App\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{}` | `{ ok: bool }` |\n",
    );
    write(
        root,
        "user_stories/app.md",
        "# App\n\n## Acceptance criteria\n\n1. **ok** Runs.\n",
    );
    write(root, "contracts/seed-world.json", r#"{"items": []}"#);
    write(
        root,
        "tests/app.json",
        &json!({
            "entry_path": "prompts/app.prompt.md",
            "initial_world": {"$seed": "contracts/seed-world.json"},
            "simulation": {"clock.now": "clock.now"},
            "steps": [{
                "id": "s1",
                "op": "run",
                "input": {},
                "checks": {"ok": [["world", "/items", "count", 0]]}
            }]
        })
        .to_string(),
    );

    assert!(std::process::Command::new("git")
        .args(["add", "."])
        .current_dir(root)
        .status()
        .unwrap()
        .success());
    assert!(std::process::Command::new("git")
        .args(["commit", "-q", "-m", "base"])
        .current_dir(root)
        .status()
        .unwrap()
        .success());

    // Modify ONLY `contracts/seed-world.json` so `/items` now has 1 element (making `count 0` fail!)
    write(root, "contracts/seed-world.json", r#"{"items": [1]}"#);

    let mut req = LocalLintRequest::new(root, &[]);
    req.json = true;
    req.diff = Some(Some("HEAD"));
    let (mut out, mut err) = (String::new(), String::new());
    let code = run_local_lint_buffered_with_warning_limit(&req, Some(0), &mut out, &mut err);
    let doc: Value = serde_json::from_str(&out).unwrap();
    // Diff scope MUST have picked up `tests/app.json` via `$seed` dependency!
    assert_eq!(
        doc["counts"]["tests"], 1,
        "diff scope must select scenario referencing modified $seed: {doc:#}"
    );
    assert!(
        doc["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "unbacked-world-mutation" && f["severity"] == "warn"),
        "expected preview unbacked-world-mutation warning: {doc:#}"
    );
    assert_eq!(
        code, 0,
        "preview-stage warning must NOT fail --fail-on-warning: {doc:#}"
    );

    // Explicit opt-in promotion to `"error"` via `pdd.json` MUST make lint exit 1!
    write(
        root,
        "pdd.json",
        r#"{"lint":{"rules":{"unbacked-world-mutation":"error"}}}"#,
    );
    let (mut out_err, mut err_err) = (String::new(), String::new());
    let code_err =
        run_local_lint_buffered_with_warning_limit(&req, Some(0), &mut out_err, &mut err_err);
    let doc_err: Value = serde_json::from_str(&out_err).unwrap();
    assert_eq!(
        code_err, 1,
        "explicit promotion of unbacked-world-mutation to error must exit 1: {doc_err:#}"
    );
    assert!(
        doc_err["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "unbacked-world-mutation" && f["severity"] == "error"),
        "expected promoted error severity: {doc_err:#}"
    );

    // Also prove editing a seed JSON file living under `tests/` referenced via `seeds.base.$seed`
    // selects the dependent scenario in `--diff`!
    write(root, "pdd.json", r#"{}"#);
    write(root, "tests/seed-world.json", r#"{"items": []}"#);
    write(
        root,
        "tests/app.json",
        &json!({
            "entry_path": "prompts/app.prompt.md",
            "seeds": {"base": {"$seed": "tests/seed-world.json"}},
            "initial_world": {"$use": "base"},
            "simulation": {"clock.now": "clock.now"},
            "steps": [{
                "id": "s1",
                "op": "run",
                "input": {},
                "checks": {"ok": [["world", "/items", "count", 0]]}
            }]
        })
        .to_string(),
    );
    assert!(std::process::Command::new("git")
        .args(["add", "."])
        .current_dir(root)
        .status()
        .unwrap()
        .success());
    assert!(std::process::Command::new("git")
        .args(["commit", "-q", "-m", "tests-seed"])
        .current_dir(root)
        .status()
        .unwrap()
        .success());
    write(root, "tests/seed-world.json", r#"{"items": [42]}"#);
    let (mut out_t, mut err_t) = (String::new(), String::new());
    let code_t = run_local_lint_buffered_with_warning_limit(&req, Some(0), &mut out_t, &mut err_t);
    let doc_t: Value = serde_json::from_str(&out_t).unwrap();
    assert_eq!(code_t, 0, "{doc_t:#}");
    assert_eq!(
        doc_t["counts"]["tests"], 1,
        "editing tests/seed-world.json referenced from seeds.base.$seed must select tests/app.json under --diff: {doc_t:#}"
    );
    assert!(
        doc_t["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "unbacked-world-mutation"),
        "expected unbacked-world-mutation after tests/seed-world.json edit: {doc_t:#}"
    );
}

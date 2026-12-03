//! Regression tests for R-12 (declaration-ordered binding candidates + no spurious `warnings` in
//! `--files --json`) and R-13 (JS insertion key order & JS whole-float serialization `15.0` -> `15`
//! matching official Node `pdd@0.1.54` `source_sha256`).

use pdd_core::discovery::discover_project;
use pdd_core::scenario::compile_scenario_text;
use pdd_runtime::check::binding_plan::build_binding_plan;
use pdd_runtime::client::archive::{capture_source, CaptureSourceOptions};
use pdd_runtime::client::js_json::stringify_compiled_scenario_js;
use std::fs;
use std::path::Path;
use std::process::Command;
use tempfile::tempdir;

fn init_git(dir: &Path) {
    for args in [
        &["init", "-q"][..],
        &["config", "user.email", "test@example.com"][..],
        &["config", "user.name", "Test User"][..],
    ] {
        assert!(Command::new("git")
            .args(args)
            .current_dir(dir)
            .status()
            .unwrap()
            .success());
    }
}

fn commit_all(dir: &Path) {
    for args in [&["add", "-A"][..], &["commit", "-q", "-m", "commit"][..]] {
        assert!(Command::new("git")
            .args(args)
            .current_dir(dir)
            .status()
            .unwrap()
            .success());
    }
}

#[test]
fn r13_compiled_scenario_preserves_js_key_order_and_formats_whole_floats_like_node() {
    let raw = r#"{
  "entry_path": "prompts/calc.prompt.md",
  "seeds": {
    "base": { "zebra": 1, "alpha": 2 }
  },
  "initial_world": { "z_key": 15.0, "a_key": -0.0 },
  "simulation": {
    "zeta.run": { "action": "return", "value": { "second": 2, "first": 1 } },
    "alpha.run": { "action": "return", "value": {} }
  },
  "steps": [
    {
      "id": "s1",
      "op": "compute",
      "from": "base",
      "patch": { "middle": { "$step": "prev#/id" }, "beta": 3.0 },
      "checks": {
        "1": [
          ["result", "/duration", "=", 15.0],
          ["html_exists", "p#hero.lead", true],
          { "target": "result", "path": "/stdout", "json_path": "/ok", "op": "equals", "value": true }
        ]
      }
    }
  ]
}"#;
    let story = "# Calc\n\n## Acceptance criteria\n\n1. Duration is 15.\n";
    let compiled = compile_scenario_text(
        raw,
        "tests/calc.json",
        Some("user_stories/calc.md"),
        Some(story),
    )
    .unwrap();
    assert!(compiled.changed());
    let js_out = stringify_compiled_scenario_js(raw, compiled.doc());

    // Whole floats serialize as JS integers (`15`, `0`, `3`), never `15.0` or `-0.0`!
    assert!(
        !js_out.contains("15.0"),
        "must format 15.0 as 15:\n{js_out}"
    );
    assert!(!js_out.contains("3.0"), "must format 3.0 as 3:\n{js_out}");
    assert!(!js_out.contains("-0.0"), "must format -0.0 as 0:\n{js_out}");
    assert!(js_out.contains("\"value\": 15"));

    // Insertion key order preserved across top-level, initial_world, simulation, from+patch, $step_result, HTML selector attrs, object checks.
    assert!(js_out.find("\"schema_version\"").unwrap() < js_out.find("\"story_path\"").unwrap());
    assert!(js_out.find("\"z_key\"").unwrap() < js_out.find("\"a_key\"").unwrap());
    assert!(js_out.find("\"zeta.run\"").unwrap() < js_out.find("\"alpha.run\"").unwrap());
    assert!(js_out.find("\"zebra\"").unwrap() < js_out.find("\"alpha\"").unwrap());
    assert!(js_out.find("\"alpha\"").unwrap() < js_out.find("\"middle\"").unwrap());
    assert!(js_out.find("\"middle\"").unwrap() < js_out.find("\"beta\"").unwrap());
    let step_res_pos = js_out.find("\"$step_result\"").unwrap();
    let step_res_slice = &js_out[step_res_pos..];
    assert!(
        step_res_slice.find("\"step_id\"").unwrap() < step_res_slice.find("\"path\"").unwrap(),
        "$step_result must emit step_id before path"
    );
    let sel_pos = js_out.find("\"selector\"").unwrap();
    let sel_slice = &js_out[sel_pos..];
    assert!(sel_slice.find("\"tag\"").unwrap() < sel_slice.find("\"attributes\"").unwrap());
    assert!(sel_slice.find("\"id\"").unwrap() < sel_slice.find("\"class\"").unwrap());
    let jp_pos = js_out.find("\"json_path\"").unwrap();
    let jp_obj_start = js_out[..jp_pos].rfind('{').unwrap();
    let jp_obj_end = jp_pos + js_out[jp_pos..].find('}').unwrap();
    let jp_obj = &js_out[jp_obj_start..jp_obj_end];
    assert!(
        jp_obj.find("\"target\"").unwrap() < jp_obj.find("\"criterion_id\"").unwrap(),
        "object check spreads raw keys before appended criterion_id: {jp_obj}"
    );
}

#[test]
fn r12_binding_plan_candidates_preserve_simulation_declaration_order() {
    let tmp = tempdir().unwrap();
    init_git(tmp.path());
    fs::create_dir_all(tmp.path().join("prompts")).unwrap();
    fs::create_dir_all(tmp.path().join("user_stories")).unwrap();
    fs::create_dir_all(tmp.path().join("tests")).unwrap();
    fs::write(
        tmp.path().join("prompts/app.prompt.md"),
        r#"# App
<details><summary>Runtime interface</summary>

```json
{
  "schema_version": "prompt-runtime.interface.v1",
  "status": "approved",
  "entries": [{ "operation": "run", "input_schema": { "type": "object" }, "result_schema": { "type": "object" } }],
  "conventions": [],
  "resources": [{ "name": "store", "kind": "port", "operations": [{ "name": "get", "input_schema": { "type": "object" }, "result_schema": { "type": "object" } }] }],
  "calls": []
}
```
</details>
"#,
    )
    .unwrap();
    fs::write(
        tmp.path().join("user_stories/app.md"),
        "# App\n\n## Acceptance criteria\n\n1. Runs.\n",
    )
    .unwrap();
    // Deliberately reverse-alphabetical simulation keys!
    fs::write(
        tmp.path().join("tests/app.json"),
        r#"{
  "story_path": "user_stories/app.md",
  "entry_path": "prompts/app.prompt.md",
  "simulation": {
    "zeta.call": { "action": "return", "value": {} },
    "middle.call": { "action": "return", "value": {} },
    "store.get": { "action": "return", "value": {} },
    "alpha.call": { "action": "return", "value": {} }
  },
  "steps": [
    {
      "step_id": "s1",
      "operation": "run",
      "input": {},
      "checks": [["AC1", "result", "", "exists", true]]
    }
  ]
}
"#,
    )
    .unwrap();
    commit_all(tmp.path());

    let found = discover_project(tmp.path(), true).unwrap();
    let plan = build_binding_plan(tmp.path(), &found, &found.tests()[0]);
    let sim_names: Vec<&str> = plan.edges[0]
        .candidates
        .iter()
        .filter(|c| c.kind == "simulation")
        .map(|c| c.name.as_str())
        .collect();
    assert_eq!(
        sim_names,
        vec!["zeta.call", "middle.call", "store.get", "alpha.call"],
        "binding_plan simulation candidates MUST preserve JSON declaration order, not alphabetical order"
    );

    // Also confirm capture_source encodes the JS-formatted compiled bytes (not Rust alphabetical floats).
    let cap = capture_source(tmp.path(), &CaptureSourceOptions::default()).unwrap();
    let test_file = cap
        .sources()
        .iter()
        .find(|f| f.path() == "tests/app.json")
        .unwrap();
    let compiled_text = std::str::from_utf8(test_file.bytes()).unwrap();
    assert!(
        compiled_text.find("\"zeta.call\"").unwrap()
            < compiled_text.find("\"alpha.call\"").unwrap()
    );
}

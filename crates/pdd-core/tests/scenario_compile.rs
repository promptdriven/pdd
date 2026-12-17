//! Native Rust tests for the Short JSON Scenario Compiler & criterion binding
//! (porting `test/scenario-compile.test.mjs`, `test/scenario-compile-patch-null.test.mjs`,
//! and `test/issue869-relational-checks.test.mjs`).

use pdd_core::scenario::criteria::{
    classify_explicit_criteria_binding, CriteriaBindingClassification,
};
use pdd_core::scenario::{
    compile_scenario_text, criterion_content_id, extract_story_criteria, needs_scenario_compile,
    V1_SCENARIO_SCHEMA,
};
use serde_json::{json, Value};

const SAMPLE_STORY: &str = "\
# Calculator Story

As a user, I want to add numbers accurately.

## Acceptance criteria

1. Adding 2 and 3 returns 5.
2. Large 64-bit integer 9007199254740993 is preserved exactly.
3. Fee stays at most the input cap.
";

#[test]
fn grouped_named_criteria_keep_their_checks_after_reordering() {
    let scenario = r#"{
        "entry_path": "prompts/echo.prompt.md",
        "steps": [{"op": "echo", "input": {"label": "red"},
            "checks": {"return-red": [["result", "/label", "=", "red"]]}}]
    }"#;
    let compile = |story| {
        compile_scenario_text(
            scenario,
            "tests/echo.json",
            Some("user_stories/echo.md"),
            Some(story),
        )
        .unwrap()
    };
    let before = compile("## Acceptance criteria\n\n1. **return-red** Return red.\n2. **return-blue** Return blue.\n");
    let after = compile("## Acceptance criteria\n\n1. **return-blue** Return blue.\n3. **return-red** Return red.\n");
    assert!(before.refusal().is_none() && after.refusal().is_none());
    assert_eq!(before.doc()["steps"], after.doc()["steps"]);
    let duplicate = compile(
        "## Acceptance criteria\n\n1. **return-red** Return red.\n2. **return-red** Return blue.\n",
    );
    assert_eq!(duplicate.refusal().unwrap().code(), "duplicate-criterion");
    let renamed = compile(
        "## Acceptance criteria\n\n1. **new-red** Return red.\n2. **return-blue** Return blue.\n",
    );
    assert_eq!(renamed.refusal().unwrap().code(), "unknown-criterion");
}

#[test]
fn compiles_short_json_with_symbol_alias_macros_and_exact_64bit_int() {
    let raw = r#"{
  "story_path": "user_stories/calc.md",
  "entry_path": "prompts/calc.prompt.md",
  "seeds": {
    "base_req": { "a": 2, "b": 3, "big": 9007199254740993, "cap_cents": 500 }
  },
  "initial_world": { "currency": "USD" },
  "steps": [
    {
      "step_id": "s1",
      "operation": "add",
      "input": { "$ref": "base_req" },
      "checks": [
        ["AC1", "result", "/sum", "==", 5],
        ["AC2", "result", "/big", "equals", 9007199254740993],
        ["AC3", "result", "/fee_cents", "at_most", 500]
      ]
    }
  ]
}"#;
    let parsed: Value = serde_json::from_str(raw).expect("valid json");
    assert!(needs_scenario_compile(&parsed));

    let compiled = compile_scenario_text(
        raw,
        "tests/calc.json",
        Some("user_stories/calc.md"),
        Some(SAMPLE_STORY),
    )
    .expect("compile ok");
    assert!(
        compiled.refusal().is_none(),
        "refusal: {:?}",
        compiled.refusal()
    );
    assert!(compiled.changed());

    let doc = compiled.doc();
    assert_eq!(doc["schema_version"], V1_SCENARIO_SCHEMA);
    assert_eq!(doc["story_path"], "user_stories/calc.md");

    let criteria = doc["criteria"].as_array().expect("criteria array");
    assert_eq!(criteria.len(), 3);
    assert_eq!(criteria[0]["text"], "Adding 2 and 3 returns 5.");

    let step = &doc["steps"][0];
    assert_eq!(step["entry_path"], "prompts/calc.prompt.md");
    assert_eq!(step["input"]["a"], 2);
    assert_eq!(step["input"]["big"].as_u64(), Some(9_007_199_254_740_993));

    let checks = step["checks"].as_array().expect("checks array");
    assert_eq!(checks.len(), 3);
    assert_eq!(checks[0]["op"], "equals");
    assert_eq!(checks[0]["value"], 5);
    assert_eq!(checks[1]["op"], "equals");
    assert_eq!(checks[1]["value"].as_u64(), Some(9_007_199_254_740_993));
    assert_eq!(checks[2]["op"], "at_most");
    assert_eq!(checks[2]["value"], 500);
}

#[test]
fn preserves_json_pointer_ref_while_expanding_declared_seed_ref() {
    let raw = r#"{
  "story_path": "user_stories/calc.md",
  "entry_path": "prompts/calc.prompt.md",
  "seeds": {
    "payload": { "x": 10 }
  },
  "steps": [
    {
      "step_id": "s1",
      "operation": "inspect",
      "input": {
        "seeded": { "$ref": "payload" },
        "pointer": { "$ref": "/state/counter" }
      },
      "checks": [
        ["AC1", "result", "/ok", "==", true]
      ]
    }
  ]
}"#;
    let compiled = compile_scenario_text(
        raw,
        "tests/calc.json",
        Some("user_stories/calc.md"),
        Some(SAMPLE_STORY),
    )
    .expect("compile ok");
    assert!(
        compiled.refusal().is_none(),
        "refusal: {:?}",
        compiled.refusal()
    );
    let inp = &compiled.doc()["steps"][0]["input"];
    assert_eq!(inp["seeded"]["x"], 10);
    assert_eq!(inp["pointer"]["$ref"], "/state/counter");
}

#[test]
fn emits_rfc7396_patch_null_warning() {
    let raw = r#"{
  "story_path": "user_stories/calc.md",
  "entry_path": "prompts/calc.prompt.md",
  "seeds": {
    "base": { "a": 1, "b": 2 }
  },
  "steps": [
    {
      "step_id": "s1",
      "operation": "add",
      "input": { "$use": "base", "patch": { "b": null } },
      "checks": [
        ["AC1", "result", "/sum", "equals", 1]
      ]
    }
  ]
}"#;
    let compiled = compile_scenario_text(
        raw,
        "tests/calc.json",
        Some("user_stories/calc.md"),
        Some(SAMPLE_STORY),
    )
    .expect("compile ok");
    assert!(
        compiled.refusal().is_none(),
        "refusal: {:?}",
        compiled.refusal()
    );
    assert!(
        !compiled.warnings().is_empty(),
        "expected RFC 7396 patch-null warning"
    );
    assert!(
        compiled.doc()["steps"][0]["input"].get("b").is_none(),
        "RFC 7396 null patch removes key"
    );
}

#[test]
fn detects_stale_legacy_criteria_after_story_edits() {
    let text = "Adding 2 and 3 returns 5.";
    let story = "## Acceptance criteria\n\n1. Adding 2 and 3 returns 5.\n";
    let bound_doc = json!({
        "schema_version": V1_SCENARIO_SCHEMA,
        "story_path": "user_stories/calc.md",
        "criteria": [{"id": criterion_content_id(text, "user_stories/calc.md"), "text": text}]
    });

    // Matching story passes binding classification.
    let ok_cls = classify_explicit_criteria_binding(
        &bound_doc,
        Some("user_stories/calc.md"),
        Some(story),
        false,
    );
    assert!(matches!(
        ok_cls,
        CriteriaBindingClassification::AlreadyBound { .. }
    ));

    // Edited story triggers StaleContentId detection.
    let edited_story = story.replace("returns 5.", "returns 6.");
    let stale_cls = classify_explicit_criteria_binding(
        &bound_doc,
        Some("user_stories/calc.md"),
        Some(&edited_story),
        false,
    );
    assert!(
        matches!(
            stale_cls,
            CriteriaBindingClassification::StaleContentId { .. }
        ),
        "expected StaleContentId, got {stale_cls:?}"
    );

    let crits = extract_story_criteria(Some(SAMPLE_STORY));
    assert_eq!(crits.len(), 3);
}

#[test]
fn html_helper_and_selector_refusals_explain_single_element_and_labels_only_rules() {
    let bad_count = r#"{
  "entry_path": "prompts/board.prompt.md",
  "steps": [
    {
      "id": "open",
      "op": "render",
      "input": { "state": {} },
      "checks": {
        "1": [["html", "div#board > div.cell", "count", 100]]
      }
    }
  ]
}"#;
    let res = compile_scenario_text(
        bad_count,
        "tests/board.json",
        Some(SAMPLE_STORY),
        Some("user_stories/board.md"),
    )
    .unwrap();
    let ref_msg = res
        .refusal()
        .expect("expected refusal for html count tuple")
        .message();
    assert!(
        ref_msg.contains("not count") && ref_msg.contains("no >, spaces, or :not()"),
        "unexpected html helper refusal: {ref_msg}"
    );

    let bad_combinator = r#"{
  "entry_path": "prompts/board.prompt.md",
  "steps": [
    {
      "id": "open",
      "op": "render",
      "input": { "state": {} },
      "checks": {
        "1": [["html_exists", "div#board > div#cell-9-9.cell"]]
      }
    }
  ]
}"#;
    let res2 = compile_scenario_text(
        bad_combinator,
        "tests/board.json",
        Some(SAMPLE_STORY),
        Some("user_stories/board.md"),
    )
    .unwrap();
    let ref_msg2 = res2
        .refusal()
        .expect("expected refusal for CSS combinator selector")
        .message();
    assert!(
        ref_msg2.contains("one element only") && ref_msg2.contains("html_attr"),
        "unexpected selector refusal: {ref_msg2}"
    );
}

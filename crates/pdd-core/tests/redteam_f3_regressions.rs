use pdd_core::discovery::preflight::{
    interface_schema_problems, plain_markdown_calls_problems, prompt_refusal, PreflightCache,
};
use pdd_core::discovery::project_files::inspect_project_files;
use pdd_core::discovery::{discover_project, preflight_test_problems, read_prompt};
use pdd_core::prompt_meta::prose_sha256;
use pdd_core::scenario::{compile_scenario, compile_scenario_text, criterion_content_id};
use pdd_infra::glob_regex::sha256_hex;
use serde_json::{json, Value};
use std::fs;
use std::path::Path;
use std::process::Command;

fn git(root: &Path, args: &[&str]) {
    let out = Command::new("git")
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
        "git {:?} failed: {}",
        args,
        String::from_utf8_lossy(&out.stderr)
    );
}

fn init_git_repo(root: &Path) {
    git(root, &["init", "-q", "-b", "main"]);
}

fn commit_all(root: &Path, msg: &str) {
    git(root, &["add", "-A"]);
    git(root, &["commit", "-q", "-m", msg]);
}

fn make_prompt_with_interface(prose: &str, iface: &Value) -> String {
    format!(
        "{prose}\n\n<details>\n<summary>Runtime interface</summary>\n\n```json\n{}\n```\n\n</details>\n",
        serde_json::to_string_pretty(iface).expect("json")
    )
}

#[test]
fn p1_9a_limits_validation_catches_missing_and_invalid_literals() {
    let missing_limits = json!({
        "schema_version": "prompt-runtime.interface.v1",
        "status": "approved",
        "entries": []
    });
    let problems = interface_schema_problems(missing_limits.as_object().unwrap(), None);
    assert!(
        problems
            .iter()
            .any(|p| p.code == "invalid-interface" && p.pointer == "/limits"),
        "expected missing /limits invalid-interface, got {problems:?}"
    );

    let float_limits_raw = r#"{
        "schema_version": "prompt-runtime.interface.v1",
        "status": "approved",
        "limits": { "max_steps": 1.0, "max_model_calls": 1e0, "extra": 2 },
        "entries": []
    }"#;
    let float_val: Value = serde_json::from_str(float_limits_raw).unwrap();
    let float_problems =
        interface_schema_problems(float_val.as_object().unwrap(), Some(float_limits_raw));
    assert!(
        float_problems
            .iter()
            .any(|p| p.code == "invalid-limits" && p.pointer == "/limits/max_steps"),
        "expected 1.0 rejected as non-integer literal: {float_problems:?}"
    );
    assert!(
        float_problems
            .iter()
            .any(|p| p.code == "invalid-limits" && p.pointer == "/limits/max_model_calls"),
        "expected 1e0 rejected as exponent literal: {float_problems:?}"
    );
    assert!(
        float_problems
            .iter()
            .any(|p| p.code == "invalid-limits" && p.pointer == "/limits/extra"),
        "expected extra limits field rejected: {float_problems:?}"
    );

    let valid_raw = r#"{
        "schema_version": "prompt-runtime.interface.v1",
        "status": "approved",
        "limits": { "max_steps": 1, "max_model_calls": 2 },
        "entries": []
    }"#;
    let valid_val: Value = serde_json::from_str(valid_raw).unwrap();
    let ok_problems = interface_schema_problems(valid_val.as_object().unwrap(), Some(valid_raw));
    assert!(
        ok_problems.is_empty(),
        "expected valid limits ok: {ok_problems:?}"
    );
}

#[test]
fn p1_9b_story_criterion_mismatch_caught_locally_in_discovery_preflight_and_files() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    init_git_repo(root);
    fs::create_dir_all(root.join("prompts")).unwrap();
    fs::create_dir_all(root.join("user_stories")).unwrap();
    fs::create_dir_all(root.join("tests")).unwrap();

    fs::write(
        root.join("prompts/calc.prompt.md"),
        "# Calc\n\nAdds numbers.\n",
    )
    .unwrap();
    fs::write(
        root.join("user_stories/calc.md"),
        "# Calc\n\n## Acceptance criteria\n\n1. Adding 2 and 3 returns 5.\n",
    )
    .unwrap();
    fs::write(
        root.join("tests/calc.json"),
        serde_json::to_string_pretty(&json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": "user_stories/calc.md",
            "criteria": [
                { "id": "AC1", "text": "Stale criterion text that does not match the Story." }
            ],
            "initial_world": {},
            "steps": [{
                "step_id": "s1",
                "entry_path": "prompts/calc.prompt.md",
                "operation": "add",
                "input": { "a": 2, "b": 3 },
                "checks": [{
                    "criterion_id": "AC1",
                    "target": "result",
                    "path": "/sum",
                    "op": "equals",
                    "value": 5
                }]
            }]
        }))
        .unwrap(),
    )
    .unwrap();
    commit_all(root, "init");

    let discovered = discover_project(root, true).expect("discover");
    let test = &discovered.tests()[0];
    assert!(
        test.error().is_some(),
        "expected story-criterion-mismatch error on MatchedTest"
    );
    assert_eq!(
        test.short_refusal().map(|r| r.code()),
        Some("story-criterion-mismatch")
    );

    let (refusals, _) = preflight_test_problems(&discovered, test);
    assert!(
        refusals
            .iter()
            .any(|r| r.code() == "story-criterion-mismatch"),
        "expected story-criterion-mismatch from preflight_test_problems: {refusals:?}"
    );

    let report = inspect_project_files(root).expect("files");
    assert!(
        report
            .refusals()
            .iter()
            .any(|r| r.code() == "story-criterion-mismatch" && r.section() == "criteria"),
        "expected story-criterion-mismatch in pdd files: {:?}",
        report.refusals()
    );
}

#[test]
fn p1_9c_short_json_operators_exact_0154_parity() {
    let story = "# Ops\n\n## Acceptance criteria\n\n1. Evaluates all allowed ops.\n";
    let valid_doc = json!({
        "entry_path": "prompts/ops.prompt.md",
        "steps": [{
            "id": "s1",
            "op": "check",
            "input": {},
            "checks": {
                "1": [
                    ["result", "/a", "=", 1],
                    ["result", "/b", "==", 2],
                    ["result", "/c", "!=", 3],
                    ["result", "/d", "<", 4],
                    ["result", "/e", "<=", 5],
                    ["result", "/f", ">", 6],
                    ["result", "/g", ">=", 7],
                    ["result", "/h", "len>=", 1],
                    ["result", "/i", "length_at_least", 2],
                    ["result", "/j", "len<=", 3],
                    ["result", "/k", "length_at_most", 4]
                ]
            }
        }]
    });
    let compiled = compile_scenario(
        &valid_doc,
        "tests/ops.json",
        Some("user_stories/ops.md"),
        Some(story),
    );
    assert!(compiled.refusal().is_none(), "{:?}", compiled.refusal());

    for bad_op in ["eq", "ne", "approx_equals", "bogus_op"] {
        let bad_doc = json!({
            "entry_path": "prompts/ops.prompt.md",
            "steps": [{
                "id": "s1",
                "op": "check",
                "input": {},
                "checks": {
                    "1": [["result", "/a", bad_op, 1]]
                }
            }]
        });
        let refused = compile_scenario(
            &bad_doc,
            "tests/ops.json",
            Some("user_stories/ops.md"),
            Some(story),
        );
        let r = refused
            .refusal()
            .unwrap_or_else(|| panic!("expected {bad_op:?} to be refused"));
        assert_eq!(r.code(), "invalid-check", "op={bad_op}");
    }
}

#[test]
fn r11_files_emits_interface_calls_refusals_single_entry_missing_and_null_story_title() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    init_git_repo(root);
    fs::create_dir_all(root.join("prompts")).unwrap();
    fs::create_dir_all(root.join("user_stories")).unwrap();
    fs::create_dir_all(root.join("tests")).unwrap();

    // 1. Prompt with missing status + missing /limits (like test/fixtures/svg-layout/game.prompt.md)
    let unapproved = make_prompt_with_interface(
        "# Game\n\nRuns game.",
        &json!({ "schema_version": "prompt-runtime.interface.v1", "entries": [] }),
    );
    fs::write(root.join("prompts/game.prompt.md"), unapproved).unwrap();

    // 2. Stale native-only prompt reached via ## Dependencies from an entry prompt
    let stale_native = make_prompt_with_interface(
        "# Helper\n\nNative helper.",
        &json!({
            "schema_version": "prompt-runtime.interface.v1",
            "status": "approved",
            "kind": "native-only",
            "reason": "Direct OS access",
            "prose_sha256": "0000000000000000000000000000000000000000000000000000000000000000"
        }),
    );
    fs::write(root.join("prompts/helper.prompt.md"), stale_native).unwrap();

    let entry_prose = "# Main\n\nRuns main.\n\n## Dependencies\n\n- [Helper](helper.prompt.md)";
    let entry_sha = prose_sha256(&format!("{entry_prose}\n\n\n"));
    let entry_prompt = make_prompt_with_interface(
        entry_prose,
        &json!({
            "schema_version": "prompt-runtime.interface.v1",
            "status": "approved",
            "prose_sha256": entry_sha,
            "limits": { "max_steps": 1, "max_model_calls": 1 },
            "entries": [{
                "operation": "run",
                "input_schema": { "type": "object", "properties": {}, "required": [], "additionalProperties": false },
                "result_schema": { "type": "object", "properties": { "ok": { "type": "boolean" } }, "required": ["ok"], "additionalProperties": false }
            }],
            "calls": [],
            "resources": []
        }),
    );
    fs::write(root.join("prompts/main.prompt.md"), entry_prompt).unwrap();

    // 3. Target prompt for Operations and ports.Calls checks
    fs::write(
        root.join("prompts/target.prompt.md"),
        "# Target\n\n## Operations and ports\n\n- `valid_op` (input) -> result\n",
    )
    .unwrap();
    fs::write(
        root.join("prompts/caller.prompt.md"),
        "# Caller\n\n## Operations and ports\n\n- `do_work`\n  Calls: target.valid_op, target.missing_op, ghost.op, bad_syntax(note)\n",
    )
    .unwrap();

    // 4. Story WITHOUT `# H1` heading -> title must serialize as null (NOT filename stem!)
    fs::write(
        root.join("user_stories/no-heading.md"),
        "No H1 title on this Story.\n\n## Acceptance criteria\n\n1. Main returns ok.\n",
    )
    .unwrap();
    fs::write(
        root.join("tests/no-heading.json"),
        serde_json::to_string_pretty(&json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": "user_stories/no-heading.md",
            "criteria": [{ "id": "AC1", "text": "Main returns ok." }],
            "initial_world": {},
            "steps": [{
                "step_id": "s1",
                "entry_path": "prompts/main.prompt.md",
                "operation": "run",
                "input": {},
                "checks": [{ "criterion_id": "AC1", "target": "result", "path": "/ok", "op": "equals", "value": true }]
            }]
        }))
        .unwrap(),
    )
    .unwrap();

    // 5. Multi-step test whose entry_path is missing -> must emit EXACTLY ONE `entry-missing`, NOT 3!
    fs::write(
        root.join("user_stories/missing-entry.md"),
        "# Missing Entry\n\n## Acceptance criteria\n\n1. Runs three steps.\n",
    )
    .unwrap();
    fs::write(
        root.join("tests/missing-entry.json"),
        serde_json::to_string_pretty(&json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": "user_stories/missing-entry.md",
            "criteria": [{ "id": "AC1", "text": "Runs three steps." }],
            "initial_world": {},
            "steps": [
                { "step_id": "s1", "entry_path": "prompts/nonexistent.prompt.md", "operation": "a", "input": {}, "checks": [{ "criterion_id": "AC1", "target": "result", "path": "/ok", "op": "equals", "value": true }] },
                { "step_id": "s2", "entry_path": "prompts/nonexistent.prompt.md", "operation": "b", "input": {}, "checks": [{ "criterion_id": "AC1", "target": "result", "path": "/ok", "op": "equals", "value": true }] },
                { "step_id": "s3", "entry_path": "prompts/nonexistent.prompt.md", "operation": "c", "input": {}, "checks": [{ "criterion_id": "AC1", "target": "result", "path": "/ok", "op": "equals", "value": true }] }
            ]
        }))
        .unwrap(),
    )
    .unwrap();

    commit_all(root, "init");

    let view = inspect_project_files(root).expect("inspect_project_files");
    let view_json = serde_json::to_value(&view).expect("json");

    // Verify null title on titleless Story
    let no_heading = view_json["stories"]
        .as_array()
        .unwrap()
        .iter()
        .find(|s| s["path"] == "user_stories/no-heading.md")
        .expect("no-heading story");
    assert!(
        no_heading["title"].is_null(),
        "expected null title, got {:?}",
        no_heading["title"]
    );

    // Verify interface-unapproved + invalid-interface (/limits) on prompts/game.prompt.md
    let refusals = view.refusals();
    assert!(refusals
        .iter()
        .any(|r| r.path() == "prompts/game.prompt.md" && r.code() == "interface-unapproved"));
    assert!(refusals.iter().any(|r| r.path() == "prompts/game.prompt.md"
        && r.code() == "invalid-interface"
        && r.section() == "/limits"));

    // Verify test-level interface-stale on tests/no-heading.json via native-only helper
    assert!(
        refusals
            .iter()
            .any(|r| r.path() == "tests/no-heading.json" && r.code() == "interface-stale"),
        "expected test-level interface-stale from transitive native-only helper: {refusals:?}"
    );

    // Verify Operations and ports.Calls refusals (c10, c2, c8)
    assert!(refusals
        .iter()
        .any(|r| r.path() == "prompts/caller.prompt.md"
            && r.code() == "invalid-calls-syntax"
            && r.section() == "Operations and ports.Calls"));
    assert!(refusals
        .iter()
        .any(|r| r.path() == "prompts/caller.prompt.md"
            && r.code() == "unknown-target"
            && r.section() == "Operations and ports.Calls"));
    assert!(refusals
        .iter()
        .any(|r| r.path() == "prompts/caller.prompt.md"
            && r.code() == "unknown-target-operation"
            && r.section() == "Operations and ports.Calls"));

    // Verify EXACTLY ONE entry-missing refusal on multi-step missing-entry test
    let missing_entry_refusals: Vec<_> = refusals
        .iter()
        .filter(|r| r.path() == "tests/missing-entry.json")
        .collect();
    assert_eq!(
        missing_entry_refusals.len(),
        1,
        "expected exactly 1 entry-missing refusal, got {missing_entry_refusals:?}"
    );
    assert_eq!(missing_entry_refusals[0].code(), "entry-missing");
    assert_eq!(missing_entry_refusals[0].section(), "steps[0]");

    // Verify prompt_refusal + plain_markdown_calls_problems direct unit coverage
    let discovered = discover_project(root, true).unwrap();
    let game_pr = read_prompt(
        root,
        discovered.visible_set(),
        "prompts/game.prompt.md",
        discovered.workspace(),
    )
    .unwrap();
    assert_eq!(
        prompt_refusal(&game_pr, "interface")
            .map(|p| p.code().to_string())
            .as_deref(),
        Some("interface-unapproved")
    );

    let caller_pr = read_prompt(
        root,
        discovered.visible_set(),
        "prompts/caller.prompt.md",
        discovered.workspace(),
    )
    .unwrap();
    let mut cache = PreflightCache::default();
    let call_probs = plain_markdown_calls_problems(
        root,
        discovered.visible_set(),
        &caller_pr,
        &mut cache,
        discovered.workspace(),
        None,
    );
    assert_eq!(
        call_probs.len(),
        3,
        "expected 3 calls problems: {call_probs:?}"
    );
}

#[test]
fn r13_exact_json_serialization_preserves_js_key_order_integer_numbers_and_3522_sha() {
    // 1. Short JSON with 15.0 and non-alphabetical keys (`z_first`, `a_second`, numeric `"10"` and `"2"`)
    let raw_short = r#"{
  "entry_path": "prompts/p16.prompt.md",
  "initial_world": {
    "z_key": 15.0,
    "a_key": -0.0,
    "10": "ten",
    "2": "two"
  },
  "steps": [
    {
      "id": "s1",
      "op": "compute",
      "input": { "zeta": 15.0, "alpha": 9007199254740993 },
      "checks": {
        "1": [["result", "/amount", "==", 15.0]]
      }
    }
  ]
}"#;
    let story = "# P16\n\n## Acceptance criteria\n\n1. Amount equals 15.\n";
    let compiled = compile_scenario_text(
        raw_short,
        "tests/p16.json",
        Some("user_stories/p16.md"),
        Some(story),
    )
    .expect("compile");
    assert!(compiled.refusal().is_none(), "{:?}", compiled.refusal());
    let text = compiled.text();

    // 15.0 must serialize as `15` (never `15.0`), -0.0 as `0`, and 64-bit integer preserved exactly
    assert!(
        !text.contains("15.0"),
        "expected integer 15 without .0, got:\n{text}"
    );
    assert!(text.contains("\"z_key\": 15"), "got:\n{text}");
    assert!(text.contains("\"a_key\": 0"), "got:\n{text}");
    assert!(text.contains("\"alpha\": 9007199254740993"), "got:\n{text}");

    // ECMAScript OrdinaryOwnPropertyKeys: array indices ("2" before "10") first, then insertion order ("z_key" before "a_key")
    let pos_2 = text.find("\"2\": \"two\"").expect("2");
    let pos_10 = text.find("\"10\": \"ten\"").expect("10");
    let pos_z = text.find("\"z_key\": 15").expect("z_key");
    let pos_a = text.find("\"a_key\": 0").expect("a_key");
    assert!(
        pos_2 < pos_10 && pos_10 < pos_z && pos_z < pos_a,
        "wrong JS key order in:\n{text}"
    );

    // Input key insertion order preserved ("zeta" before "alpha")
    let pos_zeta = text.find("\"zeta\": 15").expect("zeta");
    let pos_alpha = text.find("\"alpha\": 9007199254740993").expect("alpha");
    assert!(pos_zeta < pos_alpha, "wrong input key order in:\n{text}");

    // 2. #3522: v1 scenario with omitted criteria compiles deterministically with JS key order and exact echo hash
    let echo_story = "# Echo\n\n## Acceptance criteria\n\n1. The echo returns \"hello\".\n";
    let echo_hash = criterion_content_id("The echo returns \"hello\".", "user_stories/echo.md");
    let v1_omitted = r#"{
  "schema_version": "prompt-runtime.program-scenario.v1",
  "story_path": "user_stories/echo.md",
  "initial_world": {},
  "steps": [
    {
      "step_id": "s1",
      "entry_path": "prompts/echo.prompt.md",
      "operation": "echo",
      "input": { "text": "hello" },
      "checks": [
        { "target": "result", "path": "/text", "op": "equals", "value": "hello" }
      ]
    }
  ]
}"#;
    let compiled_echo = compile_scenario_text(
        v1_omitted,
        "tests/echo.json",
        Some("user_stories/echo.md"),
        Some(echo_story),
    )
    .expect("compile echo");
    assert!(
        compiled_echo.refusal().is_none(),
        "{:?}",
        compiled_echo.refusal()
    );
    assert!(compiled_echo.changed());
    let echo_text = compiled_echo.text();
    assert!(echo_text.contains(&echo_hash));
    // Verify `criterion_id` comes BEFORE `target` in check object (matching JS `{ criterion_id, ...check }`)
    let pos_cid = echo_text.find("\"criterion_id\"").expect("criterion_id");
    let pos_tgt = echo_text.find("\"target\"").expect("target");
    assert!(
        pos_cid < pos_tgt,
        "expected criterion_id before target:\n{echo_text}"
    );
    // Verify second pass is idempotent with identical SHA-256
    let pass2 = compile_scenario_text(
        echo_text,
        "tests/echo.json",
        Some("user_stories/echo.md"),
        Some(echo_story),
    )
    .expect("pass2");
    assert!(!pass2.changed());
    assert_eq!(
        sha256_hex(echo_text.as_bytes()),
        sha256_hex(pass2.text().as_bytes())
    );
}

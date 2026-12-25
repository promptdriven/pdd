use pdd_core::scenario::criterion_content_id;
use pdd_lint::runner::{run_local_lint_buffered, LocalLintRequest};
use serde_json::{json, Value};
use std::fs;
use std::path::Path;

const PROMPT_PATH: &str = "prompts/board.prompt.md";
const STORY_PATH: &str = "user_stories/board.md";
const TEST_PATH: &str = "tests/board.json";
const STORY_TEXT: &str = "The board contains a ready status.";
const PROMPT: &str = "# Board\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `render` | Object | Object |\n";

fn write(root: &Path, path: &str, text: &str) {
    let full_path = root.join(path);
    fs::create_dir_all(full_path.parent().unwrap()).unwrap();
    fs::write(full_path, text).unwrap();
}

fn lint(root: &Path) -> (i32, Value) {
    let mut request = LocalLintRequest::new(root, &[]);
    request.json = true;
    let (mut stdout, mut stderr) = (String::new(), String::new());
    let status = run_local_lint_buffered(&request, &mut stdout, &mut stderr);
    let output = serde_json::from_str(&stdout)
        .unwrap_or_else(|err| panic!("parse lint output: {err}\n{stdout}\n{stderr}"));
    (status, output)
}

fn assert_finding(label: &str, output: &(i32, Value), expected: Option<(&str, &str)>) {
    let (status, document) = output;
    let findings = document["findings"].as_array().unwrap();
    if let Some((code, severity)) = expected {
        assert!(
            findings
                .iter()
                .any(|f| f["code"] == code && f["severity"] == severity),
            "{label}: expected {code} ({severity}), got {document}"
        );
        let expected_status = i32::from(severity == "error");
        assert_eq!(*status, expected_status, "{label}: {document}");
    } else {
        assert_eq!(*status, 0, "{label}: {document}");
        assert!(findings.is_empty(), "{label}: {document}");
    }
}

fn short_scenario(check: Value) -> Value {
    json!({
        "entry_path": PROMPT_PATH,
        "steps": [{
            "id": "render",
            "op": "render",
            "input": {},
            "checks": {"read-ready": [check]}
        }]
    })
}

fn numbered_short_scenario(check: Value) -> Value {
    let mut scenario = short_scenario(check.clone());
    scenario["steps"][0]["checks"] = json!({"1": [check]});
    scenario
}

fn v1_scenario(check: Value) -> Value {
    let id = criterion_content_id(STORY_TEXT, STORY_PATH);
    let mut check = check;
    check["criterion_id"] = json!(id);
    json!({
        "schema_version": "prompt-runtime.program-scenario.v1",
        "story_path": STORY_PATH,
        "initial_world": {},
        "criteria": [{"id": id, "text": STORY_TEXT}],
        "steps": [{
            "step_id": "render",
            "entry_path": PROMPT_PATH,
            "operation": "render",
            "input": {},
            "checks": [check]
        }]
    })
}

fn board(root: &Path, prompt: &str, scenario: &Value) {
    write(root, PROMPT_PATH, prompt);
    write(
        root,
        STORY_PATH,
        &format!(
            "# Read the board\n\n## Acceptance criteria\n\n1. {}{STORY_TEXT}\n",
            if scenario.get("schema_version").is_some()
                || scenario["steps"][0]["checks"].get("1").is_some()
            {
                ""
            } else {
                "**read-ready** "
            }
        ),
    );
    write(root, TEST_PATH, &scenario.to_string());
}

#[test]
fn selector_objects_match_the_hosted_admission_shape() {
    let long_attributes = (0..65)
        .map(|i| (format!("data-field-{i}"), json!("value")))
        .collect::<serde_json::Map<_, _>>();
    let fixtures = [
        ("tag", json!({"tag": "p"}), true),
        (
            "element ID",
            json!({"tag": "div", "attributes": {"id": "ready"}}),
            true,
        ),
        (
            "class with spaces",
            json!({"tag": "div", "attributes": {"class": "card ready"}}),
            true,
        ),
        ("uppercase tag", json!({"tag": "DIV"}), false),
        ("unknown key", json!({"tag": "div", "id": "ready"}), false),
        (
            "attributes array",
            json!({"tag": "div", "attributes": []}),
            false,
        ),
        (
            "invalid attribute name",
            json!({"tag": "div", "attributes": {"Data Bad": "x"}}),
            false,
        ),
        (
            "non-string attribute",
            json!({"tag": "div", "attributes": {"tabindex": 1}}),
            false,
        ),
        (
            "too many attributes",
            json!({"tag": "div", "attributes": long_attributes}),
            false,
        ),
    ];
    for (label, selector, valid) in fixtures {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let expected = (!valid).then_some(("invalid-check", "error"));
        board(
            root,
            PROMPT,
            &short_scenario(json!(["html_text", selector, "=", "Ready"])),
        );
        assert_finding(&format!("Short JSON: {label}"), &lint(root), expected);
        board(
            root,
            PROMPT,
            &v1_scenario(json!({
                "target": "result",
                "path": "/html",
                "op": "equals",
                "value": "Ready",
                "html": {"kind": "text", "selector": selector}
            })),
        );
        assert_finding(
            &format!("v1 JSON: {label}"),
            &lint(root),
            expected.or(Some(("legacy-criteria", "warn"))),
        );
    }
}

#[test]
fn seed_files_are_loaded_before_simulated_world_validation() {
    let fixtures = [
        ("ready array", Some(r#"{"events":[]}"#), None, None),
        (
            "wrong container",
            Some(r#"{"events":{}}"#),
            None,
            Some("invalid-simulation-binding"),
        ),
        (
            "missing container",
            Some(r#"{"other":[]}"#),
            None,
            Some("invalid-simulation-binding"),
        ),
        (
            "repair with set",
            Some(r#"{"events":{}}"#),
            Some(json!({"/events":[]})),
            None,
        ),
        (
            "break with set",
            Some(r#"{"events":[]}"#),
            Some(json!({"/events":null})),
            Some("invalid-simulation-binding"),
        ),
        (
            "seed is array",
            Some(r#"[]"#),
            None,
            Some("invalid-document"),
        ),
        (
            "malformed seed",
            Some(r#"{"events":"#),
            None,
            Some("invalid-document"),
        ),
        ("missing seed", None, None, Some("seed-file-missing")),
        (
            "seed loop",
            Some(r#"{"$seed":"fixtures/world.json"}"#),
            None,
            Some("invalid-document"),
        ),
    ];
    for (label, seed, set, code) in fixtures {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let mut scenario = short_scenario(json!(["result", "/status", "=", "ready"]));
        scenario["initial_world"] = json!({"$seed":"fixtures/world.json"});
        if let Some(set) = set {
            scenario["initial_world"]["set"] = set;
        }
        scenario["simulation"] = json!({"audit.append":"port.write(/events)"});
        if let Some(seed) = seed {
            write(root, "fixtures/world.json", seed);
        }
        board(root, PROMPT, &scenario);
        assert_finding(label, &lint(root), code.map(|code| (code, "error")));
    }
}

#[test]
fn suffixed_call_headings_are_checked_even_without_a_story() {
    for (label, call, code) in [
        ("declared target", "`peer.fetch`", None),
        ("unknown module", "`absent.fetch`", Some("unknown-target")),
        (
            "unknown operation",
            "`peer.other`",
            Some("unknown-target-operation"),
        ),
        ("malformed call", "`fetch`", Some("invalid-calls-syntax")),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        write(root, PROMPT_PATH, &format!(
            "{PROMPT}\n### Peer calls from render\n\n- {call}\n\n## Dependencies\n\n- [Peer](peer.prompt.md)\n"
        ));
        write(root, "prompts/peer.prompt.md", "# Peer\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `fetch` | Object | Object |\n");
        let output = lint(root);
        assert_finding(label, &output, code.map(|code| (code, "error")));
        if code.is_some() {
            assert!(
                output.1.to_string().contains("## Interface (Calls)"),
                "{output:?}"
            );
        }
    }
}

#[test]
fn calls_cells_accept_a_declared_local_operation() {
    let prompt = "# Board\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `render` | Object | Object | `layout` |\n| `layout` | Object | Object | — |\n";
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), PROMPT_PATH, prompt);
    assert_finding("local operation", &lint(dir.path()), None);
}

#[test]
fn explicit_external_calls_require_a_matching_simulation_binding() {
    let prompt = format!(
        "{PROMPT}\n### Calls from render\n\n- `audit.append`\n\n## External ports\n\n- `audit.append`\n"
    );
    for (label, simulation, valid) in [
        (
            "matching binding",
            Some(json!({"audit.append": "port.write(/events)"})),
            true,
        ),
        ("missing simulation", None, false),
        (
            "misspelled binding",
            Some(json!({"audit.apend": "port.write(/events)"})),
            false,
        ),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let mut scenario = short_scenario(json!(["result", "/status", "=", "ready"]));
        scenario["initial_world"] = json!({"events":[]});
        if let Some(simulation) = simulation {
            scenario["simulation"] = simulation;
        }
        board(root, &prompt, &scenario);
        assert_finding(
            label,
            &lint(root),
            (!valid).then_some(("invalid-simulation-binding", "error")),
        );
    }
}

#[test]
fn simulation_bindings_follow_the_step_operation_and_its_overrides() {
    let prompt = format!(
        "{PROMPT}\n### Calls from render\n\n- `audit.append`\n\n### Calls from archive\n\n- `storage.save`\n\n## External ports\n\n- `audit.append`\n- `storage.save`\n\nAn audit error stops rendering.\n"
    );
    let mut scenario = short_scenario(json!(["result", "/status", "=", "ready"]));
    scenario["initial_world"] = json!({"events": []});
    scenario["steps"][0]["simulation_overrides"] = json!([{
        "operation": "audit.append",
        "criterion_id": "read-ready",
        "failure_quote": "An audit error stops rendering.",
        "reason": "Capture the operation's audit event.",
        "binding": "port.write(/events)"
    }]);

    let dir = tempfile::tempdir().unwrap();
    board(dir.path(), &prompt, &scenario);
    assert_finding("step override", &lint(dir.path()), None);

    let mut uncovered_step = scenario["steps"][0].clone();
    let uncovered = uncovered_step.as_object_mut().unwrap();
    uncovered.insert("id".to_owned(), json!("without-override"));
    uncovered.remove("simulation_overrides");
    scenario["steps"]
        .as_array_mut()
        .unwrap()
        .push(uncovered_step);
    board(dir.path(), &prompt, &scenario);
    let output = lint(dir.path());
    assert_finding(
        "override does not leak to later steps",
        &output,
        Some(("invalid-simulation-binding", "error")),
    );
    assert!(output.1.to_string().contains("audit.append"), "{output:?}");
    assert!(!output.1.to_string().contains("storage.save"), "{output:?}");
}

#[test]
fn standalone_contracts_use_the_real_inclusive_byte_cap() {
    for (label, bytes, target, code) in [
        ("under", 65_535, "", None),
        ("equal", 65_536, "", None),
        ("over", 65_537, "", Some("referenced-contract-cap-exceeded")),
        ("anchor slice", 70_000, "#ready", None),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let header = "# Board records\n\n## Ready\n\nReady.\n\n## Large\n\n";
        let contract = format!("{header}{}", "x".repeat(bytes - header.len()));
        write(root, "contracts/board.md", &contract);
        write(
            root,
            PROMPT_PATH,
            &format!("{PROMPT}\n## Dependencies\n\n- [Records](../contracts/board.md{target})\n"),
        );
        assert_finding(label, &lint(root), code.map(|code| (code, "error")));
    }
}

#[test]
fn standalone_drawings_enforce_xml_safety_and_viewbox() {
    for (label, svg, finding) in [
        (
            "safe",
            r#"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 10 10"><path d="M0 0"/></svg>"#,
            None,
        ),
        (
            "malformed",
            r#"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 10 10"><path></svg>"#,
            Some(("svg-invalid-xml", "error")),
        ),
        (
            "script",
            r#"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 10 10"><script/></svg>"#,
            Some(("svg-unsafe-content", "error")),
        ),
        (
            "inline handler",
            r#"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 10 10" onclick="alert(1)"/>"#,
            Some(("svg-unsafe-content", "error")),
        ),
        (
            "missing viewBox",
            r#"<svg xmlns="http://www.w3.org/2000/svg"/>"#,
            Some(("svg-invalid-viewbox", "warn")),
        ),
        (
            "zero width",
            r#"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 0 10"/>"#,
            Some(("svg-invalid-viewbox", "warn")),
        ),
    ] {
        let dir = tempfile::tempdir().unwrap();
        write(dir.path(), "views/board.ui.svg", svg);
        assert_finding(label, &lint(dir.path()), finding);
    }
}

#[test]
fn numbered_short_and_long_v1_need_an_exact_story_check() {
    for (label, scenario, valid) in [
        (
            "numbered Short JSON exact",
            numbered_short_scenario(json!(["result", "/status", "=", "ready"])),
            true,
        ),
        (
            "numbered Short JSON partial",
            numbered_short_scenario(json!(["result", "/status", "contains", "read"])),
            false,
        ),
        (
            "legacy v1 exact",
            v1_scenario(
                json!({"target": "result", "path": "/status", "op": "equals", "value":"ready"}),
            ),
            true,
        ),
        (
            "legacy v1 partial",
            v1_scenario(
                json!({"target":"result", "path":"/status", "op":"contains", "value":"read"}),
            ),
            false,
        ),
    ] {
        let dir = tempfile::tempdir().unwrap();
        board(dir.path(), PROMPT, &scenario);
        let output = lint(dir.path());
        assert_finding(
            label,
            &output,
            Some(if valid {
                ("legacy-criteria", "warn")
            } else {
                ("criterion-needs-exact-check", "error")
            }),
        );
        if !valid {
            let diagnostic = output.1["findings"]
                .as_array()
                .unwrap()
                .iter()
                .find(|f| f["code"] == "criterion-needs-exact-check")
                .unwrap();
            assert!(diagnostic.to_string().contains("one_of"), "{diagnostic}");
        }
    }
}

#[test]
fn explicit_operation_calls_require_multiple_and_transitive_stubs() {
    let prompt = format!(
        "{PROMPT}\n### Calls from render\n\n- `audit.append`\n- `storage.save`\n\n### Peer calls from render\n\n- `peer.fetch`\n\n## External ports\n\n- `audit.append`\n- `storage.save`\n\n## Dependencies\n\n- [Peer](peer.prompt.md)\n"
    );
    let peer = "# Peer\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `fetch` | Object | Object | `remote.read` |\n\n## External ports\n\n- `remote.read`\n";
    let mut scenario = short_scenario(json!(["result", "/status", "=", "ready"]));
    scenario["initial_world"] = json!({"events": []});
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(root, "prompts/peer.prompt.md", peer);
    board(root, &prompt, &scenario);
    let output = lint(root);
    assert_finding(
        "missing entries",
        &output,
        Some(("invalid-simulation-binding", "error")),
    );
    for port in ["audit.append", "storage.save", "remote.read"] {
        assert!(output.1.to_string().contains(port), "{output:?}");
    }

    // A simulation key named after the peer cannot hide its own required port.
    scenario["simulation"] = json!({
        "audit.append": "port.write(/events)",
        "storage.save": "port.write(/events)",
        "peer.fetch": "port.write(/events)"
    });
    board(root, &prompt, &scenario);
    let missing_peer_port = lint(root);
    assert_finding(
        "peer still needs its external port",
        &missing_peer_port,
        Some(("invalid-simulation-binding", "error")),
    );
    assert!(
        missing_peer_port.1.to_string().contains("remote.read"),
        "{missing_peer_port:?}"
    );

    scenario["simulation"] = json!({
        "audit.append": "port.write(/events)",
        "storage.save": "port.write(/events)",
        "remote.read": "port.write(/events)"
    });
    board(root, &prompt, &scenario);
    assert_finding("all required bindings provided", &lint(root), None);
}

#[test]
fn external_seed_wrappers_refuse_merge_patch() {
    let mut scenario = short_scenario(json!(["result", "/status", "=", "ready"]));
    scenario["initial_world"] = json!({"$seed": "fixtures/world.json", "patch": {"events": []}});
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "fixtures/world.json", r#"{"events":{}}"#);
    board(dir.path(), PROMPT, &scenario);
    assert_finding(
        "external seed patch",
        &lint(dir.path()),
        Some(("invalid-document", "error")),
    );
}

#[test]
fn initial_world_seed_rejects_non_json_and_noncanonical_paths() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    for file in [
        "fixtures/world.txt",
        "fixtures/world.json",
        "tests/world.json",
    ] {
        write(root, file, r#"{"events":[]}"#);
    }
    for raw in [
        "fixtures/world.txt",
        "./fixtures/world.json",
        "fixtures/world.json#/events",
        "world.json",
    ] {
        let mut scenario = short_scenario(json!(["result", "/status", "=", "ready"]));
        scenario["initial_world"] = json!({"$seed": raw});
        board(root, PROMPT, &scenario);
        assert_finding(raw, &lint(root), Some(("seed-file-missing", "error")));
    }
}

#[test]
fn a_positive_count_requires_the_asserted_port_binding() {
    let dir = tempfile::tempdir().unwrap();
    let prompt = "# Board\n\n## Interface\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `render` | Object | Object | `audit.append`, `storage.save` |\n\n## External ports\n- `audit.append`\n- `storage.save`\n";
    let mut scenario = short_scenario(json!(["calls", "audit.append", "count", 1]));
    board(dir.path(), prompt, &scenario);
    let result = lint(dir.path());
    assert_finding(
        "missing counted call",
        &result,
        Some(("invalid-simulation-binding", "error")),
    );
    assert!(result.1.to_string().contains("audit.append"));
    assert!(!result.1.to_string().contains("storage.save"));

    scenario["steps"][0]["checks"]["read-ready"] = json!([["calls", "audit.append", "count", 0]]);
    board(dir.path(), prompt, &scenario);
    assert_finding("zero counted calls", &lint(dir.path()), None);
}

#[test]
fn lint_plans_dunder_test_scenarios() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let mut scenario = short_scenario(json!(["result", "/status", "=", "ready"]));
    scenario["initial_world"] = json!({"$seed": "fixtures/missing.json"});
    board(root, PROMPT, &scenario);
    fs::create_dir(root.join("__tests__")).unwrap();
    fs::rename(root.join(TEST_PATH), root.join("__tests__/board.json")).unwrap();

    let output = lint(root);
    assert_finding(
        "dunder test missing seed",
        &output,
        Some(("seed-file-missing", "error")),
    );
    assert!(
        output.1.to_string().contains("__tests__/board.json"),
        "{output:?}"
    );
}

#[test]
fn audit_legacy_config_and_suppressions() {
    let d = tempfile::tempdir().unwrap();
    let root = d.path();
    write(
        root,
        "pdd.json",
        r#"{"verify":{"formal_targets":["src/*.rs"]}}"#,
    );
    assert_finding(
        "retired key",
        &lint(root),
        Some(("retired-verify-key", "warn")),
    );
    write(
        root,
        "prompts/demo.prompt.md",
        "<<<<<<< HEAD\n=======\n>>>>>>> topic\n",
    );
    assert_finding(
        "unsuppressed conflict",
        &lint(root),
        Some(("conflict-marker", "error")),
    );
    for cfg in [
        json!({"ignore":["diff-conflict-marker","retired-verify-key"]}),
        json!({"lint":{"ignore":["diff-conflict-marker","retired-verify-key"]}}),
    ] {
        let mut cfg = cfg;
        cfg["verify"] = json!({"formal_targets":[]});
        write(root, "pdd.json", &cfg.to_string());
        assert_finding("legacy ignore", &lint(root), None);
    }
    write(
        root,
        "pdd.json",
        r#"{"verify":{"formal_targets":[],"checks":false},"ignore":["lint-config-invalid"]}"#,
    );
    assert_finding(
        "active key",
        &lint(root),
        Some(("pdd-config-invalid", "error")),
    );
}

#[test]
fn audit_drawing_scope_and_native_cap() {
    let d = tempfile::tempdir().unwrap();
    let root = d.path();
    for path in [".pdd/output.ui.svg", "test/fixtures/repo/views/bad.ui.svg"] {
        write(root, path, "<svg");
    }
    write(root, PROMPT_PATH, "# Board\n\n![Internal](../.pdd/output.ui.svg)\n![Sample](../test/fixtures/repo/views/bad.ui.svg)\n");
    assert_finding("scope", &lint(root), None);
    write(root, "contracts/data.md", &"x".repeat(65537));
    write(root,PROMPT_PATH,"# Board\n\n## Dependencies\n- [Data](../contracts/data.md)\n\n<details>\n<summary>Runtime interface</summary>\n\n```json\n{\"kind\":\"native-only\",\"reason\":\"OS access\"}\n```\n</details>\n");
    assert_finding("native", &lint(root), None);
}

#[test]
fn audit_calls_and_selectors() {
    let d = tempfile::tempdir().unwrap();
    let root = d.path();
    let scenario = short_scenario(json!(["result", "/status", "=", "ready"]));
    for suffix in [
        "\n## Calls to action\n- Buy now\n",
        "\n## Interface\n| Operation | Calls (monthly) |\n|---|---|\n| render | Click here |\n",
        "\n## External ports\n- `audit.append` (optional)\n",
    ] {
        board(root, &format!("{PROMPT}{suffix}"), &scenario);
        assert_finding(suffix, &lint(root), None);
    }
    for selector in [
        json!(r#"svg[viewBox="0 0 100 100"][data-x.y="1"]"#),
        json!({"tag":"svg","attributes":{"viewBox":"0 0 100 100","data-x.y":"1"}}),
    ] {
        board(
            root,
            PROMPT,
            &short_scenario(json!(["html_exists", selector])),
        );
        assert_finding("selector", &lint(root), None);
    }
    board(root,"# Board\n\n## Interface\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| **render** | Object | Object | `audit.append` |\n\n## External ports\n- `audit.append`\n",&scenario);
    assert_finding(
        "bold operation",
        &lint(root),
        Some(("invalid-simulation-binding", "error")),
    );
}

#[test]
fn audit_story_union_and_exemption() {
    let d = tempfile::tempdir().unwrap();
    let root = d.path();
    let mut a = short_scenario(json!(["result", "/status", "contains", "read"]));
    a["steps"][0]["checks"]["other"] = json!([["result", "/ok", "=", true]]);
    board(root, PROMPT, &a);
    write(
        root,
        STORY_PATH,
        "# Board\n\n## Acceptance criteria\n\n1. **read-ready** Ready.\n2. **other** OK.\n",
    );
    write(
        root,
        "tests/board.extra.json",
        &short_scenario(json!(["result", "/status", "=", "ready"])).to_string(),
    );
    assert_finding("union", &lint(root), None);
    fs::remove_file(root.join("tests/board.extra.json")).unwrap();
    assert_finding(
        "missing sibling",
        &lint(root),
        Some(("criterion-needs-exact-check", "error")),
    );
    let mut v =
        v1_scenario(json!({"target":"result","path":"/status","op":"contains","value":"read"}));
    let other = criterion_content_id("OK.", STORY_PATH);
    v["check_exemptions"] =
        json!([{"criterion_id":v["criteria"][0]["id"],"reason":"Checked manually"}]);
    v["criteria"]
        .as_array_mut()
        .unwrap()
        .push(json!({"id":other,"text":"OK."}));
    v["steps"][0]["checks"].as_array_mut().unwrap().push(
        json!({"target":"result","path":"/ok","op":"equals","value":true,"criterion_id":other}),
    );
    board(root, PROMPT, &v);
    write(
        root,
        STORY_PATH,
        &format!("# Board\n\n## Acceptance criteria\n\n1. {STORY_TEXT}\n2. OK.\n"),
    );
    assert_finding("exempt", &lint(root), Some(("legacy-criteria", "warn")));
}

#[test]
fn audit_boundary_paths() {
    for path in ["contracts/item.md", "../contracts/item.md"] {
        let rows=pdd_core::graph::product::parse_boundaries(&format!("## Boundaries\n\n| From | To | Contract |\n|---|---|---|\n| A | B | [Item]({path}#item) |\n"));
        assert_eq!(rows[0].contract.as_deref(), Some("contracts/item.md#item"));
    }
}

#[test]
fn supplemental_checks_do_not_replace_required_companion_checks() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let mut weak = short_scenario(json!(["result", "/status", "contains", "read"]));
    board(root, PROMPT, &weak);
    write(
        root,
        "tests/board.extra.json",
        &short_scenario(json!(["result", "/status", "=", "ready"])).to_string(),
    );
    assert_finding(
        "no exact check in file",
        &lint(root),
        Some(("criterion-needs-exact-check", "error")),
    );
    fs::remove_file(root.join("tests/board.extra.json")).unwrap();
    weak["steps"][0]["checks"]["other"] = json!([["result", "/ok", "=", true]]);
    write(root, TEST_PATH, &weak.to_string());
    write(root, STORY_PATH, "# Board\n\n## Acceptance criteria\n\n1. **read-ready** Ready.\n2. **other** OK.\n3. **omitted** Missing.\n");
    write(
        root,
        "pdd.json",
        r#"{"lint":{"disable":["criterion-needs-exact-check"]}}"#,
    );
    let result = lint(root);
    assert_finding(
        "unrelated gap",
        &result,
        Some(("unchecked-criteria", "error")),
    );
    assert!(result.1["problems"].to_string().contains("omitted"));
}

#[test]
fn missing_simulation_binding_hint_explains_zero_call_assertions_and_all_four_outcomes() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let prompt = "# Lookup\n\nReturns a preset value immediately or reads a saved value from `store.read`.\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `resolve` | `{ mode: text }` | `{ value: text }` | `store.read` |\n\n## External ports\n\n- `store.read`\n";
    let story = "# Resolve value\n\n## Acceptance criteria\n\n1. **resolve-value** Resolves the requested value.\n";
    write(root, "prompts/lookup.prompt.md", prompt);
    write(root, "user_stories/lookup.md", story);

    // 1. Preset branch, output checked, binding omitted, no zero-call assertion -> rejected with hint.
    let preset_missing = json!({
        "entry_path": "prompts/lookup.prompt.md",
        "steps": [{
            "id": "preset-branch",
            "op": "resolve",
            "input": {"mode": "preset"},
            "checks": {"resolve-value": [["result", "/value", "=", "default"]]}
        }]
    });
    write(root, "tests/lookup.json", &preset_missing.to_string());
    let out1 = lint(root);
    assert_finding(
        "preset branch without binding or zero-call assertion",
        &out1,
        Some(("invalid-simulation-binding", "error")),
    );
    let f1 = out1.1["findings"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["code"] == "invalid-simulation-binding")
        .expect("missing binding finding");
    let formatted1 = f1["formatted"].as_str().unwrap();
    for needle in [
        "Missing simulation binding(s) for store.read.",
        "simulation",
        "simulation_overrides",
        r#"["calls", "store.read", "=", 0]"#,
        "use only when the Story forbids the call",
        "stories.md#checks-and-transitions",
    ] {
        assert!(
            formatted1.contains(needle),
            "expected {needle:?} in formatted diagnostic:
{formatted1}"
        );
    }

    // 2. Preset branch, declaration kept, binding omitted, explicit zero-call assertion -> accepted.
    let preset_zero_call = json!({
        "entry_path": "prompts/lookup.prompt.md",
        "steps": [{
            "id": "preset-branch",
            "op": "resolve",
            "input": {"mode": "preset"},
            "checks": {
                "resolve-value": [
                    ["result", "/value", "=", "default"],
                    ["calls", "store.read", "=", 0]
                ]
            }
        }]
    });
    write(root, "tests/lookup.json", &preset_zero_call.to_string());
    assert_finding(
        "preset branch with explicit zero-call assertion",
        &lint(root),
        None,
    );

    // 3. Saved-value branch requiring one read, binding omitted -> rejected (even if conflicting 0 check added).
    for checks in [
        json!([
            ["result", "/value", "=", "saved"],
            ["calls", "store.read", "=", 1]
        ]),
        json!([
            ["result", "/value", "=", "saved"],
            ["calls", "store.read", "=", 1],
            ["calls", "store.read", "=", 0]
        ]),
    ] {
        let saved_missing = json!({
            "entry_path": "prompts/lookup.prompt.md",
            "steps": [{
                "id": "saved-branch",
                "op": "resolve",
                "input": {"mode": "saved"},
                "checks": {"resolve-value": checks}
            }]
        });
        write(root, "tests/lookup.json", &saved_missing.to_string());
        let out3 = lint(root);
        assert_finding(
            "saved-value branch requiring read without binding",
            &out3,
            Some(("invalid-simulation-binding", "error")),
        );
        let fmt3 = out3.1["findings"]
            .as_array()
            .unwrap()
            .iter()
            .find(|f| f["code"] == "invalid-simulation-binding")
            .unwrap()["formatted"]
            .as_str()
            .unwrap();
        assert!(
            fmt3.contains(r#"["calls", "store.read", "=", 0]"#),
            "{fmt3}"
        );
        assert!(fmt3.contains("stories.md#checks-and-transitions"), "{fmt3}");
    }

    // 4. Saved-value branch requiring one read, valid binding supplied -> accepted.
    let saved_bound = json!({
        "entry_path": "prompts/lookup.prompt.md",
        "initial_world": {"kv": {"saved": "saved"}},
        "simulation": {"store.read": "kv.get(/kv, key=/key)"},
        "steps": [{
            "id": "saved-branch",
            "op": "resolve",
            "input": {"mode": "saved"},
            "checks": {
                "resolve-value": [
                    ["result", "/value", "=", "saved"],
                    ["calls", "store.read", "=", 1]
                ]
            }
        }]
    });
    write(root, "tests/lookup.json", &saved_bound.to_string());
    assert_finding("saved-value branch with valid binding", &lint(root), None);

    // 5. Transitive peer port missing binding suggests <peer_stem>.<port>.<op>, and asserting it passes.
    let peer_dir = tempfile::tempdir().unwrap();
    let peer_root = peer_dir.path();
    let entry_prompt = "# Entry\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `run` | Object | Object | `peer.fetch` |\n\n### Peer calls from run\n\n- `peer.fetch`\n\n## Dependencies\n\n- [Peer](peer.prompt.md)\n";
    let peer_prompt = "# Peer\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `fetch` | Object | Object | `remote.read` |\n\n## External ports\n\n- `remote.read`\n";
    write(peer_root, "prompts/entry.prompt.md", entry_prompt);
    write(peer_root, "prompts/peer.prompt.md", peer_prompt);
    write(
        peer_root,
        "user_stories/entry.md",
        "# Entry\n\n## Acceptance criteria\n\n1. **done** Done.\n",
    );
    let peer_missing = json!({
        "entry_path": "prompts/entry.prompt.md",
        "steps": [{
            "id": "s1",
            "op": "run",
            "input": {},
            "checks": {"done": [["result", "/ok", "=", true]]}
        }]
    });
    write(peer_root, "tests/entry.json", &peer_missing.to_string());
    let peer_out = lint(peer_root);
    assert_finding(
        "peer missing binding",
        &peer_out,
        Some(("invalid-simulation-binding", "error")),
    );
    let peer_fmt = peer_out.1["findings"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["code"] == "invalid-simulation-binding")
        .unwrap()["formatted"]
        .as_str()
        .unwrap();
    assert!(
        peer_fmt.contains(r#"["calls", "peer.remote.read", "=", 0]"#),
        "peer port hint should use peer_stem.port.op:
{peer_fmt}"
    );
    let peer_zero = json!({
        "entry_path": "prompts/entry.prompt.md",
        "steps": [{
            "id": "s1",
            "op": "run",
            "input": {},
            "checks": {"done": [["result", "/ok", "=", true], ["calls", "peer.remote.read", "=", 0]]}
        }]
    });
    write(peer_root, "tests/entry.json", &peer_zero.to_string());
    assert_finding("peer zero-call assertion accepted", &lint(peer_root), None);

    // 6. Multi-port missing bindings show the generic zero-call form with a concrete example.
    let multi_dir = tempfile::tempdir().unwrap();
    let multi_root = multi_dir.path();
    write(
        multi_root,
        "prompts/multi.prompt.md",
        "# Multi\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `run` | Object | Object | `audit.append`, `storage.save` |\n\n### Calls from run\n\n- `audit.append`\n- `storage.save`\n\n## External ports\n\n- `audit.append`\n- `storage.save`\n",
    );
    write(
        multi_root,
        "user_stories/multi.md",
        "# Multi\n\n## Acceptance criteria\n\n1. **done** Done.\n",
    );
    write(
        multi_root,
        "tests/multi.json",
        &json!({
            "entry_path": "prompts/multi.prompt.md",
            "steps": [{"id": "s1", "op": "run", "input": {}, "checks": {"done": [["result", "/ok", "=", true]]}}]
        })
        .to_string(),
    );
    let multi_out = lint(multi_root);
    assert_finding(
        "multi missing bindings",
        &multi_out,
        Some(("invalid-simulation-binding", "error")),
    );
    let multi_fmt = multi_out.1["findings"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["code"] == "invalid-simulation-binding")
        .unwrap()["formatted"]
        .as_str()
        .unwrap();
    assert!(
        multi_fmt.contains(
            r#"["calls", "<port>.<op>", "=", 0] (for example ["calls", "audit.append", "=", 0])"#
        ),
        "multi-port hint mismatch:\n{multi_fmt}"
    );
    assert!(
        multi_fmt.contains("stories.md#checks-and-transitions"),
        "{multi_fmt}"
    );
}

#[test]
fn offline_lint_checks_authored_story_line_counts_from_root_and_subdir() {
    use pdd_lint::runner::{run_local_lint_buffered, LocalLintRequest};

    let build_compact_json = |blank_lines_before_close: usize| -> String {
        let mut lines = vec![
            "{".to_string(),
            r#"  "entry_path": "prompts/board.prompt.md","#.to_string(),
            r#"  "steps": [{"#.to_string(),
            r#"    "id": "s1", "op": "render", "input": {},"#.to_string(),
            r#"    "checks": {"read-ready": ["#.to_string(),
        ];
        // 96 lines of 2 checks each = 192 compact checks -> expands to >1,300 compiled v1 lines.
        for i in 0..96 {
            let a = format!(r#"["result", "/f{}", "=", {}]"#, i * 2, i * 2);
            let b = format!(r#"["result", "/f{}", "=", {}]"#, i * 2 + 1, i * 2 + 1);
            let suffix = if i == 95 { "" } else { "," };
            lines.push(format!("      {a}, {b}{suffix}"));
        }
        lines.push("    ]}".to_string());
        lines.push("  }]".to_string());
        for _ in 0..blank_lines_before_close {
            lines.push(String::new());
        }
        lines.push("}".to_string());
        format!("{}\n", lines.join("\n"))
    };

    let make_exact_lines = |target: usize| -> String {
        let base = build_compact_json(0);
        let base_lines = pdd_core::discovery::count_text_lines(&base);
        if target < base_lines {
            let compacted = base.replacen("{\n  \"entry_path\":", "{ \"entry_path\":", 1);
            assert_eq!(pdd_core::discovery::count_text_lines(&compacted), target);
            compacted
        } else {
            let padded = build_compact_json(target - base_lines);
            assert_eq!(pdd_core::discovery::count_text_lines(&padded), target);
            padded
        }
    };

    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    assert!(std::process::Command::new("git")
        .args(["init", "-q"])
        .current_dir(root)
        .status()
        .unwrap()
        .success());
    write(root, PROMPT_PATH, PROMPT);
    let story = "# Board\n\n## Acceptance criteria\n\n1. **read-ready** Ready.\n";
    write(root, STORY_PATH, story);
    let nested = root.join("nested/work");
    fs::create_dir_all(&nested).unwrap();

    let run_from = |cwd: &Path| -> (i32, Value) {
        let mut out = String::new();
        let mut err = String::new();
        let code = run_local_lint_buffered(
            &LocalLintRequest {
                cwd,
                words: &[],
                json: true,
                diff: None,
                base_ref: None,
                include_svg: false,
            },
            &mut out,
            &mut err,
        );
        let doc: Value = serde_json::from_str(&out)
            .unwrap_or_else(|e| panic!("bad json: {e}\nout={out}\nerr={err}"));
        (code, doc)
    };

    // Fixture A: 103 authored lines expanding to >1,300 compiled v1 lines -> 0 warnings from root and nested/work.
    let fixture_a = make_exact_lines(103);
    write(root, TEST_PATH, &fixture_a);
    let compiled_a = pdd_core::scenario::compile_scenario(
        &serde_json::from_str::<Value>(&fixture_a).unwrap(),
        TEST_PATH,
        Some(STORY_PATH),
        Some(story),
    );
    let compiled_a_pretty = serde_json::to_string_pretty(compiled_a.doc()).unwrap();
    let compiled_a_lines = pdd_core::discovery::count_text_lines(&compiled_a_pretty);
    assert!(
        compiled_a_lines > 1300,
        "expected >1300 compiled v1 lines, got {compiled_a_lines}"
    );

    for cwd in [root, nested.as_path()] {
        let (code, doc) = run_from(cwd);
        assert_eq!(code, 0, "fixture A should exit 0: {doc}");
        assert_eq!(
            doc["counts"]["tests"], 1,
            "fixture A must inspect 1 test from {cwd:?}: {doc}"
        );
        let oversized: Vec<_> = doc["findings"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|f| f["code"] == "scenario-oversized")
            .collect();
        assert!(
            oversized.is_empty(),
            "fixture A should emit 0 oversized warnings from {cwd:?}: {oversized:?}"
        );
    }

    // Exact boundary: 1,000 authored lines -> 0 warnings.
    write(root, TEST_PATH, &make_exact_lines(1000));
    let (code_1000, doc_1000) = run_from(root);
    assert_eq!(code_1000, 0, "{doc_1000}");
    assert!(
        !doc_1000["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "scenario-oversized"),
        "1000 authored lines must not warn: {doc_1000}"
    );

    // Just over boundary: 1,001 authored lines -> 1 non-blocking warning quoting 1001 lines.
    write(root, TEST_PATH, &make_exact_lines(1001));
    let (code_1001, doc_1001) = run_from(root);
    assert_eq!(code_1001, 0, "{doc_1001}");
    let w1001: Vec<_> = doc_1001["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "scenario-oversized")
        .collect();
    assert_eq!(w1001.len(), 1, "{doc_1001}");
    assert_eq!(w1001[0]["severity"], "warn");
    assert!(
        w1001[0]["message"]
            .as_str()
            .unwrap()
            .contains("1001 lines (advisory limit: 1000)"),
        "{w1001:?}"
    );

    // Control B: 1,004 authored lines expanding to >1,300 compiled v1 lines -> 1 warning quoting 1004 lines from root and nested/work.
    write(root, TEST_PATH, &make_exact_lines(1004));
    for cwd in [root, nested.as_path()] {
        let (code, doc) = run_from(cwd);
        assert_eq!(code, 0, "warnings alone must exit 0: {doc}");
        assert_eq!(
            doc["counts"]["tests"], 1,
            "control B must inspect 1 test from {cwd:?}: {doc}"
        );
        let oversized: Vec<_> = doc["findings"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|f| f["code"] == "scenario-oversized")
            .collect();
        assert_eq!(oversized.len(), 1, "control B from {cwd:?}: {doc}");
        assert_eq!(oversized[0]["severity"], "warn");
        let msg = oversized[0]["message"].as_str().unwrap();
        assert!(
            msg.contains("1004 lines (advisory limit: 1000)"),
            "from {cwd:?}: {msg}"
        );
        assert!(
            !msg.contains(&compiled_a_lines.to_string()),
            "must quote authored count not compiled: {msg}"
        );
        let fmt = oversized[0]["formatted"].as_str().unwrap();
        assert!(fmt.contains("<slug>.<variant>.json"), "{fmt}");
    }

    // Combined >15 steps AND >1000 authored lines -> 1 combined scenario-oversized warning.
    let mut big_steps = Vec::new();
    for i in 1..=16 {
        big_steps.push(json!({
            "id": format!("s{i}"), "op": "render", "input": {},
            "checks": {"read-ready": [["result", "/status", "=", "ready"]]}
        }));
    }
    let mut combined = serde_json::to_string_pretty(&json!({
        "entry_path": PROMPT_PATH,
        "steps": big_steps
    }))
    .unwrap();
    let cur = pdd_core::discovery::count_text_lines(&combined);
    let pad = "\n".repeat(1004 - cur);
    let last_brace = combined.rfind('}').unwrap();
    combined.insert_str(last_brace, &pad);
    combined.push('\n');
    assert_eq!(pdd_core::discovery::count_text_lines(&combined), 1004);
    write(root, TEST_PATH, &combined);
    let (code_both, doc_both) = run_from(root);
    assert_eq!(code_both, 0, "{doc_both}");
    let both: Vec<_> = doc_both["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "scenario-oversized")
        .collect();
    assert_eq!(both.len(), 1, "{doc_both}");
    let msg_both = both[0]["message"].as_str().unwrap();
    assert!(
        msg_both.contains("16 steps (advisory limit: 15) and 1004 lines (advisory limit: 1000)"),
        "{msg_both}"
    );
}

#[test]
fn issue_4358_shared_seed_and_unchanged_count_pass_cleanly_in_short_and_v1() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    let prompt = "# Policy\n\nOwns policy evaluation.\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `list_policies` | `{}` | `{ policies: object[] }` | `policy_store.read` |\n";
    let story = "# Policy list\n\n## Acceptance criteria\n\n1. **empty-policies** Approval policies stay empty.\n";
    let seed = json!({
        "approval_policies": [],
        "sessions": [{"id": "s1"}],
        "devices": [{"id": "d1"}]
    });

    write(root, "prompts/policy.prompt.md", prompt);
    write(root, "user_stories/policy.md", story);
    write(root, "contracts/seed-world.json", &seed.to_string());

    // Short JSON form (exact #4358 reproduction)
    let short = json!({
        "entry_path": "prompts/policy.prompt.md",
        "initial_world": {"$seed": "contracts/seed-world.json"},
        "simulation": {
            "policy_store.read": {
                "action": "world.read",
                "world_pointer": "/approval_policies",
                "result_template": {"policies": []},
                "result_value_pointer": "/policies"
            }
        },
        "steps": [{
            "id": "check-empty",
            "op": "list_policies",
            "input": {},
            "checks": {
                "empty-policies": [["world", "/approval_policies", "count", 0]]
            }
        }]
    });
    write(root, "tests/policy.json", &short.to_string());

    let (status, doc) = lint(root);
    assert_eq!(status, 0, "short JSON #4358 repro must exit 0: {doc:#}");
    assert!(
        doc["findings"].as_array().unwrap().is_empty(),
        "short JSON #4358 repro must emit 0 findings: {doc:#}"
    );

    // Even when `unbacked-world-seed` is explicitly enabled via pdd.json, inherited `$seed`
    // keys (`sessions`, `devices`) must NEVER fire!
    write(
        root,
        "pdd.json",
        r#"{"lint":{"rules":{"unbacked-world-seed":"warn"}}}"#,
    );
    let (status_optin, doc_optin) = lint(root);
    assert_eq!(status_optin, 0, "{doc_optin:#}");
    assert!(
        doc_optin["findings"].as_array().unwrap().is_empty(),
        "inherited $seed keys must not fire even when unbacked-world-seed is opted in: {doc_optin:#}"
    );

    // Canonical v1 form with `step_id`
    write(
        root,
        "user_stories/policy.md",
        "# Policy list\n\n## Acceptance criteria\n\n1. Approval policies stay empty.\n",
    );
    let cid = criterion_content_id("Approval policies stay empty.", "user_stories/policy.md");
    let v1 = json!({
        "schema_version": "prompt-runtime.program-scenario.v1",
        "story_path": "user_stories/policy.md",
        "initial_world": {"$seed": "contracts/seed-world.json"},
        "criteria": [{"id": cid, "text": "Approval policies stay empty."}],
        "simulation": {
            "policy_store.read": {
                "action": "world.read",
                "world_pointer": "/approval_policies",
                "key_argument_pointer": null,
                "value_argument_pointer": null,
                "item_key_pointer": null,
                "item_value_pointer": null,
                "result_template": {"policies": []},
                "result_value_pointer": "/policies"
            }
        },
        "steps": [{
            "step_id": "check-empty-v1",
            "entry_path": "prompts/policy.prompt.md",
            "operation": "list_policies",
            "input": {},
            "checks": [{
                "criterion_id": cid,
                "target": "world",
                "path": "/approval_policies",
                "op": "count",
                "value": 0
            }]
        }]
    });
    write(root, "tests/policy.json", &v1.to_string());
    let (status_v1, doc_v1) = lint(root);
    assert_eq!(
        status_v1, 0,
        "canonical v1 #4358 repro must exit 0: {doc_v1:#}"
    );
    let v1_non_legacy: Vec<&Value> = doc_v1["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] != "legacy-criteria")
        .collect();
    assert!(
        v1_non_legacy.is_empty(),
        "canonical v1 #4358 repro must emit 0 non-legacy findings: {v1_non_legacy:#?}"
    );
}

#[test]
fn missing_seed_emits_only_structural_error_without_cascading_parity_noise() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    write(
        root,
        "pdd.json",
        r#"{"lint":{"rules":{"unbacked-world-seed":"warn"}}}"#,
    );
    write(root, PROMPT_PATH, PROMPT);
    write(
        root,
        STORY_PATH,
        "# Board\n\n## Acceptance criteria\n\n1. **ready** Ready.\n",
    );
    write(
        root,
        TEST_PATH,
        &json!({
            "entry_path": PROMPT_PATH,
            "initial_world": {
                "$seed": "contracts/missing-seed.json",
                "set": {"/accounts/0/status": "disabled"}
            },
            "simulation": {"clock.now": "clock.now"},
            "steps": [{
                "id": "s1",
                "op": "render",
                "input": {},
                "checks": {
                    "ready": [["world", "/accounts/0/status", "=", "disabled"]]
                }
            }]
        })
        .to_string(),
    );

    let (status, doc) = lint(root);
    assert_eq!(status, 1, "{doc:#}");
    let codes: Vec<&str> = doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|f| f["code"].as_str())
        .collect();
    assert!(codes.contains(&"seed-file-missing"), "{codes:?}");
    assert!(
        !codes.contains(&"unbacked-world-seed"),
        "missing $seed must NOT cascade fake unbacked-world-seed on `set`: {codes:?}"
    );
    assert!(
        !codes.contains(&"unbacked-world-mutation"),
        "missing $seed must NOT cascade fake unbacked-world-mutation: {codes:?}"
    );
}

#[test]
fn world_mutation_handles_exists_false_pointer_overlap_monotonic_steps_and_real_step_id() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let prompt = "# Orders\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `place` | `{}` | `{ ok: bool }` | `store.save` |\n";
    write(root, "prompts/orders.prompt.md", prompt);
    write(
        root,
        "user_stories/orders.md",
        "# Orders\n\n## Acceptance criteria\n\n1. **check-world** Checks world transitions.\n",
    );

    // 1. `exists: false` on missing path + descendant write `/account/balance` covering `/account` and `""` -> 0 findings!
    write(
        root,
        "tests/orders.json",
        &json!({
            "entry_path": "prompts/orders.prompt.md",
            "initial_world": {"account": {"balance": 10}, "orders": {}},
            "simulation": {
                "store.save": "world.write(/account/balance, value=/value)"
            },
            "steps": [{
                "id": "update-balance",
                "op": "place",
                "input": {},
                "checks": {
                    "check-world": [
                        ["world", "/orders/ord-9", "exists", false],
                        ["world", "/account", "=", {"balance": 20}],
                        ["world", "", "=", {"account": {"balance": 20}, "orders": {}}]
                    ]
                }
            }]
        })
        .to_string(),
    );
    let (s1, d1) = lint(root);
    assert_eq!(s1, 0, "{d1:#}");
    assert!(d1["findings"].as_array().unwrap().is_empty(), "{d1:#}");

    // 2. Future step override does NOT cover step 1's mutation check, AND diagnostic reports real `step_id`!
    write(
        root,
        "tests/orders.json",
        &json!({
            "entry_path": "prompts/orders.prompt.md",
            "initial_world": {"events": [], "null_key": null},
            "simulation": {
                "store.save": "world.read(/events)"
            },
            "steps": [
                {
                    "id": "step-early-check",
                    "op": "place",
                    "input": {},
                    "checks": {
                        "check-world": [
                            ["world", "/events", "count", 1],
                            ["world", "/null_key", "exists", false]
                        ]
                    }
                },
                {
                    "id": "step-late-writer",
                    "op": "place",
                    "input": {},
                    "simulation_overrides": [{
                        "operation": "store.save",
                        "criterion_id": "check-world",
                        "failure_quote": "late",
                        "reason": "late write",
                        "binding": {
                            "action": "port.write",
                            "world_pointer": "/events",
                            "result_template": {"ok": true}
                        }
                    }],
                    "checks": {
                        "check-world": [["world", "/events", "count", 1]]
                    }
                }
            ]
        })
        .to_string(),
    );
    let (s2, d2) = lint(root);
    assert_eq!(s2, 0, "preview warning must not fail lint: {d2:#}");
    let muts: Vec<&Value> = d2["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "unbacked-world-mutation")
        .collect();
    assert_eq!(
        muts.len(),
        2,
        "both /events and present null_key must warn on step-early-check: {d2:#}"
    );
    for m in &muts {
        assert_eq!(m["severity"], "warn");
        let msg = m["message"].as_str().unwrap();
        assert!(
            msg.contains("steps.step-early-check"),
            "must report real step_id: {msg}"
        );
    }
}

#[test]
fn guard1_reachability_guard3_html_ranges_and_guard4_composed_replies_work_end_to_end() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    // Thin wrapper prompt `prompts/mail.prompt.md#send` calling external `mail.send`:
    // Neither Guard 4a (`mocked-port-owner-shadow`) nor Guard 1a (`self-bound-port-prompt`) may fire!
    write(
        root,
        "prompts/mail.prompt.md",
        "# Mail\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `send` | `{ to: text }` | `{ sent: bool }` | `mail.send` |\n\n## External ports\n\n- `mail.send`\n",
    );
    write(
        root,
        "user_stories/mail.md",
        "# Mail\n\n## Acceptance criteria\n\n1. **send-ok** Sends mail.\n",
    );
    write(
        root,
        "tests/mail.json",
        &json!({
            "entry_path": "prompts/mail.prompt.md",
            "simulation": {
                "mail.send": {
                    "action": "fixture.lookup",
                    "result_template": {"sent": false},
                    "result_value_pointer": "/sent",
                    "cases": [{"args": {"to": "a@b.com"}, "result": true}]
                }
            },
            "steps": [{
                "id": "send-mail",
                "op": "send",
                "input": {"to": "a@b.com"},
                "checks": {"send-ok": [["result", "/sent", "=", true]]}
            }]
        })
        .to_string(),
    );
    let (sm, dm) = lint(root);
    assert_eq!(sm, 0, "{dm:#}");
    assert!(
        dm["findings"].as_array().unwrap().is_empty(),
        "thin wrapper + composed result_value_pointer must have 0 findings: {dm:#}"
    );

    // Screen prompt with numeric range `button#cell-0` .. `button#cell-8`, `iframe#preview`,
    // and CSS class selector `button#save.primary` + negative absence check `html_count = 0`:
    write(
        root,
        "prompts/board.prompt.md",
        "# Board\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `render` | `{}` | `{ html: text }` |\n| `handle_event` | `{ event: object }` | `{ html: text }` |\n\n## Controls\n\n| Control | Element |\n|---|---|\n| Cells | `button#cell-0` .. `button#cell-8` |\n| Save | `button#save` |\n| Frame | `iframe#preview` |\n",
    );
    write(
        root,
        "user_stories/board.md",
        "# Board\n\n## Acceptance criteria\n\n1. **play** Plays cell 4.\n",
    );
    write(
        root,
        "tests/board.json",
        &json!({
            "entry_path": "prompts/board.prompt.md",
            "steps": [
                {
                    "id": "open",
                    "op": "render",
                    "input": {},
                    "checks": {
                        "play": [
                            ["html_exists", "iframe#preview", true],
                            ["html_count", "button#save.primary", "=", 1],
                            ["html_exists", "button#admin-only", false],
                            ["html_count", "button#removed", "=", 0]
                        ]
                    }
                },
                {
                    "id": "click-4",
                    "op": "handle_event",
                    "input": {"event": {"kind": "button", "target": "cell-4"}},
                    "checks": {
                        "play": [["html_exists", "button#cell-4", true]]
                    }
                }
            ]
        })
        .to_string(),
    );
    let (sb, db) = lint(root);
    assert_eq!(sb, 0, "{db:#}");
    let ui_findings: Vec<&Value> = db["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| {
            matches!(
                f["code"].as_str(),
                Some("undeclared-html-selector" | "undeclared-screen-action")
            )
        })
        .collect();
    assert!(
        ui_findings.is_empty(),
        "range/iframe/class/negative-html must produce 0 UI findings: {ui_findings:#?}"
    );
}

#[test]
fn guard1_self_bound_and_cycles_fire_via_direct_local_peer_and_downstream_self_loop() {
    // 1. Direct & transitive (local op + peer prompt) `self-bound-port-prompt` MUST fire,
    // while unrelated unit step NOT reaching the port MUST stay silent.
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(
        root,
        "prompts/orch.prompt.md",
        "# Orch\n\nLinks: [Helper](helper.prompt.md)\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `start` | `{}` | `{ ok: bool }` | `dispatch` |\n| `dispatch` | `{}` | `{ ok: bool }` | `helper.relay` |\n| `health` | `{}` | `{ ok: bool }` | — |\n",
    );
    write(
        root,
        "prompts/helper.prompt.md",
        "# Helper\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `relay` | `{}` | `{ ok: bool }` | `orch.start` |\n",
    );
    write(
        root,
        "user_stories/orch.md",
        "# Orch\n\n## Acceptance criteria\n\n1. **ok** Runs.\n",
    );
    write(
        root,
        "tests/orch.json",
        &json!({
            "entry_path": "prompts/orch.prompt.md",
            "simulation": {
                "orch.start": "port.prompt(prompts/orch.prompt.md#start)"
            },
            "steps": [
                {"id": "hit-self", "op": "start", "input": {}, "checks": {"ok": [["result", "/ok", "=", true]]}},
                {"id": "safe-unit", "op": "health", "input": {}, "checks": {"ok": [["result", "/ok", "=", true]]}}
            ]
        })
        .to_string(),
    );
    let (status, doc) = lint(root);
    assert_eq!(status, 0, "preview guard must not fail lint: {doc:#}");
    let sb: Vec<&Value> = doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "self-bound-port-prompt")
        .collect();
    assert_eq!(
        sb.len(),
        1,
        "expected exactly 1 self-bound-port-prompt via local+peer reachability: {doc:#}"
    );
    assert!(sb[0]["message"]
        .as_str()
        .unwrap()
        .contains("steps.hit-self"));

    // 2. Downstream self-loop (`checkout#submit -> mailer#send -> mailer#send`) MUST fire
    // `port-prompt-recursion-cycle`, and step override breaking the cycle MUST silence it.
    let dir2 = tempfile::tempdir().unwrap();
    let root2 = dir2.path();
    write(
        root2,
        "prompts/checkout.prompt.md",
        "# Checkout\n\nLinks: [Mailer](mailer.prompt.md)\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `submit` | `{}` | `{ ok: bool }` | `mailer.send` |\n",
    );
    write(
        root2,
        "prompts/mailer.prompt.md",
        "# Mailer\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `send` | `{}` | `{ ok: bool }` | `mailer.send` |\n",
    );
    write(
        root2,
        "user_stories/checkout.md",
        "# Checkout\n\n## Acceptance criteria\n\n1. **ok** Submits.\n",
    );
    write(
        root2,
        "tests/checkout.json",
        &json!({
            "entry_path": "prompts/checkout.prompt.md",
            "simulation": {
                "mailer.send": "port.prompt(prompts/mailer.prompt.md#send)"
            },
            "steps": [{"id": "s1", "op": "submit", "input": {}, "checks": {"ok": [["result", "/ok", "=", true]]}}]
        })
        .to_string(),
    );
    let (s2, d2) = lint(root2);
    assert_eq!(s2, 0, "{d2:#}");
    let cyc: Vec<&Value> = d2["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "port-prompt-recursion-cycle")
        .collect();
    assert_eq!(
        cyc.len(),
        1,
        "downstream self-loop must fire port-prompt-recursion-cycle: {d2:#}"
    );
    assert!(cyc[0]["message"]
        .as_str()
        .unwrap()
        .contains("prompts/mailer.prompt.md#send -> prompts/mailer.prompt.md#send"));
}

#[test]
fn guard2_arrays_nested_missing_seed_optin_unused_seed_and_temporal_step_isolation() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(
        root,
        "pdd.json",
        r#"{"lint":{"rules":{"unbacked-world-seed":"warn"}}}"#,
    );
    write(
        root,
        "prompts/svc.prompt.md",
        "# Svc\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{}` | `{ ok: bool }` |\n",
    );
    write(
        root,
        "user_stories/svc.md",
        "# Svc\n\n## Acceptance criteria\n\n1. **ok** Runs.\n",
    );
    // 1. Array `contains`/`not_contains` must fail open (0 `unbacked-world-mutation`), while
    // genuinely unused inline `orphan` triggers opt-in `unbacked-world-seed`.
    write(
        root,
        "tests/svc.json",
        &json!({
            "entry_path": "prompts/svc.prompt.md",
            "initial_world": {"tags": ["vip"], "events": [], "orphan": {"k": 1}},
            "simulation": {"clock.now": "clock.now"},
            "steps": [{
                "id": "s1",
                "op": "run",
                "input": {},
                "checks": {
                    "ok": [
                        ["world", "/tags", "contains", "vip"],
                        ["world", "/events", "not_contains", "SECRET"]
                    ]
                }
            }]
        })
        .to_string(),
    );
    let (s1, d1) = lint(root);
    assert_eq!(s1, 0, "{d1:#}");
    let codes1: Vec<&str> = d1["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|f| f["code"].as_str())
        .collect();
    assert!(
        !codes1.contains(&"unbacked-world-mutation"),
        "array contains/not_contains must not trigger false unbacked-world-mutation: {d1:#}"
    );
    assert!(
        codes1.contains(&"unbacked-world-seed"),
        "opt-in unbacked-world-seed must fire for unused inline key: {d1:#}"
    );

    // 2. Nested unresolved `$seed` must NOT cascade `unbacked-world-mutation`!
    write(
        root,
        "tests/svc.json",
        &json!({
            "entry_path": "prompts/svc.prompt.md",
            "initial_world": {"accounts": {"$seed": "contracts/missing.json"}},
            "simulation": {"clock.now": "clock.now"},
            "steps": [{
                "id": "s1",
                "op": "run",
                "input": {},
                "checks": {"ok": [["world", "/accounts/0/balance", "=", 99]]}
            }]
        })
        .to_string(),
    );
    let (_s2, d2) = lint(root);
    let codes2: Vec<&str> = d2["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|f| f["code"].as_str())
        .collect();
    assert!(codes2.contains(&"seed-file-missing"), "{codes2:?}");
    assert!(
        !codes2.contains(&"unbacked-world-mutation"),
        "nested missing $seed must NOT cascade fake unbacked-world-mutation: {d2:#}"
    );

    // 3. Omitted simulation on step 1 with override ONLY on step 2 must NOT cause a false
    // warning on step 1 (temporal per-step model).
    write(
        root,
        "tests/svc.json",
        &json!({
            "entry_path": "prompts/svc.prompt.md",
            "initial_world": {"balance": 100},
            "steps": [
                {
                    "id": "s1",
                    "op": "run",
                    "input": {},
                    "checks": {"ok": [["world", "/balance", "=", 75]]}
                },
                {
                    "id": "s2",
                    "op": "run",
                    "input": {},
                    "simulation_overrides": [{
                        "operation": "clock.now",
                        "criterion_id": "ok",
                        "failure_quote": "q",
                        "reason": "r",
                        "binding": {"action": "clock.now"}
                    }],
                    "checks": {"ok": [["result", "/ok", "=", true]]}
                }
            ]
        })
        .to_string(),
    );
    let (s3, d3) = lint(root);
    assert_eq!(s3, 0, "{d3:#}");
    assert!(
        !d3["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "unbacked-world-mutation"),
        "later-step override must not retroactively break step 1 default-state fail-open: {d3:#}"
    );
}

#[test]
fn guard3_positive_and_negative_ranges_templates_links_and_error_absence() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(
        root,
        "docs/extra-controls.md",
        "# Extra UI Controls\n\n- `button#linked-ok`\n",
    );
    write(
        root,
        "prompts/screen.prompt.md",
        "# Screen\n\nSee [Policy](../policy.md#admin).\n\n## Dependencies\n\n- [Extra](../docs/extra-controls.md)\n\n<div data-id=\"secret\"></div>\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `render` | `{}` | `{ html: text }` |\n| `handle_event` | `{ event: object }` | `{ html: text }` |\n\n## Controls\n\n| Control | Element |\n|---|---|\n| Slots | `button#slot-01` through `button#slot-08` |\n| Grid | `div#cell-1-1` through `div#cell-4-4` |\n| Single hyphen | `button#step-1-3` |\n| Autopilot | `button#toggle-autopilot-<id>` |\n",
    );
    write(
        root,
        "user_stories/screen.md",
        "# Screen\n\n## Acceptance criteria\n\n1. **ok** Renders.\n",
    );
    write(
        root,
        "tests/screen.json",
        &json!({
            "entry_path": "prompts/screen.prompt.md",
            "steps": [
                {
                    "id": "valid-controls",
                    "op": "render",
                    "input": {},
                    "checks": {
                        "ok": [
                            ["html_exists", "button#slot-04", true],
                            ["html_exists", "div#cell-2-3", true],
                            ["html_exists", "button[id=\"toggle-autopilot-comp-macbook:maya-dev/pocket\"]", true],
                            ["html_exists", "button#linked-ok", true],
                            ["html_exists", "button#ghost-absent", false]
                        ]
                    }
                },
                {
                    "id": "valid-slash-event",
                    "op": "handle_event",
                    "input": {"event": {"kind": "button", "target": "toggle-autopilot-comp-macbook:maya-dev/pocket"}},
                    "checks": {"ok": [["html_exists", "button#slot-01", true]]}
                },
                {
                    "id": "undeclared-controls",
                    "op": "handle_event",
                    "input": {"event": {"kind": "button", "target": "admin"}},
                    "checks": {
                        "ok": [
                            ["error", "", "exists", false],
                            ["html_exists", "button#step-2", true],
                            ["html_exists", "div#secret", true]
                        ]
                    }
                }
            ]
        })
        .to_string(),
    );
    let (status, doc) = lint(root);
    assert_eq!(status, 0, "preview UI findings must not fail lint: {doc:#}");
    let html_msgs: Vec<String> = doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "undeclared-html-selector")
        .map(|f| f["message"].as_str().unwrap().to_string())
        .collect();
    let act_msgs: Vec<String> = doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "undeclared-screen-action")
        .map(|f| f["message"].as_str().unwrap().to_string())
        .collect();
    assert_eq!(
        html_msgs.len(),
        2,
        "expected exactly #step-2 (non-range) and #secret (data-id ignored), got: {html_msgs:?}"
    );
    assert!(html_msgs.iter().any(|m| m.contains("#step-2")));
    assert!(html_msgs.iter().any(|m| m.contains("#secret")));
    assert_eq!(
        act_msgs.len(),
        1,
        "error exists=false must NOT disable action check and link anchor #admin must NOT declare control: {act_msgs:?}"
    );
    assert!(act_msgs[0].contains("admin"));
}

#[test]
fn guard4_shadow_exclusion_return_shape_thin_wrapper_per_step_scope_and_bom_suppress() {
    // 1. Thin wrapper with DIFFERENT external wire arg AND return keys -> 0 findings across 4a, 4b, 4c!
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(
        root,
        "prompts/mail.prompt.md",
        "# Mail\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `send` | `{ recipient: text }` | `{ sent: bool }` | `mail.send` |\n\n## External ports\n\n- `mail.send`\n",
    );
    write(
        root,
        "user_stories/mail.md",
        "# Mail\n\n## Acceptance criteria\n\n1. **ok** Sends.\n",
    );
    write(
        root,
        "tests/mail.json",
        &json!({
            "entry_path": "prompts/mail.prompt.md",
            "simulation": {
                "mail.send": {
                    "action": "fixture.lookup",
                    "cases": [{"args": {"to": "alice@example.com"}, "result": {"message_id": "m1"}}]
                }
            },
            "steps": [{"id": "s1", "op": "send", "input": {"recipient": "alice@example.com"}, "checks": {"ok": [["result", "/sent", "=", true]]}}]
        })
        .to_string(),
    );
    let (s_wrap, d_wrap) = lint(root);
    assert_eq!(s_wrap, 0, "{d_wrap:#}");
    assert!(
        d_wrap["findings"].as_array().unwrap().is_empty(),
        "thin wrapper with different external arg & return keys must have 0 findings: {d_wrap:#}"
    );

    // 2. Shadowed owner excludes BOTH Guard 4b AND Guard 4c consistently whether 4a is active,
    // disabled via `lint_suppress`, or disabled via `pdd.json`!
    let dir2 = tempfile::tempdir().unwrap();
    let root2 = dir2.path();
    write(
        root2,
        "prompts/billing/checkout.prompt.md",
        "# Checkout\n\n## Dependencies

- [Invoices](invoices.prompt.md)\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{}` | `{ ok: bool }` |\n",
    );
    write(
        root2,
        "prompts/billing/invoices.prompt.md",
        "# Invoices\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `closeInvoice` | `{ invoice_id: text }` | `id: text, reason?: text` |\n",
    );
    write(
        root2,
        "user_stories/checkout.md",
        "# Checkout\n\n## Acceptance criteria\n\n1. **ok** Closes.\n",
    );
    let shadow_doc = json!({
        "entry_path": "prompts/billing/checkout.prompt.md",
        "simulation": {
            "billing.closeInvoice": {
                "action": "fixture.lookup",
                "cases": [{"args": {"invoiceId": "bad"}, "result": true}]
            }
        },
        "steps": [{"id": "s1", "op": "run", "input": {}, "checks": {"ok": [["result", "/ok", "=", true]]}}]
    });
    write(root2, "tests/checkout.json", &shadow_doc.to_string());
    let (sa, da) = lint(root2);
    assert_eq!(sa, 0, "shadowed port must exclude Guard 4c error: {da:#}");
    let ca: Vec<&str> = da["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|f| f["code"].as_str())
        .collect();
    assert_eq!(ca, vec!["mocked-port-owner-shadow"], "{da:#}");

    // Disabling 4a via `lint_suppress` must produce the EXACT same exclusion of 4b & 4c!
    let mut sup_shadow = shadow_doc.clone();
    sup_shadow["lint_suppress"] = json!(["mocked-port-owner-shadow"]);
    write(root2, "tests/checkout.json", &sup_shadow.to_string());
    let (sb, db) = lint(root2);
    assert_eq!(sb, 0, "{db:#}");
    assert!(
        db["findings"].as_array().unwrap().is_empty(),
        "lint_suppress on 4a must preserve shadow exclusion for 4b & 4c: {db:#}"
    );

    // 3. Cross-part linked owner (NOT shadowed): non-object composed reply `true` fires Guard 4b
    // (`mocked-port-return-shape`) and bad Takes key fires Guard 4c (`mocked-port-owner-mismatch`)!
    // Also verify step 2's Markdown directive & port declaration CANNOT silence step 1's override,
    // and a 4-space nested list fenced directive CANNOT silence step 1!
    let dir3 = tempfile::tempdir().unwrap();
    let root3 = dir3.path();
    write(
        root3,
        "prompts/app/runner.prompt.md",
        "# Runner\n\n1. Example:\n\n    ```html\n    <!-- pdd-lint-disable all -->\n    ```\n\n## Dependencies

- [Invoices](../billing/invoices.prompt.md)\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{}` | `{ ok: bool }` |\n",
    );
    write(
        root3,
        "prompts/app/other.prompt.md",
        "<!-- pdd-lint-disable mocked-port-owner-mismatch -->\n# Other\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `noop` | `{}` | `{ ok: bool }` | `billing.closeInvoice` |\n",
    );
    write(
        root3,
        "prompts/billing/invoices.prompt.md",
        "# Invoices\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `closeInvoice` | `{ invoice_id: text }` | `id: text, reason?: text` |\n",
    );
    write(
        root3,
        "user_stories/runner.md",
        "# Runner\n\n## Acceptance criteria\n\n1. **ok** Runs.\n",
    );
    write(
        root3,
        "tests/runner.json",
        &json!({
            "steps": [
                {
                    "id": "s1",
                    "entry_path": "prompts/app/runner.prompt.md",
                    "op": "run",
                    "input": {},
                    "simulation_overrides": [{
                        "operation": "billing.closeInvoice",
                        "criterion_id": "ok",
                        "failure_quote": "q",
                        "reason": "r",
                        "binding": {
                            "action": "fixture.lookup",
                            "cases": [{"args": {"invoiceId": "bad"}, "result": true}]
                        }
                    }],
                    "checks": {"ok": [["result", "/ok", "=", true]]}
                },
                {
                    "id": "s2",
                    "entry_path": "prompts/app/other.prompt.md",
                    "op": "noop",
                    "input": {},
                    "checks": {"ok": [["result", "/ok", "=", true]]}
                }
            ]
        })
        .to_string(),
    );
    let (sc, dc) = lint(root3);
    assert_eq!(
        sc, 1,
        "step 1 bad Takes must exit 1 despite step 2 directive & list-fenced example: {dc:#}"
    );
    let cc: Vec<&str> = dc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|f| f["code"].as_str())
        .collect();
    assert!(
        cc.contains(&"mocked-port-return-shape"),
        "non-object reply `true` against `id: text, reason?: text` must fire Guard 4b: {dc:#}"
    );
    assert!(
        cc.contains(&"mocked-port-owner-mismatch"),
        "step 1 bad Takes must fire Guard 4c even when step 2 suppresses it: {dc:#}"
    );

    // Explicit split-rule override (`mocked-port-owner-mismatch: off`, `mocked-port-return-shape: error`)
    write(
        root3,
        "pdd.json",
        r#"{"lint":{"rules":{"mocked-port-owner-mismatch":"off","mocked-port-return-shape":"error"}}}"#,
    );
    let (sd, dd) = lint(root3);
    assert_eq!(
        sd, 1,
        "explicit split-rule error overrides umbrella off: {dd:#}"
    );
    let cd: Vec<(&str, &str)> = dd["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|f| Some((f["code"].as_str()?, f["severity"].as_str()?)))
        .collect();
    assert!(
        cd.contains(&("mocked-port-return-shape", "error")),
        "{dd:#}"
    );
    assert!(
        !cd.iter().any(|(c, _)| *c == "mocked-port-owner-mismatch"),
        "{dd:#}"
    );
}

#[test]
fn round3_regressions_overflow_umbrella_precedence_scc_bom_wrappers_and_controls() {
    // 1. Canonical v1 scenario with UTF-8 BOM MUST fail with `invalid-json` (matching hosted
    // JSON.parse) rather than passing lint unchecked!
    let dir_bom = tempfile::tempdir().unwrap();
    let rb = dir_bom.path();
    write(
        rb,
        "prompts/app.prompt.md",
        "# App\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{}` | `{ ok: bool }` |\n",
    );
    write(
        rb,
        "user_stories/app.md",
        "# App\n\n## Acceptance criteria\n\n1. **ok** Runs.\n",
    );
    let bom_v1 = format!(
        "\u{feff}{}",
        json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": "user_stories/app.md",
            "criteria": [{"id": "ok", "text": "Runs."}],
            "initial_world": {},
            "simulation": {},
            "steps": [{
                "step_id": "s1",
                "entry_path": "prompts/app.prompt.md",
                "operation": "run",
                "input": {},
                "checks": [{"criterion_id": "ok", "target": "result", "path": "/ok", "op": "equals", "value": true}]
            }]
        })
    );
    write(rb, "tests/app.json", &bom_v1);
    let (s_bom, d_bom) = lint(rb);
    assert_eq!(
        s_bom, 1,
        "BOM scenario JSON must fail with invalid-json: {d_bom:#}"
    );
    assert!(
        d_bom["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "invalid-json"),
        "expected invalid-json on UTF-8 BOM scenario: {d_bom:#}"
    );

    // 2. 2D range overflow (`div#cell-0-1` .. `div#cell-18446744073709551615-1`), dotted HTML IDs
    // (`id="save.v2"`, bare column-0 `` `col0.id` `` in `## Controls`), `contracts/roles.md#admin`
    // in backticks NOT counting as a control, and `error /retryable = false` STILL counting as
    // error-expecting (not silencing error probe)!
    let dir_ui = tempfile::tempdir().unwrap();
    let rui = dir_ui.path();
    write(
        rui,
        "prompts/ui.prompt.md",
        "# UI\n\nRef `contracts/roles.md#admin`.\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `render` | `{}` | `{ html: text }` |\n| `handle_event` | `{ event: object }` | `{ html: text }` |\n\n## Controls\n\n| ID | Notes |\n|---|---|\n| `col0.id` | Bare col-0 dotted ID |\n| `div#cell-0-1` .. `div#cell-18446744073709551615-1` | Huge range must not panic |\n\n<button id=\"save.v2\">Save</button>\n",
    );
    write(
        rui,
        "user_stories/ui.md",
        "# UI\n\n## Acceptance criteria\n\n1. **ok** Renders.\n",
    );
    write(
        rui,
        "tests/ui.json",
        &json!({
            "entry_path": "prompts/ui.prompt.md",
            "steps": [
                {
                    "id": "valid-dotted",
                    "op": "render",
                    "input": {},
                    "checks": {
                        "ok": [
                            ["html_exists", "button[id=\"save.v2\"]", true],
                            ["html_exists", "button[id=\"col0.id\"]", true],
                            ["html_exists", "button#admin", true]
                        ]
                    }
                },
                {
                    "id": "error-retryable-probe",
                    "op": "handle_event",
                    "input": {"event": {"kind": "button", "target": "nonexistent"}},
                    "checks": {
                        "ok": [["error", "/retryable", "=", false]]
                    }
                }
            ]
        })
        .to_string(),
    );
    let (s_ui, d_ui) = lint(rui);
    assert_eq!(s_ui, 0, "{d_ui:#}");
    let html_codes: Vec<&str> = d_ui["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "undeclared-html-selector")
        .map(|f| f["message"].as_str().unwrap())
        .collect();
    assert_eq!(
        html_codes.len(),
        1,
        "save.v2 & col0.id must pass, while contracts/roles.md#admin must NOT declare #admin: {html_codes:?}"
    );
    assert!(html_codes[0].contains("#admin"));
    assert!(
        !d_ui["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "undeclared-screen-action"),
        "error /retryable = false expects an error object and must skip undeclared-screen-action: {d_ui:#}"
    );

    // 3. Local `lint_suppress: ["mocked-port-owner-mismatch"]` silences the blocking error
    // end-to-end, AND when `pdd.json` explicitly configures `mocked-port-return-shape: "error"`,
    // umbrella `lint_suppress` MUST NOT defeat the explicitly configured split rule!
    let dir_sup = tempfile::tempdir().unwrap();
    let rsup = dir_sup.path();
    write(
        rsup,
        "prompts/app/caller.prompt.md",
        "# Caller\n\n## Dependencies\n\n- [Invoices](../billing/invoices.prompt.md)\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{}` | `{ ok: bool }` |\n",
    );
    write(
        rsup,
        "prompts/billing/invoices.prompt.md",
        "# Invoices\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `closeInvoice` | `{ invoice_id: text }` | `{ id: text }` |\n",
    );
    write(
        rsup,
        "user_stories/caller.md",
        "# Caller\n\n## Acceptance criteria\n\n1. **ok** Runs.\n",
    );
    write(
        rsup,
        "tests/caller.json",
        &json!({
            "entry_path": "prompts/app/caller.prompt.md",
            "lint_suppress": ["mocked-port-owner-mismatch"],
            "simulation": {
                "billing.closeInvoice": {
                    "action": "fixture.lookup",
                    "cases": [{"args": {"invoiceId": "bad"}, "result": {"wrong": true}}]
                }
            },
            "steps": [{"id": "s1", "op": "run", "input": {}, "checks": {"ok": [["result", "/ok", "=", true]]}}]
        })
        .to_string(),
    );
    let (s_u1, d_u1) = lint(rsup);
    assert_eq!(
        s_u1, 0,
        "lint_suppress on mocked-port-owner-mismatch must silence blocking 4c: {d_u1:#}"
    );
    assert!(d_u1["findings"].as_array().unwrap().is_empty(), "{d_u1:#}");

    write(
        rsup,
        "pdd.json",
        r#"{"lint":{"rules":{"mocked-port-return-shape":"error"}}}"#,
    );
    let (s_u2, d_u2) = lint(rsup);
    assert_eq!(
        s_u2, 1,
        "explicit pdd.json split-rule error must NOT be defeated by local umbrella suppression: {d_u2:#}"
    );
    assert!(
        d_u2["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "mocked-port-return-shape" && f["severity"] == "error"),
        "{d_u2:#}"
    );

    // 4. Order-independent adapter cycle via Tarjan SCC: A calls B directly AND via adapter,
    //    and B calls A directly — MUST detect the adapter cycle regardless of call order!
    let dir_scc = tempfile::tempdir().unwrap();
    let rscc = dir_scc.path();
    write(
        rscc,
        "prompts/a.prompt.md",
        "# A\n\n## Dependencies\n\n- [B](b.prompt.md)\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `go` | `{}` | `{ ok: bool }` | `b.go`, `adapt.go` |\n",
    );
    write(
        rscc,
        "prompts/b.prompt.md",
        "# B\n\n## Dependencies\n\n- [A](a.prompt.md)\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `go` | `{}` | `{ ok: bool }` | `a.go` |\n",
    );
    write(
        rscc,
        "user_stories/a.md",
        "# A\n\n## Acceptance criteria\n\n1. **ok** Runs.\n",
    );
    write(
        rscc,
        "tests/a.json",
        &json!({
            "entry_path": "prompts/a.prompt.md",
            "simulation": {
                "adapt.go": "port.prompt(prompts/b.prompt.md#go)"
            },
            "steps": [{"id": "s1", "op": "go", "input": {}, "checks": {"ok": [["result", "/ok", "=", true]]}}]
        })
        .to_string(),
    );
    let (s_scc, d_scc) = lint(rscc);
    assert_eq!(s_scc, 0, "{d_scc:#}");
    assert!(
        d_scc["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "port-prompt-recursion-cycle"),
        "SCC cycle detector must find mixed direct+adapter cycle regardless of call order: {d_scc:#}"
    );

    // 5. Linked wrapper (`prompts/mail.prompt.md#send` declaring `## External ports: mail.send`)
    //    reached from `checkout.prompt.md` must NOT produce false Guard 4a/4b/4c findings!
    let dir_lw = tempfile::tempdir().unwrap();
    let rlw = dir_lw.path();
    write(
        rlw,
        "prompts/checkout.prompt.md",
        "# Checkout\n\n## Dependencies\n\n- [Mail](mail.prompt.md)\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `submit` | `{}` | `{ ok: bool }` | `mail.send` |\n",
    );
    write(
        rlw,
        "prompts/mail.prompt.md",
        "# Mail\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `send` | `{ recipient: text }` | `{ sent: bool }` | `mail.send` |\n\n## External ports\n\n- `mail.send`\n",
    );
    write(
        rlw,
        "user_stories/checkout.md",
        "# Checkout\n\n## Acceptance criteria\n\n1. **ok** Runs.\n",
    );
    write(
        rlw,
        "tests/checkout.json",
        &json!({
            "entry_path": "prompts/checkout.prompt.md",
            "simulation": {
                "mail.send": {
                    "action": "fixture.lookup",
                    "cases": [{"args": {"to": "alice@example.com"}, "result": {"message_id": "m1"}}]
                }
            },
            "steps": [{"id": "s1", "op": "submit", "input": {}, "checks": {"ok": [["result", "/ok", "=", true]]}}]
        })
        .to_string(),
    );
    let (s_lw, d_lw) = lint(rlw);
    assert_eq!(s_lw, 0, "{d_lw:#}");
    assert!(
        d_lw["findings"].as_array().unwrap().is_empty(),
        "linked wrapper declaring external mail.send must have 0 Guard 4a/4b/4c findings: {d_lw:#}"
    );
}

#[test]
fn round4_svg_selector_error_exists_false_and_top_level_per_entry_suppression() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    // 1. `svg#chart` is a valid HTML/SVG selector, NOT a file extension!
    write(
        root,
        "prompts/chart.prompt.md",
        "# Chart\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `render` | `{}` | `{ html: text }` |\n\n## Controls\n\n| Control | Element |\n|---|---|\n| Chart canvas | `svg#chart` |\n",
    );
    write(
        root,
        "user_stories/chart.md",
        "# Chart\n\n## Acceptance criteria\n\n1. **show** Renders chart.\n",
    );
    write(
        root,
        "tests/chart.json",
        &json!({
            "entry_path": "prompts/chart.prompt.md",
            "steps": [{
                "id": "s1",
                "op": "render",
                "input": {},
                "checks": {"show": [["html_exists", "svg#chart", true]]}
            }]
        })
        .to_string(),
    );
    let (s1, d1) = lint(root);
    assert_eq!(s1, 0, "{d1:#}");
    assert!(
        d1["findings"].as_array().unwrap().is_empty(),
        "svg#chart declared in ## Controls must not emit undeclared-html-selector: {d1:#}"
    );

    // 2. `error /code exists false` asserts error absence (so Guard 3 checks undeclared-screen-action);
    //    `error /retryable = false` expects an error object (so Guard 3 skips undeclared-screen-action)!
    let dir2 = tempfile::tempdir().unwrap();
    let r2 = dir2.path();
    write(
        r2,
        "prompts/err.prompt.md",
        "# Err\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `handle_event` | `{ event: object }` | `{ html: text }` |\n\n## Controls\n\n| Control | Element |\n|---|---|\n| Save | `button#save` |\n",
    );
    write(
        r2,
        "user_stories/err.md",
        "# Err\n\n## Acceptance criteria\n\n1. **ok** Succeeds.\n2. **fail** Fails.\n",
    );
    write(
        r2,
        "tests/err.json",
        &json!({
            "entry_path": "prompts/err.prompt.md",
            "steps": [
                {
                    "id": "no-err",
                    "op": "handle_event",
                    "input": {"event": {"kind": "button", "target": "ghost-ok"}},
                    "checks": {
                        "ok": [
                            ["error", "/code", "exists", false],
                            ["result", "/html", "=", "<div></div>"]
                        ]
                    }
                },
                {
                    "id": "has-err",
                    "op": "handle_event",
                    "input": {"event": {"kind": "button", "target": "ghost-err"}},
                    "checks": {
                        "fail": [
                            ["error", "/retryable", "=", false]
                        ]
                    }
                }
            ]
        })
        .to_string(),
    );
    let (s2, d2) = lint(r2);
    assert_eq!(s2, 0, "{d2:#}");
    let action_msgs: Vec<&str> = d2["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "undeclared-screen-action")
        .filter_map(|f| f["message"].as_str())
        .collect();
    assert!(
        action_msgs.iter().any(|m| m.contains("ghost-ok")),
        "error /code exists false asserts no error and must run undeclared-screen-action: {d2:#}"
    );
    assert!(
        !action_msgs.iter().any(|m| m.contains("ghost-err")),
        "error /retryable = false expects an error and must skip undeclared-screen-action: {d2:#}"
    );

    // 3. Top-level simulation mock with mixed entries:
    //    - step A calls `mail.send` through a prompt with `<!-- pdd-lint-disable self-bound-port-prompt -->`
    //    - step B does NOT reach `mail.send` at all
    //    Unrelated step B must NOT block step A's per-prompt suppression!
    let dir3 = tempfile::tempdir().unwrap();
    let r3 = dir3.path();
    write(
        r3,
        "prompts/mail.prompt.md",
        "<!-- pdd-lint-disable self-bound-port-prompt -->\n# Mail\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `send` | `{}` | `{ ok: bool }` | `mail.send` |\n",
    );
    write(
        r3,
        "prompts/other.prompt.md",
        "# Other\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `ping` | `{}` | `{ ok: bool }` |\n",
    );
    write(
        r3,
        "user_stories/mail.md",
        "# Mail\n\n## Acceptance criteria\n\n1. **ok** Works.\n",
    );
    write(
        r3,
        "tests/mail.json",
        &json!({
            "simulation": {"mail.send": {
                "action": "port.prompt",
                "target": "prompts/mail.prompt.md",
                "operation": "send",
                "max_calls": 4,
                "request_template": {},
                "request_mapping": [],
                "response_template": {"ok": true},
                "response_mapping": []
            }},
            "steps": [
                {"id": "s1", "entry_path": "prompts/mail.prompt.md", "op": "send", "input": {}, "checks": {"ok": [["result", "/ok", "=", true]]}},
                {"id": "s2", "entry_path": "prompts/other.prompt.md", "op": "ping", "input": {}, "checks": {"ok": [["result", "/ok", "=", true]]}}
            ]
        })
        .to_string(),
    );
    let (s3, d3) = lint(r3);
    assert_eq!(s3, 0, "{d3:#}");
    assert!(
        !d3["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "self-bound-port-prompt"),
        "unrelated step must not block per-prompt suppression of top-level self-bound-port-prompt: {d3:#}"
    );

    // 4. Nested missing `$seed` inside an external seed file emits `seed-file-missing`
    //    (and does NOT cascade into fake `unbacked-world-mutation`)!
    let dir4 = tempfile::tempdir().unwrap();
    let r4 = dir4.path();
    write(
        r4,
        "prompts/app.prompt.md",
        "# App\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{}` | `{ ok: bool }` |\n",
    );
    write(
        r4,
        "user_stories/app.md",
        "# App\n\n## Acceptance criteria\n\n1. **ok** Works.\n",
    );
    write(
        r4,
        "tests/outer-seed.json",
        r#"{"nested": {"$seed": "missing-inner-seed.json"}}"#,
    );
    write(
        r4,
        "tests/app.json",
        &json!({
            "entry_path": "prompts/app.prompt.md",
            "initial_world": {"$seed": "outer-seed.json"},
            "simulation": {"clock.now": "clock.now"},
            "steps": [{
                "id": "s1",
                "op": "run",
                "input": {},
                "checks": {"ok": [["world", "/nested/v", "=", 1]]}
            }]
        })
        .to_string(),
    );
    let (s4, d4) = lint(r4);
    assert_eq!(s4, 1, "missing nested seed file must fail lint: {d4:#}");
    assert!(
        d4["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "seed-file-missing"),
        "nested missing $seed inside external seed file must emit seed-file-missing: {d4:#}"
    );
    assert!(
        !d4["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "unbacked-world-mutation"),
        "unavailable seed world must not cascade into unbacked-world-mutation: {d4:#}"
    );

    // 5. `scalar-input` refusal MUST remain an error (not silently downgraded to warn)!
    let dir5 = tempfile::tempdir().unwrap();
    let r5 = dir5.path();
    write(
        r5,
        "prompts/scalar.prompt.md",
        "# Scalar\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{ x: int }` | `{ ok: bool }` |\n",
    );
    write(
        r5,
        "user_stories/scalar.md",
        "# Scalar\n\n## Acceptance criteria\n\n1. **ok** Works.\n",
    );
    write(
        r5,
        "tests/scalar.json",
        &json!({
            "entry_path": "prompts/scalar.prompt.md",
            "steps": [
                {
                    "id": "s1",
                    "op": "run",
                    "input": {"x": 1},
                    "checks": {"ok": [["result", "/ok", "=", true]]}
                },
                {
                    "id": "s2",
                    "op": "run",
                    "input": {"$step": "s1:/ok"},
                    "checks": {"ok": [["result", "/ok", "=", true]]}
                }
            ]
        })
        .to_string(),
    );
    let (s5, d5) = lint(r5);
    assert_eq!(s5, 1, "scalar-input must fail lint as an error: {d5:#}");
    assert!(
        d5["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "scalar-input" && f["severity"] == "error"),
        "scalar-input must have severity=error: {d5:#}"
    );
}

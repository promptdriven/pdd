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
            "id": "render",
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

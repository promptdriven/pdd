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

fn lint_with_fix(root: &Path, fix: bool, contracts_only: bool) -> (i32, Value) {
    use pdd_lint::runner::{run_local_lint_buffered_with_opts, LocalLintOptions};
    let mut request = LocalLintRequest::new(root, &[]);
    request.json = true;
    let opts = LocalLintOptions {
        fix,
        no_fix: !fix,
        contracts_only,
        ci: Some(false),
        ..LocalLintOptions::default()
    };
    let (mut stdout, mut stderr) = (String::new(), String::new());
    let status = run_local_lint_buffered_with_opts(&request, opts, &mut stdout, &mut stderr);
    let output = serde_json::from_str(&stdout)
        .unwrap_or_else(|err| panic!("parse lint output: {err}\n{stdout}\n{stderr}"));
    (status, output)
}

#[test]
fn local_lint_parity_for_wire_check_exemptions_and_compiled_interface_errors() {
    // 1. Hosted 3-key wire check_exemptions `{ criterion_id, reason, detail }` is accepted offline.
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let c1 = criterion_content_id("Alpha holds.", STORY_PATH);
    let c2 = criterion_content_id("Beta holds.", STORY_PATH);
    write(root, PROMPT_PATH, PROMPT);
    write(
        root,
        STORY_PATH,
        "# Board\n\n## Acceptance criteria\n\n1. Alpha holds.\n2. Beta holds.\n",
    );
    write(
        root,
        TEST_PATH,
        &json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": STORY_PATH,
            "initial_world": {},
            "criteria": [
                {"id": c1, "text": "Alpha holds."},
                {"id": c2, "text": "Beta holds."}
            ],
            "check_exemptions": [
                {
                    "criterion_id": c2,
                    "reason": "out-of-scope",
                    "detail": "covered by companion scenario"
                }
            ],
            "steps": [{
                "step_id": "s1",
                "entry_path": PROMPT_PATH,
                "operation": "render",
                "input": {},
                "checks": [{
                    "criterion_id": c1,
                    "target": "result",
                    "path": "/ok",
                    "op": "equals",
                    "value": true
                }]
            }]
        })
        .to_string(),
    );
    assert_finding(
        "wire 3-key exemption",
        &lint(root),
        Some(("legacy-criteria", "warn")),
    );

    // 2. Compiled Runtime interface missing the step operation refuses entry-operation-missing in local lint.
    let dir2 = tempfile::tempdir().unwrap();
    let root2 = dir2.path();
    let compiled_prompt = "# Board\n\n<details>\n<summary>Runtime interface</summary>\n\n```json\n{\"schema_version\":\"prompt-runtime.interface.v1\",\"status\":\"approved\",\"entries\":[{\"operation\":\"render\",\"input_schema\":{\"type\":\"object\"},\"output_schema\":{\"type\":\"object\"}}]}\n```\n</details>\n";
    let mut bad_op = short_scenario(json!(["result", "/ok", "=", true]));
    bad_op["steps"][0]["op"] = json!("missing_op");
    board(root2, compiled_prompt, &bad_op);
    assert_finding(
        "compiled entry-operation-missing",
        &lint(root2),
        Some(("entry-operation-missing", "error")),
    );

    // 3. Duplicate Runtime interface blocks refuse pdd-two-interfaces in local lint.
    let dir3 = tempfile::tempdir().unwrap();
    let root3 = dir3.path();
    let dup_prompt = format!(
        "{compiled_prompt}\n<details>\n<summary>Runtime interface</summary>\n\n```json\n{{\"schema_version\":\"prompt-runtime.interface.v1\",\"status\":\"approved\",\"entries\":[]}}\n```\n</details>\n"
    );
    board(
        root3,
        &dup_prompt,
        &short_scenario(json!(["result", "/ok", "=", true])),
    );
    assert_finding(
        "duplicate runtime interface",
        &lint(root3),
        Some(("pdd-two-interfaces", "error")),
    );
}

#[test]
fn seed_pointer_and_clock_diagnostics_and_safe_autofix() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let prompt = "# App\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `run` | Object | Object | `clock.now` |\n\n## External ports\n\n- `clock.now`\n";
    write(root, PROMPT_PATH, prompt);
    write(
        root,
        STORY_PATH,
        "# Clock story\n\n## Acceptance criteria\n\n1. **reads-clock** Reads the seeded clock.\n",
    );
    write(
        root,
        "fixtures/seed.json",
        "{\n  \"workspace\": { \"name\": \"demo\" }\n}\n",
    );

    // Combined M4 (missing leading `/`) + M5 (bare ISO-8601 timestamp under `set["clock"]`) + exact float token `1.0`.
    let authored = "{\n  \"entry_path\": \"prompts/board.prompt.md\",\n  \"initial_world\": {\n    \"$seed\": \"fixtures/seed.json\",\n    \"set\": {\n      \"clock\": \"2026-01-01T00:00:00Z\",\n      \"ratio\": 1.0\n    }\n  },\n  \"simulation\": {\n    \"clock.now\": \"clock.now(result=/now)\"\n  },\n  \"steps\": [\n    {\n      \"id\": \"s1\",\n      \"op\": \"run\",\n      \"input\": {},\n      \"checks\": {\n        \"reads-clock\": [[\"result\", \"/ok\", \"=\", true]]\n      }\n    }\n  ]\n}\n";
    write(root, TEST_PATH, authored);

    // Default read-only lint must NOT mutate scenario JSON and must emit invalid-pointer.
    let (rc0, doc0) = lint_with_fix(root, false, false);
    assert_eq!(rc0, 1, "{doc0}");
    assert_eq!(fs::read_to_string(root.join(TEST_PATH)).unwrap(), authored);
    assert!(
        doc0["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "invalid-pointer"),
        "{doc0}"
    );

    // Explicit `--fix` repairs BOTH M4 (`"clock"` -> `"/clock"`, `"ratio"` -> `"/ratio"`) and M5 (`{"now": ...}`) in one pass!
    let (rc1, doc1) = lint_with_fix(root, true, false);
    assert_eq!(rc1, 0, "{doc1}");
    let after = fs::read_to_string(root.join(TEST_PATH)).unwrap();
    assert!(
        after.contains("\"/clock\": {\"now\": \"2026-01-01T00:00:00Z\"}"),
        "{after}"
    );
    assert!(
        after.contains("\"/ratio\": 1.0"),
        "numeric token 1.0 must be preserved: {after}"
    );

    // Second `--fix` is 100% idempotent (0 bytes changed).
    let (rc2, doc2) = lint_with_fix(root, true, false);
    assert_eq!(rc2, 0, "{doc2}");
    assert_eq!(fs::read_to_string(root.join(TEST_PATH)).unwrap(), after);

    // Direct `initial_world.clock` bare epoch seconds diagnostic reports `initial_world.clock` (NOT `simulation.clock.now.clock`) + self-contained hint.
    let direct_clock = "{\n  \"entry_path\": \"prompts/board.prompt.md\",\n  \"initial_world\": {\n    \"clock\": 1767225600\n  },\n  \"simulation\": {\n    \"clock.now\": \"clock.now(result=/now)\"\n  },\n  \"steps\": [\n    {\n      \"id\": \"s1\",\n      \"op\": \"run\",\n      \"input\": {},\n      \"checks\": {\n        \"reads-clock\": [[\"result\", \"/ok\", \"=\", true]]\n      }\n    }\n  ]\n}\n";
    write(root, TEST_PATH, direct_clock);
    let (rc_clk, doc_clk) = lint_with_fix(root, false, false);
    assert_eq!(rc_clk, 1, "{doc_clk}");
    let clk_finding = doc_clk["findings"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["code"] == "invalid-simulation-binding")
        .expect("expected clock finding");
    let rendered = clk_finding.to_string();
    assert!(rendered.contains("(initial_world.clock)"), "{rendered}");
    assert!(
        !rendered.contains("simulation.clock.now.clock"),
        "{rendered}"
    );
    assert!(
        rendered.contains(r#"Set initial_world.clock to {\"now\": \"2026-01-01T00:00:00Z\"} (or {\"now\": <epoch seconds>})"#),
        "{rendered}"
    );

    // `--fix` wraps bare epoch number into `{"now": 1767225600}`.
    let (rc_clk_fix, doc_clk_fix) = lint_with_fix(root, true, false);
    assert_eq!(rc_clk_fix, 0, "{doc_clk_fix}");
    let after_clk = fs::read_to_string(root.join(TEST_PATH)).unwrap();
    assert!(
        after_clk.contains("\"clock\": {\"now\": 1767225600}"),
        "{after_clk}"
    );

    // Safety guardrails: colliding keys, keys with `/` or `~`, missing seed, and invalid clock strings are NEVER rewritten.
    let unsafe_doc = "{\n  \"entry_path\": \"prompts/board.prompt.md\",\n  \"initial_world\": {\n    \"$seed\": \"fixtures/seed.json\",\n    \"set\": {\n      \"workspace\": {},\n      \"/workspace\": {},\n      \"a/b\": 1,\n      \"c~d\": 2,\n      \"/clock\": \"not-a-timestamp\"\n    }\n  },\n  \"simulation\": {\n    \"clock.now\": \"clock.now(result=/now)\"\n  },\n  \"steps\": [\n    {\n      \"id\": \"s1\",\n      \"op\": \"run\",\n      \"input\": {},\n      \"checks\": {\n        \"reads-clock\": [[\"result\", \"/ok\", \"=\", true]]\n      }\n    }\n  ]\n}\n";
    write(root, TEST_PATH, unsafe_doc);
    let (rc_unsafe, _) = lint_with_fix(root, true, false);
    assert_eq!(rc_unsafe, 1);
    assert_eq!(
        fs::read_to_string(root.join(TEST_PATH)).unwrap(),
        unsafe_doc
    );
}

#[test]
fn selector_tag_conflict_is_fact_only_and_autofixes_unambiguous_tags() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let screen_prompt = "\
# Game

## Controls

| Control | Tag#id | Takes | Returns | Calls |
|---|---|---|---|---|
| Board squares | `button#cell-0` .. `button#cell-8` | `click` | `state.board` | — |
| Ambiguous | `span#ambig`, `div#ambig` | `click` | `state.x` | — |

Display-only: score `span#score`, status `span#status`.
";
    write(root, PROMPT_PATH, screen_prompt);
    write(
        root,
        STORY_PATH,
        "# Play\n\n## Acceptance criteria\n\n1. **show-status** Shows Ready and cell 4 and undeclared banner.\n",
    );

    // 1. Undeclared `#undeclared-banner` must emit ZERO findings (#4401 fact-only).
    write(
        root,
        TEST_PATH,
        &json!({
            "entry_path": PROMPT_PATH,
            "steps": [{
                "id": "open",
                "op": "render",
                "input": {},
                "checks": {
                    "show-status": [
                        ["html_text", "span#status", "=", "Ready"],
                        ["html_exists", "button#cell-4"],
                        ["html_exists", "div#undeclared-banner"]
                    ]
                }
            }]
        })
        .to_string(),
    );
    assert_finding("undeclared #id stays silent", &lint(root), None);

    // 2. Conflicting tags (`text#status`, `div#cell-4.active`, object selector `p#score`) emit selector-tag-conflict and autofix cleanly.
    let conflicting = "{\n  \"entry_path\": \"prompts/board.prompt.md\",\n  \"steps\": [\n    {\n      \"id\": \"open\",\n      \"op\": \"render\",\n      \"input\": {},\n      \"checks\": {\n        \"show-status\": [\n          [\"html_text\", \"text#status\", \"=\", \"Ready\"],\n          [\"html_exists\", \"div#cell-4.active\"],\n          [\"html_text\", {\"tag\": \"p\", \"attributes\": {\"id\": \"score\"}}, \"=\", \"0\"],\n          [\"html_exists\", \"div#undeclared-banner\"]\n        ]\n      }\n    }\n  ]\n}\n";
    write(root, TEST_PATH, conflicting);
    let (rc_err, doc_err) = lint_with_fix(root, false, false);
    assert_eq!(rc_err, 1, "{doc_err}");
    let conflicts: Vec<_> = doc_err["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "selector-tag-conflict")
        .collect();
    assert_eq!(conflicts.len(), 3, "{doc_err}");
    assert!(conflicts
        .iter()
        .any(|f| f["message"].as_str().unwrap().contains("span#status")));
    assert!(conflicts
        .iter()
        .any(|f| f["message"].as_str().unwrap().contains("button#cell-4")));
    assert!(conflicts
        .iter()
        .any(|f| f["message"].as_str().unwrap().contains("span#score")));

    let (rc_fixed, doc_fixed) = lint_with_fix(root, true, false);
    assert_eq!(rc_fixed, 0, "{doc_fixed}");
    let after = fs::read_to_string(root.join(TEST_PATH)).unwrap();
    assert!(after.contains("\"span#status\""), "{after}");
    assert!(after.contains("\"button#cell-4.active\""), "{after}");
    assert!(
        after.contains("{\"tag\": \"span\", \"attributes\": {\"id\": \"score\"}}"),
        "{after}"
    );
    assert!(after.contains("\"div#undeclared-banner\""), "{after}");

    // 3. Ambiguous multi-tag declaration (`span#ambig`, `div#ambig`) flags `p#ambig` and refuses auto-rewrite.
    let ambig = "{\n  \"entry_path\": \"prompts/board.prompt.md\",\n  \"steps\": [\n    {\n      \"id\": \"open\",\n      \"op\": \"render\",\n      \"input\": {},\n      \"checks\": {\n        \"show-status\": [[\"html_exists\", \"p#ambig\"]]\n      }\n    }\n  ]\n}\n";
    write(root, TEST_PATH, ambig);
    let (rc_ambig, doc_ambig) = lint_with_fix(root, true, false);
    assert_eq!(rc_ambig, 1, "{doc_ambig}");
    assert!(
        doc_ambig["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "selector-tag-conflict"),
        "{doc_ambig}"
    );
    assert_eq!(fs::read_to_string(root.join(TEST_PATH)).unwrap(), ambig);
}

#[test]
fn requirement_link_resolution_validates_stories_journeys_and_verify_checks() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(root, PROMPT_PATH, PROMPT);
    write(
        root,
        "pdd.json",
        r#"{"verify":{"checks":[{"id":"unit-tests","run":"echo ok","when":["src/**"]}]}}"#,
    );
    write(
        root,
        "user_stories/play.md",
        "# Play\n\n## Acceptance criteria\n\n1. **win-row** Wins a row.\n",
    );
    write(
        root,
        "tests/play.json",
        &json!({
            "entry_path": PROMPT_PATH,
            "steps": [{
                "id": "s1",
                "op": "render",
                "input": {},
                "checks": {"win-row": [["result", "/ok", "=", true]]}
            }]
        })
        .to_string(),
    );
    write(
        root,
        "user_stories/journeys/J1-checkout.md",
        "# Checkout journey\n\n## Acceptance criteria\n\n1. **paid-order** Pays order.\n",
    );
    write(
        root,
        "tests/J1-checkout.json",
        &json!({
            "entry_path": PROMPT_PATH,
            "steps": [{
                "id": "s1",
                "op": "render",
                "input": {},
                "checks": {"paid-order": [["result", "/ok", "=", true]]}
            }]
        })
        .to_string(),
    );
    write(
        root,
        "product/map.md",
        "\
# Demo: map

## Requirements

| Id | Requirement | Verified By |
|---|---|---|
| R1 | Win row | `play#win-row` |
| R2 | Journey | `J1-checkout#paid-order` |
| R3 | Native check | `verify:unit-tests` |
| R4 | Broken criterion | `play#ghost-criterion` |
| R5 | Broken story | `missing-story#foo` |
| R6 | Broken verify | `verify:no-such-check` |
| R7 | Deferred | LATER: phase 2 only |
",
    );
    write(
        root,
        "product/plan.md",
        "\
# Demo: plan

## Traceability

| Clause | Priority | Story:Criterion | Level |
|---|---|---|---|
| C1 | must | `play: win-row, ghost-crit` | Simulated |
| C2 | should | `Deferred-native: host firewall` | Deferred-native |
",
    );

    let (rc, doc) = lint_with_fix(root, false, false);
    assert_eq!(rc, 1, "{doc}");
    let broken: Vec<_> = doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "requirement-link-broken")
        .collect();
    assert_eq!(
        broken.len(),
        4,
        "expected 3 map errors + 1 plan warning: {doc}"
    );
    assert_eq!(
        broken
            .iter()
            .filter(|f| f["path"] == "product/map.md" && f["severity"] == "error")
            .count(),
        3,
        "{broken:?}"
    );
    assert_eq!(
        broken
            .iter()
            .filter(|f| f["path"] == "product/plan.md" && f["severity"] == "warn")
            .count(),
        1,
        "{broken:?}"
    );

    // Stage 0 `--contracts` mode suppresses requirement-link-broken before Stories exist.
    let (rc_contracts, doc_contracts) = lint_with_fix(root, false, true);
    assert_eq!(rc_contracts, 0, "{doc_contracts}");
    assert!(
        !doc_contracts["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "requirement-link-broken"),
        "{doc_contracts}"
    );
}

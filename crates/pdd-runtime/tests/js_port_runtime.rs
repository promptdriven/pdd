//! Ports of JS `pdd test` rendering and comparison tests to the Rust public API:
//! batch exit-code precedence, "Prompt tests" summary lines and marks, `criterion_coverage`,
//! `--target code` check operators, `--target both` comparison rules, blind-build agent
//! time limits, and live-local manifests, command limits and terminal write consent.
//! No network.

use pdd_runtime::check::render::{
    outcome_exit_code, render_json_with_meta, CheckJsonMeta, CheckRowMeta,
};
use pdd_runtime::client::state::BatchRow;
use pdd_runtime::compiled_test::checks::{evaluate_code_check, StepObservation};
use pdd_runtime::compiled_test::exact_json::{parse_exact_json, parse_strict_exact_json};
use pdd_runtime::compiled_test::target_both::compare_targets;
use pdd_runtime::live_local::{
    execute_local_command, parse_local_json, prompt_terminal_write_confirmation,
    spawn_local_command, validate_local_manifest, validate_local_request, LiveLocalError,
    LiveLocalPorts, LocalCommandOutcome,
};
use pdd_runtime::{run_blind_build, BlindBuildOptions};
use serde_json::{json, Value};
use std::collections::{BTreeMap, HashMap};
use std::ffi::CStr;
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Write};
use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
use std::os::unix::io::FromRawFd;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};
use tempfile::{tempdir, TempDir};

fn row(state: &str, story: &str, extra: Value) -> BatchRow {
    let mut doc = json!({
        "test": format!("tests/{story}.json"),
        "story": story,
        "state": state,
    });
    if let (Some(obj), Some(more)) = (doc.as_object_mut(), extra.as_object()) {
        for (k, v) in more {
            obj.insert(k.clone(), v.clone());
        }
    }
    serde_json::from_value(doc).unwrap()
}

fn rendered(rows: &[BatchRow], row_meta: &HashMap<String, CheckRowMeta>) -> Value {
    let meta = CheckJsonMeta {
        repo: Path::new("/repo"),
        source_sha256: None,
        coverage: Value::Null,
        max_calls_override: None,
        max_total_calls: None,
        full: true,
        explicit_selection: false,
        row_meta,
    };
    serde_json::from_str(&render_json_with_meta(rows, Some("b1"), &[], &meta)).unwrap()
}

const STATES: &[&str] = &[
    "passed", "failed", "refused", "not_run", "unknown", "queued", "running",
];

/// Rust's rule (owner decision, #3902/#3903): failed 1, then refused 4, then
/// unknown/queued/running 3, then not run 5; an empty batch is 0.
fn rust_exit(states: &[&str]) -> i32 {
    let has = |set: &[&str]| states.iter().any(|s| set.contains(s));
    if has(&["failed"]) {
        1
    } else if has(&["refused"]) {
        4
    } else if has(&["unknown", "queued", "running"]) {
        3
    } else if has(&["not_run"]) {
        5
    } else {
        0
    }
}

/// JS: runtime-no-verdict.formal, no-verdict.formal (exit precedence part).
/// Every batch of up to three rows maps to Rust's current exit precedence.
#[test]
fn batch_exit_code_follows_rust_precedence() {
    for (states, code) in [
        (vec![], 0),
        (vec!["passed"], 0),
        (vec!["unknown", "failed"], 1),
        (vec!["unknown", "refused"], 4),
        (vec!["not_run", "running"], 3),
        (vec!["passed", "not_run"], 5),
    ] {
        let rows: Vec<BatchRow> = states.iter().map(|s| row(s, "one", json!({}))).collect();
        assert_eq!(outcome_exit_code(&rows), code, "{states:?}");
    }
    let mut count = 0;
    for len in 0..=3u32 {
        for n in 0..STATES.len().pow(len) {
            let mut k = n;
            let states: Vec<&str> = (0..len)
                .map(|_| {
                    let s = STATES[k % STATES.len()];
                    k /= STATES.len();
                    s
                })
                .collect();
            let rows: Vec<BatchRow> = states
                .iter()
                .enumerate()
                .map(|(i, s)| row(s, &format!("story-{i}"), json!({})))
                .collect();
            assert_eq!(outcome_exit_code(&rows), rust_exit(&states), "{states:?}");
            count += 1;
        }
    }
    assert_eq!(count, 1 + 7 + 49 + 343);
}

/// JS: prompt-tests-line.vectors (replays test/fixtures/prompt-tests-line-cases.json),
/// no-verdict.formal (mark part). Each row gets "Prompt tests (story): …", the batch gets
/// "Prompt tests: …", "Runtime check" never appears, and the mark is ✗ / ✓ / "no verdict".
#[test]
fn prompt_tests_lines_and_summary_marks() {
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../test/fixtures/prompt-tests-line-cases.json");
    let scenario: Value = serde_json::from_str(&std::fs::read_to_string(fixture).unwrap()).unwrap();
    let mut seen = std::collections::BTreeSet::new();
    for step in scenario["steps"].as_array().unwrap() {
        assert_eq!(step["operation"], "renderJson");
        let rows: Vec<BatchRow> = step["input"]["rows"]
            .as_array()
            .unwrap()
            .iter()
            .map(|r| serde_json::from_value(r.clone()).unwrap())
            .collect();
        let result = rendered(&rows, &HashMap::new());
        for check in step["checks"].as_array().unwrap() {
            seen.insert(check["criterion_id"].as_str().unwrap().to_string());
            let actual = result
                .pointer(check["path"].as_str().unwrap())
                .unwrap_or(&Value::Null);
            let value = &check["value"];
            let label = format!("{} {} {}", step["step_id"], check["path"], check["op"]);
            match check["op"].as_str().unwrap() {
                "equals" => assert_eq!(actual, value, "{label}"),
                "not_equals" => assert_ne!(actual, value, "{label}"),
                "contains" => assert!(
                    actual.as_str().unwrap().contains(value.as_str().unwrap()),
                    "{label}: {actual}"
                ),
                "not_contains" => assert!(
                    !actual.as_str().unwrap().contains(value.as_str().unwrap()),
                    "{label}: {actual}"
                ),
                "count" => assert_eq!(
                    actual.as_array().map(Vec::len),
                    value.as_u64().map(|v| v as usize),
                    "{label}"
                ),
                other => panic!("Not replayed: {other}"),
            }
        }
    }
    let criteria: std::collections::BTreeSet<String> = scenario["criteria"]
        .as_array()
        .unwrap()
        .iter()
        .map(|c| c["id"].as_str().unwrap().to_string())
        .collect();
    assert_eq!(seen, criteria);

    // Marks: any failed -> ✗, all passed -> ✓, anything else -> "no verdict ·".
    for (states, mark) in [
        (vec![], "no verdict ·"),
        (vec!["passed"], "✓"),
        (vec!["passed", "passed"], "✓"),
        (vec!["failed", "running"], "✗"),
        (vec!["passed", "refused"], "no verdict ·"),
        (vec!["unknown", "not_run"], "no verdict ·"),
    ] {
        let rows: Vec<BatchRow> = states
            .iter()
            .enumerate()
            .map(|(i, s)| row(s, &format!("s{i}"), json!({})))
            .collect();
        let doc = rendered(&rows, &HashMap::new());
        let total = doc["summary_line"].as_str().unwrap();
        assert!(
            total.starts_with(&format!("Prompt tests: {mark} ")),
            "{states:?}: {total}"
        );
        for (i, r) in doc["rows"].as_array().unwrap().iter().enumerate() {
            let line = r["summary_line"].as_str().unwrap();
            assert!(
                line.starts_with(&format!("Prompt tests (s{i}): ")),
                "{line}"
            );
        }
    }
}

/// JS: pr-current-head-output. `criterion_coverage` counts checks per criterion, marks a
/// criterion checked only through `/exit_code` or `/exitCode`, lists reported criteria
/// with no checks as 0, and stays null when the facts are missing or malformed, without
/// changing the verdict.
#[test]
fn criterion_coverage_counts_checks_and_exit_code_only() {
    let chk = |cid: &str, path: &str| json!({"criterion_id": cid, "target": "result", "path": path, "passed": true});
    for state in ["passed", "failed"] {
        let r = row(
            state,
            "release",
            json!({"all_checks": [
                chk("AC1", "/stdout"), chk("AC2", "/exit_code"),
                chk("AC2", "/exitCode"), chk("AC4", "/exit_code"), chk("AC1", "/exit_code")
            ]}),
        );
        let mut meta = HashMap::new();
        meta.insert(
            "tests/release.json".to_string(),
            CheckRowMeta {
                job_doc: Some(json!({"result": {"report": {"criteria": [
                    {"criterion_id": "AC1"}, {"criterion_id": "AC2"}, {"criterion_id": "AC3"}
                ]}}})),
                ..CheckRowMeta::default()
            },
        );
        let doc = rendered(&[r], &meta);
        assert_eq!(
            doc["rows"][0]["criterion_coverage"],
            json!([
                {"criterion_id": "AC1", "check_count": 2, "exit_code_only": false},
                {"criterion_id": "AC2", "check_count": 2, "exit_code_only": true},
                {"criterion_id": "AC3", "check_count": 0, "exit_code_only": false},
                {"criterion_id": "AC4", "check_count": 1, "exit_code_only": true}
            ]),
            "{state}"
        );
    }
    for extra in [
        json!({}),
        json!({"all_checks": [{"target": "result", "path": "/exit_code"}]}),
        json!({"all_checks": [{"criterion_id": "", "path": "/exit_code"}]}),
        json!({"all_checks": [chk("AC1", "/exit_code"), {"criterion_id": null}]}),
    ] {
        let doc = rendered(&[row("passed", "legacy", extra.clone())], &HashMap::new());
        assert_eq!(doc["rows"][0]["criterion_coverage"], Value::Null, "{extra}");
        assert_eq!(doc["rows"][0]["state"], "passed");
        assert_eq!(doc["exit_code"], 0);
    }
}

fn exact(text: &str) -> pdd_runtime::compiled_test::exact_json::ExactValue {
    parse_exact_json(text).unwrap()
}

/// JS: code-pipeline-3741 `code-checks`. Exact big integers, Unicode code points and
/// case folding, strict `json_path` (duplicate keys never pass), integer relations, and
/// honest "not run" for world and calls checks without a bridge.
#[test]
fn code_checks_are_exact_and_unicode_aware() {
    let result = exact(
        r#"{"id":9007199254740993,"text":"Straße 😀","tags":["a","b"],
            "payload":"{\"id\":9007199254740993,\"count\":2}","dupPayload":"{\"a\":1,\"a\":2}",
            "subtotal":10000000000000001,"tax":2,"total":10000000000000003}"#,
    );
    let input = exact(r#"{"expected_id":9007199254740993}"#);
    let obs = StepObservation {
        result: Some(&result),
        error: None,
        has_error: false,
        input: &input,
        world: None,
        calls: None,
        world_available: false,
        calls_available: false,
    };
    let cases = [
        (
            r#""path":"/id","op":"equals","value":9007199254740993"#,
            "passed",
        ),
        (
            r#""path":"/id","op":"equals","value":9007199254740992"#,
            "failed",
        ),
        (
            r#""path":"/id","op":"not_equals","value":9007199254740992"#,
            "passed",
        ),
        (
            r#""path":"/id","op":"gt","value":9007199254740992"#,
            "passed",
        ),
        (
            r#""path":"/id","op":"at_least","value":9007199254740993"#,
            "passed",
        ),
        (
            r#""path":"/id","op":"at_most","value":9007199254740993"#,
            "passed",
        ),
        (
            r#""path":"/id","op":"one_of","value":[9007199254740992,9007199254740993]"#,
            "passed",
        ),
        (
            r#""path":"/tags","op":"all_in","value":["a","b","c"]"#,
            "passed",
        ),
        (r#""path":"/text","op":"contains","value":"😀""#, "passed"),
        (
            r#""path":"/text","op":"not_contains","value":"zzz""#,
            "passed",
        ),
        (
            r#""path":"/text","op":"equals_ignore_case","value":"STRASSE 😀""#,
            "passed",
        ),
        (r#""path":"/text","op":"count","value":8"#, "passed"),
        (
            r#""path":"/text","op":"at_most","measure":"length","value":8"#,
            "passed",
        ),
        (
            r#""path":"/payload","json_path":"/id","op":"equals","value":9007199254740993"#,
            "passed",
        ),
        (
            r#""path":"/dupPayload","json_path":"/a","op":"equals","value":2"#,
            "failed",
        ),
        (
            r#""path":"","op":"integer_relation","value":{"left":{"sum":[{"field":"/subtotal"},{"field":"/tax"}]},"compare":"eq","right":{"field":"/total"}}"#,
            "passed",
        ),
    ];
    for (body, status) in cases {
        let check = exact(&format!(
            r#"{{"criterion_id":"C1","target":"result",{body}}}"#
        ));
        let got = evaluate_code_check(&check, &obs);
        assert_eq!(got.status, status, "{body}: {:?}", got.reason);
    }
    assert!(parse_strict_exact_json(r#"{"a":1,"a":2}"#).is_err());
    for (target, path, words) in [
        ("world", "/k", "world"),
        ("calls", "/resources/db-save", "call"),
    ] {
        let check = exact(&format!(
            r#"{{"criterion_id":"C1","target":"{target}","path":"{path}","op":"equals","value":1}}"#
        ));
        let got = evaluate_code_check(&check, &obs);
        assert_eq!(got.status, "not run", "{target}");
        assert!(
            got.reason
                .as_deref()
                .unwrap_or("")
                .to_lowercase()
                .contains(words),
            "{target}: {:?}",
            got.reason
        );
    }
}

/// Code side of a two-step Story: `word` (AC1) and `digits` (AC2), each checking
/// `/stdout` and `/exit_code`.
fn code_report(digits_stdout: &str) -> Value {
    let passed = digits_stdout == "A1\n";
    json!({"commit": "abc1234", "stories": [{
    "story": "user_stories/demo.md", "status": if passed { "passed" } else { "failed" },
    "steps": [
        {"step_id": "word", "scenario": "tests/demo.json", "status": "passed", "checks": [
            {"criterion_id": "AC1", "path": "/stdout", "status": "passed", "expected": "ABC\n", "actual": "ABC\n"},
            {"criterion_id": "AC1", "path": "/exit_code", "status": "passed", "expected": 0, "actual": 0}]},
        {"step_id": "digits", "scenario": "tests/demo.json", "status": if passed { "passed" } else { "failed" }, "checks": [
            {"criterion_id": "AC2", "path": "/stdout", "status": if passed { "passed" } else { "failed" }, "expected": "A1\n", "actual": digits_stdout},
            {"criterion_id": "AC2", "path": "/exit_code", "status": "passed", "expected": 0, "actual": 0}]}
    ]}]})
}

fn interp(state: &str, failed: Value, extra: Value) -> Value {
    let mut r = json!({"story": "demo", "test": "tests/demo.json", "state": state, "failed_checks": failed, "calls": 2});
    for (k, v) in extra.as_object().unwrap() {
        r[k] = v.clone();
    }
    json!({"rows": [r]})
}

fn compare(code: &Value, interpreter: &Value) -> (Value, [usize; 4]) {
    let code = parse_exact_json(&code.to_string()).unwrap();
    let interpreter = parse_exact_json(&interpreter.to_string()).unwrap();
    let res = compare_targets(&code, Some(&interpreter));
    let story = res.stories[0].to_serde();
    (
        story,
        [res.compared, res.agree, res.disagree, res.not_compared],
    )
}

/// JS: target-both-3296. Same results agree; different results (or different failing
/// values) disagree; refused, unnamed or partly named interpreter failures are "not
/// compared", never "agree"; a failed check with no actual value is kept as missing.
#[test]
fn target_both_comparison_rules() {
    let digits_fail = json!({"criterion_id": "AC2", "step_id": "digits", "target": "result",
        "path": "/stdout", "expected": "A1\n", "actual": "A\n"});

    let (story, sum) = compare(
        &code_report("A1\n"),
        &interp("passed", json!([]), json!({})),
    );
    assert_eq!(
        (story["status"].clone(), sum),
        (json!("agree"), [4, 4, 0, 0])
    );

    let (story, sum) = compare(
        &code_report("A1\n"),
        &interp("failed", json!([digits_fail.clone()]), json!({})),
    );
    assert_eq!(sum, [4, 3, 1, 0]);
    assert_eq!(story["status"], "disagree");
    assert_eq!(
        story["differing_steps"],
        json!(["tests/demo.json · digits"])
    );
    assert_eq!(story["differing_criteria"], json!(["AC2"]));
    let diff: Vec<&Value> = story["checks"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|c| c["group"] == "disagree")
        .collect();
    assert_eq!(
        diff[0]["interpreter"],
        json!({"status": "failed", "actual": "A\n"})
    );
    assert_eq!(
        diff[0]["code"],
        json!({"status": "passed", "actual": "A1\n"})
    );

    // Both failing the same check: different values disagree, the same value agrees.
    for (actual, status) in [("B\n", "disagree"), ("A\n", "agree")] {
        let mut fc = digits_fail.clone();
        fc["actual"] = json!(actual);
        let (story, _) = compare(
            &code_report("A\n"),
            &interp("failed", json!([fc]), json!({})),
        );
        let row = story["checks"]
            .as_array()
            .unwrap()
            .iter()
            .find(|c| c["step_id"] == "digits" && c["path"] == "/stdout")
            .unwrap()
            .clone();
        assert_eq!(row["group"], status, "{actual}");
    }

    let (story, sum) = compare(
        &code_report("A1\n"),
        &interp(
            "refused",
            json!([]),
            json!({"why": null, "reason": {"code": "admission-refused", "message": "The scenario names an unknown operation."}}),
        ),
    );
    assert_eq!(
        (story["status"].clone(), sum[3]),
        (json!("not compared"), 4)
    );
    assert!(story["not_compared"]
        .as_array()
        .unwrap()
        .iter()
        .all(|n| n["reason"]
            == "The interpreter reported refused: The scenario names an unknown operation."));

    // JS code-pipeline-3741: a row run by local JIT or another engine is never compared.
    for extra in [
        json!({"jit_local": true}),
        json!({"execution_kind": "compiled"}),
    ] {
        let (story, sum) = compare(
            &code_report("A1\n"),
            &interp("passed", json!([]), extra.clone()),
        );
        assert_eq!(
            (story["status"].clone(), sum[1]),
            (json!("not compared"), 0),
            "{extra}"
        );
    }

    let mut no_step = digits_fail.clone();
    no_step["step_id"] = Value::Null;
    let mut other_path = digits_fail.clone();
    other_path["path"] = json!("/stderr");
    for (name, failed, extra) in [
        ("no failed checks", json!([]), json!({})),
        ("failed check without a step", json!([no_step]), json!({})),
        ("check the code step lacks", json!([other_path]), json!({})),
        (
            "fewer failed checks than counts",
            json!([digits_fail.clone()]),
            json!({"checks": {"passed": 2, "total": 4}}),
        ),
    ] {
        let (story, sum) = compare(&code_report("A1\n"), &interp("failed", failed, extra));
        assert_eq!(sum[1], 0, "{name}: {sum:?}");
        assert!(sum[3] >= 3, "{name}: {sum:?}");
        assert!(
            story["not_compared"]
                .as_array()
                .unwrap()
                .iter()
                .any(|n| n["reason"]
                    .as_str()
                    .unwrap()
                    .contains("did not name every failed check")),
            "{name}: {story}"
        );
    }
    let (_, sum) = compare(
        &code_report("A1\n"),
        &interp(
            "failed",
            json!([digits_fail.clone()]),
            json!({"checks": {"passed": 3, "total": 4}}),
        ),
    );
    assert_eq!(sum, [4, 3, 1, 0]);

    // Incomplete totals (aborted step, fallback 0/1) never fabricate agreement.
    let word_fail = json!({"criterion_id": "AC1", "step_id": "word", "target": "result",
        "path": "/stdout", "expected": "ABC\n", "actual": "abc\n"});
    for (failed, counts) in [
        (word_fail, json!({"passed": 1, "total": 2})),
        (digits_fail.clone(), json!({"passed": 0, "total": 1})),
    ] {
        let (_, sum) = compare(
            &code_report("A1\n"),
            &interp("failed", json!([failed]), json!({"checks": counts})),
        );
        assert_eq!(sum, [1, 0, 1, 3]);
    }

    // A failed interpreter check without `actual` stays missing (no fabricated value).
    let mut no_actual = digits_fail;
    no_actual.as_object_mut().unwrap().remove("actual");
    let (story, _) = compare(
        &code_report("A1\n"),
        &interp(
            "failed",
            json!([no_actual]),
            json!({"checks": {"passed": 3, "total": 4}}),
        ),
    );
    let row = story["checks"]
        .as_array()
        .unwrap()
        .iter()
        .find(|c| c["step_id"] == "digits" && c["path"] == "/stdout")
        .unwrap()
        .clone();
    assert_eq!(row["interpreter"], json!({"status": "failed"}));
    assert_eq!(row["group"], "disagree");
}

/// JS: code-pipeline-3741 `code-binding`. Commands are argv without a shell (no `;`,
/// newline or NUL), `{port}` only where allowed, target URLs are loopback-safe without
/// credentials, and pdd.json `targets` beat `entries`, which beat `commands`.
#[test]
fn code_binding_resolution_and_command_safety() {
    use pdd_runtime::compiled_test::binding::{
        normalize_binding_spec, resolve_code_binding, validate_command_spec, validate_target_url,
        CodeConfig,
    };
    for (spec, port, ok) in [
        (json!("node app.mjs"), false, true),
        (json!("node app.mjs; rm -rf /"), false, false),
        (json!("node app.mjs\nwhoami"), false, false),
        (json!("node app.mjs\u{0}bad"), false, false),
        (json!(["node", "app.mjs", "a;b"]), false, false),
        (json!(["node", "app.mjs", "bad\narg"]), false, false),
        (json!(["python3", "srv.py", "{port}"]), false, false),
        (json!(["python3", "srv.py", "{port}"]), true, true),
        (json!(["python3", "srv.py", "{other}"]), true, false),
    ] {
        assert_eq!(
            validate_command_spec(&spec, port).is_ok(),
            ok,
            "{spec} port={port}"
        );
    }
    assert_eq!(
        validate_target_url("http://127.0.0.1:8080/api/").unwrap(),
        "http://127.0.0.1:8080/api"
    );
    assert!(validate_target_url("http://user:pass@127.0.0.1:8080").is_err());
    assert!(validate_target_url("file:///etc/passwd").is_err());
    assert!(normalize_binding_spec(
        &json!({"kind": "http", "command": ["node", "s.mjs"], "url": "http://127.0.0.1:9000"}),
        None
    )
    .is_err());
    assert!(normalize_binding_spec(&json!({"kind": "http"}), None).is_err());
    let door = normalize_binding_spec(
        &json!({"kind": "door", "command": ["python3", "-m", "x"]}),
        None,
    )
    .unwrap();
    assert_eq!(door.kind, "door");

    let obj = |v: Value| v.as_object().unwrap().clone();
    let full = CodeConfig {
        present: true,
        valid: true,
        targets: obj(json!({
            "prompts/api/*.prompt.md": {"kind": "http", "command": ["node", "api.mjs", "--port", "{port}"], "ready": "/health"},
            "*": {"kind": "door", "command": ["node", "door.mjs"]}
        })),
        entries: obj(
            json!({"prompts/mcp.prompt.md": {"kind": "mcp", "command": ["node", "mcp.mjs"]}}),
        ),
        commands: obj(json!({"prompts/cli.prompt.md": "node cli.mjs"})),
        error: None,
    };
    let kind = |path: &str, cfg: &CodeConfig| {
        resolve_code_binding(path, None, cfg)
            .binding
            .map(|b| b.kind)
            .unwrap_or_default()
    };
    assert_eq!(kind("prompts/api/books.prompt.md", &full), "http");
    assert_eq!(kind("prompts/mcp.prompt.md", &full), "door");
    let entries_only = CodeConfig {
        targets: Default::default(),
        ..full.clone()
    };
    assert_eq!(kind("prompts/mcp.prompt.md", &entries_only), "mcp");
    assert_eq!(kind("prompts/cli.prompt.md", &entries_only), "cli");
}

// ---------------------------------------------------------------- blind build

fn bb_write(root: &Path, rel: &str, content: &str) {
    let abs = root.join(rel);
    if let Some(parent) = abs.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(abs, content).unwrap();
}

fn bb_git(dir: &Path, args: &[&str]) {
    let st = Command::new("git")
        .args(args)
        .current_dir(dir)
        .status()
        .unwrap();
    assert!(st.success(), "git {args:?}");
}

const BB_AGENT: &str = r#"#!/bin/sh
n=$(( $( (wc -l < 'CALLS') 2>/dev/null || echo 0) + 1 ))
cat > "BRIEFS/brief-$n.txt"
pwd >> 'CALLS'
case "$(cat 'MODE')" in
  sleep)
    echo '{"status":"working","done":["parse arguments"],"doing":"upper-case output","stuck_on":"app exits 1"}' > pdd-progress.json
    echo started
    sleep 30
    ;;
  ok)
    cat > app.sh <<'APP'
printf '%s\n' "$1" | tr a-z A-Z
APP
    echo '{"code":{"targets":{"prompts/shout.prompt.md":{"kind":"cli","command":["sh","app.sh"]}}}}' > pdd.json
    echo '[]' > pdd-decisions.json
    echo '{"status":"done","done":["all"],"doing":null,"stuck_on":null}' > pdd-progress.json
    ;;
esac
exit 0
"#;

struct BbSetup {
    _tmp: TempDir,
    repo: PathBuf,
    env: BTreeMap<String, String>,
    calls: PathBuf,
    briefs: PathBuf,
    mode: PathBuf,
}

/// One CLI Story (plain prompt + pdd.json command) and a fake agent named `fake` in HOME.
fn bb_setup() -> BbSetup {
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let home = tmp.path().join("home");
    let tmpdir = tmp.path().join("tmp");
    let agent = tmp.path().join("agent");
    let briefs = agent.join("briefs");
    for d in [&repo, &home, &tmpdir, &briefs] {
        fs::create_dir_all(d).unwrap();
    }
    bb_git(&repo, &["init", "-q"]);
    bb_write(
        &repo,
        "prompts/shout.prompt.md",
        "# Shout\n\nPrint the word in capitals.\n",
    );
    bb_write(
        &repo,
        "user_stories/shout.md",
        "# Shout\n\n## Acceptance criteria\n\n1. A word comes back in capitals.\n",
    );
    bb_write(
        &repo,
        "tests/shout.json",
        r#"{"schema_version":"prompt-runtime.program-scenario.v1","story_path":"user_stories/shout.md",
"criteria":[{"id":"AC1","text":"A word comes back in capitals."}],"initial_world":{},"simulation":{},"context":[],
"steps":[{"step_id":"one","entry_path":"prompts/shout.prompt.md","operation":"main","input":{"argv":["hi"]},
"checks":[{"criterion_id":"AC1","target":"result","path":"/stdout","op":"equals","value":"HI\n"},
{"criterion_id":"AC1","target":"result","path":"/exit_code","op":"equals","value":0}]}]}"#,
    );
    bb_write(
        &repo,
        "pdd.json",
        r#"{"code":{"targets":{"prompts/shout.prompt.md":{"kind":"cli","command":["sh","app.sh"]}}}}"#,
    );
    bb_git(&repo, &["add", "-A"]);
    bb_git(
        &repo,
        &[
            "-c",
            "user.email=t@example.com",
            "-c",
            "user.name=t",
            "commit",
            "-qm",
            "fixture",
        ],
    );
    let calls = agent.join("calls");
    let mode = agent.join("mode");
    let script = agent.join("agent.sh");
    fs::write(
        &script,
        BB_AGENT
            .replace("CALLS", &calls.to_string_lossy())
            .replace("BRIEFS", &briefs.to_string_lossy())
            .replace("MODE", &mode.to_string_lossy()),
    )
    .unwrap();
    fs::set_permissions(&script, fs::Permissions::from_mode(0o755)).unwrap();
    bb_write(
        &home,
        ".config/pdd/agents.json",
        &json!({"agents": [{"name": "fake", "command": ["sh", script.to_string_lossy()]}]})
            .to_string(),
    );
    let mut env = BTreeMap::new();
    env.insert(
        "PATH".to_string(),
        std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_string()),
    );
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert("TMPDIR".to_string(), tmpdir.to_string_lossy().into_owned());
    BbSetup {
        _tmp: tmp,
        repo,
        env,
        calls,
        briefs,
        mode,
    }
}

impl BbSetup {
    fn run(&self, mode: &str, words: &[&str], opts: BlindBuildOptions) -> (i32, Value) {
        fs::write(&self.mode, mode).unwrap();
        let words: Vec<String> = words.iter().map(|w| w.to_string()).collect();
        let code = run_blind_build(&self.repo, &words, &opts, &self.env);
        let latest = fs::read_to_string(self.repo.join(".pdd/blind-build/latest.json")).unwrap();
        (code, serde_json::from_str(&latest).unwrap())
    }

    fn calls(&self) -> Vec<String> {
        fs::read_to_string(&self.calls)
            .unwrap_or_default()
            .lines()
            .map(String::from)
            .collect()
    }
}

fn bb_new_run(timeout_mins: u64) -> BlindBuildOptions {
    BlindBuildOptions {
        builds: 1,
        agent: Some("fake".to_string()),
        timeout_mins,
        resume: None,
        json: false,
    }
}

#[test]
fn blind_build_agent_time_limit_leaves_a_checkpoint_and_resume_continues_in_the_same_folder() {
    let s = bb_setup();
    // timeout_mins 0 is the shortest agent limit (one second).
    let started = Instant::now();
    let (code, first) = s.run("sleep", &["shout"], bb_new_run(0));
    assert!(
        started.elapsed() < Duration::from_secs(15),
        "the agent is stopped at its time limit"
    );
    assert_eq!(code, 1);
    let build = &first["builds"][0];
    assert_eq!(build["finished"], false);
    assert_eq!(build["cases"], Value::Null);
    let checkpoint = &build["checkpoint"];
    assert_eq!(checkpoint["reason"], "timed out");
    assert_eq!(checkpoint["progress"]["doing"], "upper-case output");
    assert!(checkpoint["log_tail"]
        .as_array()
        .unwrap()
        .iter()
        .any(|l| l == "started"));
    let id = first["id"].as_str().unwrap().to_string();
    let log =
        fs::read_to_string(s.repo.join(format!(".pdd/blind-build/{id}/build-1.log"))).unwrap();
    assert!(log.contains("started"), "the agent log is kept: {log}");

    let resume = BlindBuildOptions {
        builds: 1,
        agent: None,
        timeout_mins: 1,
        resume: Some(id.clone()),
        json: false,
    };
    let (code, second) = s.run("ok", &[], resume);
    assert_eq!(code, 0, "{second}");
    let calls = s.calls();
    assert_eq!(calls.len(), 2, "only the unfinished agent runs again");
    assert_eq!(calls[0], calls[1], "resume continues in the same folder");
    let brief = fs::read_to_string(s.briefs.join("brief-2.txt")).unwrap();
    assert!(brief.contains("checkpoint"), "{brief}");
    assert!(brief.contains("upper-case output"), "{brief}");
    assert_eq!(second["id"], id.as_str());
    assert_eq!(second["builds"][0]["finished"], true);
    assert_eq!(second["builds"][0]["cases"]["passed"], 1);
    assert_eq!(second["builds"][0]["cases"]["total"], 1);
}

#[test]
fn blind_build_agent_that_exits_0_without_writing_code_fails_its_cases() {
    let s = bb_setup();
    let (code, report) = s.run("empty", &["shout"], bb_new_run(1));
    assert_eq!(code, 1);
    let build = &report["builds"][0];
    assert_eq!(build["finished"], true);
    assert_eq!(build["checkpoint"], Value::Null);
    assert_eq!(build["cases"]["passed"], 0);
}

// ---------------------------------------------------------------- live-local host

fn ll_manifest(cwd: &str, timeout_ms: u64, argv: &[&str]) -> Value {
    json!({
        "schema_version": "pdd.live-local-manifest.v1",
        "selection": {
            "schema_version": "prompt-runtime.resource-selection.v2",
            "resources": [{"resource": "tool", "mode": "real", "location": "local", "binding_id": "b1"}]
        },
        "commands": [{
            "binding_id": "b1", "resource": "tool", "operation": "read", "access": "read",
            "executable": "fixture",
            "argv": argv.iter().map(|a| json!({"literal": a})).collect::<Vec<_>>(),
            "parameters": [], "stdin": {"literal": ""}, "cwd": cwd, "environment": [],
            "timeout_ms": timeout_ms, "stdout_limit_bytes": 16384, "stderr_limit_bytes": 16384
        }]
    })
}

fn ll_request(cwd: &str, timeout_ms: u64, argv: &[&str]) -> Value {
    let mut full = vec!["fixture"];
    full.extend_from_slice(argv);
    json!({
        "schema_version": "prompt-runtime.local-command-request.v1",
        "request_id": "req-1", "run_id": "run-1", "action_id": "act-1", "attempt_id": "att-1",
        "call_id": "call-1", "graph_id": "g-1", "edge_id": "e-1",
        "resource": "tool", "operation": "read", "binding_id": "b1", "access": "read",
        "argv": full, "stdin": "", "cwd": cwd, "environment": [],
        "timeout_ms": timeout_ms, "stdout_limit_bytes": 16384, "stderr_limit_bytes": 16384
    })
}

fn ll_fixture(dir: &Path, body: &str) -> PathBuf {
    let path = dir.join("fixture");
    fs::write(&path, format!("#!/bin/sh\n{body}\n")).unwrap();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o700)).unwrap();
    path
}

fn ll_env() -> BTreeMap<String, String> {
    BTreeMap::from([("PATH".to_string(), "/usr/bin:/bin".to_string())])
}

#[test]
fn live_local_manifest_json_refuses_duplicate_keys_truncation_and_oversize() {
    let oversized = format!("{{\"pad\":\"{}\"}}", "a".repeat(2 * 1024 * 1024 + 16));
    for raw in [
        r#"{"x":1,"x":2}"#,
        r#"{"a":[{"x":1,"x":2}]}"#,
        "{",
        oversized.as_str(),
    ] {
        let err = parse_local_json(raw, "live-local-manifest-invalid").unwrap_err();
        assert_eq!(err.code(), "live-local-manifest-invalid", "{:.40}", raw);
    }
    let ok = parse_local_json(
        r#"{"x":[{"a":1},{"a":2}],"text":"\""}"#,
        "live-local-manifest-invalid",
    )
    .unwrap();
    assert_eq!(ok, json!({"x": [{"a": 1}, {"a": 2}], "text": "\""}));
}

#[test]
fn live_local_command_cwd_must_stay_a_relative_path_inside_the_repository() {
    for cwd in ["..", "/tmp", "a/../..", "..\\outside", "a//b", ""] {
        assert!(
            validate_local_manifest(&ll_manifest(cwd, 1000, &[])).is_err(),
            "manifest cwd {cwd:?} must be refused"
        );
    }
    let manifest = validate_local_manifest(&ll_manifest(".", 1000, &[])).unwrap();
    assert!(validate_local_request(&manifest, &ll_request(".", 1000, &[])).is_ok());
    for cwd in ["..", "/tmp", "sub"] {
        let err = validate_local_request(&manifest, &ll_request(cwd, 1000, &[])).unwrap_err();
        assert_eq!(
            err.code(),
            "live-local-policy-refused",
            "request cwd {cwd:?}"
        );
    }
}

struct LlSpawnPorts {
    exe: PathBuf,
    root: PathBuf,
    delivered: Option<Value>,
}

impl LiveLocalPorts for LlSpawnPorts {
    fn execute_request(&mut self, request: &Value) -> Result<LocalCommandOutcome, LiveLocalError> {
        spawn_local_command(&self.exe, request, &self.root, &ll_env(), &[])
    }
    fn confirm_write(&mut self, _: &str, _: &str, _: &[String]) -> bool {
        false
    }
    fn redact(&mut self, text: &str) -> Result<String, LiveLocalError> {
        Ok(text.to_string())
    }
    fn deliver_reply(&mut self, result: &Value) -> Result<bool, LiveLocalError> {
        self.delivered = Some(result.clone());
        Ok(true)
    }
}

#[test]
fn live_local_timeout_kills_the_command_group_and_oversized_output_is_never_delivered() {
    let root = tempdir().unwrap();
    let marker = root.path().join("survived");
    let marker_s = marker.to_string_lossy().to_string();
    let exe = ll_fixture(root.path(), "(sleep 0.4; touch \"$1\") &\nwait");
    let started = Instant::now();
    let outcome = spawn_local_command(
        &exe,
        &ll_request(".", 100, &[&marker_s]),
        root.path(),
        &ll_env(),
        &[],
    )
    .unwrap();
    assert!(outcome.timed_out);
    assert_eq!(outcome.exit_code, None);
    assert!(started.elapsed() < Duration::from_secs(5));
    thread::sleep(Duration::from_millis(900));
    assert!(
        !marker.exists(),
        "the background child of a timed-out command must be killed"
    );

    // Endless output past 1 MiB: the outcome is unknown and nothing is delivered.
    let exe = ll_fixture(root.path(), "yes x");
    let manifest = ll_manifest(".", 500, &[]).to_string();
    let request = ll_request(".", 500, &[]).to_string();
    let mut ports = LlSpawnPorts {
        exe,
        root: root.path().to_path_buf(),
        delivered: None,
    };
    let err = execute_local_command("live-local", &manifest, &request, false, false, &mut ports)
        .unwrap_err();
    assert_eq!(err.code(), "live-local-outcome-unknown");
    assert!(ports.delivered.is_none());
}

// ---------------------------------------------------------------- write consent on a real terminal

/// Child half: when `LL_CONSENT_ANSWERS` is set this test asks for consent that many times.
#[test]
fn ll_consent_pty_child() {
    let Ok(count) = std::env::var("LL_CONSENT_ANSWERS") else {
        return;
    };
    for _ in 0..count.parse::<usize>().unwrap() {
        let argv = ["fixture".to_string(), "--write".to_string()];
        let answer = prompt_terminal_write_confirmation("b1", "fixture", &argv);
        println!("LLRESULT:{answer}");
        let _ = std::io::stdout().flush();
    }
}

fn ll_child_command(count: usize) -> Command {
    let mut cmd = Command::new(std::env::current_exe().unwrap());
    cmd.args([
        "ll_consent_pty_child",
        "--exact",
        "--nocapture",
        "--test-threads=1",
    ])
    .env("LL_CONSENT_ANSWERS", count.to_string());
    cmd
}

fn ll_results(text: &str) -> Vec<bool> {
    // A terminal may echo control characters (`^D`) on the same line as the result.
    text.split("LLRESULT:")
        .skip(1)
        .map(|rest| rest.starts_with("true"))
        .collect()
}

/// Runs the child on a fresh pseudo-terminal; each answer is typed only after its prompt appears.
fn ll_consent_on_pty(answers: &[&str]) -> Vec<bool> {
    let (master, slave_path) = unsafe {
        let fd = libc::posix_openpt(libc::O_RDWR | libc::O_NOCTTY);
        assert!(fd >= 0, "posix_openpt");
        assert_eq!(libc::grantpt(fd), 0);
        assert_eq!(libc::unlockpt(fd), 0);
        let name = libc::ptsname(fd);
        assert!(!name.is_null());
        let path = PathBuf::from(CStr::from_ptr(name).to_string_lossy().into_owned());
        (File::from_raw_fd(fd), path)
    };
    let slave = OpenOptions::new()
        .read(true)
        .write(true)
        .custom_flags(libc::O_NOCTTY)
        .open(&slave_path)
        .unwrap();
    let mut child = ll_child_command(answers.len())
        .stdin(slave.try_clone().unwrap())
        .stdout(slave.try_clone().unwrap())
        .stderr(slave)
        .spawn()
        .unwrap();

    let seen = Arc::new(Mutex::new(Vec::<u8>::new()));
    let mut reader = master.try_clone().unwrap();
    let seen_bg = Arc::clone(&seen);
    let reader_thread = thread::spawn(move || {
        let mut buf = [0u8; 4096];
        while let Ok(n) = reader.read(&mut buf) {
            if n == 0 {
                break;
            }
            seen_bg.lock().unwrap().extend_from_slice(&buf[..n]);
        }
    });
    let mut writer = master;
    let deadline = Instant::now() + Duration::from_secs(20);
    for (i, answer) in answers.iter().enumerate() {
        loop {
            let text = String::from_utf8_lossy(&seen.lock().unwrap()).into_owned();
            if text.matches("Type exact").count() > i {
                break;
            }
            assert!(
                Instant::now() < deadline,
                "prompt {i} never appeared: {text}"
            );
            thread::sleep(Duration::from_millis(20));
        }
        writer.write_all(answer.as_bytes()).unwrap();
        writer.flush().unwrap();
    }
    loop {
        if child.try_wait().unwrap().is_some() {
            break;
        }
        if Instant::now() >= deadline {
            let _ = child.kill();
            panic!("consent child did not finish");
        }
        thread::sleep(Duration::from_millis(20));
    }
    drop(writer);
    let _ = reader_thread.join();
    let text = String::from_utf8_lossy(&seen.lock().unwrap()).into_owned();
    ll_results(&text)
}

#[test]
fn live_local_write_consent_needs_an_exact_yes_typed_at_the_terminal_for_each_call() {
    let cases: &[(&[&str], &[bool])] = &[
        (&["yes\n"], &[true]),
        (&["no\n"], &[false]),
        (&["\n"], &[false]),
        (&["\x04"], &[false]),
        (&["yes\n", "no\n"], &[true, false]),
        (&["yes\n", "yes\n"], &[true, true]),
    ];
    for (answers, expected) in cases {
        assert_eq!(&ll_consent_on_pty(answers), expected, "answers {answers:?}");
    }
    // Without a terminal the write is declined and no question is asked.
    let out = ll_child_command(1)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .unwrap();
    assert_eq!(
        ll_results(&String::from_utf8_lossy(&out.stdout)),
        vec![false]
    );
    assert!(!String::from_utf8_lossy(&out.stderr).contains("Type exact"));
}

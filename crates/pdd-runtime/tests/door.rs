use pdd_runtime::compiled_test::{execute_code_test_report, CodeTestOptions};
use serde_json::{json, Value};
use std::fs;
use std::process::Command;
use tempfile::TempDir;

fn fixture(program: &str, source: &str, scenario: &str, timeout_ms: u32) -> TempDir {
    let repo = tempfile::tempdir().unwrap();
    let path = repo.path();
    for dir in ["prompts", "tests", "user_stories"] {
        fs::create_dir(path.join(dir)).unwrap();
    }
    let harness = if program == "node" {
        "harness.mjs"
    } else {
        "harness.py"
    };
    fs::write(path.join("prompts/tally.prompt.md"), "# Tally\n").unwrap();
    fs::write(
        path.join("user_stories/tally.md"),
        "# Tally\n\nAs a clerk, I want to update my tally.\n\n## Acceptance criteria\n\n1. Updates the tally.\n",
    ).unwrap();
    fs::write(path.join("tests/tally.json"), scenario).unwrap();
    fs::write(path.join(harness), source).unwrap();
    fs::write(
        path.join("pdd.json"),
        json!({"code":{"targets":{"*":{
            "kind":"door", "command":[program, harness], "timeout_ms":timeout_ms,
            "env":{"DOOR_TEST_ENV":"test"}
        }}}})
        .to_string(),
    )
    .unwrap();
    for args in [&["init", "-q"][..], &["add", "."][..]] {
        assert!(Command::new("git")
            .args(args)
            .current_dir(path)
            .status()
            .unwrap()
            .success());
    }
    repo
}

fn run(repo: &TempDir) -> (i32, Value, String) {
    let run = execute_code_test_report(
        repo.path(),
        &[],
        &CodeTestOptions::default(),
        &std::env::vars().collect(),
    );
    let raw = pdd_runtime::compiled_test::exact_json::stringify_exact_json(
        &run.report.expect("compiled code report"),
    );
    (run.exit, serde_json::from_str(&raw).unwrap(), raw)
}

const SCENARIO: &str = r#"{
    "entry_path":"prompts/tally.prompt.md",
    "initial_world":{"total":922337203685477580800,"tags":[922337203685477580801]},
    "simulation":{"pay.charge":{"action":"fixture.lookup","cases":[{"result":3}]}},
    "steps":[
        {"id":"add","op":"add","input":{"n":922337203685477580801},
         "checks":{"1":[["result","/n","=",922337203685477580801],
                         ["world","/total","=",1844674407370955161601],
                         ["world","/tags","contains",922337203685477580801],
                         ["world","/tags","not_contains",922337203685477580802],
                         ["result","","contains","n"],
                         ["calls","pay.charge","=",2],
                         ["calls","internal:receipt","=",0],
                         ["calls","/resources","count",1]]}},
        {"id":"read","op":"read","input":{"prior":{"$step":"add#/n"}},
         "error":"denied",
         "simulation_overrides":[{"operation":"pay.charge","criterion_id":"1",
             "failure_quote":"Updates the tally","reason":"Exercise the alternate saved reply.",
             "binding":{"action":"fixture.lookup","cases":[{"result":7}]}}],
         "checks":{"1":[["world","/total","=",1844674407370955161601],
                         ["error","=","denied"],["calls","pay.charge","=",0]]}}
    ]
}"#;

const PYTHON: &str = r#"
import json, os, sys
print('{"v":"pdd.door.v1","hello":{"calls":["pay.charge","internal:receipt","audit.write"]}}', flush=True)
for number, line in enumerate(sys.stdin, 1):
    q = json.loads(line)
    assert q["id"] == number
    assert set(q) == {"v","id","entry_path","operation","input","world","simulation"}
    assert q["v"] == "pdd.door.v1" and q["entry_path"] == "prompts/tally.prompt.md"
    assert os.path.isfile("pdd.json") and os.environ["DOOR_TEST_ENV"] == "test"
    binding = q["simulation"]["pay.charge"]
    assert set(binding) == {"action", "cases"}
    if q["operation"] == "add":
        assert binding["cases"][0]["result"] == 3
        assert q["id"] == 1 and q["input"]["n"] == 922337203685477580801
        q["world"]["total"] += q["input"]["n"]
        r = {"result": q["input"], "calls": ["pay.charge", "pay.charge"]}
    else:
        assert binding["cases"][0]["result"] == 7
        assert q["id"] == 2 and q["input"]["prior"] == 922337203685477580801
        r = {"error":{"code":"denied","message":"Denied"}, "calls":[]}
    print(json.dumps(dict(r, id=q["id"], world=q["world"])), flush=True)
"#;

#[test]
fn door_carries_exact_world_and_grades_calls_and_errors_in_rust() {
    let repo = fixture("python3", PYTHON, SCENARIO, 2000);
    let (exit, report, raw) = run(&repo);
    assert_eq!(exit, 0, "{report}");
    assert!(raw.contains("1844674407370955161601"));
    assert_eq!(report["ai_calls"], 0);
    assert_eq!(report["stories"][0]["steps"].as_array().unwrap().len(), 2);
}

#[test]
fn door_world_mismatch_fails_and_unknown_call_cannot_pass() {
    let scenario = SCENARIO
        .replace("1844674407370955161601", "1844674407370955161602")
        .replace("internal:receipt", "internal:unknown");
    let (_, report, _) = run(&fixture("python3", PYTHON, &scenario, 2000));
    let checks = report["stories"][0]["steps"][0]["checks"]
        .as_array()
        .unwrap();
    assert!(checks
        .iter()
        .any(|c| c["target"] == "world" && c["status"] == "failed"));
    let unknown = checks
        .iter()
        .find(|c| c["path"] == "/internal/unknown")
        .unwrap();
    assert_eq!(unknown["status"], "not run");
    assert!(unknown["reason"]
        .as_str()
        .unwrap()
        .contains("not in the harness call list"));
}

#[test]
fn door_rejects_broken_exchanges() {
    let header = r#"print('{"v":"pdd.door.v1","hello":{"calls":[]}}', flush=True)
input()
"#;
    for (body, reason) in [
        ("raise SystemExit(7)", "exited"),
        ("import time; time.sleep(4)", "timed out"),
        ("print('this is not JSON')", "JSON"),
        (
            r#"print('{"id":9,"world":{},"result":null,"calls":[]}')"#,
            "id",
        ),
        (
            r#"print('{"id":1,"world":{},"result":null,"calls":["pay.charge"]}')"#,
            "pay.charge",
        ),
    ] {
        let source = format!("{header}{body}\n");
        let (exit, report, _) = run(&fixture("python3", &source, SCENARIO, 400));
        assert_eq!(exit, 1, "{report}");
        let step = &report["stories"][0]["steps"][0];
        assert_eq!(step["status"], "failed");
        assert!(step["reason"].as_str().unwrap().contains(reason), "{step}");
    }
}

#[test]
fn door_starters_replay_saved_replies_and_exact_numbers() {
    let scenario = r#"{
        "entry_path":"prompts/tally.prompt.md",
        "initial_world":{"total":-922337203685477580801},
        "simulation":{"pay.charge":{"action":"fixture.lookup","cases":[
            {"args":{"n":922337203685477580801},"result":922337203685477580802}
        ]}},
        "steps":[{"id":"add","op":"add","input":{"n":922337203685477580801},
          "checks":{"1":[["result","","=",922337203685477580802],
                          ["world","/total","=",1],
                          ["calls","pay.charge","=",1]]}}]
    }"#;
    let node = r#"
import { serve, savedReply } from './starter.mjs';
await serve((entry, operation, input, world, simulation) => {
    const calls = [];
    const result = savedReply(simulation, calls, 'pay.charge', input);
    return { result, world: { total: world.total + result }, calls };
}, ['pay.charge']);
"#;
    let python = r#"
from starter import serve, saved_reply
def dispatch(entry, operation, inp, world, simulation):
    calls = []
    result = saved_reply(simulation, calls, "pay.charge", inp)
    return {"result": result, "world": {"total": world["total"] + result}, "calls": calls}
serve(dispatch, ["pay.charge"])
"#;
    for (program, source, starter, content) in [
        (
            "node",
            node,
            "starter.mjs",
            include_str!("../../../examples/door/harness.mjs"),
        ),
        (
            "python3",
            python,
            "starter.py",
            include_str!("../../../examples/door/harness.py"),
        ),
    ] {
        let repo = fixture(program, source, scenario, 2000);
        fs::write(repo.path().join(starter), content).unwrap();
        let (exit, report, raw) = run(&repo);
        assert_eq!(exit, 0, "{program}: {report}");
        assert!(raw.contains("922337203685477580802"));
    }
}

#[test]
fn door_grades_the_expected_error_against_the_reply() {
    let scenario = SCENARIO.replace("\"denied\"", "\"other\"");
    let (exit, report, _) = run(&fixture("python3", PYTHON, &scenario, 2000));
    assert_eq!(exit, 1, "{report}");
    assert_eq!(report["stories"][0]["steps"][1]["status"], "failed");
}

#[test]
fn door_not_contains_on_object_fails_for_missing_key() {
    let scenario = SCENARIO.replace(
        r#"["result","","contains","n"]"#,
        r#"["world","","not_contains","absent"]"#,
    );
    let (exit, report, _) = run(&fixture("python3", PYTHON, &scenario, 2000));
    assert_eq!(exit, 1, "{report}");
    let checks = report["stories"][0]["steps"][0]["checks"]
        .as_array()
        .unwrap();
    assert!(checks.iter().any(|check| check["op"] == "not_contains"
        && check["path"] == ""
        && check["status"] == "failed"));
}

#[test]
fn door_call_names_use_scenario_shorthand() {
    let source = PYTHON
        .replace(
            r#"["pay.charge","internal:receipt","audit.write"]"#,
            r#"["pay.charge"," internal: receipt "," tally.pay.charge "]"#,
        )
        .replace(
            r#"["pay.charge", "pay.charge"]"#,
            r#"["pay.charge", " tally.pay.charge "]"#,
        );
    let (exit, report, _) = run(&fixture("python3", &source, SCENARIO, 2000));
    assert_eq!(exit, 0, "{report}");
}

pub(crate) use pdd_core::scenario::criterion_content_id;
use pdd_lint::runner::{run_local_lint_buffered, LocalLintRequest};
use serde_json::{json, Value};
use std::fs;
use std::path::Path;

pub(crate) const PROMPT_PATH: &str = "prompts/board.prompt.md";
pub(crate) const STORY_PATH: &str = "user_stories/board.md";
pub(crate) const TEST_PATH: &str = "tests/board.json";
pub(crate) const STORY_TEXT: &str = "The board contains a ready status.";
pub(crate) const PROMPT: &str = "# Board\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `render` | Object | Object |\n";

pub(crate) fn write(root: &Path, path: &str, text: &str) {
    let full_path = root.join(path);
    fs::create_dir_all(full_path.parent().unwrap()).unwrap();
    fs::write(full_path, text).unwrap();
}

pub(crate) fn lint(root: &Path) -> (i32, Value) {
    let mut request = LocalLintRequest::new(root, &[]);
    request.json = true;
    let (mut stdout, mut stderr) = (String::new(), String::new());
    let status = run_local_lint_buffered(&request, &mut stdout, &mut stderr);
    let output = serde_json::from_str(&stdout)
        .unwrap_or_else(|err| panic!("parse lint output: {err}\n{stdout}\n{stderr}"));
    (status, output)
}

pub(crate) fn assert_finding(label: &str, output: &(i32, Value), expected: Option<(&str, &str)>) {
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

pub(crate) fn short_scenario(check: Value) -> Value {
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

pub(crate) fn numbered_short_scenario(check: Value) -> Value {
    let mut scenario = short_scenario(check.clone());
    scenario["steps"][0]["checks"] = json!({"1": [check]});
    scenario
}

pub(crate) fn v1_scenario(check: Value) -> Value {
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

pub(crate) fn board(root: &Path, prompt: &str, scenario: &Value) {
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

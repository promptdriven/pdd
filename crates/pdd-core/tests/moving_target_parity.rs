use std::collections::BTreeSet;
use std::fs;
use std::path::Path;
use std::process::Command;

use serde_json::Value;
use tempfile::TempDir;

use pdd_core::core::discovery::{
    extract_story_criteria, has_acceptance_heading, is_candidate_scenario_json_path,
    looks_like_pdd_scenario_text,
};
use pdd_core::core::paths::is_test_owned_path;
use pdd_core::core::scenario_preflight::preflight_scenario_json;

fn bin_path() -> &'static str {
    env!("CARGO_BIN_EXE_pdd-core")
}

fn write_file(root: &Path, rel: &str, content: &str) {
    let full = root.join(rel);
    if let Some(parent) = full.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(full, content).unwrap();
}

fn run_git(root: &Path, args: &[&str]) {
    let out = Command::new("git")
        .args(args)
        .current_dir(root)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "git {:?} failed: {}",
        args,
        String::from_utf8_lossy(&out.stderr)
    );
}

fn init_repo() -> TempDir {
    let td = TempDir::new().unwrap();
    run_git(td.path(), &["init", "-b", "main"]);
    run_git(td.path(), &["config", "user.name", "Test"]);
    run_git(td.path(), &["config", "user.email", "test@example.com"]);
    td
}

#[test]
fn issue_3779_polyglot_non_scenario_json_is_not_false_orphan() {
    assert!(!is_candidate_scenario_json_path("tests/cases.json", false));
    assert!(!is_candidate_scenario_json_path(
        "tests/foo.cases.json",
        false
    ));
    assert!(!is_candidate_scenario_json_path(
        "tests/app-map.json",
        false
    ));
    assert!(is_candidate_scenario_json_path("tests/custom.json", false));
    assert!(!looks_like_pdd_scenario_text(r#"{"users": [1, 2, 3]}"#));
    assert!(!looks_like_pdd_scenario_text(
        r#"{"schema_version": "pdd.native-cases.v1", "cases": []}"#
    ));
    assert!(looks_like_pdd_scenario_text(
        r#"{"schema_version": "prompt-runtime.program-scenario.v1", "steps": []}"#
    ));
    assert!(looks_like_pdd_scenario_text(
        r#"{"story_path": "user_stories/login.md", "steps": []}"#
    ));

    // Real repo check: polyglot JSON data under tests/ does NOT trigger orphan warnings
    let repo = init_repo();
    write_file(
        repo.path(),
        "prompts/app.prompt.md",
        "# App\n\n## Dependencies\n\nNone.\n",
    );
    write_file(
        repo.path(),
        "tests/custom-fixture.json",
        r#"{"expected": 42}"#,
    );
    write_file(
        repo.path(),
        "tests/real-orphan.json",
        r#"{"story_path": "user_stories/missing.md", "steps": []}"#,
    );
    run_git(repo.path(), &["add", "."]);
    run_git(repo.path(), &["commit", "-m", "init"]);

    let out = Command::new(bin_path())
        .args(["files", "--json"])
        .current_dir(repo.path())
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0));
    let v: Value = serde_json::from_slice(&out.stdout).unwrap();
    let orphans = v["orphans"].as_array().unwrap();
    assert_eq!(orphans.len(), 1);
    assert_eq!(orphans[0]["path"], "tests/real-orphan.json");
}

#[test]
fn issue_3778_crlf_story_acceptance_and_criteria() {
    let crlf_story = "# Login\r\n\r\n## Acceptance Criteria\r\n\r\n1. Accepts valid token.\r\n2. Rejects expired token.\r\n";
    assert!(has_acceptance_heading(crlf_story));
    let criteria = extract_story_criteria(crlf_story, "user_stories/login.md");
    assert_eq!(criteria.len(), 2);
    assert_eq!(criteria[0].text, "Accepts valid token.");
    assert_eq!(criteria[1].text, "Rejects expired token.");
}

#[test]
fn issue_3765_rejects_dollar_step_in_checks_and_tests_py_is_test_owned() {
    assert!(is_test_owned_path("tests_py/browser/preview_app.py"));
    assert!(is_test_owned_path("test-e2e/smoke.ts"));

    let mut vis = BTreeSet::new();
    vis.insert("prompts/a.prompt.md".to_string());
    let raw = r#"{
      "entry_path": "prompts/a.prompt.md",
      "steps": [
        { "id": "s1", "op": "run", "input": {}, "checks": { "1": [["result", "/ok", "=", { "$step": "s0" }]] } }
      ]
    }"#;
    let pf = preflight_scenario_json("tests/a.json", raw, None, None, &vis);
    assert!(
        pf.refusals.iter().any(|r| r.message.contains("$step")),
        "expected $step refusal in checks, got {:?}",
        pf.refusals
    );
}

#[test]
fn issue_3761_3722_3768_venv_shadow_bin_scenario_16kib_and_prompt_changed() {
    let repo = init_repo();
    write_file(
        repo.path(),
        "prompts/greeter.prompt.md",
        "# Greeter\n\nOwn `src/greeter.rs`.\n\n## Dependencies\n\nNone.\n",
    );
    write_file(
        repo.path(),
        "src/greeter.rs",
        "// Prompt: prompts/greeter.prompt.md\n\npub fn greet() -> &'static str { \"hi\" }\n",
    );
    write_file(
        repo.path(),
        "user_stories/greeter.md",
        "# Greeter\n\n## Acceptance criteria\n\n1. Greets user.\n",
    );
    let big_seed = "x".repeat(17_000);
    write_file(
        repo.path(),
        "tests/greeter.json",
        &format!(
            r#"{{"entry_path":"prompts/greeter.prompt.md","initial_world":{{"blob":"{big_seed}"}},"steps":[{{"id":"s1","op":"greet","input":{{}},"checks":{{"1":[["result","/ok","=",true]]}}}}]}}"#
        ),
    );
    run_git(repo.path(), &["add", "."]);
    run_git(repo.path(), &["commit", "-m", "base"]);

    // #3722: 16384-byte scenario-oversized threshold
    let lint_out = Command::new(bin_path())
        .args(["lint", "--json"])
        .current_dir(repo.path())
        .output()
        .unwrap();
    assert_eq!(lint_out.status.code(), Some(0));
    let lv: Value = serde_json::from_slice(&lint_out.stdout).unwrap();
    assert!(lv["findings"].as_array().unwrap().iter().any(|f| {
        f["code"] == "scenario-oversized" && f["message"].as_str().unwrap_or("").contains("16384")
    }));

    // #3768: prompt edit triggers prompt-changed update drift on untouched owned code
    write_file(
        repo.path(),
        "prompts/greeter.prompt.md",
        "# Greeter\n\nOwn `src/greeter.rs`.\nUpdated behavior.\n\n## Dependencies\n\nNone.\n",
    );
    let upd_out = Command::new(bin_path())
        .args(["update", "--check", "--json"])
        .current_dir(repo.path())
        .output()
        .unwrap();
    assert_eq!(upd_out.status.code(), Some(0));
    let uv: Value = serde_json::from_slice(&upd_out.stdout).unwrap();
    assert_eq!(uv["modules"][0]["status"], "prompt-changed");
    assert_eq!(uv["modules"][0]["path"], "src/greeter.rs");

    // #3761: untracked .venv/bin/pytest flagged as Python virtual environment shadow binary
    write_file(repo.path(), ".venv/bin/pytest", "#!/bin/sh\nexit 0\n");
    let diff_out = Command::new(bin_path())
        .args(["lint", "--diff", "--json"])
        .current_dir(repo.path())
        .output()
        .unwrap();
    assert_eq!(diff_out.status.code(), Some(1));
    let dv: Value = serde_json::from_slice(&diff_out.stdout).unwrap();
    let msg = dv["diff"]["errors"][0]["formatted"].as_str().unwrap_or("");
    assert!(msg.contains("diff-shadow-bin"));
    assert!(msg.contains("Python virtual environment"));
}

// Prompt: prompts/cli/code-space-jit-promote.prompt.md

use pdd_core::{
    code_jit::{Route, Unit, Workspace},
    discovery::discover_project,
};
use pdd_runtime::code_jit::{
    builder::verify_local,
    process::{binding, ProcessAdapter},
};
use serde_json::{json, Value};
use std::{fs, process::Command};
const OWNER: &str = "prompts/add.prompt.md";
const BIN: &str = env!("CARGO_BIN_EXE_pdd");

#[test]
fn trusted_teammate_runs_actual_cli_story_once_without_a_provider() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("live");
    for path in ["prompts", "tests", "user_stories"] {
        fs::create_dir_all(root.join(path)).unwrap();
    }
    assert!(Command::new("git")
        .args(["init", "-q"])
        .current_dir(&root)
        .status()
        .unwrap()
        .success());
    fs::write(root.join(OWNER), "# Add one\n\nPrint the input plus one.\n").unwrap();
    fs::write(
        root.join("add.py"),
        format!("# Prompt: {OWNER}\nimport sys\nprint(int(sys.argv[1])+1)\n"),
    )
    .unwrap();
    fs::write(
        root.join("user_stories/add.md"),
        "# Addition\n\n## Acceptance criteria\n\n1. Add one.\n",
    )
    .unwrap();
    fs::write(
        root.join("pdd.json"),
        json!({"code":{"commands":{(OWNER):"python3 add.py"}}}).to_string(),
    )
    .unwrap();
    fs::write(root.join("tests/add.json"),json!({
        "schema_version":"prompt-runtime.program-scenario.v1","story_path":"user_stories/add.md",
        "criteria":[{"id":"AC1","text":"Add one."}],"initial_world":{},"simulation":{},"context":[],
        "steps":[{"step_id":"one","entry_path":OWNER,"operation":"main","input":{"argv":["41"],"stdin":""},
        "checks":[{"criterion_id":"AC1","target":"result","path":"/stdout","op":"equals","value":"42\n"}]}]
    }).to_string()).unwrap();
    let found = discover_project(&root, true).unwrap();
    let unit = Unit::discover(
        &found,
        OWNER,
        [],
        format!("pdd-{}", env!("CARGO_PKG_VERSION")),
    );
    assert!(unit.owned().iter().any(|path| path == "add.py"));
    let pin = unit.capture(&root).unwrap();
    let state = tmp.path().join("state");
    let ws = Workspace::at(
        &root,
        &state,
        [(OWNER.into(), binding(&root, OWNER).unwrap().unwrap())].into(),
    )
    .unwrap();
    let adapter = ProcessAdapter {
        builder: Some(tmp.path().join("missing")),
        pdd: BIN.into(),
    };
    assert!(verify_local(&ws, &pin, &adapter).is_err());
    ws.approve().unwrap();
    assert_eq!(
        verify_local(&ws, &pin, &adapter).unwrap().action,
        "verify-local"
    );
    assert_eq!(ws.workspace_trust(OWNER, &pin).unwrap().route, Route::Local);
    assert!(!root.join(".pdd/records").exists());
    let out = Command::new(BIN)
        .args(["jit", "status", OWNER, "--json"])
        .current_dir(&root)
        .env("XDG_STATE_HOME", &state)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    let rows: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(rows[0]["decision"]["state"], "ready");
}
#[cfg(unix)]
#[test]
fn compile_passes_pins_and_refuses_packages_before_verification() {
    use std::os::unix::fs::PermissionsExt;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("live");
    fs::create_dir_all(root.join("prompts")).unwrap();
    assert!(Command::new("git")
        .args(["init", "-q"])
        .current_dir(&root)
        .status()
        .unwrap()
        .success());
    fs::write(root.join(OWNER), "# Integer").unwrap();
    let generator = tmp.path().join("compiler");
    fs::write(&generator,r#"#!/usr/bin/env python3
import json,sys
from pathlib import Path
request=json.load(sys.stdin)
Path(__file__).with_suffix('.json').write_text(json.dumps(request))
print(json.dumps(dict(files={},needs_package=True,binding=dict(kind='cli',start=['python3'],build=[],env=[]))))
"#).unwrap();
    fs::set_permissions(&generator, fs::Permissions::from_mode(0o755)).unwrap();
    let out = Command::new(BIN)
        .args([
            "jit", "compile", OWNER, "--fresh", "--model", "selected", "--effort", "high",
        ])
        .current_dir(&root)
        .env("PDD_JIT_BUILDER", &generator)
        .env("XDG_STATE_HOME", tmp.path().join("state"))
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("package approval required"),
        "{out:?}"
    );
    let request: Value =
        serde_json::from_slice(&fs::read(generator.with_extension("json")).unwrap()).unwrap();
    assert_eq!(request["model"], "selected");
    assert_eq!(request["effort"], "high");
    assert!(request["prompt_diff"].is_null());
    assert!(!root.join(".pdd").exists());
}

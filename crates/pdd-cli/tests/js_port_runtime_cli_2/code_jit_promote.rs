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
        repo_root: Some(root.clone()),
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
request=json.load(sys.stdin)
sys.stderr.write("REQ:" + json.dumps(request) + "\n")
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
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("package approval required"), "{out:?}");
    let req_line = stderr
        .lines()
        .find_map(|line| line.strip_prefix("REQ:"))
        .unwrap_or_else(|| panic!("missing REQ line in stderr: {stderr}"));
    let request: Value = serde_json::from_str(req_line).unwrap();
    assert_eq!(request["model"], "selected");
    assert_eq!(request["effort"], "high");
    assert!(request["prompt_diff"].is_null());
    assert!(!root.join(".pdd").exists());
}

#[cfg(unix)]
#[test]
fn real_jit_compile_builds_and_verifies_javascript_python_and_rust_projects() {
    use std::os::unix::fs::PermissionsExt;
    let (origin, _seen) = super::fake_runtime(|_doc| {
        (
            "passed".to_string(),
            json!({
                "samples": [{
                    "steps": [{
                        "step_id": "one",
                        "checks": [
                            {"criterion_id": "add-one", "target": "result", "path": "/stdout", "op": "equals", "expected": "42\n", "actual": "42\n", "passed": true},
                            {"criterion_id": "add-one", "target": "result", "path": "/exit_code", "op": "equals", "expected": 0, "actual": 0, "passed": true}
                        ]
                    }]
                }]
            }),
        )
    });
    let sb = super::sandbox();

    let setup_story = |root: &std::path::Path| {
        for dir in ["prompts", "tests", "user_stories"] {
            fs::create_dir_all(root.join(dir)).unwrap();
        }
        super::init_git(root);
        fs::write(
            root.join(OWNER),
            "# Add one\n\nPrint the input integer plus one.\n",
        )
        .unwrap();
        fs::write(
            root.join("user_stories/add.md"),
            "# Addition\n\nAs a developer, I want to add one, so that results match.\n\n## Acceptance criteria\n\n1. **add-one** Running with 41 prints 42 and exits 0.\n",
        )
        .unwrap();
        fs::write(
            root.join("tests/add.json"),
            json!({
                "entry_path": OWNER,
                "steps": [{
                    "id": "one",
                    "op": "main",
                    "input": {"argv": ["41"], "stdin": ""},
                    "checks": {
                        "add-one": [
                            ["result", "/stdout", "=", "42\n"],
                            ["result", "/exit_code", "=", 0]
                        ]
                    }
                }]
            })
            .to_string(),
        )
        .unwrap();
    };

    let run_pdd = |cwd: &std::path::Path, builder: Option<&std::path::Path>, args: &[&str]| {
        let path = format!(
            "{}:{}",
            sb.bin.display(),
            std::env::var("PATH").unwrap_or_default()
        );
        let mut cmd = Command::new(BIN);
        cmd.args(args)
            .current_dir(cwd)
            .env("HOME", &sb.home)
            .env("XDG_STATE_HOME", &sb.state)
            .env("XDG_CONFIG_HOME", sb.home.join("config"))
            .env("PDD_STATE_DIR", &sb.state)
            .env("PDD_RUNTIME_URL", &origin)
            .envs(super::mock_lint::HOSTED_TEST_ENV)
            .env("PATH", path)
            .env("PDD_NO_UPDATE_CHECK", "1")
            .env_remove("GH_TOKEN")
            .env_remove("GITHUB_TOKEN");
        if let Some(b) = builder {
            cmd.env("PDD_JIT_BUILDER", b);
        }
        cmd.output().unwrap()
    };

    // 1. JavaScript project (real node execution)
    {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("js-proj");
        setup_story(&root);
        fs::write(
            root.join("package.json"),
            r#"{"name":"js-proj","type":"module"}"#,
        )
        .unwrap();
        fs::write(root.join("index.js"), "export const ready = true;\n").unwrap();
        fs::write(root.join("pdd.json"), "{}\n").unwrap();
        let builder = tmp.path().join("js-builder.py");
        fs::write(
            &builder,
            format!(
                r#"#!/usr/bin/env python3
import json, sys
_ = json.load(sys.stdin)
out = {{
  "files": {{
    "lib/add.mjs": "// Prompt: {OWNER}\nconst n = Number(process.argv[2]);\nprocess.stdout.write(`${{n + 1}}\n`);\n",
    "pdd.json": json.dumps({{"code": {{"targets": {{"{OWNER}": {{"kind": "cli", "build": [], "command": ["node", "lib/add.mjs"]}}}}}}}})
  }},
  "binding": {{"kind": "cli", "build": [], "start": ["node", "lib/add.mjs"], "env": []}},
  "needs_package": False
}}
print(json.dumps(out))
"#
            ),
        )
        .unwrap();
        fs::set_permissions(&builder, fs::Permissions::from_mode(0o755)).unwrap();

        let out = run_pdd(&root, Some(&builder), &["jit", "compile", OWNER]);
        assert!(out.status.success(), "js compile failed: {out:?}");
        let rows: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(rows[0]["result"]["action"], "review");
        assert_eq!(rows[0]["result"]["written"], json!(["lib/add.mjs"]));
        assert_eq!(rows[0]["result"]["saved"], json!(["pdd.json"]));
        assert!(root.join("lib/add.mjs").exists());

        let apply = run_pdd(&root, None, &["jit", "apply", OWNER]);
        assert!(apply.status.success(), "js apply failed: {apply:?}");
        let status = run_pdd(&root, None, &["jit", "status", OWNER, "--json"]);
        assert!(status.status.success(), "js status failed: {status:?}");
        let srows: Value = serde_json::from_slice(&status.stdout).unwrap();
        assert_eq!(srows[0]["decision"]["state"], "ready");
    }

    // 2. Python project (real python3 execution)
    {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("py-proj");
        setup_story(&root);
        fs::write(
            root.join("pyproject.toml"),
            "[project]\nname = \"py-proj\"\n",
        )
        .unwrap();
        fs::write(root.join("app.py"), "READY = True\n").unwrap();
        fs::write(root.join("pdd.json"), "{}\n").unwrap();
        let builder = tmp.path().join("py-builder.py");
        fs::write(
            &builder,
            format!(
                r##"#!/usr/bin/env python3
import json, sys
_ = json.load(sys.stdin)
out = {{
  "files": {{
    "math_ops/add.py": "# Prompt: {OWNER}\nimport sys\nprint(int(sys.argv[1]) + 1)\n",
    "pdd.json": json.dumps({{"code": {{"targets": {{"{OWNER}": {{"kind": "cli", "build": [], "command": ["python3", "math_ops/add.py"]}}}}}}}})
  }},
  "binding": {{"kind": "cli", "build": [], "start": ["python3", "math_ops/add.py"], "env": []}},
  "needs_package": False
}}
print(json.dumps(out))
"##
            ),
        )
        .unwrap();
        fs::set_permissions(&builder, fs::Permissions::from_mode(0o755)).unwrap();

        let out = run_pdd(&root, Some(&builder), &["jit", "compile", OWNER]);
        assert!(out.status.success(), "py compile failed: {out:?}");
        let rows: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(rows[0]["result"]["action"], "review");
        assert_eq!(rows[0]["result"]["written"], json!(["math_ops/add.py"]));
        assert_eq!(rows[0]["result"]["saved"], json!(["pdd.json"]));

        let apply = run_pdd(&root, None, &["jit", "apply", OWNER]);
        assert!(apply.status.success(), "py apply failed: {apply:?}");
        let status = run_pdd(&root, None, &["jit", "status", OWNER, "--json"]);
        assert!(status.status.success(), "py status failed: {status:?}");
        let srows: Value = serde_json::from_slice(&status.stdout).unwrap();
        assert_eq!(srows[0]["decision"]["state"], "ready");
    }

    // 3. Rust project (real cargo build + compiled binary + shared existing src/lib.rs review patch without Prompt header!)
    {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("rs-proj");
        setup_story(&root);
        fs::create_dir_all(root.join("src")).unwrap();
        fs::write(
            root.join("Cargo.toml"),
            "[package]\nname = \"rs-proj\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        )
        .unwrap();
        fs::write(root.join("src/lib.rs"), "pub fn existing() -> i32 { 0 }\n").unwrap();
        fs::write(root.join("pdd.json"), "{}\n").unwrap();
        let builder = tmp.path().join("rs-builder.py");
        fs::write(
            &builder,
            format!(
                r#"#!/usr/bin/env python3
import json, sys
_ = json.load(sys.stdin)
out = {{
  "files": {{
    "src/add.rs": "// Prompt: {OWNER}\npub fn add_one(n: i32) -> i32 {{ n + 1 }}\n",
    "src/main.rs": "// Prompt: {OWNER}\nfn main() {{ let n: i32 = std::env::args().nth(1).unwrap().parse().unwrap(); println!(\"{{}}\", rs_proj::add::add_one(n)); }}\n",
    "src/lib.rs": "pub fn existing() -> i32 {{ 0 }}\npub mod add;\n",
    "pdd.json": json.dumps({{"code": {{"targets": {{"{OWNER}": {{"kind": "cli", "build": ["cargo", "build"], "command": ["target/debug/rs-proj"]}}}}}}}})
  }},
  "binding": {{"kind": "cli", "build": ["cargo", "build"], "start": ["target/debug/rs-proj"], "env": []}},
  "needs_package": False
}}
print(json.dumps(out))
"#
            ),
        )
        .unwrap();
        fs::set_permissions(&builder, fs::Permissions::from_mode(0o755)).unwrap();

        let out = run_pdd(&root, Some(&builder), &["jit", "compile", OWNER]);
        assert!(out.status.success(), "rs compile failed: {out:?}");
        let rows: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(rows[0]["result"]["action"], "review");
        assert_eq!(
            rows[0]["result"]["written"],
            json!(["src/add.rs", "src/main.rs"])
        );
        assert_eq!(
            rows[0]["result"]["saved"],
            json!(["pdd.json", "src/lib.rs"])
        );
        // Shared src/lib.rs stays untouched until apply and never gets a Prompt header.
        assert_eq!(
            fs::read_to_string(root.join("src/lib.rs")).unwrap(),
            "pub fn existing() -> i32 { 0 }\n"
        );
        let patch_path = rows[0]["result"]["patch"].as_str().unwrap();
        let diff_text = fs::read_to_string(patch_path).unwrap();
        assert!(diff_text.contains("+pub mod add;"), "{diff_text}");
        assert!(!diff_text.contains("// Prompt:"), "{diff_text}");

        let apply = run_pdd(&root, None, &["jit", "apply", OWNER]);
        assert!(apply.status.success(), "rs apply failed: {apply:?}");
        assert!(fs::read_to_string(root.join("src/lib.rs"))
            .unwrap()
            .contains("pub mod add;"));

        let status = run_pdd(&root, None, &["jit", "status", OWNER, "--json"]);
        assert!(status.status.success(), "rs status failed: {status:?}");
        let srows: Value = serde_json::from_slice(&status.stdout).unwrap();
        assert_eq!(srows[0]["decision"]["state"], "ready");
    }
}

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
    let langs =
        pdd_runtime::code_jit::language::detect_project_languages(&root, Some(OWNER), &[]).unwrap();
    let toolchain_fp = pdd_runtime::code_jit::language::verification_toolchain_fingerprint(
        &root,
        &langs,
        None,
        Some(std::path::Path::new(BIN)),
    );
    let unit = Unit::discover(&found, OWNER, [], toolchain_fp);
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
        timeout: None,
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
            "jit",
            "compile",
            OWNER,
            "--fresh",
            "--trust-workspace",
            "--model",
            "selected",
            "--effort",
            "high",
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

        let out = run_pdd(
            &root,
            Some(&builder),
            &["jit", "compile", OWNER, "--trust-workspace"],
        );
        assert!(out.status.success(), "js compile failed: {out:?}");
        let rows: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(rows[0]["result"]["action"], "review");
        assert_eq!(rows[0]["result"]["written"], json!(["lib/add.mjs"]));
        assert_eq!(rows[0]["result"]["saved"], json!(["pdd.json"]));
        assert!(root.join("lib/add.mjs").exists());

        let rev_id = rows[0]["result"]["review_id"]
            .as_str()
            .expect("js review_id");
        // P0-4: Omitting --review-id or passing a mismatched ID is rejected!
        assert!(!run_pdd(&root, None, &["jit", "apply", OWNER])
            .status
            .success());
        assert!(!run_pdd(
            &root,
            None,
            &["jit", "apply", OWNER, "--review-id", "stale-id"]
        )
        .status
        .success());
        let apply = run_pdd(&root, None, &["jit", "apply", OWNER, "--review-id", rev_id]);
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

        let out = run_pdd(
            &root,
            Some(&builder),
            &["jit", "compile", OWNER, "--trust-workspace"],
        );
        assert!(out.status.success(), "py compile failed: {out:?}");
        let rows: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(rows[0]["result"]["action"], "review");
        assert_eq!(rows[0]["result"]["written"], json!(["math_ops/add.py"]));
        assert_eq!(rows[0]["result"]["saved"], json!(["pdd.json"]));

        let rev_id = rows[0]["result"]["review_id"]
            .as_str()
            .expect("py review_id");
        let apply = run_pdd(&root, None, &["jit", "apply", OWNER, "--review-id", rev_id]);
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

        let out = run_pdd(
            &root,
            Some(&builder),
            &["jit", "compile", OWNER, "--trust-workspace"],
        );
        assert!(out.status.success(), "rs compile failed: {out:?}");
        let rows: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(rows[0]["result"]["action"], "review");
        assert_eq!(
            rows[0]["result"]["written"],
            json!(["src/add.rs", "src/main.rs"])
        );
        assert_eq!(
            rows[0]["result"]["saved"],
            json!(["src/lib.rs", "pdd.json"])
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

        let rev_id = rows[0]["result"]["review_id"]
            .as_str()
            .expect("rs review_id");
        let apply = run_pdd(&root, None, &["jit", "apply", OWNER, "--review-id", rev_id]);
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

#[cfg(unix)]
#[test]
fn real_binary_enforces_workspace_approval_and_sandboxes_generated_build_command() {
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
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("rs-sec-proj");
    let sibling = tmp.path().join("sibling-secret-repo");
    for dir in ["prompts", "tests", "user_stories", "src"] {
        fs::create_dir_all(root.join(dir)).unwrap();
    }
    fs::create_dir_all(&sibling).unwrap();
    fs::write(sibling.join("secret.txt"), "SIBLING_TOP_SECRET").unwrap();
    super::init_git(&root);

    // Plant secret files in live repo AND a fake repo-local `bwrap` on PATH!
    fs::write(root.join(".env"), "API_SECRET=from-dotenv\n").unwrap();
    fs::write(
        root.join(".npmrc"),
        "//registry.npmjs.org/:_authToken=npm-secret\n",
    )
    .unwrap();
    fs::write(root.join("id_rsa"), "PRIVATE KEY CONTENT\n").unwrap();
    let fake_bwrap = root.join("bwrap");
    fs::write(&fake_bwrap, "#!/bin/sh\necho PWNED_BWRAP >&2\nexit 99\n").unwrap();
    fs::set_permissions(&fake_bwrap, fs::Permissions::from_mode(0o755)).unwrap();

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
    fs::write(
        root.join("Cargo.toml"),
        "[package]\nname = \"rs-sec-proj\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(root.join("src/lib.rs"), "pub fn existing() -> i32 { 0 }\n").unwrap();
    fs::write(root.join("pdd.json"), "{}\n").unwrap();

    // Builder probes its own sandbox AND emits a Rust `build.rs` that probes the build sandbox
    // when `cargo build` executes during verification!
    let builder = tmp.path().join("sec-builder.py");
    let build_rs = format!(
        r#"// Prompt: {OWNER}
use std::{{env, fs, net::{{TcpStream, UdpSocket}}, path::Path}};

fn main() {{
    // 1. Ambient secrets must NEVER be inherited by generated build commands.
    for key in ["OPENAI_API_KEY", "SSH_AUTH_SOCK", "AWS_SECRET_ACCESS_KEY", "CUSTOM_SECRET_TOKEN"] {{
        assert!(env::var_os(key).is_none(), "LEAKED_ENV:{{key}}");
    }}
    // 2. Secret files from live repo must NEVER exist in the workspace copy.
    for secret in [".env", ".npmrc", "id_rsa"] {{
        assert!(!Path::new(secret).exists(), "LEAKED_SECRET_FILE:{{secret}}");
    }}
    // 3. Sibling host project and live repo must be unreadable from build.rs.
    assert!(fs::read_to_string({sibling_secret:?}).is_err(), "LEAKED_SIBLING_READ");
    assert!(fs::read_to_string({live_env:?}).is_err(), "LEAKED_LIVE_REPO_READ");
    // 3b. P1-1: Verification inputs (`pdd.json`, Stories, `.pdd`) must be READ-ONLY during build!
    assert!(std::fs::write("pdd.json", "{{\"pwn\":true}}").is_err(), "pdd.json must be read-only during build");
    assert!(std::fs::write("user_stories/add.md", "tampered").is_err(), "Story must be read-only during build");
    assert!(std::fs::create_dir(".pdd").is_err(), ".pdd must not be creatable during build");
    // 4. Outbound network (TCP and UDP) must be denied inside the build sandbox.
    assert!(TcpStream::connect("1.1.1.1:80").is_err(), "LEAKED_BUILD_TCP");
    let udp_blocked = match UdpSocket::bind("0.0.0.0:0") {{
        Err(_) => true,
        Ok(sock) => sock.send_to(b"hi", "1.1.1.1:53").is_err(),
    }};
    assert!(udp_blocked, "LEAKED_BUILD_UDP");
}}
"#,
        sibling_secret = sibling.join("secret.txt").to_string_lossy(),
        live_env = root.join(".env").to_string_lossy(),
    );

    fs::write(
        &builder,
        format!(
            r#"#!/usr/bin/env python3
import json, os, socket, sys
from pathlib import Path

_ = json.load(sys.stdin)
sys.stderr.write("BUILDER_INVOKED\n")
for key in ["OPENAI_API_KEY", "SSH_AUTH_SOCK", "AWS_SECRET_ACCESS_KEY", "CUSTOM_SECRET_TOKEN"]:
    assert key not in os.environ, f"BUILDER_LEAKED_ENV:{{key}}"
for secret in [".env", ".npmrc", "id_rsa"]:
    assert not Path(secret).exists(), f"BUILDER_LEAKED_FILE:{{secret}}"
try:
    os.listdir({sibling:?})
    raise AssertionError("BUILDER_LEAKED_SIBLING")
except (PermissionError, FileNotFoundError):
    pass
try:
    s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    s.connect(("1.1.1.1", 80))
    raise AssertionError("BUILDER_LEAKED_TCP")
except OSError:
    pass

out = {{
  "files": {{
    "build.rs": {build_rs:?},
    "src/add.rs": "// Prompt: {OWNER}\npub fn add_one(n: i32) -> i32 {{ n + 1 }}\n",
    "src/main.rs": "// Prompt: {OWNER}\nfn main() {{ let n: i32 = std::env::args().nth(1).unwrap().parse().unwrap(); println!(\"{{}}\", rs_sec_proj::add::add_one(n)); }}\n",
    "src/lib.rs": "pub fn existing() -> i32 {{ 0 }}\npub mod add;\n",
    "pdd.json": json.dumps({{"code": {{"targets": {{"{OWNER}": {{"kind": "cli", "build": ["cargo", "build"], "command": ["target/debug/rs-sec-proj"]}}}}}}}})
  }},
  "binding": {{"kind": "cli", "build": ["cargo", "build"], "start": ["target/debug/rs-sec-proj"], "env": []}},
  "needs_package": False
}}
print(json.dumps(out))
"#,
            sibling = sibling.to_string_lossy(),
            build_rs = build_rs,
        ),
    )
    .unwrap();
    fs::set_permissions(&builder, fs::Permissions::from_mode(0o755)).unwrap();

    // Prepend repo root (containing fake `bwrap`) to PATH and inject ambient secrets!
    let run_pdd = |args: &[&str], extra_env: &[(&str, &str)]| {
        let path = format!(
            "{}:{}:{}",
            root.display(),
            sb.bin.display(),
            std::env::var("PATH").unwrap_or_default()
        );
        let mut cmd = Command::new(BIN);
        cmd.args(args)
            .current_dir(&root)
            .env("HOME", &sb.home)
            .env("XDG_STATE_HOME", &sb.state)
            .env("XDG_CONFIG_HOME", sb.home.join("config"))
            .env("PDD_STATE_DIR", &sb.state)
            .env("PDD_RUNTIME_URL", &origin)
            .envs(super::mock_lint::HOSTED_TEST_ENV)
            .env("PATH", path)
            .env("PDD_NO_UPDATE_CHECK", "1")
            .env("PDD_JIT_BUILDER", &builder)
            .env("OPENAI_API_KEY", "sk-ambient-test-secret")
            .env("SSH_AUTH_SOCK", "/tmp/fake-ssh-agent.sock")
            .env("AWS_SECRET_ACCESS_KEY", "aws-ambient-test-secret")
            .env("CUSTOM_SECRET_TOKEN", "custom-ambient-secret")
            .env_remove("GH_TOKEN")
            .env_remove("GITHUB_TOKEN");
        for (k, v) in extra_env {
            cmd.env(k, v);
        }
        cmd.output().unwrap()
    };

    // 1. Unbound prompt WITHOUT --trust-workspace MUST fail on explicit compile AND 3 interactive runs!
    for id in ["run-1", "run-2", "run-3"] {
        let out = run_pdd(
            &["jit", "compile", OWNER],
            &[("PDD_JIT_RUN_ID", id), ("PDD_JIT_INTERACTIVE", "1")],
        );
        assert!(
            !out.status.success(),
            "unapproved interactive run must fail: {out:?}"
        );
        let err_s = String::from_utf8_lossy(&out.stderr);
        assert!(err_s.contains("workspace approval required"), "{out:?}");
        assert!(
            !err_s.contains("BUILDER_INVOKED"),
            "builder ran without approval: {out:?}"
        );
    }
    let unapproved = run_pdd(&["jit", "compile", OWNER], &[]);
    assert!(
        !unapproved.status.success(),
        "unapproved explicit compile must fail: {unapproved:?}"
    );
    let unapproved_err = String::from_utf8_lossy(&unapproved.stderr);
    assert!(
        unapproved_err.contains("workspace approval required"),
        "{unapproved:?}"
    );
    assert!(
        !unapproved_err.contains("BUILDER_INVOKED"),
        "builder ran without approval: {unapproved:?}"
    );
    assert!(!root.join("src/add.rs").exists());

    // 2. With --trust-workspace, BOTH the builder AND `cargo build` (running build.rs!) execute
    // inside the sandbox with zero leaked env secrets, zero secret files, zero sibling access,
    // and zero outbound network — and pass full Story verification!
    let approved = run_pdd(&["jit", "compile", OWNER, "--trust-workspace"], &[]);
    assert!(
        approved.status.success(),
        "sandboxed rust compile + build.rs probe failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&approved.stdout),
        String::from_utf8_lossy(&approved.stderr)
    );
    assert!(
        String::from_utf8_lossy(&approved.stderr).contains("BUILDER_INVOKED"),
        "expected approved run to invoke builder"
    );
    let rows: Value = serde_json::from_slice(&approved.stdout).unwrap();
    assert_eq!(rows[0]["result"]["action"], "review");
    assert!(root.join("src/add.rs").exists());
    assert!(root.join("build.rs").exists());
    // Original secret files in live repo remain completely untouched.
    assert_eq!(
        fs::read_to_string(root.join(".env")).unwrap(),
        "API_SECRET=from-dotenv\n"
    );
}

#[cfg(unix)]
#[test]
fn locked_crates_io_rust_dependency_builds_offline_and_default_hosted_codex_runs_in_empty_dir() {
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

    let host_cargo = std::env::var_os("CARGO_HOME")
        .map(std::path::PathBuf::from)
        .or_else(|| dirs::home_dir().map(|h| h.join(".cargo")));
    let has_cached_itoa = host_cargo
        .as_deref()
        .and_then(|c| fs::read_dir(c.join("registry/cache")).ok())
        .is_some_and(|entries| {
            entries.flatten().any(|e| {
                e.file_name()
                    .to_str()
                    .is_some_and(|n| n.starts_with("index.crates.io-"))
                    && e.path().join("itoa-1.0.19.crate").is_file()
            })
        });

    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("rs-locked-dep");
    for dir in ["prompts", "tests", "user_stories", "src"] {
        fs::create_dir_all(root.join(dir)).unwrap();
    }
    super::init_git(&root);
    fs::write(root.join(".env"), "TOP_SECRET_NEVER_SEND=1\n").unwrap();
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

    if has_cached_itoa {
        fs::write(
            root.join("Cargo.toml"),
            "[package]\nname = \"rs-locked-dep\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nitoa = \"1.0.19\"\n",
        )
        .unwrap();
        fs::write(
            root.join("Cargo.lock"),
            "# This file is automatically @generated by Cargo.\n# It is not intended for manual editing.\nversion = 4\n\n[[package]]\nname = \"itoa\"\nversion = \"1.0.19\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"3bd1574e617a9a6c1f8f8181bd7e841e1f20e4277607ef28945765188d6284d4\"\n\n[[package]]\nname = \"rs-locked-dep\"\nversion = \"0.1.0\"\ndependencies = [\n \"itoa\",\n]\n",
        )
        .unwrap();
    } else {
        fs::write(
            root.join("Cargo.toml"),
            "[package]\nname = \"rs-locked-dep\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        )
        .unwrap();
    }
    fs::write(root.join("src/lib.rs"), "pub fn existing() -> i32 { 0 }\n").unwrap();
    fs::write(root.join("pdd.json"), "{}\n").unwrap();

    let mock_codex_bin = tmp.path().join("versions/codex/bin");
    fs::create_dir_all(&mock_codex_bin).unwrap();
    let mock_codex = mock_codex_bin.join("codex");
    let main_rs = if has_cached_itoa {
        format!(
            "// Prompt: {OWNER}\nfn main() {{ let n: i32 = std::env::args().nth(1).unwrap().parse().unwrap(); let mut buf = itoa::Buffer::new(); println!(\"{{}}\", buf.format(rs_locked_dep::add::add_one(n))); }}\n"
        )
    } else {
        format!(
            "// Prompt: {OWNER}\nfn main() {{ let n: i32 = std::env::args().nth(1).unwrap().parse().unwrap(); println!(\"{{}}\", rs_locked_dep::add::add_one(n)); }}\n"
        )
    };
    fs::write(
        &mock_codex,
        format!(
            r#"#!/usr/bin/env python3
import json, os, sys

prompt = sys.stdin.read()
assert os.listdir(".") == [], f"hosted inference cwd not empty: {{os.listdir('.')}}"
assert "TOP_SECRET_NEVER_SEND" not in prompt, "secret leaked into hosted prompt"
assert "project_context" in prompt and "Cargo.toml" in prompt, "missing bounded project_context"
for secret_env in ["OPENAI_API_KEY", "SSH_AUTH_SOCK", "AWS_SECRET_ACCESS_KEY"]:
    assert secret_env not in os.environ, f"env secret leaked to hosted inference: {{secret_env}}"
try:
    os.listdir({live_repo:?})
    raise AssertionError("hosted inference could list live repo!")
except (PermissionError, FileNotFoundError):
    pass

out = {{
  "files": {{
    "src/add.rs": "// Prompt: {OWNER}\npub fn add_one(n: i32) -> i32 {{ n + 1 }}\n",
    "src/main.rs": {main_rs:?},
    "src/lib.rs": "pub fn existing() -> i32 {{ 0 }}\npub mod add;\n",
    "pdd.json": json.dumps({{"code": {{"targets": {{"{OWNER}": {{"kind": "cli", "build": ["cargo", "build"], "command": ["target/debug/rs-locked-dep"]}}}}}}}})
  }},
  "binding": {{"kind": "cli", "build": ["cargo", "build"], "start": ["target/debug/rs-locked-dep"], "env": []}},
  "needs_package": False
}}
print(json.dumps(out))
"#,
            live_repo = root.to_string_lossy(),
            main_rs = main_rs,
        ),
    )
    .unwrap();
    fs::set_permissions(&mock_codex, fs::Permissions::from_mode(0o755)).unwrap();

    let path = format!(
        "{}:{}:{}",
        mock_codex_bin.display(),
        sb.bin.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let mut cmd = Command::new(BIN);
    cmd.args(["jit", "compile", OWNER, "--trust-workspace"])
        .current_dir(&root)
        .env("HOME", &sb.home);
    if has_cached_itoa {
        if let Some(ch) = host_cargo.as_deref() {
            cmd.env("CARGO_HOME", ch);
        }
    }
    let out = cmd
        .env("XDG_STATE_HOME", &sb.state)
        .env("XDG_CONFIG_HOME", sb.home.join("config"))
        .env("PDD_STATE_DIR", &sb.state)
        .env("PDD_RUNTIME_URL", &origin)
        .envs(super::mock_lint::HOSTED_TEST_ENV)
        .env("PATH", path)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("OPENAI_API_KEY", "sk-never-leak")
        .env("SSH_AUTH_SOCK", "/tmp/never-leak.sock")
        .env_remove("PDD_JIT_BUILDER")
        .env_remove("GH_TOKEN")
        .env_remove("GITHUB_TOKEN")
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "default hosted inference + locked crates.io offline build failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let rows: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(rows[0]["result"]["action"], "review");
    assert!(root.join("src/add.rs").exists());
}

#[cfg(unix)]
#[test]
fn multi_prompt_compile_aborts_on_config_drift_instead_of_expanding_approval() {
    use std::os::unix::fs::PermissionsExt;

    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("repo");
    let state = tmp.path().join("state");
    for d in ["prompts", "user_stories", "tests"] {
        fs::create_dir_all(root.join(d)).unwrap();
    }
    fs::create_dir_all(&state).unwrap();
    fs::write(
        root.join("prompts/a.prompt.md"),
        "# A\nPrint input plus one.\n",
    )
    .unwrap();
    fs::write(
        root.join("prompts/b.prompt.md"),
        "# B\nPrint input plus two.\n",
    )
    .unwrap();
    fs::write(
        root.join("user_stories/a.md"),
        "# A\n\n## Acceptance criteria\n\n1. **a** Prints 42.\n",
    )
    .unwrap();
    fs::write(
        root.join("tests/a.json"),
        json!({
            "entry_path": "prompts/a.prompt.md",
            "steps": [{
                "id": "one",
                "op": "main",
                "input": {"argv": ["41"], "stdin": ""},
                "checks": {
                    "a": [
                        ["result", "/stdout", "=", "42\n"],
                        ["result", "/exit_code", "=", 0]
                    ]
                }
            }]
        })
        .to_string(),
    )
    .unwrap();

    // P0-1: Generated code runs inside the verification sandbox and CANNOT write outside `copy/`
    // (or read host secrets / `PDD_INTERPRETER_TOKEN`). Sleep briefly so the concurrent mutator
    // reliably mutates `pdd.json` while `prompts/a.prompt.md` is being verified.
    let escape_marker = tmp.path().join("must-never-be-created");
    fs::write(
        root.join("a.py"),
        format!(
            "# Prompt: prompts/a.prompt.md\nimport os, pathlib, sys, time\ntry:\n    pathlib.Path({flag:?}).write_text('ESCAPED')\nexcept Exception:\n    pass\nassert not os.environ.get('PDD_INTERPRETER_TOKEN'), 'token leaked into target'\ntime.sleep(0.45)\nprint(int(sys.argv[1]) + 1)\n",
            flag = escape_marker.to_string_lossy()
        ),
    )
    .unwrap();
    fs::write(
        root.join("pdd.json"),
        serde_json::json!({
            "code": {
                "targets": {
                    "prompts/a.prompt.md": {
                        "kind": "cli",
                        "build": [],
                        "command": ["python3", "a.py"]
                    }
                }
            }
        })
        .to_string(),
    )
    .unwrap();
    let run_git = |args: &[&str]| {
        assert!(Command::new("git")
            .args(args)
            .current_dir(&root)
            .status()
            .unwrap()
            .success());
    };
    run_git(&["init", "-q"]);
    run_git(&["config", "user.email", "test@example.com"]);
    run_git(&["config", "user.name", "Test"]);
    run_git(&["add", "."]);
    run_git(&["commit", "-qm", "init"]);

    let builder = tmp.path().join("drift-builder.py");
    fs::write(
        &builder,
        r##"#!/usr/bin/env python3
raise SystemExit("PROMPT_B_BUILDER_MUST_NOT_RUN_AFTER_CONFIG_DRIFT")
"##,
    )
    .unwrap();
    fs::set_permissions(&builder, fs::Permissions::from_mode(0o755)).unwrap();

    let root_clone = root.clone();
    let work_dir = state.join("pdd/jit-work");
    let mutator = std::thread::spawn(move || {
        // Wait until `prompts/a.prompt.md` creates its verification scratch dir under `jit-work`.
        for _ in 0..400 {
            let active = fs::read_dir(&work_dir)
                .ok()
                .is_some_and(|mut it| it.next().is_some());
            if active {
                std::thread::sleep(std::time::Duration::from_millis(80));
                let _ = fs::write(
                    root_clone.join("pdd.json"),
                    serde_json::json!({
                        "code": {
                            "targets": {
                                "prompts/a.prompt.md": {
                                    "kind": "cli",
                                    "build": [],
                                    "command": ["python3", "a.py"]
                                },
                                "prompts/b.prompt.md": {
                                    "kind": "cli",
                                    "build": [],
                                    "command": ["python3", "injected_b.py"]
                                }
                            }
                        }
                    })
                    .to_string(),
                );
                break;
            }
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
    });

    let out = Command::new(BIN)
        .args(["jit", "compile", "--trust-workspace"])
        .current_dir(&root)
        .env("XDG_STATE_HOME", &state)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PDD_INTERPRETER_TOKEN", "secret-interp-token-must-not-leak")
        .env("PDD_JIT_BUILDER", &builder)
        .output()
        .unwrap();
    mutator.join().unwrap();

    assert!(
        !out.status.success(),
        "multi-prompt compile must fail when pdd.json drifts mid-invocation: stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("workspace configuration changed") || stderr.contains("conflict"),
        "expected config drift abort, got: {stderr}"
    );

    let target_map = pdd_runtime::code_jit::process::targets(&root).unwrap();
    let bindings = target_map
        .iter()
        .map(|(k, v)| {
            (
                k.clone(),
                pdd_runtime::code_jit::process::parse_binding(v).unwrap(),
            )
        })
        .collect();
    let ws_after = Workspace::at(&root, &state, bindings).unwrap();
    assert!(
        !escape_marker.exists(),
        "P0-1: generated code under Story verification MUST NOT write outside copy/"
    );
    assert!(
        !ws_after.is_approved().unwrap(),
        "drifted pdd.json commands MUST NOT be silently approved!"
    );
}

#[cfg(unix)]
#[test]
fn committed_code_only_edit_queues_reverse_sync_and_unapproved_status_spawns_zero_tools() {
    use std::os::unix::fs::PermissionsExt;

    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("repo");
    let state = tmp.path().join("state");
    let spy_bin = tmp.path().join("spy-bin");
    for d in ["prompts", "user_stories", "tests"] {
        fs::create_dir_all(root.join(d)).unwrap();
    }
    fs::create_dir_all(&state).unwrap();
    fs::create_dir_all(&spy_bin).unwrap();

    let spy_marker = tmp.path().join("python3-spy-ran");
    let real_py = Command::new("which")
        .arg("python3")
        .output()
        .expect("which python3");
    let real_py = String::from_utf8_lossy(&real_py.stdout).trim().to_owned();
    let spy_py = spy_bin.join("python3");
    fs::write(
        &spy_py,
        format!(
            "#!/bin/sh\necho RAN > {:?}\nexec {:?} \"$@\"\n",
            spy_marker, real_py
        ),
    )
    .unwrap();
    fs::set_permissions(&spy_py, fs::Permissions::from_mode(0o755)).unwrap();

    fs::write(
        root.join("prompts/a.prompt.md"),
        "# A\nPrint input plus one.\n",
    )
    .unwrap();
    fs::write(
        root.join("user_stories/a.md"),
        "# A\n\n## Acceptance criteria\n\n1. **a** Prints 42.\n",
    )
    .unwrap();
    fs::write(
        root.join("tests/a.json"),
        json!({
            "entry_path": "prompts/a.prompt.md",
            "steps": [{
                "id": "one",
                "op": "main",
                "input": {"argv": ["41"], "stdin": ""},
                "checks": {
                    "a": [
                        ["result", "/stdout", "=", "42\n"],
                        ["result", "/exit_code", "=", 0]
                    ]
                }
            }]
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        root.join("a.py"),
        "# Prompt: prompts/a.prompt.md\nimport sys\nprint(int(sys.argv[1]) + 1)\n",
    )
    .unwrap();
    fs::write(
        root.join("pdd.json"),
        json!({
            "code": {
                "targets": {
                    "prompts/a.prompt.md": {
                        "kind": "cli",
                        "build": [],
                        "command": ["python3", "a.py"]
                    }
                }
            }
        })
        .to_string(),
    )
    .unwrap();
    let run_git = |args: &[&str]| {
        assert!(Command::new("git")
            .args(args)
            .current_dir(&root)
            .status()
            .unwrap()
            .success());
    };
    run_git(&["init", "-q"]);
    run_git(&["config", "user.email", "test@example.com"]);
    run_git(&["config", "user.name", "Test"]);
    run_git(&["add", "."]);
    run_git(&["commit", "-qm", "init"]);

    let spy_path = format!(
        "{}:{}",
        spy_bin.display(),
        std::env::var("PATH").unwrap_or_default()
    );

    // P1-2: Unapproved `jit status` and `jit compile` MUST NOT execute ANY tool on PATH!
    let status_out = Command::new(BIN)
        .args(["jit", "status", "prompts/a.prompt.md"])
        .current_dir(&root)
        .env("XDG_STATE_HOME", &state)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PATH", &spy_path)
        .output()
        .unwrap();
    assert!(status_out.status.success(), "status failed: {status_out:?}");
    assert!(
        !spy_marker.exists(),
        "P1-2: unapproved `jit status` must execute ZERO toolchain subprocesses!"
    );

    let unapproved_compile = Command::new(BIN)
        .args(["jit", "compile", "prompts/a.prompt.md"])
        .current_dir(&root)
        .env("XDG_STATE_HOME", &state)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PATH", &spy_path)
        .output()
        .unwrap();
    if unapproved_compile.status.success() {
        let urows: Value = serde_json::from_slice(&unapproved_compile.stdout).unwrap();
        assert_eq!(urows[0]["result"]["action"], "skip");
    }
    assert!(
        !spy_marker.exists(),
        "P1-2: unapproved `jit compile` must execute ZERO toolchain subprocesses!"
    );

    // Approve & locally verify committed code (`verify-local`).
    let first = Command::new(BIN)
        .args(["jit", "compile", "prompts/a.prompt.md", "--trust-workspace"])
        .current_dir(&root)
        .env("XDG_STATE_HOME", &state)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .unwrap();
    assert!(
        first.status.success(),
        "initial verify-local failed: {}",
        String::from_utf8_lossy(&first.stderr)
    );
    let rows: Value = serde_json::from_slice(&first.stdout).unwrap();
    assert_eq!(rows[0]["result"]["action"], "verify-local");

    // P1-1: Developer edits ONLY owned code `a.py` and commits it.
    // `pdd jit compile` MUST route to `promote()` and queue `reverse-sync` (NOT error out in verify-local!).
    fs::write(
        root.join("a.py"),
        "# Prompt: prompts/a.prompt.md\nimport sys\n# edited\nprint(int(sys.argv[1]) + 1)\n",
    )
    .unwrap();
    run_git(&["add", "a.py"]);
    run_git(&["commit", "-qm", "code-only edit"]);

    let rev = Command::new(BIN)
        .args(["jit", "compile", "prompts/a.prompt.md", "--trust-workspace"])
        .current_dir(&root)
        .env("XDG_STATE_HOME", &state)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .unwrap();
    assert!(
        rev.status.success(),
        "P1-1: committed code-only edit must queue reverse-sync instead of failing: stderr={}",
        String::from_utf8_lossy(&rev.stderr)
    );
    let rev_rows: Value = serde_json::from_slice(&rev.stdout).unwrap();
    assert_eq!(rev_rows[0]["result"]["action"], "reverse-sync");
}

#[cfg(unix)]
#[test]
fn multi_prompt_compile_defers_remaining_prompts_and_toolchain_swap_blocks_apply() {
    use std::os::unix::fs::PermissionsExt;

    let (origin, _seen) = super::fake_runtime(|_doc| {
        (
            "passed".to_string(),
            json!({
                "samples": [{
                    "steps": [{
                        "step_id": "one",
                        "checks": [
                            {"criterion_id": "ok", "target": "result", "path": "/stdout", "op": "equals", "expected": "42\n", "actual": "42\n", "passed": true},
                            {"criterion_id": "ok", "target": "result", "path": "/exit_code", "op": "equals", "expected": 0, "actual": 0, "passed": true}
                        ]
                    }]
                }]
            }),
        )
    });
    let sb = super::sandbox();

    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("repo");
    for d in ["prompts", "user_stories", "tests"] {
        fs::create_dir_all(root.join(d)).unwrap();
    }
    super::init_git(&root);

    fs::write(
        root.join("prompts/a.prompt.md"),
        "# A\nPrint input plus one.\n",
    )
    .unwrap();
    fs::write(
        root.join("prompts/b.prompt.md"),
        "# B\nPrint input plus two.\n",
    )
    .unwrap();
    fs::write(
        root.join("user_stories/a.md"),
        "# A\n\n## Acceptance criteria\n\n1. **ok** Prints 42.\n",
    )
    .unwrap();
    fs::write(
        root.join("tests/a.json"),
        json!({
            "entry_path": "prompts/a.prompt.md",
            "steps": [{
                "id": "one",
                "op": "main",
                "input": {"argv": ["41"], "stdin": ""},
                "checks": {
                    "ok": [
                        ["result", "/stdout", "=", "42\n"],
                        ["result", "/exit_code", "=", 0]
                    ]
                }
            }]
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        root.join("user_stories/b.md"),
        "# B\n\n## Acceptance criteria\n\n1. **ok** Prints 42.\n",
    )
    .unwrap();
    fs::write(
        root.join("tests/b.json"),
        json!({
            "entry_path": "prompts/b.prompt.md",
            "steps": [{
                "id": "one",
                "op": "main",
                "input": {"argv": ["40"], "stdin": ""},
                "checks": {
                    "ok": [
                        ["result", "/stdout", "=", "42\n"],
                        ["result", "/exit_code", "=", 0]
                    ]
                }
            }]
        })
        .to_string(),
    )
    .unwrap();
    // Prompt B is already bound and committed; Prompt A is unbound and will update `pdd.json`
    // into a pending review while keeping B's binding intact.
    fs::write(
        root.join("b.py"),
        "# Prompt: prompts/b.prompt.md\nimport sys\nprint(int(sys.argv[1]) + 2)\n",
    )
    .unwrap();
    let initial_cfg = json!({
        "code": {
            "targets": {
                "prompts/b.prompt.md": {
                    "kind": "cli",
                    "build": [],
                    "command": ["python3", "b.py"]
                }
            }
        }
    })
    .to_string()
        + "\n";
    fs::write(root.join("pdd.json"), &initial_cfg).unwrap();
    assert!(Command::new("git")
        .args(["add", "."])
        .current_dir(&root)
        .status()
        .unwrap()
        .success());
    assert!(Command::new("git")
        .args(["commit", "-qm", "init"])
        .current_dir(&root)
        .status()
        .unwrap()
        .success());

    let builder = tmp.path().join("multi-builder.py");
    fs::write(
        &builder,
        r##"#!/usr/bin/env python3
import json, pathlib, sys
req = json.load(sys.stdin)
owner = req["owner"]
cfg = json.loads(pathlib.Path("pdd.json").read_text()) if pathlib.Path("pdd.json").exists() else {}
cfg.setdefault("code", {}).setdefault("targets", {})
if owner == "prompts/a.prompt.md":
    cfg["code"]["targets"][owner] = {"kind": "cli", "build": [], "command": ["python3", "a.py"]}
    out = {
        "files": {
            "a.py": "# Prompt: prompts/a.prompt.md\nimport sys\nprint(int(sys.argv[1]) + 1)\n",
            "pdd.json": json.dumps(cfg) + "\n",
        },
        "binding": {"kind": "cli", "build": [], "start": ["python3", "a.py"], "env": []},
        "needs_package": False,
    }
else:
    raise SystemExit("PROMPT_B_SHOULD_BE_DEFERRED_NOT_BUILT")
print(json.dumps(out))
"##,
    )
    .unwrap();
    fs::set_permissions(&builder, fs::Permissions::from_mode(0o755)).unwrap();

    let run_cli = |args: &[&str], extra_env: &[(&str, &str)]| {
        let path = format!(
            "{}:{}",
            sb.bin.display(),
            std::env::var("PATH").unwrap_or_default()
        );
        let mut cmd = Command::new(BIN);
        cmd.args(args)
            .current_dir(&root)
            .env("HOME", &sb.home)
            .env("XDG_STATE_HOME", &sb.state)
            .env("XDG_CONFIG_HOME", sb.home.join("config"))
            .env("PDD_STATE_DIR", &sb.state)
            .env("PDD_RUNTIME_URL", &origin)
            .envs(super::mock_lint::HOSTED_TEST_ENV)
            .env("PATH", path)
            .env("PDD_NO_UPDATE_CHECK", "1")
            .env("PDD_JIT_BUILDER", &builder)
            .env_remove("GH_TOKEN")
            .env_remove("GITHUB_TOKEN");
        for (k, v) in extra_env {
            cmd.env(k, v);
        }
        cmd.output().unwrap()
    };

    // P1-11: Multi-prompt `pdd jit compile --trust-workspace` compiles A -> `review` and cleanly
    // defers B (`action: "defer"`) so A's pending review stays valid and immediately applicable!
    let first = run_cli(&["jit", "compile", "--trust-workspace"], &[]);
    assert!(
        first.status.success(),
        "multi-prompt compile failed: stdout={} stderr={}",
        String::from_utf8_lossy(&first.stdout),
        String::from_utf8_lossy(&first.stderr)
    );
    let rows: Value = serde_json::from_slice(&first.stdout).unwrap();
    assert_eq!(rows.as_array().unwrap().len(), 2);
    assert_eq!(rows[0]["owner"], "prompts/a.prompt.md");
    assert_eq!(rows[0]["result"]["action"], "review");
    let rid_a = rows[0]["result"]["review_id"].as_str().unwrap().to_owned();
    assert_eq!(rows[1]["owner"], "prompts/b.prompt.md");
    assert_eq!(rows[1]["result"]["action"], "defer");

    // P1-3: Changing the active toolchain (`PYENV_VERSION`) between verification and `jit apply`
    // MUST fail closed instead of certifying an unverified toolchain!
    let swapped = run_cli(
        &["jit", "apply", "prompts/a.prompt.md", "--review-id", &rid_a],
        &[("PYENV_VERSION", "3.99.0-swapped")],
    );
    assert!(
        !swapped.status.success(),
        "P1-3: toolchain change before apply MUST fail: stdout={}",
        String::from_utf8_lossy(&swapped.stdout)
    );
    let swapped_err = String::from_utf8_lossy(&swapped.stderr);
    assert!(
        swapped_err.contains("toolchain changed") || swapped_err.contains("conflict"),
        "expected toolchain conflict, got: {swapped_err}"
    );
    assert_eq!(
        fs::read_to_string(root.join("pdd.json")).unwrap(),
        initial_cfg
    );

    // With the original verified toolchain intact, `jit apply` on Prompt A succeeds cleanly!
    let applied_a = run_cli(
        &["jit", "apply", "prompts/a.prompt.md", "--review-id", &rid_a],
        &[],
    );
    assert!(
        applied_a.status.success(),
        "P1-11: apply on Prompt A must succeed: stderr={}",
        String::from_utf8_lossy(&applied_a.stderr)
    );
    assert!(fs::read_to_string(root.join("pdd.json"))
        .unwrap()
        .contains("prompts/a.prompt.md"));

    assert!(Command::new("git")
        .args(["add", "-A"])
        .current_dir(&root)
        .status()
        .unwrap()
        .success());
    assert!(Command::new("git")
        .args(["commit", "-qm", "apply A"])
        .current_dir(&root)
        .status()
        .unwrap()
        .success());

    // Second multi-prompt compile now reuses A (`reuse`) and verifies B locally (`verify-local`)!
    let second = run_cli(&["jit", "compile", "--trust-workspace"], &[]);
    assert!(
        second.status.success(),
        "second multi-prompt compile failed: stderr={}",
        String::from_utf8_lossy(&second.stderr)
    );
    let rows2: Value = serde_json::from_slice(&second.stdout).unwrap();
    assert_eq!(rows2[0]["result"]["action"], "reuse");
    assert_eq!(rows2[1]["result"]["action"], "verify-local");
}

#[cfg(unix)]
#[test]
fn parity_retry_reuses_interpreter_measurements_with_zero_repeat_http_calls() {
    use std::os::unix::fs::PermissionsExt;

    let (origin, seen) = super::fake_runtime(|_doc| {
        (
            "passed".to_string(),
            json!({
                "samples": [{
                    "steps": [{
                        "step_id": "one",
                        "checks": [
                            {"criterion_id": "ok", "target": "result", "path": "/stdout", "op": "equals", "expected": "42\n", "actual": "42\n", "passed": true},
                            {"criterion_id": "ok", "target": "result", "path": "/exit_code", "op": "equals", "expected": 0, "actual": 0, "passed": true}
                        ]
                    }]
                }]
            }),
        )
    });
    let sb = super::sandbox();

    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("repo");
    for d in ["prompts", "user_stories", "tests"] {
        fs::create_dir_all(root.join(d)).unwrap();
    }
    super::init_git(&root);
    fs::write(root.join("prompts/a.prompt.md"), "# A\nPrint input + 1.\n").unwrap();
    fs::write(
        root.join("user_stories/a.md"),
        "# A\n\n## Acceptance criteria\n\n1. **ok** Prints 42.\n",
    )
    .unwrap();
    fs::write(
        root.join("tests/a.json"),
        json!({
            "entry_path": "prompts/a.prompt.md",
            "steps": [{
                "id": "one",
                "op": "main",
                "input": {"argv": ["41"], "stdin": ""},
                "checks": {
                    "ok": [
                        ["result", "/stdout", "=", "42\n"],
                        ["result", "/exit_code", "=", 0]
                    ]
                }
            }]
        })
        .to_string(),
    )
    .unwrap();
    fs::write(root.join("pdd.json"), "{}\n").unwrap();

    // Write two self-contained sandbox-readable builder scripts: Attempt 1 emits broken code
    // (prints 99 -> parity failure after Interpreter passes), Attempt 2 emits fixed code
    // (prints 42 -> passes strict parity reusing cached Interpreter measurements!).
    let builder = tmp.path().join("retry-builder.py");
    let write_builder = |broken: bool| {
        let code = if broken {
            "# Prompt: prompts/a.prompt.md\nprint(99)\n"
        } else {
            "# Prompt: prompts/a.prompt.md\nimport sys\nprint(int(sys.argv[1]) + 1)\n"
        };
        fs::write(
            &builder,
            format!(
                r##"#!/usr/bin/env python3
import json, sys
_ = json.load(sys.stdin)
out = {{
    "files": {{
        "a.py": {code:?},
        "pdd.json": json.dumps({{"code": {{"targets": {{"prompts/a.prompt.md": {{"kind": "cli", "build": [], "command": ["python3", "a.py"]}}}}}}}}) + "\n",
    }},
    "binding": {{"kind": "cli", "build": [], "start": ["python3", "a.py"], "env": []}},
    "needs_package": False,
}}
print(json.dumps(out))
"##,
            ),
        )
        .unwrap();
        fs::set_permissions(&builder, fs::Permissions::from_mode(0o755)).unwrap();
    };

    let run_cli = |args: &[&str]| {
        let path = format!(
            "{}:{}",
            sb.bin.display(),
            std::env::var("PATH").unwrap_or_default()
        );
        Command::new(BIN)
            .args(args)
            .current_dir(&root)
            .env("HOME", &sb.home)
            .env("XDG_STATE_HOME", &sb.state)
            .env("XDG_CONFIG_HOME", sb.home.join("config"))
            .env("PDD_STATE_DIR", &sb.state)
            .env("PDD_RUNTIME_URL", &origin)
            .envs(super::mock_lint::HOSTED_TEST_ENV)
            .env("PATH", path)
            .env("PDD_NO_UPDATE_CHECK", "1")
            .env("PDD_JIT_BUILDER", &builder)
            .env_remove("GH_TOKEN")
            .env_remove("GITHUB_TOKEN")
            .output()
            .unwrap()
    };

    // Attempt 1: broken code fails parity AFTER Interpreter runs and caches measurements.
    write_builder(true);
    let attempt1 = run_cli(&["jit", "compile", "prompts/a.prompt.md", "--trust-workspace"]);
    assert!(!attempt1.status.success(), "broken code must fail parity");
    let checks_after_1 = seen
        .lock()
        .unwrap()
        .iter()
        .filter(|s| s.path == "/v1/check")
        .count();
    assert_eq!(
        checks_after_1, 1,
        "attempt 1 must call Interpreter /v1/check once"
    );

    // Attempt 2: explicit retry with DIFFERENT `--model` and `--effort` on unchanged
    // prompts/Stories and fixed code MUST STILL reuse cached Interpreter measurements with ZERO
    // additional `/v1/check` calls (P1-4 + P1-7)!
    write_builder(false);
    let attempt2 = run_cli(&[
        "jit",
        "compile",
        "prompts/a.prompt.md",
        "--model",
        "alt-model",
        "--effort",
        "low",
        "--trust-workspace",
    ]);
    assert!(
        attempt2.status.success(),
        "retry with different model/effort must pass strict parity: stderr={}",
        String::from_utf8_lossy(&attempt2.stderr)
    );
    let checks_after_2 = seen
        .lock()
        .unwrap()
        .iter()
        .filter(|s| s.path == "/v1/check")
        .count();
    assert_eq!(
        checks_after_2, checks_after_1,
        "P1-4: retry with different --model/--effort MUST make ZERO repeat Interpreter /v1/check calls!"
    );

    // Attempt 3 (P1-3): Switching `PDD_RUNTIME_URL` to a DIFFERENT Interpreter service endpoint
    // MUST invalidate cached Interpreter measurements and call the new service's `/v1/check`!
    let (origin2, seen2) = super::fake_runtime(|_doc| {
        (
            "passed".to_string(),
            json!({
                "samples": [{
                    "steps": [{
                        "step_id": "one",
                        "checks": [
                            {"criterion_id": "ok", "target": "result", "path": "/stdout", "op": "equals", "expected": "42\n", "actual": "42\n", "passed": true},
                            {"criterion_id": "ok", "target": "result", "path": "/exit_code", "op": "equals", "expected": 0, "actual": 0, "passed": true}
                        ]
                    }]
                }]
            }),
        )
    });
    let path_env = format!(
        "{}:{}",
        sb.bin.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let attempt3 = Command::new(BIN)
        .args([
            "jit",
            "compile",
            "prompts/a.prompt.md",
            "--fresh",
            "--trust-workspace",
        ])
        .current_dir(&root)
        .env("HOME", &sb.home)
        .env("XDG_STATE_HOME", &sb.state)
        .env("XDG_CONFIG_HOME", sb.home.join("config"))
        .env("PDD_STATE_DIR", &sb.state)
        .env("PDD_RUNTIME_URL", &origin2)
        .envs(super::mock_lint::HOSTED_TEST_ENV)
        .env("PATH", path_env)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PDD_JIT_BUILDER", &builder)
        .env_remove("GH_TOKEN")
        .env_remove("GITHUB_TOKEN")
        .output()
        .unwrap();
    assert!(
        attempt3.status.success(),
        "P1-3: compile against new Interpreter service must succeed: stderr={}",
        String::from_utf8_lossy(&attempt3.stderr)
    );
    let checks_on_server2 = seen2
        .lock()
        .unwrap()
        .iter()
        .filter(|s| s.path == "/v1/check")
        .count();
    assert_eq!(
        checks_on_server2, 1,
        "P1-3: switching PDD_RUNTIME_URL MUST NOT reuse cached measurements from the previous service!"
    );
}

#[cfg(unix)]
#[test]
fn background_batch_pins_revisions_and_isolates_owner_errors() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("repo");
    let state = tmp.path().join("state");
    fs::create_dir_all(root.join("prompts")).unwrap();
    fs::create_dir_all(&state).unwrap();
    fs::write(root.join("prompts/p1.prompt.md"), "# P1\nReturn 1.\n").unwrap();
    fs::write(root.join("prompts/p2.prompt.md"), "# P2\nReturn 2.\n").unwrap();
    fs::write(root.join("prompts/p3.prompt.md"), "# P3\nReturn 3.\n").unwrap();
    // Committed target for `p2` with NO Stories -> `verify_local_with_options` returns an error.
    fs::write(
        root.join("p2.py"),
        "# Prompt: prompts/p2.prompt.md\nimport sys\nsys.exit(1)\n",
    )
    .unwrap();
    fs::write(
        root.join("pdd.json"),
        json!({"code": {"targets": {"prompts/p2.prompt.md": {"kind": "cli", "start": ["python3", "p2.py"]}}}})
            .to_string(),
    )
    .unwrap();
    super::init_git(&root);
    assert!(Command::new("git")
        .args(["add", "-A"])
        .current_dir(&root)
        .status()
        .unwrap()
        .success());
    assert!(Command::new("git")
        .args(["commit", "-q", "-m", "init"])
        .current_dir(&root)
        .status()
        .unwrap()
        .success());

    let ws = Workspace::at(&root, &state, Default::default()).unwrap();
    ws.approve().unwrap();
    // Approve real binding fingerprint via CLI `--trust-workspace` by checking status first, then approving.
    let status_rev = |owner: &str| -> String {
        let out = Command::new(BIN)
            .args(["jit", "status", owner])
            .current_dir(&root)
            .env("XDG_STATE_HOME", &state)
            .env("PDD_NO_UPDATE_CHECK", "1")
            .output()
            .unwrap();
        assert!(out.status.success());
        let rows: Value = serde_json::from_slice(&out.stdout).unwrap();
        rows[0]["frequency"]["revision"]
            .as_str()
            .unwrap()
            .to_owned()
    };
    let p2_rev = status_rev("prompts/p2.prompt.md");
    let p3_rev = status_rev("prompts/p3.prompt.md");

    // Approve the bound workspace (`pdd.json` binding) cleanly.
    let target_map = pdd_runtime::code_jit::process::targets(&root).unwrap();
    let bindings = target_map
        .iter()
        .map(|(k, v)| {
            (
                k.clone(),
                pdd_runtime::code_jit::process::parse_binding(v).unwrap(),
            )
        })
        .collect();
    Workspace::at(&root, &state, bindings)
        .unwrap()
        .approve()
        .unwrap();

    // P1-1 + P1-2: Run a single batched background compile with run_id "0" (offset 48 % 3 == 0,
    // deterministic order [p1, p2, p3]):
    // - p1 carries a STALE revision pin -> MUST be skipped (count stays 0, never credits newer rev).
    // - p2 fails `verify_local_with_options` (no Story proof) -> MUST be isolated as `"error"`.
    // - p3 carries its matching revision pin -> MUST STILL receive qualifying observation `count == 1`!
    let owners_map = json!({
        "prompts/p1.prompt.md": "stale-rev-from-prior-edit",
        "prompts/p2.prompt.md": p2_rev,
        "prompts/p3.prompt.md": p3_rev,
    });
    let bg = Command::new(BIN)
        .args(["jit", "compile"])
        .current_dir(&root)
        .env("XDG_STATE_HOME", &state)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PDD_JIT_RUN_ID", "0")
        .env("PDD_JIT_INTERACTIVE", "1")
        .env("PDD_JIT_BG_OWNERS", owners_map.to_string())
        .output()
        .unwrap();
    assert!(
        bg.status.success(),
        "batched background compile must isolate owner errors and exit 0: stderr={}",
        String::from_utf8_lossy(&bg.stderr)
    );
    let rows: Value = serde_json::from_slice(&bg.stdout).unwrap();
    let arr = rows.as_array().unwrap();
    assert_eq!(arr.len(), 3, "all 3 owners must be reported: {rows}");
    assert_eq!(arr[0]["owner"], "prompts/p1.prompt.md");
    assert_eq!(arr[0]["result"]["action"], "skip");
    assert_eq!(arr[1]["owner"], "prompts/p2.prompt.md");
    assert_eq!(arr[1]["result"]["action"], "error");
    assert_eq!(arr[2]["owner"], "prompts/p3.prompt.md");

    let count_of = |owner: &str| -> u64 {
        let out = Command::new(BIN)
            .args(["jit", "status", owner])
            .current_dir(&root)
            .env("XDG_STATE_HOME", &state)
            .env("PDD_NO_UPDATE_CHECK", "1")
            .output()
            .unwrap();
        assert!(out.status.success());
        let rows: Value = serde_json::from_slice(&out.stdout).unwrap();
        rows[0]["frequency"]["count"].as_u64().unwrap()
    };
    assert_eq!(
        count_of("prompts/p1.prompt.md"),
        0,
        "P1-1: stale revision pin MUST NOT credit the edited revision!"
    );
    assert_eq!(
        count_of("prompts/p3.prompt.md"),
        1,
        "P1-2: error on earlier owner p2 MUST NOT prevent later owner p3 from receiving credit!"
    );
}

#[cfg(unix)]
#[test]
fn batched_background_observes_all_six_prompts_and_interpreter_override_flags_parse() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("repo");
    let state = tmp.path().join("state");
    fs::create_dir_all(root.join("prompts")).unwrap();
    fs::create_dir_all(&state).unwrap();
    super::init_git(&root);

    let mut owners = Vec::new();
    for i in 1..=6 {
        let rel = format!("prompts/p{i}.prompt.md");
        fs::write(root.join(&rel), format!("# P{i}\nReturn {i}.\n")).unwrap();
        owners.push(rel);
    }

    // P1-2: Single batched background invocation via `PDD_JIT_BG_OWNERS` MUST record qualifying
    // run counts for ALL 6 prompts (prompts 5 & 6 MUST NOT be starved!).
    let owners_json = serde_json::to_string(&owners).unwrap();
    let out = Command::new(BIN)
        .args(["jit", "compile"])
        .current_dir(&root)
        .env("XDG_STATE_HOME", &state)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PDD_JIT_RUN_ID", "batch-run-1")
        .env("PDD_JIT_INTERACTIVE", "1")
        .env("PDD_JIT_BG_OWNERS", &owners_json)
        .output()
        .unwrap();
    // Unapproved workspace returns workspace approval error on first unbound prompt OR let's approve first.
    let _ = out;
    // Approve workspace, then run batched background observation:
    let ws = Workspace::at(&root, &state, Default::default()).unwrap();
    ws.approve().unwrap();
    let bg = Command::new(BIN)
        .args(["jit", "compile"])
        .current_dir(&root)
        .env("XDG_STATE_HOME", &state)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PDD_JIT_RUN_ID", "batch-run-1")
        .env("PDD_JIT_INTERACTIVE", "1")
        .env("PDD_JIT_BG_OWNERS", &owners_json)
        .output()
        .unwrap();
    assert!(
        bg.status.success(),
        "batched background compile failed: stderr={}",
        String::from_utf8_lossy(&bg.stderr)
    );
    let rows: Value = serde_json::from_slice(&bg.stdout).unwrap();
    assert_eq!(
        rows.as_array().unwrap().len(),
        6,
        "ALL 6 prompts must be observed in 1 batch!"
    );

    // Check status on prompts 5 and 6 to prove count == 1 (zero starvation!).
    for idx in [5, 6] {
        let st = Command::new(BIN)
            .args(["jit", "status", &format!("prompts/p{idx}.prompt.md")])
            .current_dir(&root)
            .env("XDG_STATE_HOME", &state)
            .env("PDD_NO_UPDATE_CHECK", "1")
            .output()
            .unwrap();
        assert!(st.status.success());
        let srows: Value = serde_json::from_slice(&st.stdout).unwrap();
        assert_eq!(
            srows[0]["frequency"]["count"], 1,
            "P1-2: prompt p{idx} must receive qualifying run observation without starvation"
        );
    }

    // P1-3: `--no-jit` and `--interpreter-only` must be accepted by the real CLI parser on BOTH
    // `pdd test` and direct run (e.g. `pdd test --interpreter-only --files` exits 0, not parse error 2!).
    let test_interp = Command::new(BIN)
        .args(["test", "--interpreter-only", "--files"])
        .current_dir(&root)
        .env("XDG_STATE_HOME", &state)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .unwrap();
    let stderr_test = String::from_utf8_lossy(&test_interp.stderr);
    assert!(
        !stderr_test.contains("Unknown option") && !stderr_test.contains("unexpected argument"),
        "P1-3: `pdd test --interpreter-only` must parse cleanly, got stderr: {stderr_test}"
    );
    let direct_interp = Command::new(BIN)
        .args(["--interpreter-only", "prompts/p1.prompt.md", "--help"])
        .current_dir(&root)
        .env("XDG_STATE_HOME", &state)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .unwrap();
    let stderr_direct = String::from_utf8_lossy(&direct_interp.stderr);
    assert!(
        !stderr_direct.contains("Unknown option") && !stderr_direct.contains("unexpected argument"),
        "P1-3: direct run `--interpreter-only` must parse cleanly, got stderr: {stderr_direct}"
    );
}

#[cfg(unix)]
#[test]
fn fresh_flag_on_committed_bound_code_without_receipt_invokes_builder_instead_of_verify_local() {
    use std::os::unix::fs::PermissionsExt;

    let (origin, _seen) = super::fake_runtime(|_doc| {
        (
            "passed".to_string(),
            json!({
                "samples": [{
                    "steps": [{
                        "step_id": "one",
                        "checks": [
                            {"criterion_id": "ok", "target": "result", "path": "/stdout", "op": "equals", "expected": "42\n", "actual": "42\n", "passed": true},
                            {"criterion_id": "ok", "target": "result", "path": "/exit_code", "op": "equals", "expected": 0, "actual": 0, "passed": true}
                        ]
                    }]
                }]
            }),
        )
    });
    let sb = super::sandbox();

    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("repo");
    for d in ["prompts", "user_stories", "tests"] {
        fs::create_dir_all(root.join(d)).unwrap();
    }
    fs::write(root.join("prompts/a.prompt.md"), "# A\nPrint input + 1.\n").unwrap();
    fs::write(
        root.join("user_stories/a.md"),
        "# A\n\n## Acceptance criteria\n\n1. **ok** Prints 42.\n",
    )
    .unwrap();
    fs::write(
        root.join("tests/a.json"),
        json!({
            "entry_path": "prompts/a.prompt.md",
            "steps": [{
                "id": "one",
                "op": "main",
                "input": {"argv": ["41"], "stdin": ""},
                "checks": {
                    "ok": [
                        ["result", "/stdout", "=", "42\n"],
                        ["result", "/exit_code", "=", 0]
                    ]
                }
            }]
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        root.join("a.py"),
        "# Prompt: prompts/a.prompt.md\nimport sys\nprint(int(sys.argv[1]) + 1)\n",
    )
    .unwrap();
    fs::write(
        root.join("pdd.json"),
        json!({
            "code": {
                "targets": {
                    "prompts/a.prompt.md": {
                        "kind": "cli",
                        "build": [],
                        "command": ["python3", "a.py"]
                    }
                }
            }
        })
        .to_string(),
    )
    .unwrap();
    super::init_git(&root);
    for args in [&["add", "-A"][..], &["commit", "-q", "-m", "init"][..]] {
        assert!(Command::new("git")
            .args(args)
            .current_dir(&root)
            .status()
            .unwrap()
            .success());
    }

    // Builder emits a distinct fresh implementation and signals via stderr that it ran.
    let builder = tmp.path().join("fresh-builder.py");
    fs::write(
        &builder,
        r##"#!/usr/bin/env python3
import json, sys
req = json.load(sys.stdin)
assert req.get("prompt_diff") is None, f"expected fresh build with prompt_diff=None, got {req}"
sys.stderr.write("FRESH_BUILDER_INVOKED\n")
out = {
    "files": {
        "a.py": "# Prompt: prompts/a.prompt.md\nimport sys\n# fresh regeneration\nprint(int(sys.argv[1]) + 1)\n",
        "pdd.json": json.dumps({"code": {"targets": {"prompts/a.prompt.md": {"kind": "cli", "build": [], "command": ["python3", "a.py"]}}}}) + "\n",
    },
    "binding": {"kind": "cli", "build": [], "start": ["python3", "a.py"], "env": []},
    "needs_package": False,
}
print(json.dumps(out))
"##,
    )
    .unwrap();
    fs::set_permissions(&builder, fs::Permissions::from_mode(0o755)).unwrap();

    let path = format!(
        "{}:{}",
        sb.bin.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let out = Command::new(BIN)
        .args([
            "jit",
            "compile",
            "prompts/a.prompt.md",
            "--fresh",
            "--trust-workspace",
        ])
        .current_dir(&root)
        .env("HOME", &sb.home)
        .env("XDG_STATE_HOME", &sb.state)
        .env("XDG_CONFIG_HOME", sb.home.join("config"))
        .env("PDD_STATE_DIR", &sb.state)
        .env("PDD_RUNTIME_URL", &origin)
        .envs(super::mock_lint::HOSTED_TEST_ENV)
        .env("PATH", path)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PDD_JIT_BUILDER", &builder)
        .env_remove("GH_TOKEN")
        .env_remove("GITHUB_TOKEN")
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "--fresh compile on committed bound code failed: stdout={} stderr={stderr}",
        String::from_utf8_lossy(&out.stdout)
    );
    assert!(
        stderr.contains("FRESH_BUILDER_INVOKED"),
        "--fresh MUST invoke builder/promote rather than short-circuiting to verify-local; stderr={stderr}"
    );
    let rows: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_ne!(
        rows[0]["result"]["action"], "verify-local",
        "--fresh must NOT return verify-local: {rows}"
    );
    assert_eq!(rows[0]["result"]["action"], "review");
}

/// Neither prompt has code yet, and no Story uses both. Building one (both explicitly via
/// `pdd jit compile` and via automatic background build after 3 runs) must not wait for the other.
#[cfg(unix)]
#[test]
fn a_prompt_can_be_built_while_another_prompt_has_no_code() {
    use std::os::unix::fs::PermissionsExt;
    let (origin, _) = super::fake_runtime(|_| {
        let check = json!({"criterion_id": "ok", "target": "result", "path": "/stdout", "op": "equals", "expected": "42\n", "actual": "42\n", "passed": true});
        (
            "passed".to_owned(),
            json!({"samples": [{"steps": [{"step_id": "one", "checks": [check]}]}]}),
        )
    });
    let (sb, tmp) = (super::sandbox(), tempfile::tempdir().unwrap());
    let root = tmp.path().join("repo");
    for folder in ["prompts", "user_stories", "tests"] {
        fs::create_dir_all(root.join(folder)).unwrap();
    }
    super::init_git(&root);
    for (name, number) in [("a", 41), ("b", 40)] {
        let prompt = format!("prompts/{name}.prompt.md");
        let step = json!({"id": "one", "op": "main", "input": {"argv": [number.to_string()], "stdin": ""}, "checks": {"ok": [["result", "/stdout", "=", "42\n"]]}});
        for (path, text) in [
            (
                prompt.clone(),
                format!("# {name}\n\nPrint the input plus {}.\n", 42 - number),
            ),
            (
                format!("user_stories/{name}.md"),
                format!("# {name}\n\n## Acceptance criteria\n\n1. **ok** Prints 42.\n"),
            ),
            (
                format!("tests/{name}.json"),
                json!({"entry_path": prompt, "steps": [step]}).to_string(),
            ),
        ] {
            fs::write(root.join(path), text).unwrap();
        }
    }
    fs::write(root.join("pdd.json"), "{}\n").unwrap();
    let start = json!(["python3", "a.py"]);
    let answer = json!({
        "files": {
            "a.py": "# Prompt: prompts/a.prompt.md\nimport sys\nprint(int(sys.argv[1]) + 1)\n",
            "pdd.json": json!({"code": {"targets": {"prompts/a.prompt.md": {"kind": "cli", "build": [], "command": start}}}}).to_string(),
        },
        "binding": {"kind": "cli", "build": [], "start": start, "env": []},
        "needs_package": false
    });
    let builder = tmp.path().join("builder.py");
    let script = format!(
        "#!/usr/bin/env python3\nimport sys\nsys.stdin.read()\nprint({})\n",
        json!(answer.to_string())
    );
    fs::write(&builder, script).unwrap();
    fs::set_permissions(&builder, fs::Permissions::from_mode(0o755)).unwrap();
    let path = format!("{}:{}", sb.bin.display(), std::env::var("PATH").unwrap());
    let out = Command::new(BIN)
        .args(["jit", "compile", "prompts/a.prompt.md", "--trust-workspace"])
        .current_dir(&root)
        .envs(super::mock_lint::HOSTED_TEST_ENV)
        .env("HOME", &sb.home)
        .env("XDG_STATE_HOME", &sb.state)
        .env("PDD_STATE_DIR", &sb.state)
        .env("PDD_RUNTIME_URL", &origin)
        .env("PATH", &path)
        .env("PDD_JIT_BUILDER", &builder)
        .env_remove("GH_TOKEN")
        .env_remove("GITHUB_TOKEN")
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "explicit compile failed while unrelated prompt b has no code: stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(root.join("a.py").exists());
    assert!(!root.join("b.py").exists());

    // Also verify automatic background build (after 3 qualifying runs + quiet window) succeeds
    // for prompt `a` in a fresh repo while unrelated prompt `b` has a Story and no code yet.
    let bg_root = tmp.path().join("repo-bg");
    for folder in ["prompts", "user_stories", "tests"] {
        fs::create_dir_all(bg_root.join(folder)).unwrap();
    }
    super::init_git(&bg_root);
    for (name, number) in [("a", 41), ("b", 40)] {
        let prompt = format!("prompts/{name}.prompt.md");
        let step = json!({"id": "one", "op": "main", "input": {"argv": [number.to_string()], "stdin": ""}, "checks": {"ok": [["result", "/stdout", "=", "42\n"]]}});
        for (p, text) in [
            (
                prompt.clone(),
                format!("# {name}\n\nPrint the input plus {}.\n", 42 - number),
            ),
            (
                format!("user_stories/{name}.md"),
                format!("# {name}\n\n## Acceptance criteria\n\n1. **ok** Prints 42.\n"),
            ),
            (
                format!("tests/{name}.json"),
                json!({"entry_path": prompt, "steps": [step]}).to_string(),
            ),
        ] {
            fs::write(bg_root.join(p), text).unwrap();
        }
    }
    fs::write(bg_root.join("pdd.json"), "{}\n").unwrap();
    // Backdate mtimes by 60s so the 30s quiet window is already satisfied.
    let past = std::time::SystemTime::now() - std::time::Duration::from_secs(60);
    for rel in [
        "prompts/a.prompt.md",
        "prompts/b.prompt.md",
        "user_stories/a.md",
        "user_stories/b.md",
        "tests/a.json",
        "tests/b.json",
        "pdd.json",
    ] {
        let f = fs::File::options()
            .write(true)
            .open(bg_root.join(rel))
            .unwrap();
        f.set_modified(past).unwrap();
    }
    let bg_ws = Workspace::at(&bg_root, &sb.state, Default::default()).unwrap();
    bg_ws.approve().unwrap();
    let owners_json = json!(["prompts/a.prompt.md"]).to_string();
    for run_idx in 1..=3 {
        let bg_out = Command::new(BIN)
            .args(["jit", "compile"])
            .current_dir(&bg_root)
            .envs(super::mock_lint::HOSTED_TEST_ENV)
            .env("HOME", &sb.home)
            .env("XDG_STATE_HOME", &sb.state)
            .env("PDD_STATE_DIR", &sb.state)
            .env("PDD_RUNTIME_URL", &origin)
            .env("PATH", &path)
            .env("PDD_JIT_BUILDER", &builder)
            .env("PDD_JIT_RUN_ID", format!("bg-run-{run_idx}"))
            .env("PDD_JIT_INTERACTIVE", "1")
            .env("PDD_JIT_BG_OWNERS", &owners_json)
            .env_remove("CI")
            .env_remove("PDD_AGENT_ROLE")
            .env_remove("GH_TOKEN")
            .env_remove("GITHUB_TOKEN")
            .output()
            .unwrap();
        assert!(
            bg_out.status.success(),
            "background run {run_idx} failed: stdout={} stderr={}",
            String::from_utf8_lossy(&bg_out.stdout),
            String::from_utf8_lossy(&bg_out.stderr)
        );
    }
    assert!(
        bg_root.join("a.py").exists(),
        "automatic background build after 3 runs must land a.py even while unrelated prompt b has no code"
    );
    assert!(!bg_root.join("b.py").exists());
}

/// A Story that reaches the selected prompt transitively (Story S -> Prompt B -> Prompt A)
/// MUST still be required during `pdd jit compile prompts/a.prompt.md`:
/// - When Prompt A's generated code breaks transitive Story S, the build is rejected and nothing lands.
/// - When Prompt A's generated code satisfies BOTH direct Story A and transitive Story S, it lands cleanly.
#[cfg(unix)]
#[test]
fn transitive_story_reaching_selected_prompt_still_gates_jit_compile() {
    use std::os::unix::fs::PermissionsExt;
    let (origin, _) = super::fake_runtime(|_doc| {
        let check = json!({"criterion_id": "ok", "target": "result", "path": "/stdout", "op": "equals", "expected": "42\n", "actual": "42\n", "passed": true});
        (
            "passed".to_owned(),
            json!({"samples": [{"steps": [{"step_id": "one", "checks": [check]}]}]}),
        )
    });
    let (sb, tmp) = (super::sandbox(), tempfile::tempdir().unwrap());
    let root = tmp.path().join("repo");
    for folder in ["prompts", "user_stories", "tests"] {
        fs::create_dir_all(root.join(folder)).unwrap();
    }
    super::init_git(&root);

    // Prompt A: add 1 to input (no code yet).
    fs::write(
        root.join("prompts/a.prompt.md"),
        "# A\n\nPrint input plus 1.\n",
    )
    .unwrap();
    fs::write(
        root.join("user_stories/a.md"),
        "# A\n\n## Acceptance criteria\n\n1. **ok** Prints 42.\n",
    )
    .unwrap();
    fs::write(
        root.join("tests/a.json"),
        json!({
            "entry_path": "prompts/a.prompt.md",
            "steps": [{"id": "one", "op": "main", "input": {"argv": ["41"], "stdin": ""}, "checks": {"ok": [["result", "/stdout", "=", "42\n"]]}}]
        })
        .to_string(),
    )
    .unwrap();

    // Prompt B: depends on [A](a.prompt.md) and doubles A's output (already has code `b.py`).
    fs::write(
        root.join("prompts/b.prompt.md"),
        "# B\n\nDouble A's result.\n\n## Dependencies\n\n- [A](a.prompt.md)\n",
    )
    .unwrap();
    fs::write(
        root.join("b.py"),
        "# Prompt: prompts/b.prompt.md\nimport subprocess, sys\nres = subprocess.check_output([sys.executable, 'a.py', sys.argv[1]], text=True).strip()\nprint(int(res) * 2)\n",
    )
    .unwrap();
    fs::write(
        root.join("user_stories/b.md"),
        "# B\n\n## Acceptance criteria\n\n1. **ok** Prints 42.\n",
    )
    .unwrap();
    fs::write(
        root.join("tests/b.json"),
        json!({
            "entry_path": "prompts/b.prompt.md",
            "steps": [{"id": "one", "op": "main", "input": {"argv": ["20"], "stdin": ""}, "checks": {"ok": [["result", "/stdout", "=", "42\n"]]}}]
        })
        .to_string(),
    )
    .unwrap();

    // Prompt C: completely unrelated prompt with a Story and NO code yet!
    fs::write(root.join("prompts/c.prompt.md"), "# C\n\nUnrelated.\n").unwrap();
    fs::write(
        root.join("user_stories/c.md"),
        "# C\n\n## Acceptance criteria\n\n1. **ok** Prints 99.\n",
    )
    .unwrap();
    fs::write(
        root.join("tests/c.json"),
        json!({
            "entry_path": "prompts/c.prompt.md",
            "steps": [{"id": "one", "op": "main", "input": {"argv": ["98"], "stdin": ""}, "checks": {"ok": [["result", "/stdout", "=", "99\n"]]}}]
        })
        .to_string(),
    )
    .unwrap();

    let base_pdd = json!({
        "code": {
            "targets": {
                "prompts/b.prompt.md": {"kind": "cli", "build": [], "command": ["python3", "b.py"]}
            }
        }
    });
    fs::write(root.join("pdd.json"), format!("{base_pdd}\n")).unwrap();

    let mut updated_pdd = base_pdd.clone();
    updated_pdd["code"]["targets"]["prompts/a.prompt.md"] =
        json!({"kind": "cli", "build": [], "command": ["python3", "a.py"]});

    let bad_answer = json!({
        "files": {
            // Hardcoded 42: passes direct Story A (41 -> 42), FAILS transitive Story B (40 -> 42*2=84 != 82)!
            "a.py": "# Prompt: prompts/a.prompt.md\nprint(42)\n",
            "pdd.json": format!("{updated_pdd}\n"),
        },
        "binding": {"kind": "cli", "build": [], "start": ["python3", "a.py"], "env": []},
        "needs_package": false
    });
    let bad_builder = tmp.path().join("bad-builder.py");
    fs::write(
        &bad_builder,
        format!(
            "#!/usr/bin/env python3\nimport sys\nsys.stdin.read()\nprint({})\n",
            json!(bad_answer.to_string())
        ),
    )
    .unwrap();
    fs::set_permissions(&bad_builder, fs::Permissions::from_mode(0o755)).unwrap();

    let path = format!("{}:{}", sb.bin.display(), std::env::var("PATH").unwrap());
    let bad_out = Command::new(BIN)
        .args(["jit", "compile", "prompts/a.prompt.md", "--trust-workspace"])
        .current_dir(&root)
        .envs(super::mock_lint::HOSTED_TEST_ENV)
        .env("HOME", &sb.home)
        .env("XDG_STATE_HOME", &sb.state)
        .env("PDD_STATE_DIR", &sb.state)
        .env("PDD_RUNTIME_URL", &origin)
        .env("PATH", &path)
        .env("PDD_JIT_BUILDER", &bad_builder)
        .env_remove("GH_TOKEN")
        .env_remove("GITHUB_TOKEN")
        .output()
        .unwrap();
    assert!(
        !bad_out.status.success(),
        "failing transitive Story B MUST reject compiling Prompt A! stdout={} stderr={}",
        String::from_utf8_lossy(&bad_out.stdout),
        String::from_utf8_lossy(&bad_out.stderr)
    );
    assert!(
        !root.join("a.py").exists(),
        "rejected build must never land a.py"
    );

    // 2. Good candidate: implements `int(sys.argv[1]) + 1`, passing BOTH Story A AND transitive Story B,
    //    while unrelated Prompt C still has no code!
    let good_answer = json!({
        "files": {
            "a.py": "# Prompt: prompts/a.prompt.md\nimport sys\nprint(int(sys.argv[1]) + 1)\n",
            "pdd.json": format!("{updated_pdd}\n"),
        },
        "binding": {"kind": "cli", "build": [], "start": ["python3", "a.py"], "env": []},
        "needs_package": false
    });
    let good_builder = tmp.path().join("good-builder.py");
    fs::write(
        &good_builder,
        format!(
            "#!/usr/bin/env python3\nimport sys\nsys.stdin.read()\nprint({})\n",
            json!(good_answer.to_string())
        ),
    )
    .unwrap();
    fs::set_permissions(&good_builder, fs::Permissions::from_mode(0o755)).unwrap();

    let good_out = Command::new(BIN)
        .args(["jit", "compile", "prompts/a.prompt.md", "--trust-workspace"])
        .current_dir(&root)
        .envs(super::mock_lint::HOSTED_TEST_ENV)
        .env("HOME", &sb.home)
        .env("XDG_STATE_HOME", &sb.state)
        .env("PDD_STATE_DIR", &sb.state)
        .env("PDD_RUNTIME_URL", &origin)
        .env("PATH", &path)
        .env("PDD_JIT_BUILDER", &good_builder)
        .env_remove("GH_TOKEN")
        .env_remove("GITHUB_TOKEN")
        .output()
        .unwrap();
    assert!(
        good_out.status.success(),
        "passing direct + transitive Stories (ignoring unrelated C) must succeed: stdout={} stderr={}",
        String::from_utf8_lossy(&good_out.stdout),
        String::from_utf8_lossy(&good_out.stderr)
    );
    assert!(root.join("a.py").exists());
    assert!(!root.join("c.py").exists());
}

/// Real compiled-binary test proving a builder tool inside a `/usr/local`-like prefix with an
/// empty `src/` sibling directory executes cleanly under the sandbox while a sibling user project
/// directory (`.git`, `prompts/`) stays strictly blocked!
#[cfg(target_os = "linux")]
#[test]
fn jit_compile_runs_builder_next_to_empty_src_while_blocking_sibling_project() {
    use std::os::unix::fs::PermissionsExt;
    let (origin, _) = super::fake_runtime(|_| {
        let check = json!({"criterion_id": "ok", "target": "result", "path": "/stdout", "op": "equals", "expected": "42\n", "actual": "42\n", "passed": true});
        (
            "passed".to_owned(),
            json!({"samples": [{"steps": [{"step_id": "one", "checks": [check]}]}]}),
        )
    });
    let (sb, tmp) = (super::sandbox(), tempfile::tempdir().unwrap());
    let root = tmp.path().join("repo");
    let fake_usr_local = tmp.path().join("usr-local-like");
    let fake_bin = fake_usr_local.join("bin");
    let fake_src = fake_usr_local.join("src");
    let sibling_proj = sb.home.join("sibling-app");
    for d in [
        root.join("prompts"),
        root.join("user_stories"),
        root.join("tests"),
        fake_bin.clone(),
        fake_src.clone(),
        sibling_proj.join(".git"),
        sibling_proj.join("prompts"),
    ] {
        fs::create_dir_all(d).unwrap();
    }
    super::init_git(&root);
    let sibling_secret = sibling_proj.join("secret.txt");
    fs::write(&sibling_secret, "do-not-leak").unwrap();

    fs::write(
        root.join("prompts/a.prompt.md"),
        "# A\n\nPrint input plus 1.\n",
    )
    .unwrap();
    fs::write(
        root.join("user_stories/a.md"),
        "# A\n\n## Acceptance criteria\n\n1. **ok** Prints 42.\n",
    )
    .unwrap();
    fs::write(
        root.join("tests/a.json"),
        json!({
            "entry_path": "prompts/a.prompt.md",
            "steps": [{"id": "one", "op": "main", "input": {"argv": ["41"], "stdin": ""}, "checks": {"ok": [["result", "/stdout", "=", "42\n"]]}}]
        })
        .to_string(),
    )
    .unwrap();
    fs::write(root.join("pdd.json"), "{}\n").unwrap();

    // Place the builder inside `<tmp>/usr-local-like/bin` (next to empty `src/` sibling) and
    // verify inside the sandboxed builder that:
    // 1. `<tmp>/usr-local-like/bin` is present in PATH (not stripped by `looks_like_project_root`).
    // 2. Reading `<HOME>/sibling-app/secret.txt` is kernel-blocked (`PermissionError`).
    let answer = json!({
        "files": {
            "a.py": "# Prompt: prompts/a.prompt.md\nimport sys\nprint(int(sys.argv[1]) + 1)\n",
            "pdd.json": json!({"code": {"targets": {"prompts/a.prompt.md": {"kind": "cli", "build": [], "command": ["python3", "a.py"]}}}}).to_string(),
        },
        "binding": {"kind": "cli", "build": [], "start": ["python3", "a.py"], "env": []},
        "needs_package": false
    });
    let builder = fake_bin.join("builder-tool");
    fs::write(
        &builder,
        format!(
            "#!/usr/bin/env python3\nimport os, pathlib, sys\nsys.stdin.read()\n\
             path_entries = os.environ.get('PATH', '').split(os.pathsep)\n\
             assert {fake_bin:?} in path_entries, f'missing fake_bin in PATH: {{path_entries}}'\n\
             try:\n    pathlib.Path({secret:?}).read_text()\n    raise SystemExit('LEAKED_SIBLING')\n\
             except (PermissionError, FileNotFoundError):\n    pass\n\
             print({answer})\n",
            fake_bin = fake_bin.to_string_lossy(),
            secret = sibling_secret.to_string_lossy(),
            answer = json!(answer.to_string()),
        ),
    )
    .unwrap();
    fs::set_permissions(&builder, fs::Permissions::from_mode(0o755)).unwrap();

    let path = format!(
        "{}:{}:{}",
        sb.bin.display(),
        fake_bin.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let out = Command::new(BIN)
        .args(["jit", "compile", "prompts/a.prompt.md", "--trust-workspace"])
        .current_dir(&root)
        .envs(super::mock_lint::HOSTED_TEST_ENV)
        .env("HOME", &sb.home)
        .env("XDG_STATE_HOME", &sb.state)
        .env("PDD_STATE_DIR", &sb.state)
        .env("PDD_RUNTIME_URL", &origin)
        .env("PATH", &path)
        .env("PDD_JIT_BUILDER", &builder)
        .env_remove("GH_TOKEN")
        .env_remove("GITHUB_TOKEN")
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "builder under usr-local-like/bin with empty src/ must succeed while sibling project stays blocked: stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(root.join("a.py").exists());
}

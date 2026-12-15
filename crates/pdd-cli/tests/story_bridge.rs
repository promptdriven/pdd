#![cfg(unix)]

use serde_json::{json, Value};
use std::{
    fs,
    io::Write,
    path::Path,
    process::{Command, Stdio},
};

fn write(root: &Path, path: &str, text: &str) {
    let file = root.join(path);
    fs::create_dir_all(file.parent().unwrap()).unwrap();
    fs::write(file, text).unwrap();
}

fn project() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(
        root,
        "prompts/page.prompt.md",
        "# Page\n\n### `render`\n\nRender the label.\n",
    );
    write(
        root,
        "user_stories/page.md",
        "# Page\n\n## Acceptance criteria\n\n1. **label** Show red.\n",
    );
    write(root,"tests/page.json",&json!({"entry_path":"prompts/page.prompt.md","steps":[{"id":"open","op":"render","input":{},"checks":{"label":[["html_text","span#label","=","red"]]}}]}).to_string());
    write(
        root,
        "client/package.json",
        r#"{"name":"@promptdriven/runtime-client","version":"2.2.0","type":"module"}"#,
    );
    write(
        root,
        "client/src/runtime/index.mjs",
        "export const version = 'fake';",
    );
    write(
        root,
        "client/src/index.mjs",
        "export * from './runtime/index.mjs';",
    );
    for args in [["init", "-q"], ["add", "."]] {
        assert!(Command::new("git")
            .args(args)
            .current_dir(root)
            .status()
            .unwrap()
            .success());
    }
    dir
}

fn cli(root: &Path) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_pdd"));
    cmd.current_dir(root)
        .env("HOME", root)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PDD_RUNTIME_RUNNER_PATH", root.join("runner.mjs"))
        .env("PDD_RUNTIME_CLIENT_PATH", root.join("client"));
    cmd
}

#[test]
fn check_keeps_stdin_redacts_buffered_text_and_reports_html_failures() {
    let dir = project();
    let root = dir.path();
    write(
        root,
        "runner.mjs",
        r#"import fs from 'node:fs';
const payload = JSON.parse(fs.readFileSync(Number(process.env.PDD_RUNTIME_PAYLOAD_FD), 'utf8'));
if (fs.readFileSync(0,'utf8') !== 'human input') process.exit(43);
if (!payload.report_story_results) process.exit(44);
const row = {test:'tests/page.json',state:'failed',checks:{total:1,passed:0},
  failed_checks:[{step_id:'open',criterion_id:'label',target:'html_text',path:'span#label'}]};
console.error('pdd: internal Story results ' + JSON.stringify([row]));
console.log(payload.options['--json'] ? '{}' : 'visible ghp_' + 'a'.repeat(36));
process.exitCode=1;
"#,
    );
    for json_mode in [false, true] {
        let mut cmd = cli(root);
        cmd.arg("test");
        if json_mode {
            cmd.arg("--json");
        }
        let mut child = cmd
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(b"human input")
            .unwrap();
        let output = child.wait_with_output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        let text = String::from_utf8(output.stdout).unwrap();
        if json_mode {
            let doc: Value = serde_json::from_str(&text).unwrap();
            assert_eq!(doc["stories"][0]["criteria"]["label"], "failed", "{text}");
        } else {
            assert!(text.contains("visible") && !text.contains("ghp_"), "{text}");
        }
    }
}

#[test]
fn mcp_snapshot_includes_new_uncovered_criteria() {
    let dir = project();
    let root = dir.path();
    write(
        root,
        "user_stories/page.md",
        "# Page\n\n## Acceptance criteria\n\n1. **label** Show red.\n2. **other** Show blue.\n",
    );
    let out = cli(root)
        .arg("mcp")
        .env("PDD_INTERNAL_MCP_SNAPSHOT", "1")
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    let map: Value = serde_json::from_slice(&out.stdout).unwrap();
    let key = root.canonicalize().unwrap().join("tests/page.json");
    let doc: Value = serde_json::from_str(map[key.to_str().unwrap()].as_str().unwrap()).unwrap();
    assert_eq!(doc["criteria"][1]["text"], "**other** Show blue.");
}

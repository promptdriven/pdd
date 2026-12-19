//! Ports of JS `pdd test` and direct-run CLI tests to the real Rust `pdd` binary: result
//! lines and `criterion_coverage` in `--json` and `--read`, paid `--affected` dispatch
//! membership and option rejection, `--target code` step rules, `--target both` exit
//! handling, `--blind-build` and `--live-local` refusals, direct runs (`pdd <prompt>`,
//! `pdd --product`), saved-batch isolation, `--lf` (and the refused `--lf --fresh`), and `pdd -VV`.
//! Every hosted call goes to a loopback fake runtime (`PDD_RUNTIME_URL`).
//! Part 2 of the tests ported from JS; shared helpers are repeated in each part.
#![allow(dead_code, unused_imports)]

#[path = "parity/mock_lint.rs"]
mod mock_lint;

use pdd_cli::parse_argv;
use pdd_cli::parser::ResolvedDirectTarget;
use serde_json::{json, Value};
use std::fs;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};
use tempfile::{tempdir, TempDir};

fn git(dir: &Path, args: &[&str]) {
    let st = Command::new("git")
        .args(args)
        .current_dir(dir)
        .status()
        .unwrap();
    assert!(st.success(), "git {args:?}");
}

fn init_git(dir: &Path) {
    git(dir, &["init", "-q"]);
    git(dir, &["config", "user.email", "test@example.com"]);
    git(dir, &["config", "user.name", "Test User"]);
}

fn commit_all(dir: &Path) {
    git(dir, &["add", "-A"]);
    git(dir, &["commit", "-q", "-m", "fixture"]);
}

fn write_file(root: &Path, rel: &str, content: &str) {
    let abs = root.join(rel);
    fs::create_dir_all(abs.parent().unwrap()).unwrap();
    fs::write(abs, content).unwrap();
}

/// One recorded request: method, path and the request JSON (plain JSON or multipart `request`).
#[derive(Clone, Debug)]
struct Seen {
    method: String,
    path: String,
    json: Value,
}

fn read_request(stream: &mut TcpStream) -> Option<(String, String, Vec<u8>)> {
    let _ = stream.set_read_timeout(Some(Duration::from_secs(10)));
    let mut buf = Vec::new();
    let mut tmp = [0u8; 8192];
    let header_end = loop {
        let n = stream.read(&mut tmp).ok()?;
        if n == 0 {
            return None;
        }
        buf.extend_from_slice(&tmp[..n]);
        if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
            break pos + 4;
        }
    };
    let head = String::from_utf8_lossy(&buf[..header_end]).to_string();
    let mut lines = head.split("\r\n");
    let first: Vec<String> = lines.next()?.split_whitespace().map(String::from).collect();
    let len = lines
        .filter_map(|l| l.split_once(':'))
        .find(|(k, _)| k.trim().eq_ignore_ascii_case("content-length"))
        .and_then(|(_, v)| v.trim().parse::<usize>().ok())
        .unwrap_or(0);
    let mut body = buf[header_end..].to_vec();
    while body.len() < len {
        let n = stream.read(&mut tmp).ok()?;
        if n == 0 {
            break;
        }
        body.extend_from_slice(&tmp[..n]);
    }
    body.truncate(len);
    Some((first.first()?.clone(), first.get(1)?.clone(), body))
}

fn request_json(body: &[u8]) -> Value {
    if let Ok(v) = serde_json::from_slice::<Value>(body) {
        return v;
    }
    let text = String::from_utf8_lossy(body);
    let Some(idx) = text.find("name=\"request\"") else {
        return Value::Null;
    };
    let after = &text[idx..];
    let Some(start) = after.find("\r\n\r\n") else {
        return Value::Null;
    };
    let rest = &after[start + 4..];
    let end = rest.find("\r\n--").unwrap_or(rest.len());
    serde_json::from_str(rest[..end].trim()).unwrap_or(Value::Null)
}

/// Loopback fake runtime. `check` maps the `/v1/check` request JSON to `(state, checks)`.
/// The accept thread is left running; the listener dies with the test process.
fn fake_runtime<F>(check: F) -> (String, Arc<Mutex<Vec<Seen>>>)
where
    F: Fn(&Value) -> (String, Value) + Send + Sync + 'static,
{
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let origin = format!("http://{}", listener.local_addr().unwrap());
    let seen = Arc::new(Mutex::new(Vec::new()));
    let seen_bg = Arc::clone(&seen);
    let check = Arc::new(check);
    thread::spawn(move || {
        for stream in listener.incoming() {
            let Ok(mut stream) = stream else { break };
            let seen = Arc::clone(&seen_bg);
            let check = Arc::clone(&check);
            thread::spawn(move || {
                let Some((method, path, body)) = read_request(&mut stream) else {
                    return;
                };
                let doc = request_json(&body);
                seen.lock().unwrap().push(Seen {
                    method: method.clone(),
                    path: path.clone(),
                    json: doc.clone(),
                });
                let rid = doc
                    .get("requestId")
                    .and_then(Value::as_str)
                    .unwrap_or("aaaaaaaa-aaaa-4aaa-8aaa-aaaaaaaaaaaa")
                    .to_string();
                let (status, reply) = match (method.as_str(), path.as_str()) {
                    ("GET", "/v1/capacity") => ("200 OK", json!({"ok": true, "features": []})),
                    ("POST", "/v1/lint") => {
                        ("200 OK", mock_lint::passing_lint_job_from_body(&rid, &body))
                    }
                    ("POST", "/v1/check") => {
                        let (state, checks) = check(&doc);
                        let failed: Vec<Value> = checks
                            .as_array()
                            .map(|a| {
                                a.iter()
                                    .filter(|c| c["passed"] == json!(false))
                                    .cloned()
                                    .collect()
                            })
                            .unwrap_or_default();
                        (
                            "200 OK",
                            json!({"id": rid, "requestId": rid, "command": "check", "state": state,
                                "result": {"passed": state == "passed", "checks": checks, "failed_checks": failed},
                                "usage": {"calls": 1, "accounting_complete": true}}),
                        )
                    }
                    _ => ("404 Not Found", json!({})),
                };
                let body = reply.to_string();
                let head = format!(
                    "HTTP/1.1 {status}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                    body.len()
                );
                let _ = stream.write_all(head.as_bytes());
                let _ = stream.write_all(body.as_bytes());
            });
        }
    });
    (origin, seen)
}

fn check_posts(seen: &Arc<Mutex<Vec<Seen>>>) -> Vec<Value> {
    seen.lock()
        .unwrap()
        .iter()
        .filter(|s| s.method == "POST" && s.path == "/v1/check")
        .map(|s| s.json.clone())
        .collect()
}

/// Sandbox HOME, state folder and a fake `gh` on PATH.
struct Sandbox {
    _dir: TempDir,
    home: PathBuf,
    state: PathBuf,
    bin: PathBuf,
}

fn sandbox() -> Sandbox {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    let bin = dir.path().join("bin");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&bin).unwrap();
    let gh = bin.join("gh");
    fs::write(
        &gh,
        "#!/bin/sh\nif [ \"$1\" = auth ] && [ \"$2\" = token ]; then echo ghp_fake_token_123456; exit 0; fi\nif [ \"$1\" = api ]; then echo '{\"login\":\"octo\",\"id\":4242}'; exit 0; fi\nexit 0\n",
    )
    .unwrap();
    fs::set_permissions(&gh, fs::Permissions::from_mode(0o755)).unwrap();
    Sandbox {
        home,
        state: dir.path().join("state"),
        bin,
        _dir: dir,
    }
}

fn pdd(cwd: &Path, sb: &Sandbox, origin: &str, args: &[&str]) -> (i32, String, String) {
    let path = format!(
        "{}:{}",
        sb.bin.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(args)
        .current_dir(cwd)
        .env("HOME", &sb.home)
        .env("XDG_CONFIG_HOME", sb.home.join("config"))
        .env("PDD_STATE_DIR", &sb.state)
        .env("PDD_RUNTIME_URL", origin)
        .envs(mock_lint::HOSTED_TEST_ENV)
        .env("PATH", path)
        .env_remove("GH_TOKEN")
        .env_remove("GITHUB_TOKEN")
        .output()
        .unwrap();
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

fn parse_json(stdout: &str) -> Value {
    serde_json::from_str(stdout.trim()).unwrap_or_else(|e| panic!("{e}: {stdout}"))
}

/// A plain-prompt Story project: one prompt, Story and test per name.
fn plain_project(root: &Path, names: &[&str]) {
    init_git(root);
    for name in names {
        write_file(
            root,
            &format!("prompts/{name}.prompt.md"),
            &format!("# {name}\n\n## Rules\n- Print the sum of the two numbers.\n"),
        );
        write_file(
            root,
            &format!("user_stories/{name}.md"),
            &format!(
                "# {name}\n\n## Acceptance criteria\n1. Adding 2 and 3 prints 5.\n2. It exits 0.\n"
            ),
        );
        let doc = json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": format!("user_stories/{name}.md"),
            "initial_world": {},
            "steps": [{
                "step_id": "s1",
                "entry_path": format!("prompts/{name}.prompt.md"),
                "operation": "main",
                "input": {"argv": ["2", "3"]},
                "checks": [
                    {"criterion_id": "AC1", "target": "result", "path": "/stdout", "op": "equals", "value": "5\n"},
                    {"criterion_id": "AC2", "target": "result", "path": "/exit_code", "op": "equals", "value": 0}
                ]
            }]
        });
        write_file(
            root,
            &format!("tests/{name}.json"),
            &serde_json::to_string_pretty(&doc).unwrap(),
        );
    }
    commit_all(root);
}

fn runtime_checks(passed: bool) -> Value {
    json!([
        {"step_id": "s1", "criterion_id": "AC1", "target": "result", "path": "/stdout", "op": "equals",
         "expected": "5\n", "actual": if passed { "5\n" } else { "6\n" }, "passed": passed},
        {"step_id": "s1", "criterion_id": "AC2", "target": "result", "path": "/exit_code", "op": "equals",
         "expected": 0, "actual": 0, "passed": true},
        {"step_id": "s1", "criterion_id": "AC2", "target": "result", "path": "/exitCode", "op": "equals",
         "expected": 0, "actual": 0, "passed": true}
    ])
}

fn scenarios(posts: &[Value]) -> Vec<String> {
    let mut v: Vec<String> = posts
        .iter()
        .filter_map(|p| p["scenario"].as_str().map(String::from))
        .collect();
    v.sort();
    v
}

/// A/B/C project for `--affected`: A has two test variants.
fn affected_project(root: &Path) {
    plain_project(root, &["A", "B", "C"]);
    let doc = fs::read_to_string(root.join("tests/A.json")).unwrap();
    write_file(root, "tests/A.recorded.json", &doc);
    commit_all(root);
}

const ECHO_APP: &str =
    "import sys\ndata = sys.stdin.read()\nsys.stdout.write(sys.argv[1] + data)\n";

/// A `--target code` project: plain prompt (no Runtime interface), command from `pdd.json`.
fn code_project(root: &Path, command: Option<&str>, change: impl Fn(&mut Value)) {
    init_git(root);
    write_file(root, "app.py", ECHO_APP);
    write_file(
        root,
        "prompts/app.prompt.md",
        "# app\n\nPrint the first argument, then stdin.\n",
    );
    write_file(
        root,
        "user_stories/demo.md",
        "# Demo\n\n## Acceptance criteria\n\n1. A result.\n",
    );
    if let Some(cmd) = command {
        let cfg = json!({"code": {"commands": {"prompts/app.prompt.md": cmd}}});
        write_file(root, "pdd.json", &cfg.to_string());
    }
    let mut doc = json!({
        "schema_version": "prompt-runtime.program-scenario.v1",
        "story_path": "user_stories/demo.md",
        "criteria": [{"id": "AC1", "text": "A result."}],
        "initial_world": {}, "simulation": {}, "context": [],
        "steps": [{
            "step_id": "one", "entry_path": "prompts/app.prompt.md", "operation": "main",
            "input": {"argv": ["hello"], "stdin": "\n"},
            "checks": [
                {"criterion_id": "AC1", "target": "result", "path": "/stdout", "op": "equals", "value": "hello\n"},
                {"criterion_id": "AC1", "target": "result", "path": "/exit_code", "op": "equals", "value": 0},
                {"criterion_id": "AC1", "target": "result", "path": "/stderr", "op": "equals", "value": ""}
            ]
        }]
    });
    change(&mut doc);
    write_file(root, "tests/demo.json", &doc.to_string());
    commit_all(root);
}

const CLOSED: &str = "http://127.0.0.1:1";

fn code_run(root: &Path, sb: &Sandbox, extra: &[&str]) -> (i32, Value, String) {
    let mut args = vec!["test", "--target", "code"];
    args.extend_from_slice(extra);
    args.push("--json");
    let (code, out, err) = pdd(root, sb, CLOSED, &args);
    (code, parse_json(&out), err)
}

const MARK_APP: &str = "import sys\nopen('EXECUTED', 'w').write('yes')\ndata = sys.stdin.read()\nsys.stdout.write(sys.argv[1] + data)\n";

/// A `--target code` project whose prompt embeds a Runtime interface (JS `project()`).
fn iface_project(root: &Path, iface_change: impl Fn(&mut Value), change: impl Fn(&mut Value)) {
    init_git(root);
    write_file(root, "app.py", MARK_APP);
    write_file(root, ".gitignore", "EXECUTED\n");
    let mut iface = json!({
        "status": "draft", "prose_sha256": "HASH",
        "entries": [{
            "operation": "main",
            "implementation": {"kind": "cli", "command": "python3 app.py"},
            "input_schema": {"type": "object", "properties": {"argv": {"type": "array", "items": {"type": "string"}}, "stdin": {"type": "string"}}, "required": ["argv"], "additionalProperties": false},
            "result_schema": {"type": "object", "properties": {"stdout": {"type": "string"}, "stderr": {"type": "string"}, "exit_code": {"type": "integer"}}, "required": ["stdout", "stderr", "exit_code"], "additionalProperties": false},
            "errors": ["bad-input"]
        }],
        "resources": [],
        "conventions": [{"path": "/entries/0/input_schema", "convention": "cli"}, {"path": "/entries/0/result_schema", "convention": "cli"}],
        "calls": [],
        "limits": {"max_steps": 4, "max_model_calls": 2}
    });
    iface_change(&mut iface);
    let prompt = format!(
        "# app\n\n<details><summary>Runtime interface</summary>\n\n```json\n{iface}\n```\n</details>\n"
    );
    let sha = pdd_core::prompt_meta::prose_sha256(&prompt);
    write_file(root, "prompts/app.prompt.md", &prompt.replace("HASH", &sha));
    write_file(
        root,
        "user_stories/demo.md",
        "# Demo\n\n## Acceptance criteria\n\n1. A result.\n",
    );
    let mut doc = json!({
        "schema_version": "prompt-runtime.program-scenario.v1",
        "story_path": "user_stories/demo.md",
        "criteria": [{"id": "AC1", "text": "A result."}],
        "initial_world": {}, "simulation": {}, "context": [],
        "steps": [{
            "step_id": "one", "entry_path": "prompts/app.prompt.md", "operation": "main",
            "input": {"argv": ["hello"], "stdin": "\n"},
            "checks": [
                {"criterion_id": "AC1", "target": "result", "path": "/stdout", "op": "equals", "value": "hello\n"},
                {"criterion_id": "AC1", "target": "result", "path": "/exit_code", "op": "equals", "value": 0},
                {"criterion_id": "AC1", "target": "result", "path": "/stderr", "op": "equals", "value": ""}
            ]
        }]
    });
    change(&mut doc);
    write_file(root, "tests/demo.json", &doc.to_string());
    commit_all(root);
}

type Edit = fn(&mut Value);

// ---- blind build and live-local (JS blind-build, live-local-host) ----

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

fn bb_commit(dir: &Path) {
    bb_git(dir, &["add", "-A"]);
    bb_git(
        dir,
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
}

/// No HTTP may reach the runtime: a listener nobody accepts on; a queued connection means a network call.
struct BbNoNetwork {
    listener: TcpListener,
    origin: String,
}

impl BbNoNetwork {
    fn new() -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        listener.set_nonblocking(true).unwrap();
        let origin = format!("http://{}", listener.local_addr().unwrap());
        Self { listener, origin }
    }

    fn assert_untouched(&self, label: &str) {
        assert!(
            self.listener.accept().is_err(),
            "{label}: the runtime was contacted"
        );
    }
}

/// A one-entry CLI Story (plain prompt + pdd.json command) and a fake agent configured in HOME.
struct BbProject {
    _tmp: TempDir,
    repo: PathBuf,
    home: PathBuf,
    tmpdir: PathBuf,
    calls: PathBuf,
    mode: PathBuf,
}

fn bb_project() -> BbProject {
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let home = tmp.path().join("home");
    let tmpdir = tmp.path().join("tmp");
    let agent_dir = tmp.path().join("agent");
    for d in [&repo, &home, &tmpdir, &agent_dir] {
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
    bb_commit(&repo);

    let calls = agent_dir.join("calls");
    let mode = agent_dir.join("mode");
    fs::write(&mode, "fail").unwrap();
    let script = agent_dir.join("agent.sh");
    fs::write(
        &script,
        format!(
            "#!/bin/sh\ncat >/dev/null\npwd >> '{calls}'\nmode=$(cat '{mode}')\n\
             if [ \"$mode\" = fail ]; then echo '{{\"status\":\"working\",\"done\":[],\"doing\":\"x\",\"stuck_on\":null}}' > pdd-progress.json; exit 1; fi\n\
             exit 0\n",
            calls = calls.display(),
            mode = mode.display()
        ),
    )
    .unwrap();
    fs::set_permissions(&script, fs::Permissions::from_mode(0o755)).unwrap();
    bb_write(
        &home,
        ".config/pdd/agents.json",
        &serde_json::json!({"agents": [{"name": "fake", "command": ["sh", script.to_string_lossy()]}]})
            .to_string(),
    );
    BbProject {
        _tmp: tmp,
        repo,
        home,
        tmpdir,
        calls,
        mode,
    }
}

impl BbProject {
    fn run(&self, args: &[&str], runtime: &str) -> (i32, String, String) {
        let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
            .args(args)
            .current_dir(&self.repo)
            .env("HOME", &self.home)
            .env("TMPDIR", &self.tmpdir)
            .env("PDD_STATE_DIR", self.home.join("state"))
            .env("PDD_RUNTIME_URL", runtime)
            .envs(mock_lint::HOSTED_TEST_ENV)
            .env_remove("GH_TOKEN")
            .env_remove("GITHUB_TOKEN")
            .output()
            .unwrap();
        (
            out.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    }

    fn agent_calls(&self) -> usize {
        fs::read_to_string(&self.calls)
            .map(|s| s.lines().count())
            .unwrap_or(0)
    }
}

/// The calc Story project with an approved Runtime interface (the shape the Rust tests use).
fn ll_calc_repo(root: &Path) {
    bb_git(root, &["init", "-q"]);
    bb_write(
        root,
        "prompts/calc.prompt.md",
        r#"# Calculator

Adds numbers accurately.

<details><summary>Runtime interface</summary>

```json
{
  "schema_version": "prompt-runtime.interface.v1",
  "status": "approved",
  "entries": [
    {
      "operation": "add",
      "input_schema": {"type": "object", "properties": {"a": {"type": "integer"}, "b": {"type": "integer"}}, "required": ["a", "b"]},
      "result_schema": {"type": "object", "properties": {"sum": {"type": "integer"}}}
    }
  ],
  "conventions": [],
  "resources": [],
  "calls": []
}
```
</details>
"#,
    );
    bb_write(
        root,
        "user_stories/calc.md",
        "# Calc\n\nAs a user, I want to add.\n\n## Acceptance criteria\n\n1. Adding 2 and 3 returns 5.\n",
    );
    bb_write(
        root,
        "tests/calc.json",
        r#"{"story_path":"user_stories/calc.md","entry_path":"prompts/calc.prompt.md",
"steps":[{"step_id":"s1","operation":"add","input":{"a":2,"b":3},"checks":[["AC1","result","/sum","=",5]]}]}"#,
    );
    bb_commit(root);
}

#[test]
fn live_local_bad_manifest_files_and_incompatible_flags_exit_2_without_network() {
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let home = tmp.path().join("home");
    fs::create_dir_all(&repo).unwrap();
    fs::create_dir_all(&home).unwrap();
    ll_calc_repo(&repo);
    let net = BbNoNetwork::new();
    let run = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
            .args(args)
            .current_dir(&repo)
            .env("HOME", &home)
            .env("PDD_STATE_DIR", home.join("state"))
            .env("PDD_RUNTIME_URL", &net.origin)
            .envs(mock_lint::HOSTED_TEST_ENV)
            .env("GH_TOKEN", "gho_fixture_token_not_used")
            .output()
            .unwrap();
        (
            out.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    };

    // Unreadable owner manifests stop before any runtime request.
    let manifest = tmp.path().join("manifest.json");
    let manifest_s = manifest.to_string_lossy().to_string();
    let oversized = format!("{{\"pad\":\"{}\"}}", "a".repeat(2 * 1024 * 1024 + 16));
    let contents: [&[u8]; 5] = [
        b"\xff",
        b"{",
        br#"{"x":1,"x":2}"#,
        br#"{"a":[{"x":1,"x":2}]}"#,
        oversized.as_bytes(),
    ];
    for content in contents {
        fs::write(&manifest, content).unwrap();
        let (code, stdout, stderr) = run(&[
            "test",
            "calc",
            "--live-local",
            "--command-manifest",
            &manifest_s,
        ]);
        assert_eq!(code, 2, "{stdout}{stderr}");
        assert!(stderr.contains("live-local-manifest-invalid"), "{stderr}");
    }

    // Flags that cannot run in the foreground with --live-local exit 2 with an empty stdout.
    fs::write(&manifest, "{}").unwrap();
    let m = manifest_s.as_str();
    let incompatible: &[&[&str]] = &[
        &["test", "--live-local", "--command-manifest", "   "],
        &["test", "--live-local", "--command-manifest", m, "--lint"],
        &[
            "test",
            "--live-local",
            "--command-manifest",
            m,
            "--target",
            "code",
        ],
        &["test", "--live-local", "--command-manifest", m, "--read"],
        &["test", "--live-local", "--command-manifest", m, "--files"],
        &[
            "test",
            "--live-local",
            "--command-manifest",
            m,
            "--affected",
        ],
        &["test", "--allow-live-writes", "--lint"],
        &[".", "--live-local", "--command-manifest", m, "--serve"],
        &[".", "--live-local", "--command-manifest", m, "--stop"],
        &["lint", "--live-local", "--command-manifest", m],
    ];
    for argv in incompatible {
        let (code, stdout, stderr) = run(argv);
        assert_eq!(code, 2, "{argv:?}: {stdout}{stderr}");
        assert!(stdout.is_empty(), "{argv:?}: {stdout}");
        assert!(!stderr.trim().is_empty(), "{argv:?}");
        assert!(!stderr.contains("internal error"), "{argv:?}: {stderr}");
    }
    net.assert_untouched("live-local refusals");
}

// ---- direct runs, product, read isolation, version (JS direct-prompt-run and others) ----

#[derive(Clone, Debug)]
struct PdReq {
    origin: String,
    method: String,
    path: String,
    bearer: Option<String>,
    body: String,
}

struct PdServer {
    origin: String,
    log: Arc<Mutex<Vec<PdReq>>>,
    stop: Arc<AtomicBool>,
}

impl Drop for PdServer {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
    }
}

impl PdServer {
    fn reqs(&self) -> Vec<PdReq> {
        self.log.lock().unwrap().clone()
    }
    fn count(&self, method: &str, path: &str) -> usize {
        self.reqs()
            .iter()
            .filter(|r| r.method == method && r.path == path)
            .count()
    }
}

fn pd_read(stream: &mut TcpStream) -> Option<PdReq> {
    let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
    let mut buf = Vec::new();
    let mut tmp = [0u8; 8192];
    let end = loop {
        let n = stream.read(&mut tmp).ok()?;
        if n == 0 {
            return None;
        }
        buf.extend_from_slice(&tmp[..n]);
        if let Some(p) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
            break p + 4;
        }
    };
    let head = String::from_utf8_lossy(&buf[..end]).to_string();
    let mut lines = head.split("\r\n");
    let first: Vec<String> = lines.next()?.split_whitespace().map(String::from).collect();
    let mut cl = 0usize;
    let mut bearer = None;
    for l in lines {
        if let Some((k, v)) = l.split_once(':') {
            if k.trim().eq_ignore_ascii_case("content-length") {
                cl = v.trim().parse().unwrap_or(0);
            }
            if k.trim().eq_ignore_ascii_case("authorization") {
                bearer = v.trim().strip_prefix("Bearer ").map(String::from);
            }
        }
    }
    let mut body = buf[end..].to_vec();
    while body.len() < cl {
        let n = stream.read(&mut tmp).ok()?;
        if n == 0 {
            break;
        }
        body.extend_from_slice(&tmp[..n]);
    }
    Some(PdReq {
        origin: format!("http://{}", stream.local_addr().ok()?),
        method: first.first()?.clone(),
        path: first.get(1)?.clone(),
        bearer,
        body: String::from_utf8_lossy(&body).into_owned(),
    })
}

/// Loopback fake runtime. The handler returns (status, body); a body starting with
/// `LOCATION ` becomes a redirect header instead.
fn pd_server<F>(h: F) -> PdServer
where
    F: Fn(&PdReq) -> (u16, String) + Send + Sync + 'static,
{
    let l = TcpListener::bind("127.0.0.1:0").unwrap();
    let origin = format!("http://{}", l.local_addr().unwrap());
    l.set_nonblocking(true).unwrap();
    let log = Arc::new(Mutex::new(Vec::new()));
    let stop = Arc::new(AtomicBool::new(false));
    let (lg, st, h) = (log.clone(), stop.clone(), Arc::new(h));
    thread::spawn(move || {
        while !st.load(Ordering::Relaxed) {
            match l.accept() {
                Ok((mut s, _)) => {
                    let _ = s.set_nonblocking(false);
                    let (lg, h) = (lg.clone(), h.clone());
                    thread::spawn(move || {
                        if let Some(r) = pd_read(&mut s) {
                            lg.lock().unwrap().push(r.clone());
                            let (code, b) = h(&r);
                            let resp = match b.strip_prefix("LOCATION ") {
                                Some(loc) => format!(
                                    "HTTP/1.1 {code} X\r\nLocation: {loc}/v1/version\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
                                ),
                                None => format!(
                                    "HTTP/1.1 {code} X\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{b}",
                                    b.len()
                                ),
                            };
                            let _ = s.write_all(resp.as_bytes());
                        }
                    });
                }
                Err(_) => thread::sleep(Duration::from_millis(5)),
            }
        }
    });
    PdServer { origin, log, stop }
}

fn pd_git(dir: &Path, args: &[&str]) {
    assert!(Command::new("git")
        .args(args)
        .current_dir(dir)
        .status()
        .unwrap()
        .success());
}

fn pd_repo(files: &[(&str, &str)]) -> tempfile::TempDir {
    let d = tempdir().unwrap();
    pd_git(d.path(), &["init", "-q"]);
    for (p, c) in files {
        let a = d.path().join(p);
        fs::create_dir_all(a.parent().unwrap()).unwrap();
        fs::write(a, c).unwrap();
    }
    pd_git(d.path(), &["add", "-A"]);
    pd_git(
        d.path(),
        &[
            "-c",
            "user.email=t@example.invalid",
            "-c",
            "user.name=t",
            "commit",
            "-qm",
            "init",
            "--allow-empty",
        ],
    );
    d
}

/// Fake `gh` on PATH: `auth token` prints a test token, `api user` prints the login.
fn pd_gh(login: &str, token: &str) -> tempfile::TempDir {
    let d = tempdir().unwrap();
    let gh = d.path().join("gh");
    fs::write(
        &gh,
        format!("#!/bin/sh\nif [ \"$1\" = auth ]; then echo {token}; exit 0; fi\nif [ \"$1\" = api ]; then echo '{login} 1001'; exit 0; fi\nexit 0\n"),
    )
    .unwrap();
    fs::set_permissions(&gh, fs::Permissions::from_mode(0o755)).unwrap();
    d
}

struct PdOut {
    code: i32,
    out: String,
    err: String,
}

fn pd_run(cwd: &Path, args: &[&str], home: &Path, state: &Path, gh: &Path, origin: &str) -> PdOut {
    let sys_path = std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_string());
    let o = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(args)
        .current_dir(cwd)
        .env("HOME", home)
        .env("PDD_STATE_DIR", state)
        .env("PDD_RUNTIME_URL", origin)
        .envs(mock_lint::HOSTED_TEST_ENV)
        .env("PDD_NO_OPEN", "1")
        .env("PATH", format!("{}:{sys_path}", gh.display()))
        .env_remove("GH_TOKEN")
        .env_remove("GITHUB_TOKEN")
        .stdin(Stdio::null())
        .output()
        .unwrap();
    PdOut {
        code: o.status.code().unwrap_or(-1),
        out: String::from_utf8_lossy(&o.stdout).into(),
        err: String::from_utf8_lossy(&o.stderr).into(),
    }
}

fn pd_multipart_json(body: &str) -> Value {
    let Some(i) = body.find("name=\"request\"") else {
        return serde_json::from_str(body).unwrap_or(Value::Null);
    };
    let rest = &body[i..];
    let Some(s) = rest.find("\r\n\r\n") else {
        return Value::Null;
    };
    let rest = &rest[s + 4..];
    let e = rest.find("\r\n--").unwrap_or(rest.len());
    serde_json::from_str(rest[..e].trim()).unwrap_or(Value::Null)
}

const PD_UI: &str = "# Counter\n\n## Operations and ports\n\n- `sync render({ state }) -> { state, html }`\n- `sync handle_event({ state, event }) -> { state, html }`\n";
const PD_MATH: &str = "# Math\n\n## Operations and ports\n\n- `sync add({ a, b }) -> { sum }`\n";
const PD_TOOL: &str = "# Tool\n\nCLI tool.\n\n<details><summary>Runtime interface</summary>\n\n```json\n{\"schema_version\":\"prompt-runtime.interface.v1\",\"status\":\"draft\",\"prose_sha256\":\"d730b3ff6b099aa07fa7b130a16f3c2601d45a42052a226bc1bec10712969817\",\"limits\":{\"max_steps\":1,\"max_model_calls\":1},\"entries\":[{\"operation\":\"main\",\"input_schema\":{\"type\":\"object\",\"properties\":{\"argv\":{\"type\":\"array\",\"items\":{\"type\":\"string\"}}},\"required\":[\"argv\"],\"additionalProperties\":false},\"result_schema\":{\"type\":\"object\",\"properties\":{\"stdout\":{\"type\":\"string\"},\"stderr\":{\"type\":\"string\"},\"exit_code\":{\"type\":\"integer\"}},\"required\":[\"stdout\",\"stderr\",\"exit_code\"],\"additionalProperties\":false}}],\"conventions\":[{\"path\":\"/entries/0/input_schema\",\"convention\":\"cli\"},{\"path\":\"/entries/0/result_schema\",\"convention\":\"cli\"}],\"resources\":[],\"calls\":[]}\n```\n</details>\n";
const PD_TRY_ID: &str = "44444444-4444-4444-8444-444444444444";

fn pd_story(t: &str) -> String {
    format!("# {t}\n\nAs a user, I want {t}, so that it works.\n\n## Acceptance criteria\n\n1. It works.\n")
}

fn pd_test_doc(entry: &str, story: &str, op: &str) -> Value {
    json!({
        "story_path": format!("user_stories/{story}.md"),
        "entry_path": entry,
        "steps": [{ "step_id": "s1", "operation": op, "input": {}, "checks": [["AC1", "result", "/x", "=", 0]] }]
    })
}

/// Try/product fake runtime: `features` is what `/v1/version` advertises.
fn pd_try_server(features: &'static [&'static str]) -> PdServer {
    pd_server(move |r: &PdReq| {
        if r.path == "/v1/capacity" {
            return (200, json!({"ok": true, "features": features}).to_string());
        }
        if r.path == "/v1/version" {
            return (200, json!({ "features": features }).to_string());
        }
        if r.method == "POST" && r.path == "/v1/lint" {
            let doc = pd_multipart_json(&r.body);
            let rid = doc["requestId"]
                .as_str()
                .unwrap_or("44444444-4444-4444-8444-444444444441")
                .to_string();
            return (
                200,
                mock_lint::passing_lint_job_from_body(&rid, r.body.as_bytes()).to_string(),
            );
        }
        if r.method == "POST" && r.path == "/v1/try" {
            let doc = pd_multipart_json(&r.body);
            let rid = doc["requestId"].as_str().unwrap_or(PD_TRY_ID).to_string();
            return (
                200,
                json!({
                    "id": rid,
                    "requestId": rid,
                    "command": "try",
                    "state": "passed",
                    "result": {
                        "id": rid,
                        "url": format!("{}/s/{PD_TRY_ID}/", r.origin),
                        "session": { "id": rid, "state": "running" }
                    }
                })
                .to_string(),
            );
        }
        if r.method == "GET" && r.path.starts_with("/v1/runs/") {
            let rid = r
                .path
                .trim_start_matches("/v1/runs/")
                .split('?')
                .next()
                .unwrap_or(PD_TRY_ID);
            return (
                200,
                json!({
                    "id": rid,
                    "requestId": rid,
                    "command": "try",
                    "state": "passed",
                    "result": {
                        "id": rid,
                        "url": format!("{}/s/{PD_TRY_ID}/", r.origin),
                        "session": { "id": rid, "state": "paused" }
                    }
                })
                .to_string(),
            );
        }
        if r.method == "POST" && r.path.ends_with("/reopen") {
            let rid = r
                .path
                .trim_start_matches("/v1/try/")
                .trim_end_matches("/reopen");
            return (
                200,
                json!({
                    "id": rid,
                    "requestId": rid,
                    "command": "try",
                    "state": "passed",
                    "result": {
                        "id": rid,
                        "url": format!("{}/s/{PD_TRY_ID}/", r.origin),
                        "session": { "id": rid, "state": "running" }
                    }
                })
                .to_string(),
            );
        }
        if r.method == "DELETE" && r.path.starts_with("/v1/try/") {
            return (404, json!({}).to_string());
        }
        (200, json!({"ok": true}).to_string())
    })
}

fn pd_try_tabs(srv: &PdServer) -> Vec<String> {
    srv.reqs()
        .iter()
        .filter(|r| r.method == "POST" && r.path == "/v1/try")
        .map(|r| {
            pd_multipart_json(&r.body)["tab"]
                .as_str()
                .unwrap_or("")
                .to_string()
        })
        .collect()
}

// test/direct-prompt-run.test.mjs: Python-style argv boundary, prefix options, trailing
// interactive flags, `.` with interpreter options, `--help`/`''` passthrough; plus
// fresh-implies-new-3755 / runtime-client-upgrade-3594 parse forms.
#[test]
fn pd_direct_run_argv_grid_keeps_program_args_and_pdd_options_apart() {
    let rt = |w: &str| match w {
        "todo" => Some(ResolvedDirectTarget {
            kind: "prompt".into(),
            operand: "prompts/todo.prompt.md".into(),
        }),
        "my-story" => Some(ResolvedDirectTarget {
            kind: "story".into(),
            operand: "my-story".into(),
        }),
        _ => None,
    };
    // (argv, operands, option keys). Empty operands with "help" key means focused direct help.
    let ok: &[(&[&str], &[&str], &[&str])] = &[
        (
            &["prompts/calc.prompt.md", "add", "--a", "1"],
            &["prompts/calc.prompt.md", "add", "--a", "1"],
            &[],
        ),
        (
            &["prompts/calc.prompt.md", "--help"],
            &["prompts/calc.prompt.md", "--help"],
            &[],
        ),
        (
            &["prompts/echo.prompt.md", ""],
            &["prompts/echo.prompt.md", ""],
            &[],
        ),
        (
            &["prompts/app.prompt.md", "--", "--page", "--fresh"],
            &["prompts/app.prompt.md", "--page", "--fresh"],
            &[],
        ),
        (
            &[
                "--data",
                "seed.json",
                "-q",
                "prompts/todo.prompt.md",
                "list",
            ],
            &["prompts/todo.prompt.md", "list"],
            &["--data", "-q"],
        ),
        (
            &["--fresh", "prompts/calc.prompt.md", "--help"],
            &["prompts/calc.prompt.md", "--help"],
            &["--fresh"],
        ),
        (
            &["prompts/app.prompt.md", "--page", "--new", "--fresh"],
            &["prompts/app.prompt.md"],
            &["--fresh", "--new", "--page"],
        ),
        (
            &["prompts/app.prompt.md", "--serve"],
            &["prompts/app.prompt.md"],
            &["--serve"],
        ),
        (
            &["prompts/fmt.prompt.md", "--tab", "4"],
            &["prompts/fmt.prompt.md", "--tab", "4"],
            &[],
        ),
        (
            &["prompts/app.prompt.md", "--page", "extra"],
            &["prompts/app.prompt.md", "--page", "extra"],
            &[],
        ),
        (
            &["--page", "prompts/app.prompt.md", "--page"],
            &["prompts/app.prompt.md", "--page"],
            &["--page"],
        ),
        (
            &["prompts/todo.prompt.md", "--parts", "a"],
            &["prompts/todo.prompt.md", "--parts", "a"],
            &[],
        ),
        (&["."], &[], &[]),
        (&["--fresh", "."], &[], &["--fresh"]),
        (&[".", "--serve", "8080"], &[], &["--serve"]),
        (
            &["--product", "--parts", "phone,server", "--journey", "J1"],
            &[],
            &["--journey", "--parts", "--product"],
        ),
        (&["--product", "--fresh"], &[], &["--fresh", "--product"]),
        (&["--stop", "todo"], &["todo"], &["--stop"]),
        (
            &["--fresh", "todo", "add", "Buy milk"],
            &["prompts/todo.prompt.md", "add", "Buy milk"],
            &["--fresh"],
        ),
        (
            &["my-story", "--serve", "8080"],
            &["my-story"],
            &["--serve"],
        ),
    ];
    for (argv, operands, keys) in ok {
        let a: Vec<String> = argv.iter().map(|s| s.to_string()).collect();
        let p = parse_argv(&a, rt).unwrap_or_else(|e| panic!("{argv:?}: {}", e.message));
        assert_eq!(p.local, "runtime-try", "{argv:?}");
        assert_eq!(p.operands, *operands, "{argv:?}");
        assert_eq!(
            p.options.keys().map(String::as_str).collect::<Vec<_>>(),
            *keys,
            "{argv:?}"
        );
    }
    for argv in [
        &[".", "--help"][..],
        &["help", "."],
        &["--product", "--help"],
        &["--stop", "todo", "--help"],
    ] {
        let a: Vec<String> = argv.iter().map(|s| s.to_string()).collect();
        let p = parse_argv(&a, rt).unwrap();
        assert_eq!(
            (p.local.as_str(), p.help_prefix),
            ("help", vec![".".to_string()]),
            "{argv:?}"
        );
    }
    for argv in [
        &["--foo.prompt.md"][..],
        &[".prompt.md"],
        &["app-map.json"],
        &["app-map.json", "--help"],
        &["app-map.json", "foo", "bar"],
        &["run", "app-map.json"],
        &[".", "extra"],
        &["--fresh=1"],
        &["--serve", "70000"],
        &["--tab", "phone"],
        &["--lf", "--fresh"],
        &["statis"],
    ] {
        let a: Vec<String> = argv.iter().map(|s| s.to_string()).collect();
        let err = parse_argv(&a, rt).expect_err(&format!("{argv:?} must be refused"));
        assert_eq!(err.exit_code, 2, "{argv:?}");
    }
    // Explicit subcommands win over direct targets; `pdd test --lf --fresh` is a valid check form.
    let a: Vec<String> = ["test", "--lf", "--fresh"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    assert_eq!(parse_argv(&a, rt).unwrap().local, "runtime-check");
}

// test/direct-prompt-run.test.mjs (E2E subprocess part): bare pdd prints root help, typos are
// unknown commands, Story slug/path/test path (also from a subfolder) reach the interpreter
// door, and session-control misuse is refused with exit 2 before any network call.
#[test]
fn pd_direct_run_binary_routes_refuse_misuse_without_network() {
    let doc = pd_test_doc("prompts/calc.prompt.md", "my-story", "add").to_string();
    let st = pd_story("my-story");
    let repo = pd_repo(&[
        ("prompts/todo.prompt.md", PD_TOOL),
        ("prompts/calc.prompt.md", PD_MATH),
        ("user_stories/my-story.md", &st),
        ("tests/my-story.json", &doc),
        ("sub/.keep", ""),
    ]);
    let (home, state, gh) = (
        tempdir().unwrap(),
        tempdir().unwrap(),
        pd_gh("alice", "gho_test_token"),
    );
    let srv = pd_server(|_r: &PdReq| (500, "{}".to_string()));
    let run = |cwd: &Path, args: &[&str]| {
        pd_run(cwd, args, home.path(), state.path(), gh.path(), &srv.origin)
    };

    let bare = run(repo.path(), &[]);
    let help = run(repo.path(), &["--help"]);
    assert_eq!((bare.code, help.code), (0, 0));
    assert_eq!(bare.out, help.out);

    let typo = run(repo.path(), &["statis"]);
    assert_eq!(typo.code, 2);
    assert!(
        typo.err.contains("Unknown command \"statis\""),
        "{}",
        typo.err
    );

    let sub = repo.path().join("sub");
    for (cwd, target) in [
        (repo.path(), "my-story"),
        (repo.path(), "user_stories/my-story.md"),
        (sub.as_path(), "tests/my-story.json"),
    ] {
        let o = run(cwd, &[target, "--stop"]);
        assert_eq!(o.code, 2, "{target}: {}", o.err);
        assert!(o.err.contains("No open Try"), "{target}: {}", o.err);
    }
    let story_help = run(&sub, &["user_stories/my-story.md", "--help"]);
    assert_eq!(story_help.code, 0);
    assert!(
        story_help.out.contains("<PROMPT.md|STORY|.>"),
        "{}",
        story_help.out
    );

    for (args, words) in [
        (&["--stop", "prompts/todo.prompt.md"][..], "No open Try"),
        (&["--save-last", "prompts/todo.prompt.md"], "--save-last"),
        (&["--product", "prompts/todo.prompt.md"], "--product"),
        (&["app-map.json", "--cli"], "app-map.json"),
        (&["--product", "--fresh", "--stop"], "--stop"),
        (&["--product", "--fresh", "--save-last"], "--save-last"),
    ] {
        let o = run(repo.path(), args);
        assert_eq!(o.code, 2, "{args:?}: {}", o.err);
        assert!(o.err.contains(words), "{args:?}: {}", o.err);
        assert_eq!(o.out, "", "{args:?}");
    }
    assert!(srv.reqs().is_empty(), "refusals must not reach the runtime");
}

// test/hybrid-ui-simulate-and-lint.test.mjs (3596): plain-prose render/handle_event UI opens on
// the screen tab; reopen keeps the session; explicit --tab wins; non-UI Stories, mixed CLI+UI
// whole-project runs and a Git-visible app-map.json are not hijacked to the screen tab.
#[test]
fn pd_auto_screen_tab_for_plain_prose_ui_without_hijacking_other_sessions() {
    let docs = [
        (
            "tests/counter.json",
            pd_test_doc("prompts/counter.prompt.md", "counter", "render"),
        ),
        (
            "tests/math.json",
            pd_test_doc("prompts/math.prompt.md", "math", "add"),
        ),
        ("tests/tool.json", {
            let mut d = pd_test_doc("prompts/tool.prompt.md", "tool", "main");
            d["steps"][0]["input"] = json!({"argv": []});
            d["steps"][0]["checks"] = json!([["AC1", "result", "/stdout", "=", "ok"]]);
            d
        }),
    ];
    let texts: Vec<(String, String)> = docs
        .iter()
        .map(|(p, d)| (p.to_string(), d.to_string()))
        .collect();
    let stories: Vec<(String, String)> = ["counter", "math", "tool"]
        .iter()
        .map(|s| (format!("user_stories/{s}.md"), pd_story(s)))
        .collect();
    let mut files: Vec<(&str, &str)> = vec![
        ("prompts/counter.prompt.md", PD_UI),
        ("prompts/math.prompt.md", PD_MATH),
        ("prompts/tool.prompt.md", PD_TOOL),
    ];
    files.extend(texts.iter().map(|(p, c)| (p.as_str(), c.as_str())));
    files.extend(stories.iter().map(|(p, c)| (p.as_str(), c.as_str())));
    let repo = pd_repo(&files);
    let (home, state, gh) = (
        tempdir().unwrap(),
        tempdir().unwrap(),
        pd_gh("alice", "gho_test_token"),
    );
    let srv = pd_try_server(&[]);
    let run = |args: &[&str]| {
        let mut all = args.to_vec();
        all.extend(["--no-open", "--no-wait"]);
        let o = pd_run(
            repo.path(),
            &all,
            home.path(),
            state.path(),
            gh.path(),
            &srv.origin,
        );
        assert_eq!(o.code, 0, "{args:?}: out={} err={}", o.out, o.err);
    };

    run(&["counter"]);
    assert_eq!(pd_try_tabs(&srv), ["screen"]);
    run(&["counter"]);
    assert_eq!(pd_try_tabs(&srv).len(), 1, "reopen must not upload again");
    assert_eq!(
        srv.reqs()
            .iter()
            .filter(|r| r.method == "POST" && r.path.ends_with("/reopen"))
            .count(),
        1
    );
    run(&["counter", "--new", "--tab", "call"]);
    run(&["math"]);
    assert_eq!(pd_try_tabs(&srv)[1..], ["call", "call"]);
    run(&[".", "--new"]);
    assert_ne!(
        pd_try_tabs(&srv)[3],
        "screen",
        "mixed CLI+UI project is not hijacked"
    );

    fs::write(
        repo.path().join("app-map.json"),
        json!({"schema_version": "prompt-runtime.app-map.v1", "name": "O", "initial_screen": "main",
            "screens": [{"id": "main", "title": "C", "source": "operation", "prompt_path": "prompts/counter.prompt.md", "operation": "render"}]})
        .to_string(),
    )
    .unwrap();
    pd_git(repo.path(), &["add", "app-map.json"]);
    run(&["counter", "--new"]);
    let last_try = srv
        .reqs()
        .iter()
        .filter(|r| r.method == "POST" && r.path == "/v1/try")
        .map(|r| pd_multipart_json(&r.body))
        .next_back()
        .unwrap();
    assert_eq!(
        last_try["app_map"].as_str(),
        Some("app-map.json"),
        "a Git-visible app-map.json decides the screen: {last_try}"
    );
}

// test/product-simulator.test.mjs, test/fresh-implies-new-3755.test.mjs and
// test/runtime-client-upgrade-3594.test.mjs (#3594 R2/R3): `pdd --product` needs the
// product-parts-v1 capability before any upload, reopens the same product session without a
// new upload, and `--product --fresh` implies `--new` (stop, then a fresh upload).
#[test]
fn pd_product_capability_reopen_and_fresh_implies_new() {
    let doc = pd_test_doc("prompts/counter.prompt.md", "counter", "render").to_string();
    let st = pd_story("counter");
    let map = json!({
        "schema_version": "prompt-runtime.app-map.v1",
        "name": "C",
        "initial_screen": "main",
        "initial_route": null,
        "initial_state": {},
        "state_schema": {},
        "synthetic": false,
        "screens": [{
            "id": "main",
            "prompt_path": "prompts/counter.prompt.md",
            "operation": "render",
            "source": "operation",
            "format": "html",
            "input": {},
            "result_pointer": "/html"
        }],
        "router": null,
        "routes": [],
        "handlers": [],
        "stylesheets": []
    })
    .to_string();
    let repo = pd_repo(&[
        ("prompts/counter.prompt.md", PD_UI),
        ("user_stories/counter.md", &st),
        ("tests/counter.json", &doc),
        ("app/maps/counter.json", &map),
        (
            "product/map.md",
            "# Product map\n\n## Parts\n- `counter` — Counter UI\n",
        ),
    ]);
    let (home, state, gh) = (
        tempdir().unwrap(),
        tempdir().unwrap(),
        pd_gh("alice", "gho_test_token"),
    );
    let args = ["--product", "--no-open", "--no-wait"];

    let old = pd_try_server(&[]);
    let o = pd_run(
        repo.path(),
        &args,
        home.path(),
        state.path(),
        gh.path(),
        &old.origin,
    );
    assert_eq!(o.code, 5, "{}", o.err);
    assert!(o.err.contains("product-parts-v1"), "{}", o.err);
    assert_eq!(
        old.count("POST", "/v1/try"),
        0,
        "nothing is uploaded without the capability"
    );

    let srv = pd_try_server(&["product-parts-v1"]);
    let run = |extra: &[&str]| {
        let mut all = args.to_vec();
        all.extend_from_slice(extra);
        let o = pd_run(
            repo.path(),
            &all,
            home.path(),
            state.path(),
            gh.path(),
            &srv.origin,
        );
        assert_eq!(o.code, 0, "{extra:?}: {}", o.err);
    };
    run(&[]);
    assert_eq!(srv.count("POST", "/v1/try"), 1);
    run(&[]);
    assert_eq!(
        srv.count("POST", "/v1/try"),
        1,
        "a second --product reopens, no new upload"
    );
    assert_eq!(
        srv.reqs()
            .iter()
            .filter(|r| r.method == "POST" && r.path.ends_with("/reopen"))
            .count(),
        1
    );
    run(&["--fresh"]);
    assert_eq!(
        srv.reqs()
            .iter()
            .filter(|r| r.method == "DELETE" && r.path.starts_with("/v1/try/"))
            .count(),
        1,
        "--fresh stops the open product Try"
    );
    let uploads: Vec<Value> = srv
        .reqs()
        .iter()
        .filter(|r| r.method == "POST" && r.path == "/v1/try")
        .map(|r| pd_multipart_json(&r.body))
        .collect();
    assert_eq!(uploads.len(), 2);
    assert_eq!(uploads[1]["fresh"], true);
}

fn pd_calc_repo(second_story: bool) -> tempfile::TempDir {
    let t1 = json!({"schema_version": "prompt-runtime.program-scenario.v1", "story_path": "user_stories/calc.md",
        "criteria": [{"id": "AC1", "text": "Adding 2 and 3 prints 5."}],
        "initial_world": {},
        "steps": [
        {"step_id": "s1", "entry_path": "prompts/calc.prompt.md", "operation": "main", "input": {"argv": ["2", "3"]},
         "checks": [{"criterion_id": "AC1", "target": "result", "path": "/stdout", "op": "equals", "value": "5\n"}]},
        {"step_id": "s2", "entry_path": "prompts/calc.prompt.md", "operation": "main", "input": {"argv": ["1", "1"]},
         "checks": [{"criterion_id": "AC1", "target": "result", "path": "/stdout", "op": "equals", "value": "2\n"}]}]})
    .to_string();
    let t2 = t1.replace("user_stories/calc.md", "user_stories/calc2.md");
    let mut files: Vec<(&str, &str)> = vec![
        ("prompts/calc.prompt.md", "# Calculator\n\n## Rules\n- Always add the two numbers exactly.\n- Reject negative inputs with an error.\n"),
        ("user_stories/calc.md", "# Calculator\n\n## Acceptance criteria\n\n1. Adding 2 and 3 prints 5.\n"),
        ("tests/calc.json", &t1),
    ];
    if second_story {
        files.push((
            "user_stories/calc2.md",
            "# Calculator two\n\n## Acceptance criteria\n\n1. Adding 2 and 3 prints 5.\n",
        ));
        files.push(("tests/calc2.json", &t2));
    }
    pd_repo(&files)
}

/// Check fake runtime. `legacy`: the old fail-only server cites clauses only on the failed step.
/// `fail_calc2`: while set, the calc2 Story fails.
fn pd_check_server(legacy: bool, fail_calc2: Arc<AtomicBool>) -> PdServer {
    pd_server(move |r: &PdReq| {
        if r.path == "/v1/capacity" {
            return (
                200,
                json!({"ok": true, "features": ["clause-citations-v1"]}).to_string(),
            );
        }
        let doc = pd_multipart_json(&r.body);
        let rid = doc["requestId"]
            .as_str()
            .unwrap_or("12345678-1234-4123-8123-123456789abc")
            .to_string();
        if r.path == "/v1/lint" {
            return (
                200,
                mock_lint::passing_lint_job_from_body(&rid, r.body.as_bytes()).to_string(),
            );
        }
        if r.path != "/v1/check" {
            return (404, "{}".to_string());
        }
        let first_clause = doc["clause_table"][0]["id"].clone();
        let failed = legacy
            || (fail_calc2.load(Ordering::SeqCst)
                && doc["scenario"]
                    .as_str()
                    .is_some_and(|s| s.contains("calc2")));
        let pass = json!({"step_id": "s1", "criterion_id": "AC1", "passed": true, "target": "result", "path": "/stdout", "op": "equals", "expected": "5\n", "actual": "5\n"});
        let second = json!({"step_id": "s2", "criterion_id": "AC1", "passed": !failed, "target": "result", "path": "/stdout", "op": "equals", "expected": "2\n", "actual": if failed { "3\n" } else { "2\n" }});
        let steps = if legacy {
            json!([{"step_id": "s1", "checks": [pass]}, {"step_id": "s2", "clauses": [first_clause], "checks": [second]}])
        } else {
            json!([{"step_id": "s1", "clauses": [first_clause], "checks": [pass]}, {"step_id": "s2", "clauses": [], "checks": [second]}])
        };
        (200, json!({"id": rid, "requestId": rid, "command": "check", "state": if failed { "failed" } else { "passed" },
            "result": {"passed": !failed, "checks": [pass, second], "report": {"samples": [{"sample": 1, "steps": steps}]}},
            "usage": {"calls": 1, "accounting_complete": true}}).to_string())
    })
}

// test/uncited-clauses-3738.test.mjs (Blocking #1): `--read`/`--retry` of a saved batch never
// prints it for another repository (exit 2) or another GitHub user (exit 5), and a bad option
// mix exits 2; none of these print to stdout or send a paid request.
#[test]
fn pd_read_and_retry_never_leak_other_repo_or_user_batches() {
    let (repo, other) = (pd_calc_repo(false), pd_calc_repo(false));
    let (home, state) = (tempdir().unwrap(), tempdir().unwrap());
    let (alice, bob) = (
        pd_gh("alice", "gho_alice_test_1"),
        pd_gh("bob", "gho_bob_test_2"),
    );
    let srv = pd_check_server(false, Arc::new(AtomicBool::new(false)));
    let run = |cwd: &Path, gh: &Path, args: &[&str]| {
        pd_run(cwd, args, home.path(), state.path(), gh, &srv.origin)
    };

    let made = run(repo.path(), alice.path(), &["test", "--json"]);
    assert_eq!(made.code, 0, "{}", made.err);
    let made: Value = serde_json::from_str(&made.out).unwrap();
    let batch = made["batch"].as_str().unwrap().to_string();
    let posts = srv.reqs().len();

    for (cwd, gh, args, code, words) in [
        (
            other.path(),
            alice.path(),
            vec!["test", "--read", &batch, "--details"],
            2,
            "different repository",
        ),
        (
            other.path(),
            alice.path(),
            vec!["test", "--retry", &batch, "--details"],
            2,
            "different repository",
        ),
        (
            repo.path(),
            bob.path(),
            vec!["test", "--read", &batch, "--details"],
            5,
            "belong to alice",
        ),
        (
            repo.path(),
            bob.path(),
            vec!["test", "--read", "--details"],
            5,
            "belong to alice",
        ),
        (
            repo.path(),
            bob.path(),
            vec!["test", "--retry", &batch, "--details"],
            5,
            "belong to alice",
        ),
        (
            repo.path(),
            alice.path(),
            vec!["test", "--read", &batch, "--lf"],
            2,
            "does not work together",
        ),
    ] {
        let o = run(cwd, gh, &args);
        assert_eq!(o.code, code, "{args:?}: {}", o.err);
        assert!(o.err.contains(words), "{args:?}: {}", o.err);
        assert_eq!(o.out, "", "{args:?} leaked stdout");
    }
    let own = run(
        repo.path(),
        alice.path(),
        &["test", "--read", &batch, "--details"],
    );
    assert_eq!(own.code, 0, "{}", own.err);
    assert!(own.out.contains("Prompt tests"), "{}", own.out);
    assert_eq!(
        srv.reqs().len(),
        posts,
        "reads and refusals send no request"
    );
}

// test/uncited-clauses-3738.test.mjs (Blocking #2): a legacy server that cites clauses only on
// failed steps keeps the failed-check citation but never gets an uncited-clause summary.
#[test]
fn pd_fail_only_citations_keep_check_citation_without_uncited_summary() {
    let repo = pd_calc_repo(false);
    let (home, state, gh) = (
        tempdir().unwrap(),
        tempdir().unwrap(),
        pd_gh("alice", "gho_alice_test_1"),
    );
    let srv = pd_check_server(true, Arc::new(AtomicBool::new(false)));
    let run = |args: &[&str]| {
        pd_run(
            repo.path(),
            args,
            home.path(),
            state.path(),
            gh.path(),
            &srv.origin,
        )
    };

    let j = run(&["test", "--fresh", "--json"]);
    assert_eq!(j.code, 1, "{}", j.err);
    let v: Value = serde_json::from_str(&j.out).unwrap();
    assert_eq!(v["rows"][0]["failed_checks"][0]["clauses"][0]["line"], 4);
    assert!(
        v.get("uncited_clauses").is_none() && v.get("clause_citations").is_none(),
        "{v}"
    );

    for args in [
        &["test", "--fresh", "--details"][..],
        &["test", "--read", "--details"],
    ] {
        let o = run(args);
        assert_eq!(o.code, 1, "{args:?}: {}", o.err);
        assert!(
            o.out
                .contains("Prompt (cited by the interpreter): prompts/calc.prompt.md:4"),
            "{}",
            o.out
        );
        assert!(!o.out.contains("prompt clauses"), "{args:?}: {}", o.out);
    }
}

// `pdd test --lf --fresh` exits 2 before any check: the runtime client's `--fresh` clears the
// cache that `--lf` reads. `--lf` alone reruns only the last failed Story, and `--fresh` alone
// sends `fresh: true`.
#[test]
fn pd_lf_reruns_only_the_last_failed_story_and_refuses_fresh() {
    let repo = pd_calc_repo(true);
    let second = repo.path().join("tests/calc2.json");
    let contents = fs::read_to_string(&second).unwrap();
    fs::write(
        second,
        contents.replace("prompts/calc.prompt.md", "prompts/calc2.prompt.md"),
    )
    .unwrap();
    fs::copy(
        repo.path().join("prompts/calc.prompt.md"),
        repo.path().join("prompts/calc2.prompt.md"),
    )
    .unwrap();
    let (home, state, gh) = (
        tempdir().unwrap(),
        tempdir().unwrap(),
        pd_gh("alice", "gho_alice_test_1"),
    );
    let fail = Arc::new(AtomicBool::new(true));
    let srv = pd_check_server(false, fail.clone());
    let checks = || -> Vec<Value> {
        srv.reqs()
            .iter()
            .filter(|r| r.path == "/v1/check")
            .map(|r| pd_multipart_json(&r.body))
            .collect()
    };
    let first = pd_run(
        repo.path(),
        &["test", "--json"],
        home.path(),
        state.path(),
        gh.path(),
        &srv.origin,
    );
    assert_eq!(first.code, 1, "{}", first.err);
    assert_eq!(checks().len(), 2);
    fail.store(false, Ordering::SeqCst);
    let lf_fresh = pd_run(
        repo.path(),
        &["test", "--lf", "--fresh", "--json"],
        home.path(),
        state.path(),
        gh.path(),
        &srv.origin,
    );
    assert_eq!(lf_fresh.code, 2, "{}", lf_fresh.err);
    assert!(lf_fresh.err.contains("--cache-clear"), "{}", lf_fresh.err);
    assert_eq!(checks().len(), 2, "a refused --lf --fresh sends no check");
    let lf = pd_run(
        repo.path(),
        &["test", "--lf", "--json"],
        home.path(),
        state.path(),
        gh.path(),
        &srv.origin,
    );
    assert_eq!(lf.code, 0, "{}", lf.err);
    assert!(!repo.path().join(".pdd/records").exists());
    assert!(!repo
        .path()
        .join(".pdd/cache/verification-records.lock")
        .exists());
    let sent = checks();
    assert_eq!(sent.len(), 3, "only the failed Story runs again");
    assert_eq!(
        sent[0]["arch_graph"]["schema_version"], "pdd.arch-graph.v1",
        "hosted check attaches the repo-wide arch_graph on the wire"
    );
    assert!(
        sent[2]["scenario"]
            .as_str()
            .is_some_and(|s| s.contains("calc2")),
        "expected calc2 rerun, got {}",
        sent[2]["scenario"]
    );
    assert!(
        sent[2].get("fresh").is_none(),
        "plain --lf does not ask for fresh checks"
    );
    // Standalone `--fresh` clears the cache (like `--cache-clear`) and sends `fresh: true`.
    let fresh_run = pd_run(
        repo.path(),
        &["test", "calc2", "--fresh", "--json"],
        home.path(),
        state.path(),
        gh.path(),
        &srv.origin,
    );
    assert_eq!(fresh_run.code, 0, "{}", fresh_run.err);
    let sent_after = checks();
    assert_eq!(sent_after.len(), 4);
    assert_eq!(sent_after[3]["fresh"], true);
}

// test/interpreter-version.test.mjs: `pdd -VV` reads the token once and sends one
// authenticated GET; a hanging credential process is killed near 2 s; redirects are not
// followed; help, plain versions, bad syntax and a non-loopback http origin never read a token
// or send a request.
#[test]
fn pd_detailed_version_token_deadline_redirects_and_quiet_help() {
    let d = tempdir().unwrap();
    let log = d.path().join("gh.log");
    let gh = d.path().join("gh");
    fs::write(
        &gh,
        format!("#!/bin/sh\necho \"$@\" >> '{}'\nif [ \"$PD_GH_MODE\" = hang ]; then exec sleep 30; fi\nif [ \"$1\" = auth ]; then echo gho_version_test; exit 0; fi\nexit 1\n", log.display()),
    )
    .unwrap();
    fs::set_permissions(&gh, fs::Permissions::from_mode(0o755)).unwrap();
    let meta = json!({"engine_sha": "0123456789ABCDEF0123456789ABCDEF01234567",
        "formats": {"interface": ["prompt-runtime.interface.v4"], "test": [], "app_map": []}})
    .to_string();
    let srv = pd_server(move |_r: &PdReq| (200, meta.clone()));
    let dest = srv.origin.clone();
    let redirect = pd_server(move |_r: &PdReq| (302, format!("LOCATION {dest}")));
    let run = |args: &[&str], origin: &str, mode: &str| {
        let _ = fs::remove_file(&log);
        let start = Instant::now();
        let o = Command::new(env!("CARGO_BIN_EXE_pdd"))
            .args(args)
            .current_dir(d.path())
            .env("HOME", d.path())
            .env("PATH", format!("{}:/usr/bin:/bin", d.path().display()))
            .env("PDD_RUNTIME_URL", origin)
            .env("PD_GH_MODE", mode)
            .envs(mock_lint::HOSTED_TEST_ENV)
            .env_remove("GH_TOKEN")
            .env_remove("GITHUB_TOKEN")
            .stdin(Stdio::null())
            .output()
            .unwrap();
        (
            o.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&o.stdout).into_owned(),
            fs::read_to_string(&log).unwrap_or_default(),
            start.elapsed(),
        )
    };

    let (code, out, gh_calls, _) = run(&["-VV"], &srv.origin, "ok");
    assert_eq!(code, 0);
    assert!(out.contains("PDD interpreter: 01234567\n"), "{out}");
    assert_eq!(gh_calls, "auth token\n");
    let reqs = srv.reqs();
    assert_eq!(reqs.len(), 1);
    assert_eq!(
        (reqs[0].method.as_str(), reqs[0].path.as_str()),
        ("GET", "/v1/version")
    );
    assert_eq!(reqs[0].bearer.as_deref(), Some("gho_version_test"));

    let (code, out, _, took) = run(&["-VV"], &srv.origin, "hang");
    assert_eq!(code, 0);
    assert!(out.contains("PDD interpreter: unknown"), "{out}");
    assert!(
        took >= Duration::from_millis(1800) && took < Duration::from_secs(8),
        "{took:?}"
    );
    assert_eq!(srv.reqs().len(), 1, "no request without a token");

    let (code, out, _, _) = run(&["-VV"], &redirect.origin, "ok");
    assert_eq!(code, 0);
    assert!(out.contains("PDD interpreter: unknown"), "{out}");
    assert_eq!(redirect.reqs().len(), 1);
    assert_eq!(
        srv.reqs().len(),
        1,
        "the redirect target is never contacted"
    );

    for (args, want) in [
        (&["--version"][..], 0),
        (&["-V"], 0),
        (&["-VV", "--help"], 0),
        (&["help", "-VV"], 0),
        (&["--help"], 0),
        (&["-VV", "extra"], 2),
        (&["-VVV"], 2),
        (&["--version", "-VV"], 2),
    ] {
        let (code, out, gh_calls, _) = run(args, &srv.origin, "ok");
        assert_eq!(code, want, "{args:?}");
        assert_eq!(gh_calls, "", "{args:?} must not read the token");
        if want == 2 {
            assert_eq!(out, "", "{args:?}");
        }
    }
    let (code, out, gh_calls, _) = run(&["-VV"], "http://outside.invalid", "ok");
    assert_eq!((code, gh_calls.as_str()), (0, ""));
    assert!(out.contains("PDD interpreter: unknown"), "{out}");
    assert_eq!(srv.reqs().len(), 1);
}

#[cfg(unix)]
#[test]
fn target_code_affected_scoping_and_inline_prompt_only_steps_work_end_to_end() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    init_git(root);

    let billing_bin = root.join("src/billing.sh");
    write_file(
        root,
        "src/billing.sh",
        "#!/bin/sh\n# Prompt: prompts/billing.prompt.md\nprintf 'billing-ok'\n",
    );
    fs::set_permissions(&billing_bin, fs::Permissions::from_mode(0o755)).unwrap();

    // Unimplemented orders binary intentionally exits 1 if invoked during billing-only PR.
    let orders_bin = root.join("src/orders.sh");
    write_file(
        root,
        "src/orders.sh",
        "#!/bin/sh\n# Prompt: prompts/orders.prompt.md\nprintf 'orders-ok'\n",
    );
    fs::set_permissions(&orders_bin, fs::Permissions::from_mode(0o755)).unwrap();

    write_file(
        root,
        "pdd.json",
        &serde_json::to_string_pretty(&json!({
            "code": {
                "commands": {
                    "prompts/billing.prompt.md": billing_bin.to_string_lossy(),
                    "prompts/orders.prompt.md": orders_bin.to_string_lossy()
                }
            }
        }))
        .unwrap(),
    );
    write_file(
        root,
        "prompts/billing.prompt.md",
        "# Billing\n\nPrints billing-ok.\n",
    );
    write_file(
        root,
        "prompts/orders.prompt.md",
        "# Orders\n\nPrints orders-ok.\n",
    );
    write_file(
        root,
        "user_stories/billing.md",
        "# Billing\n\n## Acceptance criteria\n\n1. **bill-ok** Prints billing-ok.\n",
    );
    write_file(
        root,
        "user_stories/orders.md",
        "# Orders\n\n## Acceptance criteria\n\n1. **create-order** Prints orders-ok.\n2. **apply-coupon** Applies coupon in Prompt Space.\n",
    );
    write_file(
        root,
        "tests/billing.json",
        &serde_json::to_string_pretty(&json!({
            "entry_path": "prompts/billing.prompt.md",
            "steps": [{
                "id": "b1",
                "op": "main",
                "input": { "argv": [] },
                "checks": { "bill-ok": [["result", "/stdout", "=", "billing-ok"]] }
            }]
        }))
        .unwrap(),
    );
    write_file(
        root,
        "tests/orders.json",
        &serde_json::to_string_pretty(&json!({
            "entry_path": "prompts/orders.prompt.md",
            "steps": [
                {
                    "id": "o1",
                    "op": "main",
                    "input": { "argv": [] },
                    "checks": { "create-order": [["result", "/stdout", "=", "orders-ok"]] }
                },
                {
                    "id": "o2-coupon",
                    "op": "main",
                    "target": "prompt",
                    "input": { "argv": ["--coupon", "SAVE10"] },
                    "checks": { "apply-coupon": [["result", "/stdout", "=", "discount-10"]] }
                }
            ]
        }))
        .unwrap(),
    );
    git(root, &["checkout", "-b", "main"]);
    commit_all(root);

    let run_pdd = |args: &[&str]| -> (i32, Value, String) {
        let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
            .args(args)
            .current_dir(root)
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        let doc: Value = serde_json::from_str(&stdout)
            .unwrap_or_else(|e| panic!("bad JSON ({e}): stdout={stdout:?} stderr={stderr:?}"));
        (out.status.code().unwrap_or(-1), doc, stderr)
    };

    // 1. Empty diff (--base main when clean at main) MUST fail closed to code-full (NEVER prompt-only).
    let (code, doc, _) = run_pdd(&[
        "test",
        "--target",
        "code",
        "--affected",
        "--base",
        "main",
        "--json",
    ]);
    assert_eq!(code, 0, "{doc}");
    assert_eq!(doc["affected_mode"], "code-full");
    assert_eq!(doc["fallback_reason"], "shared-config-or-unowned-code");
    assert_eq!(doc["skipped_prompt_only"], 1);
    // Orders has a skipped_prompt_only step so it must NOT get a code verification record;
    // billing has zero skipped steps so it DOES get a code verification record.
    let records_dir = root.join(".pdd/records");
    assert!(
        records_dir.join("prompts/billing.json").is_file(),
        "billing should get code verification record"
    );
    assert!(
        !records_dir.join("prompts/orders.json").exists(),
        "orders with target:prompt step must NOT get code verification record"
    );
    let _ = fs::remove_dir_all(&records_dir);

    // 2. Prompt-only diff skips code execution cleanly with exit 0.
    write_file(
        root,
        "prompts/orders.prompt.md",
        "# Orders\n\nPrints orders-ok (updated).\n",
    );
    let (code, doc, _) = run_pdd(&[
        "test",
        "--target",
        "code",
        "--affected",
        "--base",
        "main",
        "--json",
    ]);
    assert_eq!(code, 0, "{doc}");
    assert_eq!(doc["affected_mode"], "prompt-only");
    assert_eq!(doc["run_prompt_space"], true);
    assert_eq!(doc["run_code_space"], false);
    assert_eq!(doc["selected_code_scenarios"], json!([]));
    assert_eq!(doc["stories"], json!([]));
    assert!(
        !records_dir.exists(),
        "prompt-only must not write code records"
    );

    // 3. Code diff on src/billing.sh (+ prompt-only edit on orders) runs ONLY billing,
    // leaving orders untouched even if orders' code is failing.
    write_file(
        root,
        "src/billing.sh",
        "#!/bin/sh\n# Prompt: prompts/billing.prompt.md\n# changed\nprintf 'billing-ok'\n",
    );
    let (code, doc, _) = run_pdd(&[
        "test",
        "--target",
        "code",
        "--affected",
        "--base",
        "main",
        "--json",
    ]);
    assert_eq!(code, 0, "{doc}");
    assert_eq!(doc["affected_mode"], "code-affected");
    assert_eq!(doc["run_code_space"], true);
    assert_eq!(
        doc["selected_code_scenarios"],
        json!(["tests/billing.json"])
    );
    assert_eq!(doc["stories"].as_array().unwrap().len(), 1);
    assert_eq!(doc["stories"][0]["story"], "user_stories/billing.md");

    // 3b. Subdirectory invocation of `--target code --affected` in `code-affected` mode resolves
    // repo-root-relative selected scenarios cleanly and exits 0 (regression for P1 subdir bug).
    let sub_out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args([
            "test",
            "--target",
            "code",
            "--affected",
            "--base",
            "main",
            "--json",
        ])
        .current_dir(root.join("src"))
        .output()
        .unwrap();
    let sub_stdout = String::from_utf8_lossy(&sub_out.stdout).into_owned();
    let sub_stderr = String::from_utf8_lossy(&sub_out.stderr).into_owned();
    let sub_doc: Value = serde_json::from_str(&sub_stdout)
        .unwrap_or_else(|e| panic!("bad JSON ({e}): stdout={sub_stdout:?} stderr={sub_stderr:?}"));
    assert_eq!(
        sub_out.status.code(),
        Some(0),
        "{sub_doc} stderr={sub_stderr}"
    );
    assert_eq!(sub_doc["affected_mode"], "code-affected");
    assert_eq!(
        sub_doc["selected_code_scenarios"],
        json!(["tests/billing.json"])
    );
    assert_eq!(sub_doc["stories"].as_array().unwrap().len(), 1);
    assert_eq!(sub_doc["stories"][0]["story"], "user_stories/billing.md");

    // 4. Unowned code file falls back to code-full.
    write_file(root, "src/legacy.sh", "#!/bin/sh\necho legacy\n");
    let (code, doc, _) = run_pdd(&[
        "test",
        "--target",
        "code",
        "--affected",
        "--base",
        "main",
        "--json",
    ]);
    assert_eq!(code, 0, "{doc}");
    assert_eq!(doc["affected_mode"], "code-full");
    assert_eq!(doc["fallback_reason"], "shared-config-or-unowned-code");
    let _ = fs::remove_file(root.join("src/legacy.sh"));

    // 5. All-prompt-only scenario: single-Story exits 5, while multi-Story (`billing` passes +
    // `orders` all-`"target": "prompt"`) exits 0 under both plain `--target code` and `code-full`
    // while withholding code verification credit for `orders`.
    write_file(
        root,
        "tests/orders.json",
        &serde_json::to_string_pretty(&json!({
            "entry_path": "prompts/orders.prompt.md",
            "steps": [
                {
                    "id": "o1-only-prompt",
                    "op": "main",
                    "target": "prompt",
                    "input": { "argv": [] },
                    "checks": {
                        "create-order": [["result", "/stdout", "=", "orders-ok"]],
                        "apply-coupon": [["result", "/stdout", "=", "orders-ok"]]
                    }
                }
            ]
        }))
        .unwrap(),
    );
    let (code, doc, _) = run_pdd(&["test", "--target", "code", "orders", "--json"]);
    assert_eq!(code, 5, "{doc}");
    assert_eq!(doc["skipped_prompt_only"], 1);
    assert_eq!(doc["stories"][0]["status"], "skipped_prompt_only");

    let _ = fs::remove_dir_all(&records_dir);
    let (code, doc, _) = run_pdd(&["test", "--target", "code", "--json"]);
    assert_eq!(code, 0, "{doc}");
    assert_eq!(doc["skipped_prompt_only"], 1);
    let stories = doc["stories"].as_array().unwrap();
    assert_eq!(stories.len(), 2, "{doc}");
    assert_eq!(stories[0]["story"], "user_stories/billing.md");
    assert_eq!(stories[0]["status"], "passed");
    assert_eq!(stories[1]["story"], "user_stories/orders.md");
    assert_eq!(stories[1]["status"], "skipped_prompt_only");
    assert!(
        records_dir.join("prompts/billing.json").is_file(),
        "billing should get code verification record in multi-Story run"
    );
    assert!(
        !records_dir.join("prompts/orders.json").exists(),
        "all-prompt-only orders must NOT get code verification record"
    );

    let _ = fs::remove_dir_all(&records_dir);
    write_file(root, "src/legacy.sh", "#!/bin/sh\necho legacy\n");
    let (code, doc, _) = run_pdd(&[
        "test",
        "--target",
        "code",
        "--affected",
        "--base",
        "main",
        "--json",
    ]);
    assert_eq!(code, 0, "{doc}");
    assert_eq!(doc["affected_mode"], "code-full");
    assert_eq!(doc["fallback_reason"], "shared-config-or-unowned-code");
    assert!(records_dir.join("prompts/billing.json").is_file());
    assert!(!records_dir.join("prompts/orders.json").exists());
    let _ = fs::remove_file(root.join("src/legacy.sh"));
}

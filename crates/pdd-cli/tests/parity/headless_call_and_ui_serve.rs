use pdd_runtime::{
    classify_plain_ui_serve, plan_headless_call, HeadlessCallPlanRequest, PlainUiServeInput,
    PlainUiServeMode,
};
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpStream;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Duration;
use tempfile::tempdir;

fn pdd_bin() -> &'static str {
    env!("CARGO_BIN_EXE_pdd")
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn init_git_repo(dir: &Path) {
    let status = Command::new("git")
        .args(["init", "-q"])
        .current_dir(dir)
        .status()
        .expect("git init");
    assert!(status.success());
}

fn write_mock_runtime_client(dir: &Path, body: &str) {
    fs::create_dir_all(dir.join("src/runtime")).unwrap();
    fs::write(
        dir.join("package.json"),
        r#"{"name":"@promptdriven/runtime-client","version":"2.4.1","type":"module"}"#,
    )
    .unwrap();
    fs::write(
        dir.join("src/index.mjs"),
        "export * from './runtime/index.mjs';\n",
    )
    .unwrap();
    fs::write(dir.join("src/runtime/index.mjs"), body).unwrap();
}

#[test]
fn story_contract_headless_call_plan_and_plain_ui_serve_classifier() {
    let default_plan = plan_headless_call(&HeadlessCallPlanRequest {
        target: "place-order",
        operation: "place_order",
        json: true,
        ..HeadlessCallPlanRequest::default()
    });
    assert!(default_plan.ok);
    assert_eq!(default_plan.input_source.as_deref(), Some("default"));
    assert_eq!(default_plan.json, Some(true));
    assert_eq!(default_plan.exit_code, 0);

    let file_plan = plan_headless_call(&HeadlessCallPlanRequest {
        target: "place-order",
        operation: "place_order",
        input_file: Some("payload.json"),
        prompt: Some("./prompts/orders.prompt.md"),
        fresh: true,
        new_session: true,
        quiet: true,
        ..HeadlessCallPlanRequest::default()
    });
    assert!(file_plan.ok);
    assert_eq!(file_plan.input_source.as_deref(), Some("file"));
    assert_eq!(
        file_plan.prompt.as_deref(),
        Some("prompts/orders.prompt.md")
    );
    assert_eq!(file_plan.fresh, Some(true));
    assert_eq!(file_plan.new_session, Some(true));
    assert_eq!(file_plan.quiet, Some(true));

    let conflict = plan_headless_call(&HeadlessCallPlanRequest {
        target: "place-order",
        operation: "place_order",
        input_json: Some("{}"),
        stdin: true,
        ..HeadlessCallPlanRequest::default()
    });
    assert!(!conflict.ok);
    assert_eq!(
        conflict.error_code.as_deref(),
        Some("conflicting_input_sources")
    );
    assert_eq!(conflict.exit_code, 2);

    let traversal = plan_headless_call(&HeadlessCallPlanRequest {
        target: "place-order",
        operation: "place_order",
        prompt: Some("../secrets.prompt.md"),
        ..HeadlessCallPlanRequest::default()
    });
    assert!(!traversal.ok);
    assert_eq!(traversal.error_code.as_deref(), Some("invalid_prompt_path"));
    assert_eq!(traversal.exit_code, 2);

    assert_eq!(
        classify_plain_ui_serve(PlainUiServeInput {
            has_app_map: false,
            has_http_routes: false,
            has_surfaces: false,
            has_ui_render: true,
            has_ui_controls: false,
        }),
        PlainUiServeMode::PlainUi
    );
    assert_eq!(
        classify_plain_ui_serve(PlainUiServeInput {
            has_app_map: false,
            has_http_routes: true,
            has_surfaces: false,
            has_ui_render: true,
            has_ui_controls: true,
        }),
        PlainUiServeMode::Delegate
    );
    assert_eq!(
        classify_plain_ui_serve(PlainUiServeInput {
            has_app_map: false,
            has_http_routes: false,
            has_surfaces: false,
            has_ui_render: false,
            has_ui_controls: false,
        }),
        PlainUiServeMode::Delegate
    );
}

#[test]
fn pdd_call_help_and_local_input_validation_exit_2_before_node() {
    let tmp = tempdir().unwrap();
    let help = Command::new(pdd_bin())
        .args(["call", "--help"])
        .current_dir(tmp.path())
        .output()
        .unwrap();
    assert!(help.status.success());
    let help_out = String::from_utf8_lossy(&help.stdout);
    assert!(help_out.contains("Usage: pdd call <STORY|PROMPT.md> <operation> [options]"));
    assert!(help_out.contains("--input JSON"));
    assert!(help_out.contains("--input-file PATH"));
    assert!(help_out.contains("--stdin"));
    assert!(help_out.contains("--prompt REL_PATH"));
    assert!(help_out.contains("--json"));
    assert!(help.stderr.is_empty());

    // Conflicting input sources with --json emit structured JSON on stdout, empty stderr, exit 2.
    let conflict = Command::new(pdd_bin())
        .args([
            "call",
            "orders",
            "place_order",
            "--input",
            "{}",
            "--stdin",
            "--json",
        ])
        .env("PDD_RUNTIME_RUNNER_PATH", "/nonexistent/runner.mjs")
        .current_dir(tmp.path())
        .output()
        .unwrap();
    assert_eq!(conflict.status.code(), Some(2));
    assert!(conflict.stderr.is_empty());
    let doc: Value = serde_json::from_slice(&conflict.stdout).unwrap();
    assert_eq!(doc["ok"], Value::Bool(false));
    assert_eq!(doc["error"]["code"], "conflicting_input_sources");

    // Invalid inline JSON fails closed before starting Node.
    let bad_json = Command::new(pdd_bin())
        .args(["call", "orders", "place_order", "--input", "{bad", "--json"])
        .env("PDD_RUNTIME_RUNNER_PATH", "/nonexistent/runner.mjs")
        .current_dir(tmp.path())
        .output()
        .unwrap();
    assert_eq!(bad_json.status.code(), Some(2));
    assert!(bad_json.stderr.is_empty());
    let doc: Value = serde_json::from_slice(&bad_json.stdout).unwrap();
    assert_eq!(doc["ok"], Value::Bool(false));
    assert_eq!(doc["error"]["code"], "invalid_json");

    // Traversal --prompt fails closed before starting Node.
    let bad_prompt = Command::new(pdd_bin())
        .args([
            "call",
            "orders",
            "place_order",
            "--prompt",
            "../escape.prompt.md",
            "--json",
        ])
        .env("PDD_RUNTIME_RUNNER_PATH", "/nonexistent/runner.mjs")
        .current_dir(tmp.path())
        .output()
        .unwrap();
    assert_eq!(bad_prompt.status.code(), Some(2));
    assert!(bad_prompt.stderr.is_empty());
    let doc: Value = serde_json::from_slice(&bad_prompt.stdout).unwrap();
    assert_eq!(doc["ok"], Value::Bool(false));
    assert_eq!(doc["error"]["code"], "invalid_prompt_path");

    // Unreadable --input-file fails closed before starting Node.
    let bad_file = Command::new(pdd_bin())
        .args([
            "call",
            "orders",
            "place_order",
            "--input-file",
            "does-not-exist.json",
            "--json",
        ])
        .env("PDD_RUNTIME_RUNNER_PATH", "/nonexistent/runner.mjs")
        .current_dir(tmp.path())
        .output()
        .unwrap();
    assert_eq!(bad_file.status.code(), Some(2));
    assert!(bad_file.stderr.is_empty());
    let doc: Value = serde_json::from_slice(&bad_file.stdout).unwrap();
    assert_eq!(doc["ok"], Value::Bool(false));
    assert_eq!(doc["error"]["code"], "input_file_unreadable");
}

#[test]
fn pdd_call_json_end_to_end_story_and_program_with_leak_hygiene() {
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let rc_dir = tmp.path().join("mock-rc");
    fs::create_dir_all(repo.join("prompts")).unwrap();
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    init_git_repo(&repo);
    fs::write(
        repo.join("prompts/orders.prompt.md"),
        "# Orders\n\nPlaces orders.\n",
    )
    .unwrap();
    fs::write(repo.join("input.json"), r#"{"item":"scone","qty":2}"#).unwrap();

    let mock_rc = r#"
import { createHash } from 'node:crypto';
import { mkdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

export async function runTry(req, ports) {
  ports.stdout.write('Try ready: https://runtime.promptdriven.ai/t/PRIVATE_HOSTED_TOKEN_987654\n');
  ports.stderr.write('Session link: https://runtime.promptdriven.ai/t/PRIVATE_STDERR_TOKEN_111222\n');
  const word = req.words[0];
  if (word && word.endsWith('.prompt.md')) {
    const stateDir = ports.env.PDD_STATE_DIR;
    const programsDir = join(stateDir, 'programs');
    mkdirSync(programsDir, { recursive: true });
    const realRoot = req.cwd;
    const key = createHash('sha256').update(`${realRoot}\0${word}`).digest('hex');
    writeFileSync(join(programsDir, `${key}.json`), JSON.stringify({
      id: '11111111-1111-4111-8111-111111111111',
      entry: word,
      origin: 'https://runtime.promptdriven.ai',
      login: 'tester',
      prompt_hashes: { [word]: 'a'.repeat(64) },
    }));
  }
  return 0;
}

export async function readTryOwner(req, ports) {
  ports.stdout.write('Try ready: https://runtime.promptdriven.ai/t/PRIVATE_STORY_TOKEN_555666\n');
  return {
    root: req.cwd,
    test: { path: 'tests/orders.json', doc: { steps: [] } },
    record: {
      id: '22222222-2222-4222-8222-222222222222',
      origin: 'https://runtime.promptdriven.ai',
      login: 'tester',
    },
    model: {
      entries: [
        { entry_path: 'prompts/orders.prompt.md', operation: 'place_order', errors: ['invalid_items'] },
        { entry_path: 'prompts/other.prompt.md', operation: 'dup_op', errors: [] },
        { entry_path: 'prompts/orders.prompt.md', operation: 'dup_op', errors: [] },
      ],
      calls: { cap: 400, remaining: 399 },
    },
  };
}

export async function runDoorCall(descriptor, input) {
  if (descriptor.operation === 'place_order' && input?.qty === 99) {
    return {
      id: 'run-refusal',
      result: null,
      error: { code: 'invalid_items', message: 'too many items (see https://runtime.promptdriven.ai/t/LEAK_ERR_123456)' },
      usage: { calls: 1 },
    };
  }
  return {
    id: 'run-ok-1',
    replayed: false,
    result: {
      echoed_op: descriptor.operation,
      echoed_prompt: descriptor.prompt,
      fresh: Boolean(descriptor.fresh),
      input,
      business_path: '/r/releases2024',
      business_url: 'https://example.com/t/topic-12345',
      leaked: 'https://runtime.promptdriven.ai/t/LEAK_RESULT_789012',
    },
    error: null,
    usage: { calls: 1 },
  };
}
"#;
    write_mock_runtime_client(&rc_dir, mock_rc);

    let runner = repo_root().join("runtime-jit/runtime-runner.mjs");

    // 1. Story target with --input-file and --json
    let story_ok = Command::new(pdd_bin())
        .args([
            "call",
            "orders",
            "place_order",
            "--input-file",
            "input.json",
            "--fresh",
            "--json",
        ])
        .current_dir(&repo)
        .env("HOME", &home)
        .env("PDD_STATE_DIR", &state)
        .env("PDD_RUNTIME_CLIENT_PATH", &rc_dir)
        .env("PDD_RUNTIME_RUNNER_PATH", &runner)
        .output()
        .unwrap();
    assert_eq!(
        story_ok.status.code(),
        Some(0),
        "stdout={} stderr={}",
        String::from_utf8_lossy(&story_ok.stdout),
        String::from_utf8_lossy(&story_ok.stderr)
    );
    let stdout_str = String::from_utf8_lossy(&story_ok.stdout);
    let stderr_str = String::from_utf8_lossy(&story_ok.stderr);
    assert!(
        stderr_str.is_empty(),
        "expected empty stderr, got: {stderr_str}"
    );
    assert!(!stdout_str.contains("PRIVATE_STORY_TOKEN_555666"));
    assert!(!stdout_str.contains("LEAK_RESULT_789012"));
    let doc: Value = serde_json::from_str(&stdout_str).unwrap();
    assert_eq!(doc["ok"], Value::Bool(true));
    assert_eq!(doc["result"]["echoed_op"], "place_order");
    assert_eq!(doc["result"]["fresh"], Value::Bool(true));
    assert_eq!(doc["result"]["input"]["item"], "scone");
    assert_eq!(doc["result"]["business_path"], "/r/releases2024");
    assert_eq!(
        doc["result"]["business_url"],
        "https://example.com/t/topic-12345"
    );
    assert_eq!(doc["result"]["leaked"], "[redacted-session-url]");

    // 2. Program .prompt.md target with --stdin, --new, and --json
    let mut prog_child = Command::new(pdd_bin())
        .args([
            "call",
            "prompts/orders.prompt.md",
            "place_order",
            "--stdin",
            "--new",
            "--json",
        ])
        .current_dir(&repo)
        .env("HOME", &home)
        .env("PDD_STATE_DIR", &state)
        .env("PDD_RUNTIME_CLIENT_PATH", &rc_dir)
        .env("PDD_RUNTIME_RUNNER_PATH", &runner)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    prog_child
        .stdin
        .take()
        .unwrap()
        .write_all(br#"{"item":"espresso","qty":1}"#)
        .unwrap();
    let prog_ok = prog_child.wait_with_output().unwrap();
    assert_eq!(prog_ok.status.code(), Some(0));
    let prog_out = String::from_utf8_lossy(&prog_ok.stdout);
    let prog_err = String::from_utf8_lossy(&prog_ok.stderr);
    assert!(prog_err.is_empty(), "stderr={prog_err}");
    assert!(!prog_out.contains("PRIVATE_HOSTED_TOKEN_987654"));
    let doc: Value = serde_json::from_str(&prog_out).unwrap();
    assert_eq!(doc["ok"], Value::Bool(true));
    assert_eq!(doc["prompt"], "prompts/orders.prompt.md");
    assert_eq!(doc["result"]["input"]["item"], "espresso");

    // 3. Program error returns exit 1 with redacted JSON error envelope
    let refusal = Command::new(pdd_bin())
        .args([
            "call",
            "orders",
            "place_order",
            "--input",
            r#"{"qty":99}"#,
            "--json",
        ])
        .current_dir(&repo)
        .env("HOME", &home)
        .env("PDD_STATE_DIR", &state)
        .env("PDD_RUNTIME_CLIENT_PATH", &rc_dir)
        .env("PDD_RUNTIME_RUNNER_PATH", &runner)
        .output()
        .unwrap();
    assert_eq!(refusal.status.code(), Some(1));
    assert!(refusal.stderr.is_empty());
    let ref_out = String::from_utf8_lossy(&refusal.stdout);
    assert!(!ref_out.contains("LEAK_ERR_123456"));
    let doc: Value = serde_json::from_str(&ref_out).unwrap();
    assert_eq!(doc["ok"], Value::Bool(false));
    assert_eq!(doc["error"]["code"], "invalid_items");

    // 4. Ambiguous op requires --prompt (exit 2), and --prompt disambiguates (exit 0)
    let ambig = Command::new(pdd_bin())
        .args(["call", "orders", "dup_op", "--json"])
        .current_dir(&repo)
        .env("HOME", &home)
        .env("PDD_STATE_DIR", &state)
        .env("PDD_RUNTIME_CLIENT_PATH", &rc_dir)
        .env("PDD_RUNTIME_RUNNER_PATH", &runner)
        .output()
        .unwrap();
    assert_eq!(ambig.status.code(), Some(2));
    let doc: Value = serde_json::from_slice(&ambig.stdout).unwrap();
    assert_eq!(doc["error"]["code"], "ambiguous_operation");

    let disambig = Command::new(pdd_bin())
        .args([
            "call",
            "orders",
            "dup_op",
            "--prompt",
            "prompts/other.prompt.md",
            "--json",
        ])
        .current_dir(&repo)
        .env("HOME", &home)
        .env("PDD_STATE_DIR", &state)
        .env("PDD_RUNTIME_CLIENT_PATH", &rc_dir)
        .env("PDD_RUNTIME_RUNNER_PATH", &runner)
        .output()
        .unwrap();
    assert_eq!(disambig.status.code(), Some(0));
    let doc: Value = serde_json::from_slice(&disambig.stdout).unwrap();
    assert_eq!(doc["ok"], Value::Bool(true));
    assert_eq!(doc["prompt"], "prompts/other.prompt.md");

    // 5. Unknown operation exits 4
    let unknown = Command::new(pdd_bin())
        .args(["call", "orders", "missing_op", "--json"])
        .current_dir(&repo)
        .env("HOME", &home)
        .env("PDD_STATE_DIR", &state)
        .env("PDD_RUNTIME_CLIENT_PATH", &rc_dir)
        .env("PDD_RUNTIME_RUNNER_PATH", &runner)
        .output()
        .unwrap();
    assert_eq!(unknown.status.code(), Some(4));
    let doc: Value = serde_json::from_slice(&unknown.stdout).unwrap();
    assert_eq!(doc["error"]["code"], "unknown_operation");
}

fn http_request(port: u16, request: &str) -> String {
    let mut stream = TcpStream::connect(("127.0.0.1", port)).expect("connect local ui serve");
    stream
        .set_read_timeout(Some(Duration::from_secs(5)))
        .unwrap();
    stream.write_all(request.as_bytes()).unwrap();
    let mut response = String::new();
    let _ = stream.read_to_string(&mut response);
    response
}

#[test]
fn plain_prose_ui_serve_end_to_end_via_pdd_binary() {
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let rc_dir = tmp.path().join("mock-rc");
    fs::create_dir_all(repo.join("prompts")).unwrap();
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    init_git_repo(&repo);
    fs::write(
        repo.join("prompts/counter.prompt.md"),
        "# Counter\n\nA simple counter screen.\n\n## Controls\n\n| Control | Tag#id | Takes | Returns | Calls |\n|---|---|---|---|---|\n| Increment | `button#inc` | `click` | `state.count` | — |\n",
    )
    .unwrap();

    let mock_rc = r#"
import { createHash } from 'node:crypto';
import { mkdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

export async function runTry(req, ports) {
  ports.stdout.write('Try ready: https://runtime.promptdriven.ai/t/SHOULD_NOT_LEAK_SERVE\n');
  const word = req.words[0];
  const stateDir = ports.env.PDD_STATE_DIR;
  const programsDir = join(stateDir, 'programs');
  mkdirSync(programsDir, { recursive: true });
  const key = createHash('sha256').update(`${req.cwd}\0${word}`).digest('hex');
  writeFileSync(join(programsDir, `${key}.json`), JSON.stringify({
    id: '33333333-3333-4333-8333-333333333333',
    entry: word,
    origin: 'https://runtime.promptdriven.ai',
    login: 'tester',
    prompt_hashes: { [word]: 'b'.repeat(64) },
  }));
  return 0;
}

export async function runDoorCall(descriptor, input) {
  if (descriptor.operation === 'render') {
    const count = input?.state?.count ?? 0;
    return {
      id: 'ui-render-1',
      result: {
        state: { count },
        html: `<main><span id="count">${count}</span><button id="inc" value="inc">Add</button></main>`,
      },
      error: null,
      usage: { calls: 1 },
    };
  }
  if (descriptor.operation === 'handle_event') {
    const count = (input?.state?.count ?? 0) + 1;
    return {
      id: 'ui-event-1',
      result: {
        state: { count },
        html: `<main><span id="count">${count}</span><button id="inc" value="inc">Add</button></main>`,
      },
      error: null,
      usage: { calls: 1 },
    };
  }
  throw new Error(`unexpected op ${descriptor.operation}`);
}
"#;
    write_mock_runtime_client(&rc_dir, mock_rc);
    let runner = repo_root().join("runtime-jit/runtime-runner.mjs");

    let mut child = Command::new(pdd_bin())
        .args(["prompts/counter.prompt.md", "--serve", "0", "--no-open"])
        .current_dir(&repo)
        .env("HOME", &home)
        .env("PDD_STATE_DIR", &state)
        .env("PDD_RUNTIME_CLIENT_PATH", &rc_dir)
        .env("PDD_RUNTIME_RUNNER_PATH", &runner)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn pdd --serve");

    let stdout = child.stdout.take().unwrap();
    let mut reader = BufReader::new(stdout);
    let mut first_line = String::new();
    reader.read_line(&mut first_line).unwrap();
    assert!(
        first_line.contains("Try is serving at http://127.0.0.1:"),
        "unexpected startup line: {first_line}"
    );
    assert!(!first_line.contains("SHOULD_NOT_LEAK_SERVE"));

    let port: u16 = first_line
        .split("http://127.0.0.1:")
        .nth(1)
        .unwrap()
        .split_whitespace()
        .next()
        .unwrap()
        .parse()
        .unwrap();

    // 1. GET / returns rendered UI HTML + bridge script
    let page = http_request(
        port,
        &format!("GET / HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nConnection: close\r\n\r\n"),
    );
    assert!(page.starts_with("HTTP/1.1 200 OK"), "page={page}");
    assert!(page.contains(r#"<span id="count">0</span>"#));
    assert!(page.contains(r#"<script src="/__pdd/ui/bridge.js" defer></script>"#));

    // 2. POST /__pdd/ui/event transitions state to 1
    let body = r#"{"event":{"kind":"button","target":"inc","value":"inc"}}"#;
    let ev = http_request(
        port,
        &format!(
            "POST /__pdd/ui/event HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
            body.len()
        ),
    );
    assert!(ev.starts_with("HTTP/1.1 200 OK"), "ev={ev}");
    let ev_body = ev.split("\r\n\r\n").nth(1).expect("HTTP body");
    let ev_doc: Value = serde_json::from_str(ev_body).expect("valid JSON event reply");
    assert_eq!(ev_doc["ok"], Value::Bool(true));
    assert_eq!(ev_doc["state"]["count"], 1);
    assert!(
        ev_doc["html"]
            .as_str()
            .unwrap_or("")
            .contains(r#"<span id="count">1</span>"#),
        "ev_doc={ev_doc}"
    );

    // 2b. Subsequent GET / serves the updated HTML with count 1
    let page_after = http_request(
        port,
        &format!("GET / HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nConnection: close\r\n\r\n"),
    );
    assert!(
        page_after.starts_with("HTTP/1.1 200 OK"),
        "page_after={page_after}"
    );
    assert!(page_after.contains(r#"<span id="count">1</span>"#));

    // 3. Invalid Host header is rejected with 403
    let bad_host = http_request(
        port,
        "GET / HTTP/1.1\r\nHost: evil.example:9999\r\nConnection: close\r\n\r\n",
    );
    assert!(bad_host.starts_with("HTTP/1.1 403"), "bad_host={bad_host}");

    let _ = child.kill();
    let _ = child.wait();
}

#[test]
fn embedded_runners_include_headless_call_and_plain_ui_serve() {
    let tmp = tempdir().unwrap();
    let mut env = BTreeMap::new();
    env.insert(
        "PDD_RUNTIME_CLIENT_HOME".to_string(),
        tmp.path().join("rc").to_string_lossy().into_owned(),
    );
    let call_mod = pdd_runtime::runners::materialize_embedded_runner(&env, "headless-call.mjs")
        .expect("materialize headless-call.mjs");
    let serve_mod = pdd_runtime::runners::materialize_embedded_runner(&env, "plain-ui-serve.mjs")
        .expect("materialize plain-ui-serve.mjs");
    assert!(call_mod.is_file());
    assert!(serve_mod.is_file());
}

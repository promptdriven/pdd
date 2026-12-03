//! Integration tests for direct prompt execution, Try doors (`--cli`, `--serve`, `--stop`,
//! `--fresh`), plain-prose UI auto-tab detection, and the pure-Rust stdio JSON-RPC 2.0 MCP server.

use pdd_runtime::client::auth::RuntimeIdentity;
use pdd_runtime::client::state::{load_repo_state, save_repo_state};
use pdd_runtime::client::RuntimeClient;
use pdd_runtime::direct::doors::{open_cli_door, open_serve_door, CliDoorSpec};
use pdd_runtime::direct::program::{
    resolve_direct_cli_entry, run_direct_program, ProgramOptions, CLI_PROGRAM_REQUIRED_MSG,
};
use pdd_runtime::direct::{is_plain_prose_hybrid_ui_prompt, run_try, TryOptions};
use pdd_runtime::mcp::tools::MCP_TOOL_NAMES;
use pdd_runtime::serve_mcp_io;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::Path;
use std::process::Command;
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;
use tempfile::tempdir;

fn init_git_repo(dir: &Path) {
    for args in [
        &["init", "-q"][..],
        &["config", "user.email", "test@example.com"][..],
        &["config", "user.name", "Test User"][..],
    ] {
        assert!(Command::new("git")
            .args(args)
            .current_dir(dir)
            .status()
            .unwrap()
            .success());
    }
}

fn commit_all(dir: &Path) {
    for args in [&["add", "-A"][..], &["commit", "-q", "-m", "init"][..]] {
        assert!(Command::new("git")
            .args(args)
            .current_dir(dir)
            .status()
            .unwrap()
            .success());
    }
}

fn write_calc_repo(root: &Path) {
    fs::create_dir_all(root.join("prompts")).unwrap();
    fs::create_dir_all(root.join("user_stories")).unwrap();
    fs::create_dir_all(root.join("tests")).unwrap();

    fs::write(
        root.join("prompts/calc.prompt.md"),
        r#"# Calculator

Adds two numbers.

<details><summary>Runtime interface</summary>

```json
{
  "schema_version": "prompt-runtime.interface.v1",
  "status": "approved",
  "entries": [
    {
      "operation": "add",
      "description": "Add two numbers.",
      "input_schema": {
        "type": "object",
        "properties": {
          "a": { "type": "number" },
          "b": { "type": "number" }
        },
        "required": ["a", "b"]
      },
      "result_schema": {
        "type": "object",
        "properties": { "sum": { "type": "number" } }
      }
    }
  ],
  "conventions": [],
  "resources": [],
  "calls": []
}
```
</details>
"#,
    )
    .unwrap();

    fs::write(
        root.join("user_stories/calc.md"),
        "# Calculator\n\nAs a user, I want addition.\n\n## Acceptance criteria\n\n1. Adding 2 and 3 returns 5.\n",
    )
    .unwrap();

    // Short JSON scenario!
    fs::write(
        root.join("tests/calc.json"),
        r#"{
  "story_path": "user_stories/calc.md",
  "entry_path": "prompts/calc.prompt.md",
  "steps": [
    {
      "step_id": "s1",
      "operation": "add",
      "input": { "a": 2, "b": 3 },
      "checks": [["AC1", "result", "/sum", "=", 5]]
    }
  ]
}
"#,
    )
    .unwrap();
}

type RequestLog = Arc<Mutex<Vec<(String, String, String)>>>;

fn spawn_mock_http<F>(max_requests: usize, handler: F) -> (String, RequestLog)
where
    F: Fn(&str, &str, &str) -> (u16, String) + Send + Sync + 'static,
{
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let origin = format!("http://127.0.0.1:{port}");
    let log = Arc::new(Mutex::new(Vec::new()));
    let log_c = Arc::clone(&log);
    let h = Arc::new(handler);

    thread::spawn(move || {
        for _ in 0..max_requests {
            let Ok((mut stream, _)) = listener.accept() else {
                break;
            };
            let mut reader = BufReader::new(&stream);
            let mut line = String::new();
            if reader.read_line(&mut line).is_err() || line.trim().is_empty() {
                continue;
            }
            let parts: Vec<&str> = line.split_whitespace().collect();
            let method = parts.first().copied().unwrap_or("GET").to_string();
            let path = parts.get(1).copied().unwrap_or("/").to_string();
            let mut cl = 0usize;
            let mut hdr = String::new();
            while reader.read_line(&mut hdr).unwrap_or(0) > 0 {
                let t = hdr.trim();
                if t.is_empty() {
                    break;
                }
                if let Some((k, v)) = t.split_once(':') {
                    if k.trim().eq_ignore_ascii_case("content-length") {
                        cl = v.trim().parse().unwrap_or(0);
                    }
                }
                hdr.clear();
            }
            let mut body = vec![0u8; cl];
            if cl > 0 {
                let _ = reader.read_exact(&mut body);
            }
            drop(reader);
            let body_str = String::from_utf8_lossy(&body).into_owned();
            log_c
                .lock()
                .unwrap()
                .push((method.clone(), path.clone(), body_str.clone()));
            let (status, resp_body) = h(&method, &path, &body_str);
            let resp = format!(
                "HTTP/1.1 {status} OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{resp_body}",
                resp_body.len()
            );
            let _ = stream.write_all(resp.as_bytes());
            let _ = stream.flush();
        }
    });
    (origin, log)
}

#[test]
fn direct_prompt_rejects_non_cli_prompts_with_125_offline_zero_network() {
    let tmp = tempdir().unwrap();
    init_git_repo(tmp.path());
    write_calc_repo(tmp.path());
    commit_all(tmp.path());

    // @promptdriven/runtime-client@2.0.0 retired runProgram/typed CLI args:
    // embedded non-CLI prompts fail closed with exit 125 and zero network calls.
    let prompt_text = fs::read_to_string(tmp.path().join("prompts/calc.prompt.md")).unwrap();
    let err = resolve_direct_cli_entry(&prompt_text).unwrap_err();
    assert_eq!(err.0, 125);
    assert_eq!(err.1, CLI_PROGRAM_REQUIRED_MSG);

    // Plain-prose prompts are accepted lazily (lazy_interfaces: true).
    let plain = resolve_direct_cli_entry("# Todo CLI\n\nA command-line todo app.\n").unwrap();
    assert!(plain.plain_prose);
    assert_eq!(plain.operation, "main");

    let env = BTreeMap::new();
    let prog_opts = ProgramOptions::default();
    assert_eq!(
        run_direct_program(
            tmp.path(),
            "prompts/calc.prompt.md",
            &["--help".to_string()],
            &prog_opts,
            &env,
        ),
        125
    );
    assert_eq!(
        run_direct_program(
            tmp.path(),
            "prompts/calc.prompt.md",
            &[
                "add".to_string(),
                "--a".to_string(),
                "1".to_string(),
                "--b".to_string(),
                "2".to_string()
            ],
            &prog_opts,
            &env,
        ),
        125
    );
}

#[test]
fn direct_try_stop_disambiguation_and_fresh_guardrails() {
    let tmp = tempdir().unwrap();
    let state_dir = tempdir().unwrap();
    init_git_repo(tmp.path());
    write_calc_repo(tmp.path());
    commit_all(tmp.path());

    let real_root = fs::canonicalize(tmp.path()).unwrap();
    let mut env = BTreeMap::new();
    env.insert(
        "PDD_STATE_DIR".to_string(),
        state_dir.path().to_string_lossy().into_owned(),
    );
    env.insert("GH_TOKEN".to_string(), "ghp_mocktoken123456".to_string());

    // Seed two open Story Tries referencing the same prompt -> `--stop prompts/calc.prompt.md` refuses with exit 2.
    let mut rs = load_repo_state(state_dir.path(), &real_root);
    rs.tries.insert(
        "tests/calc.json".to_string(),
        json!({ "id": "sess-1", "story": "calc", "prompt": "prompts/calc.prompt.md" }),
    );
    rs.tries.insert(
        "tests/calc.edge.json".to_string(),
        json!({ "id": "sess-2", "story": "calc-edge", "prompt": "prompts/calc.prompt.md" }),
    );
    save_repo_state(state_dir.path(), &real_root, &rs).unwrap();

    let stop_opts = TryOptions {
        stop: true,
        ..TryOptions::default()
    };
    assert_eq!(
        run_try(
            tmp.path(),
            &["prompts/calc.prompt.md".to_string()],
            &stop_opts,
            &env
        ),
        2
    );

    // `--fresh --stop` and `--fresh --save-last` still refuse with exit 2 (#3813).
    let fresh_stop = TryOptions {
        fresh: true,
        stop: true,
        ..TryOptions::default()
    };
    assert_eq!(
        run_try(tmp.path(), &["calc".to_string()], &fresh_stop, &env),
        2
    );
    let fresh_save = TryOptions {
        fresh: true,
        save_last: true,
        ..TryOptions::default()
    };
    assert_eq!(
        run_try(tmp.path(), &["calc".to_string()], &fresh_save, &env),
        2
    );
}

#[test]
fn plain_prose_hybrid_ui_detection_and_cli_door_permissions() {
    let ui_prompt = "# Counter UI\n\n## render\nRenders `<main>0</main>`.\n\n## handle_event\nIncrements count.\n";
    assert!(is_plain_prose_hybrid_ui_prompt(ui_prompt));
    assert!(!is_plain_prose_hybrid_ui_prompt(
        "# Plain backend\n\nAdds two numbers.\n"
    ));

    let tmp = tempdir().unwrap();
    let state_dir = tempdir().unwrap();
    let (shim, door) = open_cli_door(&CliDoorSpec {
        real_root: tmp.path(),
        state_dir: state_dir.path(),
        session_id: "try-abc",
        command_name: "calc",
        entry_path: "prompts/calc.prompt.md",
        operation: "main",
        origin: "https://runtime.promptdriven.ai",
        fresh: true,
    })
    .expect("cli door ok");

    assert!(shim.is_file());
    assert!(door.is_file());
    let door_doc: Value = serde_json::from_str(&fs::read_to_string(&door).unwrap()).unwrap();
    assert_eq!(door_doc["fresh"], true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mode = fs::metadata(&door).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o600);
    }
}

#[test]
fn serve_door_forwards_screen_api_with_fresh_and_usage_headers() {
    let (origin, log) = spawn_mock_http(4, |method, path, body| {
        if method == "GET" && path == "/v1/try/try-serve-1/model" {
            return (
                200,
                json!({
                    "app_map": true,
                    "entries": []
                })
                .to_string(),
            );
        }
        assert_eq!(path, "/v1/try/try-serve-1/screen/api/act");
        assert!(body.contains("\"fresh\":true"));
        (
            200,
            json!({
                "ok": true,
                "usage": { "calls": 1, "source": "runtime" },
                "result": { "session": { "id": "try-serve-1", "max_calls": 20, "remaining_calls": 19, "used_calls": 1 } }
            })
            .to_string(),
        )
    });

    // Pick a free ephemeral port for serve door.
    let probe = TcpListener::bind("127.0.0.1:0").unwrap();
    let serve_port = probe.local_addr().unwrap().port();
    drop(probe);

    let client = RuntimeClient::new(
        origin,
        RuntimeIdentity::new("tester", None, "ghp_mocktoken123456"),
        Duration::from_secs(5),
    )
    .unwrap();

    let server_thread =
        thread::spawn(move || open_serve_door(&client, "try-serve-1", serve_port, true, Some(1)));

    // Connect and send one POST /__pdd/screen/api/act request.
    let mut stream = loop {
        if let Ok(s) = TcpStream::connect(format!("127.0.0.1:{serve_port}")) {
            break s;
        }
        thread::sleep(Duration::from_millis(10));
    };
    let body = r#"{"action":"inc"}"#;
    let req = format!(
        "POST /__pdd/screen/api/act HTTP/1.1\r\nHost: 127.0.0.1:{serve_port}\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{body}",
        body.len()
    );
    stream.write_all(req.as_bytes()).unwrap();
    stream.flush().unwrap();

    let mut raw_resp = String::new();
    stream.read_to_string(&mut raw_resp).unwrap();
    assert!(raw_resp.contains("Content-Security-Policy:"));
    assert!(raw_resp.contains("x-pdd-ai-calls: 1"));
    assert!(raw_resp.contains("x-pdd-try-used: 1"));
    assert!(raw_resp.contains("x-pdd-try-remaining: 19"));
    assert!(raw_resp.contains("x-pdd-try-cap: 20"));
    assert!(raw_resp.contains("x-pdd-usage-source: runtime"));

    assert_eq!(server_thread.join().unwrap(), 0);
    assert_eq!(log.lock().unwrap().len(), 2);
}

#[test]
fn mcp_stdio_server_full_protocol_and_cold_short_json_try_open() {
    let tmp = tempdir().unwrap();
    let state_dir = tempdir().unwrap();
    init_git_repo(tmp.path());
    write_calc_repo(tmp.path());
    commit_all(tmp.path());

    let engine_sha = "1111111111111111111111111111111111111111";
    let server_commit = "2222222222222222222222222222222222222222";
    let try_uuid = "11111111-2222-4333-8444-555555555551";
    let run_uuid = "11111111-2222-4333-8444-555555555599";

    let (origin, log) = spawn_mock_http(20, move |_method, path, body| {
        if path == "/v1/capacity" {
            return (
                200,
                json!({ "ok": true, "maintenance": false, "features": ["lazy-interfaces"] })
                    .to_string(),
            );
        }
        if path == "/v1/try" {
            // Verify cold Short JSON was compiled to v1 inside the uploaded TAR and NO client_version was sent!
            assert!(
                body.contains("prompt-runtime.program-scenario.v1"),
                "expected compiled v1 scenario inside uploaded TAR"
            );
            assert!(
                !body.contains("client_version"),
                "disallowed client_version must not be sent on /v1/try"
            );
            return (
                200,
                json!({
                    "state": "passed",
                    "engine_sha": engine_sha,
                    "server_commit": server_commit,
                    "result": {
                        "url": format!("https://runtime.promptdriven.ai/s/{try_uuid}"),
                        "session": { "id": try_uuid, "state": "open", "max_calls": 25, "remaining_calls": 25 }
                    }
                })
                .to_string(),
            );
        }
        if path == format!("/v1/try/{try_uuid}/model") {
            return (
                200,
                json!({
                    "engine_sha": engine_sha,
                    "server_commit": server_commit,
                    "entries": [
                        {
                            "entry_path": "prompts/calc.prompt.md",
                            "operation": "add",
                            "input_schema": { "type": "object" }
                        }
                    ],
                    "calls": { "cap": 25, "used": 0, "remaining": 25 }
                })
                .to_string(),
            );
        }
        if path == format!("/v1/try/{try_uuid}/state") {
            return (
                200,
                json!({
                    "id": try_uuid,
                    "engine_sha": engine_sha,
                    "server_commit": server_commit,
                    "world": { "total": 5 },
                    "actions": []
                })
                .to_string(),
            );
        }
        if path == format!("/v1/try/{try_uuid}/call") {
            return (
                200,
                json!({
                    "id": run_uuid,
                    "state": "passed",
                    "result": {
                        "program_result": { "sum": 5 },
                        "input_world": {},
                        "world": { "total": 5 }
                    },
                    "usage": { "calls": 1 }
                })
                .to_string(),
            );
        }
        if path == format!("/v1/try/{try_uuid}/calls/{run_uuid}/observation") {
            return (
                200,
                json!({
                    "session_id": try_uuid,
                    "request_id": run_uuid,
                    "action_id": "act-99",
                    "state": "passed",
                    "session_state": "open",
                    "engine_sha": engine_sha,
                    "server_commit": server_commit
                })
                .to_string(),
            );
        }
        (404, "{}".to_string())
    });

    let mut env = BTreeMap::new();
    env.insert("PDD_RUNTIME_URL".to_string(), origin);
    env.insert("GH_TOKEN".to_string(), "ghp_mocktoken123456".to_string());
    env.insert(
        "PDD_STATE_DIR".to_string(),
        state_dir.path().to_string_lossy().into_owned(),
    );

    let requests = [
        json!({ "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": { "protocolVersion": "2024-11-05", "capabilities": {}, "clientInfo": { "name": "test", "version": "1.0" } } }),
        json!({ "jsonrpc": "2.0", "method": "notifications/initialized" }),
        json!({ "jsonrpc": "2.0", "id": 2, "method": "ping" }),
        json!({ "jsonrpc": "2.0", "id": 3, "method": "tools/list" }),
        json!({ "jsonrpc": "2.0", "id": 4, "method": "tools/call", "params": { "name": "try_open", "arguments": { "story": "calc" } } }),
        json!({ "jsonrpc": "2.0", "id": 5, "method": "tools/call", "params": { "name": "try_state", "arguments": { "story": "calc" } } }),
        json!({ "jsonrpc": "2.0", "id": 6, "method": "tools/call", "params": { "name": "try_run", "arguments": { "story": "calc", "entry": "prompts/calc.prompt.md#add", "input": { "a": 2, "b": 3 } } } }),
        json!({ "jsonrpc": "2.0", "id": 7, "method": "tools/call", "params": { "name": "try_observe", "arguments": { "try_id": try_uuid, "run_id": run_uuid } } }),
        json!({ "jsonrpc": "2.0", "id": 8, "method": "tools/call", "params": { "name": "try_check", "arguments": { "story": "calc", "run_id": run_uuid } } }),
        json!({ "jsonrpc": "2.0", "id": 9, "method": "tools/call", "params": { "name": "try_save_case", "arguments": { "story": "calc", "run_id": run_uuid } } }),
    ];

    let input_stream: String = requests
        .iter()
        .map(|v| format!("{v}\n"))
        .collect::<Vec<_>>()
        .join("");
    let mut stdout_buf: Vec<u8> = Vec::new();
    let mut stderr_buf: Vec<u8> = Vec::new();

    let code = serve_mcp_io(
        tmp.path(),
        &env,
        BufReader::new(input_stream.as_bytes()),
        &mut stdout_buf,
        &mut stderr_buf,
    );
    assert_eq!(code, 0);
    assert!(stderr_buf.is_empty());

    let out_str = String::from_utf8(stdout_buf).unwrap();
    let responses: Vec<Value> = out_str
        .lines()
        .map(|l| serde_json::from_str::<Value>(l).expect("valid jsonrpc line"))
        .collect();
    // Notification produced no response -> 9 responses for 10 messages.
    assert_eq!(responses.len(), 9);

    // 1. initialize
    assert_eq!(responses[0]["result"]["serverInfo"]["name"], "pdd-try");
    assert_eq!(
        responses[0]["result"]["serverInfo"]["version"],
        env!("CARGO_PKG_VERSION")
    );

    // 2. ping
    assert_eq!(responses[1]["id"], 2);

    // 3. tools/list — EXACT 6-tool order!
    let tool_names: Vec<&str> = responses[2]["result"]["tools"]
        .as_array()
        .unwrap()
        .iter()
        .map(|t| t["name"].as_str().unwrap())
        .collect();
    assert_eq!(tool_names.as_slice(), MCP_TOOL_NAMES);

    // 4. cold Short JSON try_open succeeded with provenance fields & structuredContent!
    assert!(responses[3]["result"].get("isError").is_none());
    let open_payload: Value = serde_json::from_str(
        responses[3]["result"]["content"][0]["text"]
            .as_str()
            .unwrap(),
    )
    .unwrap();
    assert_eq!(open_payload["try_id"], try_uuid);
    assert_eq!(open_payload["engine_sha"], engine_sha);
    assert_eq!(open_payload["server_commit"], server_commit);
    assert_eq!(
        responses[3]["result"]["structuredContent"]["try_id"],
        try_uuid
    );
    assert!(open_payload["source_sha256"]
        .as_str()
        .is_some_and(|s| s.len() == 64));

    // 5. try_state
    assert!(responses[4]["result"].get("isError").is_none());
    let state_payload = &responses[4]["result"]["structuredContent"];
    assert_eq!(state_payload["engine_sha"], engine_sha);

    // 6. try_run
    assert!(responses[5]["result"].get("isError").is_none());
    assert_eq!(
        responses[5]["result"]["structuredContent"]["run_id"],
        run_uuid
    );

    // 7. try_observe — exact 0.1.54 schema!
    assert!(responses[6]["result"].get("isError").is_none());
    let obs_payload = &responses[6]["result"]["structuredContent"];
    assert_eq!(obs_payload["try_id"], try_uuid);
    assert_eq!(obs_payload["run_id"], run_uuid);
    assert_eq!(obs_payload["action_id"], "act-99");
    assert_eq!(obs_payload["terminal"], true);
    assert_eq!(obs_payload["unknown_outcome"], false);

    // 8. try_check — local 0-AI-call RunJudge passes against compiled Short JSON scenario!
    assert!(responses[7]["result"].get("isError").is_none());
    assert_eq!(
        responses[7]["result"]["structuredContent"]["run_id"],
        run_uuid
    );
    assert_eq!(
        responses[7]["result"]["structuredContent"]["verdict"]["state"],
        "pass"
    );
    assert!(
        !log.lock().unwrap().iter().any(|(_, p, _)| p == "/v1/check"),
        "try_check must be 0-AI-call local RunJudge and never call /v1/check!"
    );

    // 9. try_save_case persisted clean Short JSON step (tuple checks, zero raw report blobs)!
    assert!(responses[8]["result"].get("isError").is_none());
    let saved_doc: Value =
        serde_json::from_str(&fs::read_to_string(tmp.path().join("tests/calc.json")).unwrap())
            .unwrap();
    let steps = saved_doc["steps"].as_array().unwrap();
    assert_eq!(steps.len(), 2);
    assert!(
        steps[1]["checks"][0].is_array(),
        "Short JSON saved step must use clean tuple check format, got: {}",
        steps[1]["checks"][0]
    );
    assert_eq!(steps[1]["checks"][0][4], json!({ "sum": 5 }));
}

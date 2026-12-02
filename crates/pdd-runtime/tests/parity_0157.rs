//! End-to-end 0.1.57 parity tests for `pdd-runtime`:
//! 1. Wire 1.2.2 (`blob-sync-v1`, SSE immediate completion & keepalive fallback, #3746 no client max_calls clamp, saved_evidence intent guard)
//! 2. Stateful `--target code` (`cli`, `http`, `mcp` with `0.1.57` `clientInfo.version`, `shell: false`, `--ports real`), exact BigInt `9007199254740993` + planted bug catch, and `--target both`
//! 3. Uncited prompt clauses (#3775) & blind build (#3626)
//! 4. All 4 PR #3801 P0 Alpha fixes (#3742, #3743, #3744, #3764)

use pdd_runtime::client::saved_evidence::{read_saved_story_evidence, SavedStoryEvidenceInput};
use pdd_runtime::{
    run_blind_build, run_check_ext, run_compiled_test_ext, run_jobs, run_target_both, run_try_ext,
    BlindBuildOptions, CheckOptions, CheckOptionsExt, LiveLocalOptions, ServeOptions,
    TargetBothOptions, TryOptions, TryOptionsExt,
};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};
use tempfile::tempdir;

fn init_git_repo(dir: &Path) {
    assert!(Command::new("git")
        .args(["init", "-q"])
        .current_dir(dir)
        .status()
        .unwrap()
        .success());
    assert!(Command::new("git")
        .args(["config", "user.email", "test@example.com"])
        .current_dir(dir)
        .status()
        .unwrap()
        .success());
    assert!(Command::new("git")
        .args(["config", "user.name", "Test User"])
        .current_dir(dir)
        .status()
        .unwrap()
        .success());
}

fn commit_all(dir: &Path) {
    assert!(Command::new("git")
        .args(["add", "-A"])
        .current_dir(dir)
        .status()
        .unwrap()
        .success());
    assert!(Command::new("git")
        .args(["commit", "-q", "-m", "fixture"])
        .current_dir(dir)
        .status()
        .unwrap()
        .success());
}

fn write_file(root: &Path, rel: &str, content: &str) {
    let abs = root.join(rel);
    if let Some(parent) = abs.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(abs, content).unwrap();
}

struct HttpRequest {
    method: String,
    path: String,
    body: Vec<u8>,
}

fn read_http_request(stream: &mut TcpStream) -> Option<HttpRequest> {
    let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
    let mut buf = Vec::new();
    let mut tmp = [0u8; 4096];
    let header_end = loop {
        let n = stream.read(&mut tmp).ok()?;
        if n == 0 {
            return None;
        }
        buf.extend_from_slice(&tmp[..n]);
        if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
            break pos + 4;
        }
        if buf.len() > 2 * 1024 * 1024 {
            return None;
        }
    };
    let head = String::from_utf8_lossy(&buf[..header_end]).to_string();
    let mut lines = head.split("\r\n");
    let first = lines.next()?.split_whitespace().collect::<Vec<_>>();
    if first.len() < 2 {
        return None;
    }
    let method = first[0].to_string();
    let path = first[1].to_string();
    let mut content_len = 0usize;
    let mut is_chunked = false;
    for line in lines {
        if let Some((k, v)) = line.split_once(':') {
            let key = k.trim().to_ascii_lowercase();
            let val = v.trim();
            if key == "content-length" {
                content_len = val.parse().unwrap_or(0);
            } else if key == "transfer-encoding" && val.to_ascii_lowercase().contains("chunked") {
                is_chunked = true;
            }
        }
    }
    let mut body = buf[header_end..].to_vec();
    if is_chunked {
        while !body.windows(5).any(|w| w == b"0\r\n\r\n") {
            let n = stream.read(&mut tmp).ok()?;
            if n == 0 {
                break;
            }
            body.extend_from_slice(&tmp[..n]);
        }
    } else {
        while body.len() < content_len {
            let n = stream.read(&mut tmp).ok()?;
            if n == 0 {
                break;
            }
            body.extend_from_slice(&tmp[..n]);
        }
        body.truncate(content_len);
    }
    Some(HttpRequest { method, path, body })
}

fn send_http(stream: &mut TcpStream, status: &str, content_type: &str, body: &[u8]) {
    let resp = format!(
        "HTTP/1.1 {status}\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        body.len()
    );
    let _ = stream.write_all(resp.as_bytes());
    let _ = stream.write_all(body);
    let _ = stream.flush();
}

fn spawn_mock_server<F>(handler: F) -> (String, Arc<AtomicUsize>, thread::JoinHandle<()>)
where
    F: Fn(HttpRequest, &mut TcpStream) + Send + Sync + 'static,
{
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    let origin = format!("http://{addr}");
    listener.set_nonblocking(true).unwrap();
    let stop = Arc::new(AtomicUsize::new(0));
    let stop_bg = Arc::clone(&stop);
    let handler = Arc::new(handler);
    let handle = thread::spawn(move || {
        while stop_bg.load(Ordering::Relaxed) == 0 {
            match listener.accept() {
                Ok((mut stream, _)) => {
                    let _ = stream.set_nonblocking(false);
                    let h = Arc::clone(&handler);
                    thread::spawn(move || {
                        if let Some(req) = read_http_request(&mut stream) {
                            h(req, &mut stream);
                        }
                    });
                }
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(10));
                }
                Err(_) => break,
            }
        }
    });
    (origin, stop, handle)
}

fn make_stub_gh_dir() -> tempfile::TempDir {
    let dir = tempdir().unwrap();
    let gh = dir.path().join("gh");
    fs::write(&gh, "#!/bin/sh\nif [ \"$1\" = \"auth\" ] && [ \"$2\" = \"token\" ]; then echo ghp_test_token_123456; exit 0; fi\nexit 0\n").unwrap();
    fs::set_permissions(&gh, fs::Permissions::from_mode(0o755)).unwrap();
    dir
}

fn base_env(origin: &str, state_dir: &Path, gh_dir: &Path) -> BTreeMap<String, String> {
    let mut env = BTreeMap::new();
    env.insert("PDD_RUNTIME_URL".to_string(), origin.to_string());
    env.insert(
        "PDD_STATE_DIR".to_string(),
        state_dir.to_string_lossy().to_string(),
    );
    env.insert("PDD_NO_UPDATE_CHECK".to_string(), "1".to_string());
    let sys_path = std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_string());
    env.insert(
        "PATH".to_string(),
        format!("{}:{sys_path}", gh_dir.display()),
    );
    env
}

fn write_plain_calc_repo(root: &Path) {
    init_git_repo(root);
    write_file(
        root,
        "prompts/calc.prompt.md",
        "# Calculator\n\n## Rules\n- Always add the two numbers exactly.\n- Reject negative inputs with an error.\n",
    );
    write_file(
        root,
        "user_stories/calc.md",
        "# Calculator\n\n## Acceptance criteria\n1. Adding 2 and 3 prints 5.\n",
    );
    write_file(
        root,
        "tests/calc.json",
        r#"{
  "schema_version": "prompt-runtime.program-scenario.v1",
  "story_path": "user_stories/calc.md",
  "initial_world": {},
  "steps": [
    {
      "step_id": "s1",
      "entry_path": "prompts/calc.prompt.md",
      "operation": "main",
      "input": { "argv": ["2", "3"] },
      "checks": [
        { "criterion_id": "AC1", "target": "result", "path": "/stdout", "op": "equals", "value": "5\n" }
      ]
    }
  ]
}
"#,
    );
    commit_all(root);
}

fn parse_multipart_request_json(body: &[u8]) -> Option<Value> {
    let text = String::from_utf8_lossy(body);
    let idx = text.find("name=\"request\"")?;
    let after = &text[idx..];
    let body_start = after.find("\r\n\r\n")? + 4;
    let rest = &after[body_start..];
    let end = rest.find("\r\n--").unwrap_or(rest.len());
    serde_json::from_str(rest[..end].trim()).ok()
}

#[test]
fn wire_122_blob_sync_v1_sse_completion_and_no_client_max_calls_clamp() {
    let repo = tempdir().unwrap();
    write_plain_calc_repo(repo.path());
    let state = tempdir().unwrap();
    let gh = make_stub_gh_dir();

    let trees_calls = Arc::new(AtomicUsize::new(0));
    let blobs_calls = Arc::new(AtomicUsize::new(0));
    let check_payloads = Arc::new(Mutex::new(Vec::<Value>::new()));
    let sse_calls = Arc::new(AtomicUsize::new(0));

    let trees_bg = Arc::clone(&trees_calls);
    let blobs_bg = Arc::clone(&blobs_calls);
    let payloads_bg = Arc::clone(&check_payloads);
    let sse_bg = Arc::clone(&sse_calls);

    let (origin, stop, handle) = spawn_mock_server(move |req, stream| {
        if req.method == "GET" && req.path == "/v1/capacity" {
            let body = json!({
                "ok": true,
                "features": ["blob-sync-v1", "lazy-interfaces", "sse-events-v1"]
            })
            .to_string();
            send_http(stream, "200 OK", "application/json", body.as_bytes());
        } else if req.method == "POST" && req.path == "/v1/trees" {
            trees_bg.fetch_add(1, Ordering::SeqCst);
            let doc: Value = serde_json::from_slice(&req.body).unwrap_or(Value::Null);
            let mut missing = Vec::new();
            if let Some(files) = doc.get("files").and_then(Value::as_object) {
                for f in files.values() {
                    if let Some(sha) = f.get("sha256").and_then(Value::as_str) {
                        missing.push(Value::String(sha.to_string()));
                    }
                }
            }
            let body = json!({
                "tree_sha256": "1111111111111111111111111111111111111111111111111111111111111111",
                "missing_blobs": missing
            })
            .to_string();
            send_http(stream, "200 OK", "application/json", body.as_bytes());
        } else if req.method == "POST" && req.path == "/v1/blobs" {
            blobs_bg.fetch_add(1, Ordering::SeqCst);
            let raw_text = String::from_utf8_lossy(&req.body);
            let count = raw_text
                .matches("Content-Disposition: form-data; name=\"")
                .count();
            let body = if count > 0 {
                json!({ "ok": true, "count": count }).to_string()
            } else {
                json!({ "ok": true, "count": 1 }).to_string()
            };
            send_http(stream, "200 OK", "application/json", body.as_bytes());
        } else if req.method == "POST" && req.path == "/v1/lint" {
            let doc: Value = serde_json::from_slice(&req.body)
                .ok()
                .or_else(|| parse_multipart_request_json(&req.body))
                .unwrap_or(Value::Null);
            let rid = doc
                .get("requestId")
                .and_then(Value::as_str)
                .unwrap_or("aaaaaaaa-aaaa-4aaa-8aaa-aaaaaaaaaaaa");
            let body = json!({
                "id": rid,
                "requestId": rid,
                "command": "lint",
                "state": "passed",
                "result": { "problems_complete": true, "capabilities_complete": true },
                "usage": { "calls": 0, "accounting_complete": true }
            })
            .to_string();
            send_http(stream, "200 OK", "application/json", body.as_bytes());
        } else if req.method == "POST" && req.path == "/v1/check" {
            let doc: Value = serde_json::from_slice(&req.body)
                .ok()
                .or_else(|| parse_multipart_request_json(&req.body))
                .unwrap_or(Value::Null);
            let rid = doc
                .get("requestId")
                .and_then(Value::as_str)
                .unwrap_or("bbbbbbbb-bbbb-4bbb-8bbb-bbbbbbbbbbbb")
                .to_string();
            payloads_bg.lock().unwrap().push(doc);
            let body = json!({
                "id": rid,
                "requestId": rid,
                "command": "check",
                "state": "running"
            })
            .to_string();
            send_http(stream, "202 Accepted", "application/json", body.as_bytes());
        } else if req.method == "GET" && req.path.ends_with("/events") {
            let n = sse_bg.fetch_add(1, Ordering::SeqCst);
            let rid = req
                .path
                .trim_start_matches("/v1/runs/")
                .trim_end_matches("/events");
            if n == 0 {
                let sse = format!(
                    ": keepalive\n\nevent: progress\ndata: {{\"completed\":1,\"total\":1}}\n\nevent: completed\ndata: {}\n\n",
                    json!({
                        "id": rid,
                        "requestId": rid,
                        "command": "check",
                        "state": "passed",
                        "result": {
                            "passed": true,
                            "checks": [{ "step_id": "s1", "criterion_id": "AC1", "passed": true }]
                        },
                        "usage": { "calls": 1, "accounting_complete": true }
                    })
                );
                send_http(stream, "200 OK", "text/event-stream", sse.as_bytes());
            } else {
                send_http(stream, "200 OK", "text/event-stream", b": keepalive\n\n");
            }
        } else if req.method == "GET" && req.path.starts_with("/v1/runs/") {
            let rid = req.path.trim_start_matches("/v1/runs/");
            let body = json!({
                "id": rid,
                "requestId": rid,
                "command": "check",
                "state": "passed",
                "result": {
                    "passed": true,
                    "checks": [{ "step_id": "s1", "criterion_id": "AC1", "passed": true }]
                },
                "usage": { "calls": 1, "accounting_complete": true }
            })
            .to_string();
            send_http(stream, "200 OK", "application/json", body.as_bytes());
        } else {
            send_http(stream, "404 Not Found", "application/json", b"{}");
        }
    });

    let env = base_env(&origin, state.path(), gh.path());
    let started = Instant::now();
    let ext = CheckOptionsExt {
        base: CheckOptions {
            fresh: true,
            json: true,
            ..CheckOptions::default()
        },
        retry_unresolved: None,
        live_local: LiveLocalOptions::default(),
        skip_auto_reconcile: true,
        suppress_stdout: true,
    };
    let code1 = run_check_ext(repo.path(), &[], &ext, &env);
    assert_eq!(code1, 0, "first check must pass via blob-sync-v1 + SSE");
    assert!(
        started.elapsed() < Duration::from_secs(10),
        "SSE completion must not hang 30s"
    );
    assert!(
        trees_calls.load(Ordering::SeqCst) >= 1,
        "must call /v1/trees"
    );
    assert!(
        blobs_calls.load(Ordering::SeqCst) >= 1,
        "must call /v1/blobs"
    );

    {
        let payloads = check_payloads.lock().unwrap();
        assert_eq!(payloads.len(), 1);
        assert!(
            payloads[0].get("tree_sha256").is_some(),
            "blob-sync-v1 must send tree_sha256: {:?}",
            payloads[0]
        );
        assert!(
            payloads[0].get("max_calls").is_none(),
            "#3746: client must NOT clamp or inject max_calls when unset: {:?}",
            payloads[0]
        );
    }

    let code2 = run_check_ext(repo.path(), &[], &ext, &env);
    assert_eq!(
        code2, 0,
        "keepalive-only SSE stream must fall back cleanly to JSON poll"
    );

    // Verify saved_evidence intent guard (#3746): batch with intent:"check" & max_calls:null is accepted,
    // while legacy batch without intent and without max_calls is rejected.
    let real_repo = fs::canonicalize(repo.path()).unwrap();
    let rid = "11111111-2222-4333-8444-555555555555";
    let receipt = json!({
        "id": rid,
        "requestId": rid,
        "command": "check",
        "state": "passed",
        "result": {
            "passed": true,
            "report": {
                "criterion_results": [{ "criterion_id": "AC1", "status": "passed" }],
                "steps": [{ "step_id": "s1", "checks": [{ "criterion_id": "AC1", "passed": true }] }]
            }
        },
        "usage": { "calls": 1, "accounting_complete": true }
    });
    let make_check_row = || {
        json!({
            "test": "tests/calc.json",
            "story": "user_stories/calc.md",
            "request_ids": [rid],
            "state": "passed",
            "max_calls": null,
            "criteria_total": 1,
            "criterion_texts": { "AC1": "Adding 2 and 3 prints 5." },
            "steps": [{
                "step_id": "s1",
                "entry_path": "prompts/calc.prompt.md",
                "operation": "main",
                "checks": [{ "criterion_id": "AC1" }]
            }]
        })
    };

    // Case A: intent == "check" with max_calls: null -> ACCEPTED!
    let ev_state_ok = tempdir().unwrap();
    let bdir_ok = ev_state_ok.path().join("batches/20261201-010101-ab12");
    fs::create_dir_all(&bdir_ok).unwrap();
    fs::write(
        bdir_ok.join("batch.json"),
        json!({
            "version": 1,
            "batch": "20261201-010101-ab12",
            "root": real_repo.to_string_lossy(),
            "intent": "check",
            "created_at": 1_796_117_000_000_i64,
            "rows": [make_check_row()]
        })
        .to_string(),
    )
    .unwrap();
    fs::write(bdir_ok.join(format!("{rid}.json")), receipt.to_string()).unwrap();
    let mut env_ok = env.clone();
    env_ok.insert(
        "PDD_STATE_DIR".to_string(),
        ev_state_ok.path().to_string_lossy().to_string(),
    );
    let ev_ok = read_saved_story_evidence(
        &SavedStoryEvidenceInput {
            root: repo.path(),
            comparison_root: None,
            any_root: false,
            limit: None,
        },
        &env_ok,
    );
    assert!(
        ev_ok
            .stories
            .iter()
            .any(|r| r.story == "user_stories/calc.md" && r.pass),
        "saved check with intent:check and server-default max_calls:null must be accepted: {:?}",
        ev_ok.stories
    );

    // Case B: legacy batch WITHOUT intent and max_calls: null -> REJECTED!
    let ev_state_leg = tempdir().unwrap();
    let bdir_leg = ev_state_leg.path().join("batches/20261201-010102-cd34");
    fs::create_dir_all(&bdir_leg).unwrap();
    fs::write(
        bdir_leg.join("batch.json"),
        json!({
            "version": 1,
            "batch": "20261201-010102-cd34",
            "root": real_repo.to_string_lossy(),
            "created_at": 1_796_117_000_000_i64,
            "rows": [make_check_row()]
        })
        .to_string(),
    )
    .unwrap();
    fs::write(bdir_leg.join(format!("{rid}.json")), receipt.to_string()).unwrap();
    let mut env_leg = env.clone();
    env_leg.insert(
        "PDD_STATE_DIR".to_string(),
        ev_state_leg.path().to_string_lossy().to_string(),
    );
    let ev_leg = read_saved_story_evidence(
        &SavedStoryEvidenceInput {
            root: repo.path(),
            comparison_root: None,
            any_root: false,
            limit: None,
        },
        &env_leg,
    );
    assert!(
        !ev_leg
            .stories
            .iter()
            .any(|r| r.story == "user_stories/calc.md" && r.pass),
        "legacy batch without intent and without max_calls must still be rejected: {:?}",
        ev_leg.stories
    );

    stop.store(1, Ordering::Relaxed);
    handle.join().unwrap();
}

#[test]
fn target_code_exact_bigint_9007199254740993_pass_and_planted_bug_catch() {
    let repo = tempdir().unwrap();
    init_git_repo(repo.path());
    write_file(
        repo.path(),
        "prompts/bigint.prompt.md",
        "# BigInt Adder\n\nAdd two arbitrary-precision integers and return JSON.\n",
    );
    write_file(
        repo.path(),
        "user_stories/bigint.md",
        "# BigInt Adder\n\n## Acceptance criteria\n1. Adds 9007199254740992 and 1 to produce 9007199254740993.\n2. Adds 30-digit integers exactly.\n",
    );
    write_file(
        repo.path(),
        "src/adder.py",
        r#"import json, sys
a = int(sys.argv[1])
b = int(sys.argv[2])
print(json.dumps({"total": a + b, "left": a, "right": b}))
"#,
    );
    write_file(
        repo.path(),
        "pdd.json",
        r#"{
  "code": {
    "targets": {
      "prompts/bigint.prompt.md": {
        "kind": "cli",
        "command": ["python3", "src/adder.py"]
      }
    }
  }
}
"#,
    );
    write_file(
        repo.path(),
        "tests/bigint.json",
        r#"{
  "schema_version": "prompt-runtime.program-scenario.v1",
  "story_path": "user_stories/bigint.md",
  "initial_world": {},
  "steps": [
    {
      "step_id": "s1",
      "entry_path": "prompts/bigint.prompt.md",
      "operation": "add",
      "input": { "argv": ["9007199254740992", "1"] },
      "checks": [
        { "criterion_id": "AC1", "target": "result", "path": "/stdout", "json_path": "/total", "op": "equals", "value": 9007199254740993 },
        {
          "criterion_id": "AC1",
          "target": "result",
          "path": "/stdout",
          "json_path": "/total",
          "op": "integer_relation",
          "value": {
            "compare": "eq",
            "left": { "field": "" },
            "right": {
              "sum": [
                { "ref_target": "result", "ref_path": "/stdout", "ref_json_path": "/left" },
                { "ref_target": "result", "ref_path": "/stdout", "ref_json_path": "/right" }
              ]
            }
          }
        }
      ]
    },
    {
      "step_id": "s2",
      "entry_path": "prompts/bigint.prompt.md",
      "operation": "add",
      "input": { "argv": ["1000000000000000000000000000000", "7"] },
      "checks": [
        { "criterion_id": "AC2", "target": "result", "path": "/stdout", "json_path": "/total", "op": "equals", "value": 1000000000000000000000000000007 }
      ]
    }
  ]
}
"#,
    );
    commit_all(repo.path());

    let env = BTreeMap::new();
    let pass_code = run_compiled_test_ext(repo.path(), &[], true, None, &env);
    assert_eq!(
        pass_code, 0,
        "exact BigInt 9007199254740993 + 30-digit integer must pass"
    );

    write_file(
        repo.path(),
        "src/adder.py",
        r#"import json, sys
a = int(sys.argv[1])
b = int(sys.argv[2])
print(json.dumps({"total": a + b + 1, "left": a, "right": b}))
"#,
    );
    let fail_code = run_compiled_test_ext(repo.path(), &[], true, None, &env);
    assert_eq!(
        fail_code, 1,
        "planted +1 bug at 9007199254740993 MUST FAIL (zero f64 rounding!)"
    );
}

#[test]
fn target_code_http_mcp_and_ports_real() {
    let repo = tempdir().unwrap();
    init_git_repo(repo.path());

    write_file(
        repo.path(),
        "prompts/api.prompt.md",
        "# Items API\n\nGET /health and GET /items/:id.\n",
    );
    write_file(
        repo.path(),
        "user_stories/api.md",
        "# Items API\n\n## Acceptance criteria\n1. Returns item by id.\n",
    );
    write_file(
        repo.path(),
        "src/server.py",
        r#"import http.server, sys
port = int(sys.argv[1])
class H(http.server.BaseHTTPRequestHandler):
    def log_message(self, *args): pass
    def do_GET(self):
        if self.path == "/health":
            self.send_response(200); self.send_header("Content-Type", "application/json"); self.end_headers()
            self.wfile.write(b'{"ok":true}')
        elif self.path == "/items/42":
            self.send_response(200); self.send_header("Content-Type", "application/json"); self.end_headers()
            self.wfile.write(b'{"id":9007199254740993,"name":"widget"}')
        else:
            self.send_response(404); self.end_headers()
http.server.HTTPServer(("127.0.0.1", port), H).serve_forever()
"#,
    );

    write_file(
        repo.path(),
        "prompts/tool.prompt.md",
        "# Echo Tool\n\nEcho tool over MCP.\n",
    );
    write_file(
        repo.path(),
        "user_stories/tool.md",
        "# Echo Tool\n\n## Acceptance criteria\n1. MCP tool receives 0.1.57 clientInfo.version.\n",
    );
    write_file(
        repo.path(),
        "src/mcp_srv.py",
        r#"import json, sys
client_ver = None
for line in sys.stdin:
    line = line.strip()
    if not line: continue
    msg = json.loads(line)
    mid = msg.get("id")
    method = msg.get("method")
    if method == "initialize":
        client_ver = msg.get("params", {}).get("clientInfo", {}).get("version")
        resp = {"jsonrpc": "2.0", "id": mid, "result": {"protocolVersion": "2024-11-05", "capabilities": {"tools": {}}, "serverInfo": {"name": "mock", "version": "1.0"}}}
        sys.stdout.write(json.dumps(resp) + "\n"); sys.stdout.flush()
    elif method == "tools/call":
        args = msg.get("params", {}).get("arguments", {})
        resp = {"jsonrpc": "2.0", "id": mid, "result": {"structuredContent": {"seen_version": client_ver, "echo": args.get("msg")}}}
        sys.stdout.write(json.dumps(resp) + "\n"); sys.stdout.flush()
"#,
    );

    write_file(
        repo.path(),
        "pdd.json",
        r#"{
  "code": {
    "targets": {
      "prompts/api.prompt.md": {
        "kind": "http",
        "command": ["python3", "src/server.py", "{port}"],
        "ready": "/health"
      },
      "prompts/tool.prompt.md": {
        "kind": "mcp",
        "command": ["python3", "src/mcp_srv.py"]
      }
    }
  }
}
"#,
    );

    write_file(
        repo.path(),
        "tests/api.json",
        r#"{
  "schema_version": "prompt-runtime.program-scenario.v1",
  "story_path": "user_stories/api.md",
  "initial_world": {},
  "steps": [
    {
      "step_id": "get_item",
      "entry_path": "prompts/api.prompt.md",
      "operation": "GET /items/:id",
      "input": { "method": "GET", "path": "/items/:id", "params": { "id": "42" } },
      "checks": [
        { "criterion_id": "AC1", "target": "result", "path": "/body/id", "op": "equals", "value": 9007199254740993 },
        { "criterion_id": "AC1", "target": "world", "path": "/db/items", "op": "exists", "value": true }
      ]
    }
  ]
}
"#,
    );
    write_file(
        repo.path(),
        "tests/tool.json",
        &format!(
            r#"{{
  "schema_version": "prompt-runtime.program-scenario.v1",
  "story_path": "user_stories/tool.md",
  "initial_world": {{}},
  "steps": [
    {{
      "step_id": "call_echo",
      "entry_path": "prompts/tool.prompt.md",
      "operation": "echo",
      "input": {{ "msg": "hello" }},
      "checks": [
        {{ "criterion_id": "AC1", "target": "result", "path": "/structuredContent/seen_version", "op": "equals", "value": "{}" }},
        {{ "criterion_id": "AC1", "target": "result", "path": "/structuredContent/echo", "op": "equals", "value": "hello" }}
      ]
    }}
  ]
}}
"#,
            env!("CARGO_PKG_VERSION")
        ),
    );
    commit_all(repo.path());

    let env = BTreeMap::new();
    let mcp_code = run_compiled_test_ext(repo.path(), &["tool".to_string()], true, None, &env);
    assert_eq!(
        mcp_code, 0,
        "MCP target must pass and report 0.1.57 clientInfo.version"
    );

    let api_code =
        run_compiled_test_ext(repo.path(), &["api".to_string()], true, Some("real"), &env);
    assert_eq!(
        api_code, 1,
        "HTTP target with --ports real must exit 1 (honest not_run) when world check is unbridged"
    );
    let latest_raw = fs::read_to_string(repo.path().join(".pdd/code-test/latest.json")).unwrap();
    assert!(
        latest_raw.contains("9007199254740993"),
        "real-port HTTP result check must preserve exact BigInt 9007199254740993: {latest_raw}"
    );
    assert!(
        latest_raw.contains("Real-port mode has no world snapshot bridge."),
        "real-port mode must honestly report unbridged world check as not run: {latest_raw}"
    );
}

#[test]
fn target_both_exact_bigint_agreement_and_disagreement() {
    let repo = tempdir().unwrap();
    init_git_repo(repo.path());
    write_file(
        repo.path(),
        "prompts/bigint.prompt.md",
        "# BigInt\n\nAdd 1 to input.\n",
    );
    write_file(
        repo.path(),
        "user_stories/bigint.md",
        "# BigInt\n\n## Acceptance criteria\n1. Returns 9007199254740993.\n",
    );
    write_file(
        repo.path(),
        "src/adder.py",
        "print('{\"total\": 9007199254740993}')\n",
    );
    write_file(
        repo.path(),
        "pdd.json",
        r#"{"code":{"targets":{"prompts/bigint.prompt.md":{"kind":"cli","command":["python3","src/adder.py"]}}}}"#,
    );
    write_file(
        repo.path(),
        "tests/bigint.json",
        r#"{
  "schema_version": "prompt-runtime.program-scenario.v1",
  "story_path": "user_stories/bigint.md",
  "initial_world": {},
  "steps": [
    {
      "step_id": "s1",
      "entry_path": "prompts/bigint.prompt.md",
      "operation": "add",
      "input": { "argv": ["9007199254740992"] },
      "checks": [
        { "criterion_id": "AC1", "target": "result", "path": "/stdout", "json_path": "/total", "op": "equals", "value": 9007199254740993 }
      ]
    }
  ]
}
"#,
    );
    commit_all(repo.path());

    let state = tempdir().unwrap();
    let gh = make_stub_gh_dir();
    let interp_answer = Arc::new(Mutex::new("9007199254740993".to_string()));
    let ans_bg = Arc::clone(&interp_answer);
    let saw_no_jit = Arc::new(AtomicUsize::new(0));
    let jit_bg = Arc::clone(&saw_no_jit);

    let (origin, stop, handle) = spawn_mock_server(move |req, stream| {
        if req.method == "GET" && req.path == "/v1/capacity" {
            send_http(
                stream,
                "200 OK",
                "application/json",
                b"{\"ok\":true,\"features\":[]}",
            );
        } else if req.method == "POST" && req.path == "/v1/lint" {
            let doc: Value = serde_json::from_slice(&req.body)
                .ok()
                .or_else(|| parse_multipart_request_json(&req.body))
                .unwrap_or(Value::Null);
            let rid = doc
                .get("requestId")
                .and_then(Value::as_str)
                .unwrap_or("aaaaaaaa-aaaa-4aaa-8aaa-aaaaaaaaaaaa");
            let body = json!({
                "id": rid,
                "requestId": rid,
                "command": "lint",
                "state": "passed",
                "result": { "problems_complete": true, "capabilities_complete": true },
                "usage": { "calls": 0, "accounting_complete": true }
            })
            .to_string();
            send_http(stream, "200 OK", "application/json", body.as_bytes());
        } else if req.method == "POST" && req.path == "/v1/check" {
            let doc = serde_json::from_slice::<Value>(&req.body)
                .ok()
                .or_else(|| parse_multipart_request_json(&req.body))
                .unwrap_or(Value::Null);
            if doc.get("no_jit") == Some(&Value::Bool(true)) {
                jit_bg.fetch_add(1, Ordering::SeqCst);
            }
            let rid = doc
                .get("requestId")
                .and_then(Value::as_str)
                .unwrap_or("bbbbbbbb-bbbb-4bbb-8bbb-bbbbbbbbbbbb");
            let ans = ans_bg.lock().unwrap().clone();
            let passed = ans == "9007199254740993";
            let state_str = if passed { "passed" } else { "failed" };
            let raw = format!(
                r#"{{"id":"{rid}","requestId":"{rid}","command":"check","state":"{state_str}","result":{{"passed":{passed},"execution_kind":"interpreter","steps":[{{"step_id":"s1","result":{{"stdout":"{{\"total\": {ans}}}\n"}}}}],"checks":[{{"step_id":"s1","criterion_id":"AC1","target":"result","path":"/stdout","json_path":"/total","op":"equals","expected":9007199254740993,"actual":{ans},"passed":{passed}}}]}},"usage":{{"calls":1,"accounting_complete":true}}}}"#
            );
            send_http(stream, "200 OK", "application/json", raw.as_bytes());
        } else {
            send_http(stream, "404 Not Found", "application/json", b"{}");
        }
    });

    let env = base_env(&origin, state.path(), gh.path());
    let agree = run_target_both(
        repo.path(),
        &[],
        &TargetBothOptions {
            json: true,
            ports: None,
            fresh: true,
            max_calls: None,
            timeout_secs: None,
            verbose: false,
        },
        &env,
    );
    assert_eq!(
        agree, 0,
        "--target both must agree on exact 9007199254740993"
    );
    let _ = saw_no_jit;

    *interp_answer.lock().unwrap() = "9007199254740994".to_string();
    let disagree = run_target_both(
        repo.path(),
        &[],
        &TargetBothOptions {
            json: true,
            ports: None,
            fresh: true,
            max_calls: None,
            timeout_secs: None,
            verbose: false,
        },
        &env,
    );
    assert_eq!(
        disagree, 1,
        "--target both MUST catch 1-ULP BigInt disagreement (9007199254740993 vs 9007199254740994)"
    );

    stop.store(1, Ordering::Relaxed);
    handle.join().unwrap();
}

#[test]
fn uncited_prompt_clauses_saved_in_batch_summary() {
    let repo = tempdir().unwrap();
    write_plain_calc_repo(repo.path());
    let state = tempdir().unwrap();
    let gh = make_stub_gh_dir();

    let (origin, stop, handle) = spawn_mock_server(move |req, stream| {
        if req.method == "GET" && req.path == "/v1/capacity" {
            send_http(
                stream,
                "200 OK",
                "application/json",
                b"{\"ok\":true,\"features\":[\"clause-citations-v1\"]}",
            );
        } else if req.method == "POST" && req.path == "/v1/lint" {
            let doc: Value = serde_json::from_slice(&req.body)
                .ok()
                .or_else(|| parse_multipart_request_json(&req.body))
                .unwrap_or(Value::Null);
            let rid = doc
                .get("requestId")
                .and_then(Value::as_str)
                .unwrap_or("aaaaaaaa-aaaa-4aaa-8aaa-aaaaaaaaaaaa");
            let body = json!({
                "id": rid,
                "requestId": rid,
                "command": "lint",
                "state": "passed",
                "result": { "problems_complete": true, "capabilities_complete": true },
                "usage": { "calls": 0, "accounting_complete": true }
            })
            .to_string();
            send_http(stream, "200 OK", "application/json", body.as_bytes());
        } else if req.method == "POST" && req.path == "/v1/check" {
            let doc = parse_multipart_request_json(&req.body).unwrap_or(Value::Null);
            let first_clause = doc
                .get("clause_table")
                .and_then(Value::as_array)
                .and_then(|a| a.first())
                .cloned();
            let clauses = first_clause.into_iter().collect::<Vec<_>>();
            let rid = doc
                .get("requestId")
                .and_then(Value::as_str)
                .unwrap_or("cccccccc-cccc-4ccc-8ccc-cccccccccccc");
            let body = json!({
                "id": rid,
                "requestId": rid,
                "command": "check",
                "state": "passed",
                "result": {
                    "passed": true,
                    "checks": [{
                        "step_id": "s1",
                        "criterion_id": "AC1",
                        "passed": true,
                        "clauses": clauses
                    }]
                },
                "usage": { "calls": 1, "accounting_complete": true }
            })
            .to_string();
            send_http(stream, "200 OK", "application/json", body.as_bytes());
        } else {
            send_http(stream, "404 Not Found", "application/json", b"{}");
        }
    });

    let env = base_env(&origin, state.path(), gh.path());
    let ext = CheckOptionsExt {
        base: CheckOptions {
            fresh: true,
            json: true,
            ..CheckOptions::default()
        },
        retry_unresolved: None,
        live_local: LiveLocalOptions::default(),
        skip_auto_reconcile: true,
        suppress_stdout: true,
    };
    assert_eq!(run_check_ext(repo.path(), &[], &ext, &env), 0);

    let batch_entry = fs::read_dir(state.path().join("batches"))
        .unwrap()
        .flatten()
        .next()
        .expect("saved batch dir");
    let batch_rec: Value =
        serde_json::from_str(&fs::read_to_string(batch_entry.path().join("batch.json")).unwrap())
            .unwrap();
    let clauses = batch_rec["clauses"]
        .as_array()
        .expect("saved clauses array");
    assert!(
        clauses.len() >= 2,
        "expected >= 2 extracted prompt clauses, got {clauses:?}"
    );

    stop.store(1, Ordering::Relaxed);
    handle.join().unwrap();
}

#[test]
fn blind_build_packet_isolation_and_two_build_comparison() {
    let repo = tempdir().unwrap();
    init_git_repo(repo.path());
    write_file(
        repo.path(),
        "prompts/echo.prompt.md",
        "# Echo\n\nRead stdin JSON `{text}` and print `{out: text}`.\n",
    );
    write_file(
        repo.path(),
        "user_stories/echo.md",
        "# Echo\n\n## Acceptance criteria\n1. Echoes text.\n",
    );
    write_file(
        repo.path(),
        "tests/echo.json",
        r#"{
  "schema_version": "prompt-runtime.program-scenario.v1",
  "story_path": "user_stories/echo.md",
  "initial_world": {},
  "steps": [
    {
      "step_id": "s1",
      "entry_path": "prompts/echo.prompt.md",
      "operation": "echo",
      "input": { "argv": ["hi"] },
      "checks": [
        { "criterion_id": "AC1", "target": "result", "path": "/stdout", "json_path": "/out", "op": "equals", "value": "hi" }
      ]
    }
  ]
}
"#,
    );
    write_file(
        repo.path(),
        "src/secret_impl.py",
        "# SECRET_EXISTING_CODE\n",
    );
    write_file(
        repo.path(),
        "pdd.json",
        r#"{"code":{"targets":{"prompts/echo.prompt.md":{"kind":"cli","command":["python3","src/secret_impl.py"]}}}}"#,
    );
    commit_all(repo.path());

    let home = tempdir().unwrap();
    let agent_script = home.path().join("mock-agent.py");
    fs::write(
        &agent_script,
        r#"#!/usr/bin/env python3
import json, os, sys
assert "GH_TOKEN" not in os.environ, "GH_TOKEN leaked!"
assert "GITHUB_TOKEN" not in os.environ, "GITHUB_TOKEN leaked!"
assert not os.path.exists("user_stories"), "user_stories leaked into blind workspace!"
assert not os.path.exists("tests"), "tests leaked into blind workspace!"
assert not os.path.exists("src/secret_impl.py"), "existing source leaked into blind workspace!"
prompt = sys.stdin.read()
if "pdd-probes.json" in prompt:
    with open("pdd-probes.json", "w") as f:
        json.dump([{"entry_path": "prompts/echo.prompt.md", "operation": "echo", "input": {"argv": ["probe1"]}}], f)
else:
    os.makedirs("out", exist_ok=True)
    lines = [
        "import json, sys",
        "print(json.dumps({'out': sys.argv[1] if len(sys.argv) > 1 else ''}))",
    ]
    with open("out/echo.py", "w") as f:
        f.write(chr(10).join(lines) + chr(10))
    with open("pdd-decisions.json", "w") as f:
        json.dump([], f)
    with open("pdd.json", "w") as f:
        json.dump({"code": {"targets": {"prompts/echo.prompt.md": {"kind": "cli", "command": ["python3", "out/echo.py"]}}}}, f)
"#,
    )
    .unwrap();
    fs::set_permissions(&agent_script, fs::Permissions::from_mode(0o755)).unwrap();

    let agents_cfg = home.path().join(".config/pdd/agents.json");
    fs::create_dir_all(agents_cfg.parent().unwrap()).unwrap();
    fs::write(
        &agents_cfg,
        json!({
            "agents": [{
                "name": "mock-builder",
                "command": ["python3", agent_script.to_string_lossy()]
            }]
        })
        .to_string(),
    )
    .unwrap();

    let mut env = BTreeMap::new();
    env.insert(
        "HOME".to_string(),
        home.path().to_string_lossy().to_string(),
    );
    env.insert("GH_TOKEN".to_string(), "ghp_should_be_stripped".to_string());
    env.insert(
        "GITHUB_TOKEN".to_string(),
        "ghp_should_also_be_stripped".to_string(),
    );
    let sys_path = std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_string());
    env.insert("PATH".to_string(), sys_path);

    let code = run_blind_build(
        repo.path(),
        &[],
        &BlindBuildOptions {
            builds: 2,
            agent: Some("mock-builder".to_string()),
            timeout_mins: 5,
            resume: None,
            json: true,
        },
        &env,
    );
    assert_eq!(
        code, 0,
        "2-build blind build with isolated packet and stripped tokens must pass"
    );

    let bb_root = repo.path().join(".pdd/blind-build");
    let run_dir = fs::read_dir(&bb_root)
        .unwrap()
        .flatten()
        .find(|e| e.path().is_dir())
        .expect("blind-build run dir");
    assert!(run_dir.path().join("manifest.json").is_file());
    assert!(run_dir.path().join("state.json").is_file());
    assert!(run_dir.path().join("report.json").is_file());
    let run_id = run_dir.file_name().to_string_lossy().to_string();

    let resume_code = run_blind_build(
        repo.path(),
        &[],
        &BlindBuildOptions {
            builds: 1,
            agent: None,
            timeout_mins: 5,
            resume: Some(run_id),
            json: true,
        },
        &env,
    );
    assert_eq!(
        resume_code, 0,
        "--resume on completed blind-build run must succeed"
    );
}

#[test]
fn p0_3742_missing_and_signed_out_gh_exits_5_on_plain_markdown() {
    let repo = tempdir().unwrap();
    write_plain_calc_repo(repo.path());
    let state = tempdir().unwrap();

    let empty_bin = tempdir().unwrap();
    let mut env_missing = BTreeMap::new();
    env_missing.insert(
        "PDD_STATE_DIR".to_string(),
        state.path().to_string_lossy().to_string(),
    );
    env_missing.insert(
        "PATH".to_string(),
        empty_bin.path().to_string_lossy().to_string(),
    );
    let ext = CheckOptionsExt {
        base: CheckOptions {
            json: true,
            ..CheckOptions::default()
        },
        retry_unresolved: None,
        live_local: LiveLocalOptions::default(),
        skip_auto_reconcile: true,
        suppress_stdout: false,
    };
    assert_eq!(
        run_check_ext(repo.path(), &[], &ext, &env_missing),
        5,
        "#3742: missing gh on plain-Markdown repo MUST exit 5"
    );

    let signed_out_bin = tempdir().unwrap();
    let gh = signed_out_bin.path().join("gh");
    fs::write(&gh, "#!/bin/sh\nexit 1\n").unwrap();
    fs::set_permissions(&gh, fs::Permissions::from_mode(0o755)).unwrap();
    let mut env_out = BTreeMap::new();
    env_out.insert(
        "PDD_STATE_DIR".to_string(),
        state.path().to_string_lossy().to_string(),
    );
    env_out.insert(
        "PATH".to_string(),
        signed_out_bin.path().to_string_lossy().to_string(),
    );
    assert_eq!(
        run_check_ext(repo.path(), &[], &ext, &env_out),
        5,
        "#3742: signed-out gh on plain-Markdown repo MUST exit 5"
    );
}

#[test]
fn p0_3743_readonly_home_falls_back_to_private_tmpdir_for_test_read_and_jobs() {
    let repo = tempdir().unwrap();
    write_plain_calc_repo(repo.path());
    let ro_home = tempdir().unwrap();
    let tmp_root = tempdir().unwrap();
    let gh = make_stub_gh_dir();

    fs::set_permissions(ro_home.path(), fs::Permissions::from_mode(0o555)).unwrap();

    let (origin, stop, handle) = spawn_mock_server(move |req, stream| {
        if req.method == "GET" && req.path == "/v1/capacity" {
            send_http(
                stream,
                "200 OK",
                "application/json",
                b"{\"ok\":true,\"features\":[]}",
            );
        } else if req.method == "POST" && req.path == "/v1/lint" {
            let doc: Value = serde_json::from_slice(&req.body)
                .ok()
                .or_else(|| parse_multipart_request_json(&req.body))
                .unwrap_or(Value::Null);
            let rid = doc
                .get("requestId")
                .and_then(Value::as_str)
                .unwrap_or("aaaaaaaa-aaaa-4aaa-8aaa-aaaaaaaaaaaa");
            let body = json!({
                "id": rid,
                "requestId": rid,
                "command": "lint",
                "state": "passed",
                "result": { "problems_complete": true, "capabilities_complete": true },
                "usage": { "calls": 0, "accounting_complete": true }
            })
            .to_string();
            send_http(stream, "200 OK", "application/json", body.as_bytes());
        } else if req.method == "POST" && req.path == "/v1/check" {
            let doc = serde_json::from_slice::<Value>(&req.body)
                .ok()
                .or_else(|| parse_multipart_request_json(&req.body))
                .unwrap_or(Value::Null);
            let rid = doc
                .get("requestId")
                .and_then(Value::as_str)
                .unwrap_or("dddddddd-dddd-4ddd-8ddd-dddddddddddd");
            let b = json!({"id":rid,"requestId":rid,"command":"check","state":"passed","result":{"passed":true,"checks":[{"step_id":"s1","criterion_id":"AC1","passed":true}]},"usage":{"calls":1,"accounting_complete":true}}).to_string();
            send_http(stream, "200 OK", "application/json", b.as_bytes());
        } else {
            send_http(stream, "404 Not Found", "application/json", b"{}");
        }
    });

    let mut env = BTreeMap::new();
    env.insert("PDD_RUNTIME_URL".to_string(), origin);
    env.insert(
        "HOME".to_string(),
        ro_home.path().to_string_lossy().to_string(),
    );
    env.insert(
        "TMPDIR".to_string(),
        tmp_root.path().to_string_lossy().to_string(),
    );
    env.insert("PDD_NO_UPDATE_CHECK".to_string(), "1".to_string());
    let sys_path = std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_string());
    env.insert(
        "PATH".to_string(),
        format!("{}:{sys_path}", gh.path().display()),
    );

    let run_ext = CheckOptionsExt {
        base: CheckOptions {
            fresh: true,
            json: true,
            ..CheckOptions::default()
        },
        retry_unresolved: None,
        live_local: LiveLocalOptions::default(),
        skip_auto_reconcile: true,
        suppress_stdout: true,
    };
    let test_code = run_check_ext(repo.path(), &[], &run_ext, &env);
    assert_eq!(
        test_code, 0,
        "#3743: pdd test must fall back to TMPDIR when HOME is 555"
    );

    let uid = unsafe { libc::geteuid() };
    let fallback_dir = tmp_root.path().join(format!("pdd-runtime-{uid}"));
    assert!(
        fallback_dir.is_dir(),
        "expected fallback dir {}",
        fallback_dir.display()
    );
    let mode = fs::metadata(&fallback_dir).unwrap().permissions().mode() & 0o777;
    assert_eq!(mode, 0o700, "fallback state dir must be 0700, got {mode:o}");
    assert!(
        !repo.path().join(".pdd/runtime").exists(),
        "fallback state dir must live outside the repo"
    );

    let read_ext = CheckOptionsExt {
        base: CheckOptions {
            read: Some(None),
            json: true,
            ..CheckOptions::default()
        },
        retry_unresolved: None,
        live_local: LiveLocalOptions::default(),
        skip_auto_reconcile: true,
        suppress_stdout: true,
    };
    assert_eq!(
        run_check_ext(repo.path(), &[], &read_ext, &env),
        0,
        "#3743: pdd test --read must reuse TMPDIR fallback"
    );
    assert_eq!(
        run_jobs(&env),
        0,
        "#3743: pdd jobs must succeed under read-only HOME"
    );

    let mut bad_env = env.clone();
    bad_env.insert(
        "PDD_STATE_DIR".to_string(),
        ro_home
            .path()
            .join("explicit-unwritable")
            .to_string_lossy()
            .to_string(),
    );
    assert_eq!(
        run_check_ext(repo.path(), &[], &run_ext, &bad_env),
        2,
        "#3743: explicit unwritable PDD_STATE_DIR must exit 2"
    );

    fs::set_permissions(ro_home.path(), fs::Permissions::from_mode(0o755)).unwrap();
    stop.store(1, Ordering::Relaxed);
    handle.join().unwrap();
}

#[test]
fn p0_3744_invalid_request_preserves_nested_field_and_engine_message() {
    let repo = tempdir().unwrap();
    write_plain_calc_repo(repo.path());
    let state = tempdir().unwrap();
    let gh = make_stub_gh_dir();

    let (origin, stop, handle) = spawn_mock_server(move |req, stream| {
        if req.method == "GET" && req.path == "/v1/capacity" {
            send_http(
                stream,
                "200 OK",
                "application/json",
                b"{\"ok\":true,\"features\":[]}",
            );
        } else if req.method == "POST" && req.path == "/v1/lint" {
            let doc: Value = serde_json::from_slice(&req.body)
                .ok()
                .or_else(|| parse_multipart_request_json(&req.body))
                .unwrap_or(Value::Null);
            let rid = doc
                .get("requestId")
                .and_then(Value::as_str)
                .unwrap_or("aaaaaaaa-aaaa-4aaa-8aaa-aaaaaaaaaaaa");
            let body = json!({
                "id": rid,
                "requestId": rid,
                "command": "lint",
                "state": "passed",
                "result": { "problems_complete": true, "capabilities_complete": true },
                "usage": { "calls": 0, "accounting_complete": true }
            })
            .to_string();
            send_http(stream, "200 OK", "application/json", body.as_bytes());
        } else if req.method == "POST" && req.path == "/v1/check" {
            let b = json!({
                "error": {
                    "code": "invalid-request",
                    "message": "Invalid scenario payload",
                    "details": {
                        "field": "samples",
                        "fields": ["samples", "steps"],
                        "engine_message": "samples must be a JSON array"
                    }
                }
            })
            .to_string();
            send_http(stream, "400 Bad Request", "application/json", b.as_bytes());
        } else {
            send_http(stream, "404 Not Found", "application/json", b"{}");
        }
    });

    let env = base_env(&origin, state.path(), gh.path());
    let ext = CheckOptionsExt {
        base: CheckOptions {
            fresh: true,
            details: true,
            json: true,
            ..CheckOptions::default()
        },
        retry_unresolved: None,
        live_local: LiveLocalOptions::default(),
        skip_auto_reconcile: true,
        suppress_stdout: true,
    };
    let code = run_check_ext(repo.path(), &[], &ext, &env);
    assert_eq!(code, 4, "#3744: HTTP 400 invalid-request must exit 4");

    let batch_entry = fs::read_dir(state.path().join("batches"))
        .unwrap()
        .flatten()
        .next()
        .expect("saved batch dir");
    let summary: Value =
        serde_json::from_str(&fs::read_to_string(batch_entry.path().join("summary.json")).unwrap())
            .unwrap();
    let refusal = &summary["rows"][0]["refusals"][0];
    assert_eq!(refusal["code"], "invalid-request");
    assert_eq!(
        refusal["section"].as_str(),
        Some("samples, steps"),
        "refusal must surface offending field in section: {refusal:?}"
    );
    assert_eq!(
        refusal["engine_message"].as_str(),
        Some("samples must be a JSON array"),
        "refusal must preserve engine_message: {refusal:?}"
    );

    stop.store(1, Ordering::Relaxed);
    handle.join().unwrap();
}

#[test]
fn p0_3764_standalone_prompt_cli_door_and_app_map_guard_and_no_open() {
    let repo = tempdir().unwrap();
    write_plain_calc_repo(repo.path());
    write_file(repo.path(), "app-map.json", r#"{"screens":[]}"#);
    commit_all(repo.path());
    let state = tempdir().unwrap();
    let gh = make_stub_gh_dir();

    let (origin, stop, handle) = spawn_mock_server(move |req, stream| {
        if req.method == "GET" && req.path == "/v1/capacity" {
            send_http(
                stream,
                "200 OK",
                "application/json",
                b"{\"ok\":true,\"features\":[]}",
            );
        } else if req.method == "POST" && req.path == "/v1/try" {
            let b = json!({
                "id": "eeeeeeee-eeee-4eee-8eee-eeeeeeeeeeee",
                "sessionId": "eeeeeeee-eeee-4eee-8eee-eeeeeeeeeeee",
                "command": "try",
                "state": "ready",
                "result": { "session_id": "eeeeeeee-eeee-4eee-8eee-eeeeeeeeeeee" }
            })
            .to_string();
            send_http(stream, "200 OK", "application/json", b.as_bytes());
        } else {
            send_http(stream, "404 Not Found", "application/json", b"{}");
        }
    });

    let env = base_env(&origin, state.path(), gh.path());

    let cli_ext = TryOptionsExt {
        base: TryOptions {
            cli: true,
            ..TryOptions::default()
        },
        serve_options: ServeOptions::default(),
        live_local: LiveLocalOptions::default(),
    };
    assert_eq!(
        run_try_ext(
            repo.path(),
            &["prompts/calc.prompt.md".to_string()],
            &cli_ext,
            &env
        ),
        0,
        "#3764: standalone .prompt.md --cli must succeed"
    );

    assert_eq!(
        run_try_ext(repo.path(), &["app-map.json".to_string()], &cli_ext, &env),
        2,
        "#3764: app-map.json --cli must exit 2"
    );

    let page_ext = TryOptionsExt {
        base: TryOptions {
            page: true,
            ..TryOptions::default()
        },
        serve_options: ServeOptions::default(),
        live_local: LiveLocalOptions::default(),
    };
    assert_eq!(
        run_try_ext(
            repo.path(),
            &[
                "prompts/calc.prompt.md".to_string(),
                "2".to_string(),
                "3".to_string()
            ],
            &page_ext,
            &env
        ),
        2,
        "#3764: --page with trailing program args must exit 2"
    );

    stop.store(1, Ordering::Relaxed);
    handle.join().unwrap();
}

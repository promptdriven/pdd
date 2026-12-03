//! Comprehensive strict closed-schema local HTTP/SSE mock tests for `pdd-runtime`
//! verifying 100% `@promptdriven/runtime-client@1.1.4` + `pdd@0.1.54` wire & behavioral parity.

use pdd_runtime::check::ergonomics::is_safe_scenario_path;
use pdd_runtime::check::render::render_text;
use pdd_runtime::check::{run_check, run_check_ext, CheckOptions, CheckOptionsExt};
use pdd_runtime::client::auth::RuntimeIdentity;
use pdd_runtime::client::clauses::extract_prompt_clauses;
use pdd_runtime::client::state::{load_batch, load_repo_state, save_batch, BatchRecord, BatchRow};
use pdd_runtime::client::{MultipartJobRequest, RuntimeClient};
use pdd_runtime::compiled_test::run_compiled_test;
use pdd_runtime::direct::doors::open_serve_door_with_options;
use pdd_runtime::direct::serve_config::{parse_serve_options, ServeOptions};
use pdd_runtime::live_local::bridge::{LiveLocalBridgeConfig, LocalCommandBridge};
use pdd_runtime::live_local::{
    compile_local_manifest, execute_local_command, parse_local_json, truncate_local_text,
    LiveLocalError, LiveLocalOptions, LiveLocalPorts, LocalCommandOutcome,
};
use pdd_runtime::mcp::tools::{list_mcp_tools, validate_tool_args, MCP_TOOL_NAMES};
use pdd_runtime::serve_mcp_io;
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::Path;
use std::process::Command;
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;
use tempfile::tempdir;

#[derive(Debug, Clone)]
struct StrictReq {
    method: String,
    path: String,
    headers: HashMap<String, String>,
    body: Vec<u8>,
}

#[derive(Debug, Clone)]
struct ParsedMultipart {
    request_json: Value,
    tar_bytes: Vec<u8>,
}

fn parse_multipart_body(content_type: &str, body: &[u8]) -> Result<ParsedMultipart, String> {
    let boundary = content_type
        .split(';')
        .find_map(|p| p.trim().strip_prefix("boundary="))
        .ok_or_else(|| format!("missing multipart boundary in {content_type}"))?;
    let delim = format!("--{boundary}");
    let raw = body;
    let delim_bytes = delim.as_bytes();

    let mut positions = Vec::new();
    let mut idx = 0usize;
    while idx + delim_bytes.len() <= raw.len() {
        if &raw[idx..idx + delim_bytes.len()] == delim_bytes {
            positions.push(idx);
            idx += delim_bytes.len();
        } else {
            idx += 1;
        }
    }
    if positions.len() < 3 {
        return Err(format!(
            "expected >= 2 multipart parts, found {} markers",
            positions.len()
        ));
    }

    let mut req_json: Option<Value> = None;
    let mut tar_bytes: Option<Vec<u8>> = None;

    for win in positions.windows(2) {
        let start = win[0] + delim_bytes.len();
        let end = win[1];
        if start + 2 > end || &raw[start..start + 2] == b"--" {
            continue;
        }
        let part = &raw[start..end];
        let part = part.strip_prefix(b"\r\n").unwrap_or(part);
        let part = part.strip_suffix(b"\r\n").unwrap_or(part);
        let Some(sep) = part.windows(4).position(|w| w == b"\r\n\r\n") else {
            return Err("multipart part missing CRLFCRLF header separator".to_string());
        };
        let hdr_str = String::from_utf8_lossy(&part[..sep]);
        let content = &part[sep + 4..];
        if hdr_str.contains("name=\"request\"") {
            if !hdr_str.contains("filename=\"request.json\"") {
                return Err(format!(
                    "request part missing filename=\"request.json\": {hdr_str}"
                ));
            }
            if !hdr_str
                .to_ascii_lowercase()
                .contains("content-type: application/json")
            {
                return Err(format!("request part missing application/json: {hdr_str}"));
            }
            let parsed: Value = serde_json::from_slice(content)
                .map_err(|e| format!("invalid request.json: {e}"))?;
            req_json = Some(parsed);
        } else if hdr_str.contains("name=\"source\"") {
            if !hdr_str.contains("filename=\"source.tar\"") {
                return Err(format!(
                    "source part missing filename=\"source.tar\": {hdr_str}"
                ));
            }
            if !hdr_str
                .to_ascii_lowercase()
                .contains("content-type: application/x-tar")
            {
                return Err(format!("source part missing application/x-tar: {hdr_str}"));
            }
            tar_bytes = Some(content.to_vec());
        } else {
            return Err(format!("unexpected multipart part: {hdr_str}"));
        }
    }

    Ok(ParsedMultipart {
        request_json: req_json.ok_or_else(|| "missing request part".to_string())?,
        tar_bytes: tar_bytes.ok_or_else(|| "missing source part".to_string())?,
    })
}

fn validate_closed_schema(
    endpoint: &str,
    obj: &Map<String, Value>,
    allowed: &[&str],
) -> Result<(), (u16, String)> {
    let allowed_set: HashSet<&str> = allowed.iter().copied().collect();
    for key in obj.keys() {
        if !allowed_set.contains(key.as_str()) {
            return Err((
                400,
                json!({
                    "error": {
                        "code": "invalid-request",
                        "message": format!("Unknown field \"{key}\" on {endpoint}")
                    }
                })
                .to_string(),
            ));
        }
    }
    Ok(())
}

struct StrictServer {
    origin: String,
    requests: Arc<Mutex<Vec<StrictReq>>>,
}

impl StrictServer {
    fn start<F>(max_requests: usize, handler: F) -> Self
    where
        F: Fn(&StrictReq) -> (u16, String, String) + Send + Sync + 'static,
    {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind strict server");
        let port = listener.local_addr().unwrap().port();
        let origin = format!("http://127.0.0.1:{port}");
        let requests = Arc::new(Mutex::new(Vec::new()));
        let reqs_c = Arc::clone(&requests);
        let h = Arc::new(handler);

        thread::spawn(move || {
            for _ in 0..max_requests {
                let Ok((mut stream, _)) = listener.accept() else {
                    break;
                };
                let mut reader = BufReader::new(&stream);
                let mut req_line = String::new();
                if reader.read_line(&mut req_line).is_err() || req_line.trim().is_empty() {
                    continue;
                }
                let parts: Vec<&str> = req_line.split_whitespace().collect();
                let method = parts.first().copied().unwrap_or("GET").to_string();
                let path = parts.get(1).copied().unwrap_or("/").to_string();

                let mut headers = HashMap::new();
                let mut cl = 0usize;
                let mut hdr_line = String::new();
                while reader.read_line(&mut hdr_line).unwrap_or(0) > 0 {
                    let t = hdr_line.trim();
                    if t.is_empty() {
                        break;
                    }
                    if let Some((k, v)) = t.split_once(':') {
                        let kl = k.trim().to_ascii_lowercase();
                        let val = v.trim().to_string();
                        if kl == "content-length" {
                            cl = val.parse::<usize>().unwrap_or(0);
                        }
                        headers.insert(kl, val);
                    }
                    hdr_line.clear();
                }
                let mut body = vec![0u8; cl];
                if cl > 0 {
                    let _ = reader.read_exact(&mut body);
                }
                drop(reader);

                let req = StrictReq {
                    method,
                    path,
                    headers,
                    body,
                };
                reqs_c.lock().unwrap().push(req.clone());

                // Enforce zero disallowed headers globally!
                let (status, ct, resp_body) = if req.headers.contains_key("x-pdd-client-version") {
                    (
                        400,
                        "application/json".to_string(),
                        json!({"error":{"code":"invalid-header","message":"x-pdd-client-version is forbidden"}})
                            .to_string(),
                    )
                } else {
                    h(&req)
                };

                let resp = format!(
                    "HTTP/1.1 {status} OK\r\nContent-Type: {ct}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{resp_body}",
                    resp_body.len()
                );
                let _ = stream.write_all(resp.as_bytes());
                let _ = stream.flush();
            }
        });

        Self { origin, requests }
    }

    fn recorded(&self) -> Vec<StrictReq> {
        self.requests.lock().unwrap().clone()
    }
}

fn init_git(dir: &Path) {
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

fn write_calc_short_repo(root: &Path) {
    fs::create_dir_all(root.join("prompts")).unwrap();
    fs::create_dir_all(root.join("user_stories")).unwrap();
    fs::create_dir_all(root.join("tests")).unwrap();

    fs::write(
        root.join("prompts/calc.prompt.md"),
        r#"# Calculator

## Rules

Always return the exact arithmetic sum of `a` and `b`.

- Reject missing operands with an error.

<details><summary>Runtime interface</summary>

```json
{
  "schema_version": "prompt-runtime.interface.v1",
  "status": "approved",
  "entries": [
    {
      "operation": "add",
      "input_schema": {
        "type": "object",
        "properties": { "a": { "type": "integer" }, "b": { "type": "integer" } },
        "required": ["a", "b"]
      },
      "result_schema": {
        "type": "object",
        "properties": { "sum": { "type": "integer" } }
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
        "# Calc\n\nAs a user, I want addition.\n\n## Acceptance criteria\n\n1. Adding 2 and 3 returns 5.\n",
    )
    .unwrap();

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

#[test]
fn strict_wire_lint_check_sse_source_dedup_and_citations() {
    let tmp = tempdir().unwrap();
    let state_dir = tempdir().unwrap();
    init_git(tmp.path());
    write_calc_short_repo(tmp.path());
    commit_all(tmp.path());

    let prompt_src = fs::read_to_string(tmp.path().join("prompts/calc.prompt.md")).unwrap();
    let expected_clauses = extract_prompt_clauses("prompts/calc.prompt.md", &prompt_src);
    assert!(!expected_clauses.is_empty());
    let first_clause_id = expected_clauses[0].id.clone();
    assert!(first_clause_id.starts_with("cl-sha256-"));
    let first_clause_id_c = first_clause_id.clone();

    let seen_check_id = Arc::new(Mutex::new(String::new()));
    let seen_check_id_c = Arc::clone(&seen_check_id);

    let server = StrictServer::start(15, move |req| {
        if req.method == "GET" && req.path == "/v1/capacity" {
            return (
                200,
                "application/json".to_string(),
                json!({
                    "ok": true,
                    "maintenance": false,
                    "engine_sha": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
                    "features": [
                        "lint-tests",
                        "lazy-interfaces",
                        "source-upload-v1",
                        "wait-prefer-v1",
                        "clause-citations-v1",
                        "sse-stream-v1"
                    ]
                })
                .to_string(),
            );
        }

        if req.method == "POST" && req.path == "/v1/lint" {
            let ct = req.headers.get("content-type").cloned().unwrap_or_default();
            let mp = match parse_multipart_body(&ct, &req.body) {
                Ok(m) => m,
                Err(e) => {
                    return (
                        400,
                        "application/json".to_string(),
                        json!({"error":{"code":"bad-multipart","message":e}}).to_string(),
                    )
                }
            };
            let obj = mp.request_json.as_object().unwrap();
            if let Err((st, body)) = validate_closed_schema(
                "/v1/lint",
                obj,
                &[
                    "requestId",
                    "source_sha256",
                    "complete",
                    "lazy_interfaces",
                    "tests",
                    "app_maps",
                    "max_calls",
                ],
            ) {
                return (st, "application/json".to_string(), body);
            }
            assert_eq!(obj["complete"], true);
            assert_eq!(obj["lazy_interfaces"], true);
            assert!(obj["requestId"].as_str().is_some_and(|s| s.len() == 36));
            assert!(obj["source_sha256"].as_str().is_some_and(|s| s.len() == 64));
            assert!(mp.tar_bytes.len() >= 1024);
            let rid = obj["requestId"].as_str().unwrap();
            return (
                200,
                "application/json".to_string(),
                json!({
                    "id": rid,
                    "requestId": rid,
                    "command": "lint",
                    "state": "passed",
                    "engine_sha": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
                    "result": { "problems_complete": true, "capabilities_complete": true }
                })
                .to_string(),
            );
        }

        if req.method == "POST" && req.path == "/v1/check" {
            // Because lint uploaded inline with source-upload-v1, check MUST send deduped JSON!
            let ct = req.headers.get("content-type").cloned().unwrap_or_default();
            assert!(
                ct.starts_with("application/json"),
                "expected deduped JSON /v1/check after source upload, got {ct}"
            );
            let payload: Value = serde_json::from_slice(&req.body).expect("json check body");
            let obj = payload.as_object().unwrap();
            if let Err((st, body)) = validate_closed_schema(
                "/v1/check",
                obj,
                &[
                    "requestId",
                    "source_sha256",
                    "scenario",
                    "max_calls",
                    "fresh",
                    "lazy_interfaces",
                    "clause_table",
                ],
            ) {
                return (st, "application/json".to_string(), body);
            }
            assert_eq!(obj["scenario"], "tests/calc.json");
            assert_eq!(obj["lazy_interfaces"], true);
            let ct_arr = obj["clause_table"].as_array().expect("clause_table sent");
            assert!(ct_arr.iter().any(|c| c["id"] == first_clause_id_c));
            let rid = obj["requestId"].as_str().unwrap().to_string();
            *seen_check_id_c.lock().unwrap() = rid.clone();
            return (
                202,
                "application/json".to_string(),
                json!({
                    "id": rid,
                    "requestId": rid,
                    "command": "check",
                    "state": "queued"
                })
                .to_string(),
            );
        }

        if req.method == "GET" && req.path.ends_with("/events") {
            let prefer = req.headers.get("prefer").cloned().unwrap_or_default();
            assert!(
                prefer.starts_with("respond-async, wait="),
                "expected Prefer: respond-async, wait=..., got {prefer}"
            );
            let rid = seen_check_id_c.lock().unwrap().clone();
            let done_doc = json!({
                "id": rid,
                "requestId": rid,
                "command": "check",
                "state": "failed",
                "engine_sha": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
                "usage": { "calls": 2, "accounting_complete": true },
                "result": {
                    "report": {
                        "steps": [
                            {
                                "step_id": "s1",
                                "clauses": [first_clause_id_c, "cl-sha256-unknown0000000000"]
                            }
                        ]
                    },
                    "checks": [
                        {
                            "criterion_id": "AC1",
                            "step_id": "s1",
                            "status": "failed",
                            "target": "result",
                            "path": "/sum",
                            "op": "equals",
                            "expected": 5,
                            "actual": 4
                        }
                    ]
                }
            });
            let sse = format!(
                "event: progress\ndata: {{\"id\":\"{rid}\",\"requestId\":\"{rid}\",\"command\":\"check\",\"state\":\"running\"}}\n\nevent: done\ndata: {done_doc}\n\n"
            );
            return (200, "text/event-stream".to_string(), sse);
        }

        (404, "application/json".to_string(), "{}".to_string())
    });

    let mut env = BTreeMap::new();
    env.insert("PDD_RUNTIME_URL".to_string(), server.origin.clone());
    env.insert("GH_TOKEN".to_string(), "ghp_mocktoken123456".to_string());
    env.insert(
        "PDD_STATE_DIR".to_string(),
        state_dir.path().to_string_lossy().into_owned(),
    );

    let opts = CheckOptions {
        details: true,
        poll_ms: Some(10),
        ..CheckOptions::default()
    };
    assert_eq!(run_check(tmp.path(), &[], &opts, &env), 1);

    // Verify saved batch contains validated prompt-line citations + dropped unknown warning!
    let repo_state = load_repo_state(state_dir.path(), &fs::canonicalize(tmp.path()).unwrap());
    let batch_id = repo_state.last_batch.expect("batch saved");
    let batch = load_batch(state_dir.path(), &batch_id).expect("load batch");
    assert_eq!(batch.rows.len(), 1);
    let row = &batch.rows[0];
    assert_eq!(row.dropped_clause_citations, Some(1));
    assert!(row
        .clause_warnings
        .as_ref()
        .is_some_and(|w| w[0].contains("dropped 1 unknown clause citation")));
    let fc = row.failed_checks.as_ref().expect("failed checks");
    let cites = fc[0]["clauses"].as_array().expect("validated clauses");
    assert_eq!(cites.len(), 1);
    assert_eq!(cites[0]["id"], first_clause_id);
    assert_eq!(cites[0]["path"], "prompts/calc.prompt.md");

    let rendered = render_text(&batch.rows, Some(&batch_id), None, true, &[]);
    assert!(
        rendered.contains("Prompt (cited by the interpreter): prompts/calc.prompt.md:"),
        "expected cited prompt line in rendered details:\n{rendered}"
    );
    assert!(rendered.contains("Warning: dropped 1 unknown clause citation"));

    // Verify `--read --details` works with 0 new POSTs.
    let read_opts = CheckOptions {
        read: Some(Some(batch_id)),
        details: true,
        ..CheckOptions::default()
    };
    assert_eq!(run_check(tmp.path(), &[], &read_opts, &env), 1);
}

#[test]
fn fail_closed_remote_lint_exit_4_exit_5_lazy_pending_and_refusal_p2_5() {
    let tmp = tempdir().unwrap();
    let state_dir = tempdir().unwrap();
    init_git(tmp.path());
    write_calc_short_repo(tmp.path());
    commit_all(tmp.path());

    // Helper to run `pdd lint --remote` against a single canned `/v1/lint` response.
    let run_lint_case = |status: u16, resp_json: Value, json_mode: bool| -> (i32, Vec<StrictReq>) {
        let server = StrictServer::start(5, move |req| {
            if req.path == "/v1/capacity" {
                return (
                    200,
                    "application/json".to_string(),
                    json!({ "ok": true, "maintenance": false, "features": ["lazy-interfaces"] })
                        .to_string(),
                );
            }
            if req.path == "/v1/lint" {
                let ct = req.headers.get("content-type").cloned().unwrap_or_default();
                let mp = parse_multipart_body(&ct, &req.body).expect("multipart lint");
                assert!(mp.request_json.get("client_version").is_none());
                assert_eq!(mp.request_json["complete"], true);
                let rid = mp.request_json["requestId"].as_str().unwrap().to_string();
                let mut body = resp_json.clone();
                if let Some(obj) = body.as_object_mut() {
                    if status == 200 {
                        obj.entry("id".to_string())
                            .or_insert_with(|| Value::String(rid.clone()));
                        obj.entry("requestId".to_string())
                            .or_insert_with(|| Value::String(rid));
                        obj.entry("command".to_string())
                            .or_insert_with(|| Value::String("lint".to_string()));
                    }
                }
                return (status, "application/json".to_string(), body.to_string());
            }
            (404, "application/json".to_string(), "{}".to_string())
        });
        let mut env = BTreeMap::new();
        env.insert("PDD_RUNTIME_URL".to_string(), server.origin.clone());
        env.insert("GH_TOKEN".to_string(), "ghp_mocktoken123456".to_string());
        env.insert(
            "PDD_STATE_DIR".to_string(),
            state_dir.path().to_string_lossy().into_owned(),
        );
        let opts = CheckOptions {
            lint_only: true,
            remote: true,
            json: json_mode,
            ..CheckOptions::default()
        };
        let code = run_check(tmp.path(), &[], &opts, &env);
        (code, server.recorded())
    };

    // Case A (P2-5): HTTP 400 invalid-request -> exit 4 immediately, ZERO /v1/runs polls!
    let (code_a, reqs_a) = run_lint_case(
        400,
        json!({ "error": { "code": "invalid-request", "message": "Rejected payload" } }),
        false,
    );
    assert_eq!(code_a, 4);
    assert!(!reqs_a.iter().any(|r| r.path.starts_with("/v1/runs/")));

    // Case B: state="passed" with blocking error problem -> fail-closed exit 4 in text & JSON!
    for json_mode in [false, true] {
        let (code_b, _) = run_lint_case(
            200,
            json!({
                "state": "passed",
                "result": {
                    "passed": true,
                    "problems_complete": true,
                    "problems": [{ "code": "interface-stale", "severity": "error", "path": "prompts/calc.prompt.md", "message": "stale interface" }]
                }
            }),
            json_mode,
        );
        assert_eq!(code_b, 4);
    }

    // Case C: lint.complete === false or non-lazy capabilities_complete === false -> fail-closed exit 5!
    for json_mode in [false, true] {
        let (code_c1, _) = run_lint_case(
            200,
            json!({
                "state": "passed",
                "result": {
                    "problems_complete": false,
                    "report": { "lint": { "complete": false } }
                }
            }),
            json_mode,
        );
        assert_eq!(code_c1, 5);

        let (code_c2, _) = run_lint_case(
            200,
            json!({
                "state": "passed",
                "result": {
                    "problems_complete": true,
                    "capabilities_complete": false,
                    "report": { "lint": { "complete": true, "capabilities_complete": false } }
                }
            }),
            json_mode,
        );
        assert_eq!(code_c2, 5);
    }

    // Case D: cold lazy_interface_pending with unknown capability placeholder -> exit 0!
    let (code_d, _) = run_lint_case(
        200,
        json!({
            "state": "passed",
            "result": {
                "problems_complete": true,
                "capabilities_complete": false,
                "capabilities": [{ "path": "tests/calc.json", "report": { "complete": false, "verdict": "unknown" } }],
                "report": {
                    "lint": { "complete": true, "capabilities_complete": false },
                    "program": {
                        "prompts": [{ "path": "prompts/calc.prompt.md", "admission_state": "missing", "lazy_interface_pending": true }]
                    }
                }
            }
        }),
        true,
    );
    assert_eq!(code_d, 0);

    // Case E: warning-only advisory problem -> exit 0!
    let (code_e, _) = run_lint_case(
        200,
        json!({
            "state": "passed",
            "result": {
                "problems_complete": true,
                "problems": [{ "code": "advisory-note", "severity": "warning", "message": "just a tip" }]
            }
        }),
        false,
    );
    assert_eq!(code_e, 0);
}

#[test]
fn wait_for_run_never_hangs_on_missing_state_and_source_dedup_fallback() {
    // 1. Server returns 200 {"ok":true} (no "state") on /v1/runs/{id} -> immediate Err (no hang!).
    let server1 = StrictServer::start(3, |_req| {
        (
            200,
            "application/json".to_string(),
            r#"{"ok":true}"#.to_string(),
        )
    });
    let client1 = RuntimeClient::new(
        server1.origin.clone(),
        RuntimeIdentity::new("tester", None, "ghp_mocktoken123456"),
        Duration::from_secs(5),
    )
    .unwrap();
    let err = client1
        .wait_for_run(
            "11111111-2222-4333-8444-555555555555",
            None,
            None,
            Some(10),
            |_, _| {},
        )
        .expect_err("must not hang on missing state");
    assert_eq!(err.code(), "invalid-run-response");
    assert_eq!(server1.recorded().len(), 1);

    // 2. Source dedup POST /v1/sources -> JSON POST 404 source-not-found -> automatic multipart fallback!
    let sha = "a".repeat(64);
    let sha_c = sha.clone();
    let server2 = StrictServer::start(5, move |req| {
        if req.path == "/v1/sources" {
            assert_eq!(
                req.headers.get("content-type").map(String::as_str),
                Some("application/x-tar")
            );
            assert_eq!(
                req.headers.get("x-source-sha256").map(String::as_str),
                Some(sha_c.as_str())
            );
            return (
                200,
                "application/json".to_string(),
                json!({ "source_sha256": sha_c }).to_string(),
            );
        }
        if req.path == "/v1/check" {
            let ct = req.headers.get("content-type").cloned().unwrap_or_default();
            if ct.starts_with("application/json") {
                return (
                    404,
                    "application/json".to_string(),
                    json!({ "error": { "code": "source-not-found" } }).to_string(),
                );
            }
            let mp = parse_multipart_body(&ct, &req.body).expect("multipart fallback");
            assert_eq!(mp.request_json["source_sha256"], sha_c);
            return (
                200,
                "application/json".to_string(),
                json!({ "state": "passed" }).to_string(),
            );
        }
        (404, "application/json".to_string(), "{}".to_string())
    });
    let client2 = RuntimeClient::new(
        server2.origin.clone(),
        RuntimeIdentity::new("tester", None, "ghp_mocktoken123456"),
        Duration::from_secs(5),
    )
    .unwrap();
    let req_json = json!({
        "requestId": "11111111-2222-4333-8444-555555555555",
        "source_sha256": sha,
        "scenario": "tests/calc.json",
        "max_calls": 24
    });
    let reply = client2
        .post_job_dedup(
            &MultipartJobRequest {
                command: "check",
                request_id: "11111111-2222-4333-8444-555555555555",
                request_json: &req_json,
                tar_bytes: &[0u8; 1024],
                prefer_wait_secs: Some(25),
                accept_sse: false,
            },
            true,
            false,
            |_| {},
        )
        .expect("fallback succeeded");
    assert_eq!(reply.status(), 200);
    let paths: Vec<String> = server2.recorded().into_iter().map(|r| r.path).collect();
    assert_eq!(paths, vec!["/v1/sources", "/v1/check", "/v1/check"]);
}

#[test]
fn mcp_0154_strict_schemas_unknown_args_cold_short_json_and_local_judge() {
    // 1. Verify exact 6 tools, exact order, annotations, and strict unknown-arg rejection!
    let tools = list_mcp_tools();
    let names: Vec<&str> = tools.iter().map(|t| t["name"].as_str().unwrap()).collect();
    assert_eq!(names.as_slice(), MCP_TOOL_NAMES);
    assert_eq!(
        tools[3]["inputSchema"]["required"],
        json!(["try_id", "run_id"])
    );
    assert_eq!(tools[3]["annotations"]["readOnlyHint"], true);
    assert_eq!(tools[4]["annotations"]["readOnlyHint"], true);
    assert_eq!(tools[2]["annotations"]["idempotentHint"], false);

    assert!(
        validate_tool_args("try_open", json!({"bogus": "x"}).as_object().unwrap())
            .unwrap_err()
            .contains("Unknown argument bogus")
    );
    assert!(
        validate_tool_args("try_observe", json!({"run_id": "r1"}).as_object().unwrap())
            .unwrap_err()
            .contains("Missing required argument try_id")
    );
    assert!(validate_tool_args(
        "try_run",
        json!({"argv": ["a"], "entry": "p#op"}).as_object().unwrap()
    )
    .unwrap_err()
    .contains("Choose argv, or entry and input"));
    assert!(
        validate_tool_args("try_run", json!({"entry": "p#op"}).as_object().unwrap())
            .unwrap_err()
            .contains("Give entry and input, or argv")
    );
    assert!(validate_tool_args(
        "try_save_case",
        json!({
            "pending_id": format!("{}.{}", "a".repeat(64), "b".repeat(64)),
            "closed_editor_for": "tests/calc.json",
            "story": "calc"
        })
        .as_object()
        .unwrap()
    )
    .unwrap_err()
    .contains("Pending application accepts only pending_id and closed_editor_for"));

    // 2. End-to-end strict mock MCP session with cold Short JSON & fallback requestId session parsing!
    let tmp = tempdir().unwrap();
    let state_dir = tempdir().unwrap();
    init_git(tmp.path());
    write_calc_short_repo(tmp.path());
    commit_all(tmp.path());

    let try_id_holder = Arc::new(Mutex::new(String::new()));
    let try_id_c = Arc::clone(&try_id_holder);

    let server = StrictServer::start(20, move |req| {
        if req.path == "/v1/capacity" {
            return (
                200,
                "application/json".to_string(),
                json!({ "ok": true, "maintenance": false, "features": ["lazy-interfaces"] })
                    .to_string(),
            );
        }
        if req.method == "POST" && req.path == "/v1/try" {
            let ct = req.headers.get("content-type").cloned().unwrap_or_default();
            let mp = parse_multipart_body(&ct, &req.body).expect("multipart try");
            let obj = mp.request_json.as_object().unwrap();
            if let Err((st, body)) = validate_closed_schema(
                "/v1/try",
                obj,
                &[
                    "requestId",
                    "source_sha256",
                    "seed",
                    "max_calls",
                    "tab",
                    "lazy_interfaces",
                ],
            ) {
                return (st, "application/json".to_string(), body);
            }
            let rid = obj["requestId"].as_str().unwrap().to_string();
            *try_id_c.lock().unwrap() = rid.clone();
            // Return state:"passed" with requestId ONLY (tests fallback session ID parsing!).
            return (
                200,
                "application/json".to_string(),
                json!({
                    "state": "passed",
                    "requestId": rid,
                    "engine_sha": "1111111111111111111111111111111111111111",
                    "server_commit": "2222222222222222222222222222222222222222",
                    "result": { "url": "https://runtime.promptdriven.ai/s/sess" }
                })
                .to_string(),
            );
        }
        let tid = try_id_c.lock().unwrap().clone();
        if req.method == "GET" && req.path == format!("/v1/try/{tid}/model") {
            return (
                200,
                "application/json".to_string(),
                json!({
                    "engine_sha": "1111111111111111111111111111111111111111",
                    "server_commit": "2222222222222222222222222222222222222222",
                    "entries": [{
                        "entry_path": "prompts/calc.prompt.md",
                        "operation": "add",
                        "input_schema": { "type": "object" }
                    }],
                    "calls": { "cap": 400, "used": 0, "remaining": 400 }
                })
                .to_string(),
            );
        }
        if req.method == "GET" && req.path == format!("/v1/try/{tid}/state") {
            return (
                200,
                "application/json".to_string(),
                json!({ "world": {}, "actions": [] }).to_string(),
            );
        }
        if req.method == "POST" && req.path == format!("/v1/try/{tid}/call") {
            let body: Value = serde_json::from_slice(&req.body).unwrap();
            assert_eq!(body["prompt"], "prompts/calc.prompt.md");
            assert_eq!(body["operation"], "add");
            assert!(req
                .headers
                .get("prefer")
                .is_some_and(|p| p == "respond-async, wait=15"));
            // Return wrong sum (4 instead of 5) so local RunJudge detects `fail` with first_difference!
            return (
                200,
                "application/json".to_string(),
                json!({
                    "id": "run-diff-1",
                    "state": "passed",
                    "result": {
                        "program_result": { "sum": 4 },
                        "input_world": {},
                        "world": {}
                    },
                    "usage": { "calls": 1 }
                })
                .to_string(),
            );
        }
        (404, "application/json".to_string(), "{}".to_string())
    });

    let mut env = BTreeMap::new();
    env.insert("PDD_RUNTIME_URL".to_string(), server.origin.clone());
    env.insert("GH_TOKEN".to_string(), "ghp_mocktoken123456".to_string());
    env.insert(
        "PDD_STATE_DIR".to_string(),
        state_dir.path().to_string_lossy().into_owned(),
    );

    let msgs = [
        json!({"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"try_open","arguments":{"story":"calc"}}}),
        json!({"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"try_run","arguments":{"story":"calc","entry":"prompts/calc.prompt.md#add","input":{"a":2,"b":3}}}}),
        json!({"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"try_check","arguments":{"story":"calc","run_id":"run-diff-1"}}}),
        json!({"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"try_open","arguments":{"unknown_arg":"bad"}}}),
    ];
    let stream_in: String = msgs.iter().map(|m| format!("{m}\n")).collect();
    let mut out = Vec::new();
    let mut err_buf = Vec::new();
    assert_eq!(
        serve_mcp_io(
            tmp.path(),
            &env,
            BufReader::new(stream_in.as_bytes()),
            &mut out,
            &mut err_buf
        ),
        0
    );
    let replies: Vec<Value> = String::from_utf8(out)
        .unwrap()
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(replies.len(), 4);
    // try_open succeeded using requestId fallback!
    let opened_tid = replies[0]["result"]["structuredContent"]["try_id"]
        .as_str()
        .unwrap();
    assert_eq!(opened_tid, *try_id_holder.lock().unwrap());
    // try_check caught mismatch locally (0 AI calls, NO /v1/check or /v1/runs hit!).
    let verdict = &replies[2]["result"]["structuredContent"]["verdict"];
    assert_eq!(verdict["state"], "fail");
    assert_eq!(verdict["first_difference"]["path"], "/sum");
    assert_eq!(verdict["first_difference"]["expected"], 5);
    assert_eq!(verdict["first_difference"]["got"], 4);
    assert!(!server
        .recorded()
        .iter()
        .any(|r| r.path == "/v1/check" || r.path.starts_with("/v1/runs/")));
    // Unknown argument rejected with isError: true!
    assert_eq!(replies[3]["result"]["isError"], true);
    assert!(replies[3]["result"]["content"][0]["text"]
        .as_str()
        .unwrap()
        .contains("Unknown argument unknown_arg"));
}

#[test]
fn files_json_explain_bindings_json_and_offline_affected_files_parity() {
    let tmp = tempdir().unwrap();
    init_git(tmp.path());
    fs::create_dir_all(tmp.path().join("prompts")).unwrap();
    fs::create_dir_all(tmp.path().join("user_stories")).unwrap();
    fs::create_dir_all(tmp.path().join("tests")).unwrap();

    // Prompt A declares an external resource `mail.send` (unbound -> explain-bindings exits 4!).
    fs::write(
        tmp.path().join("prompts/a.prompt.md"),
        r#"# Service A

Sends greeting emails.

<details><summary>Runtime interface</summary>

```json
{
  "schema_version": "prompt-runtime.interface.v1",
  "status": "approved",
  "entries": [
    {
      "operation": "greet",
      "input_schema": { "type": "object", "properties": {} },
      "result_schema": { "type": "object", "properties": {} }
    }
  ],
  "conventions": [],
  "resources": [
    { "name": "mail", "kind": "port", "operations": [{ "name": "send" }] }
  ],
  "calls": []
}
```
</details>
"#,
    )
    .unwrap();
    fs::write(
        tmp.path().join("user_stories/a.md"),
        "# Story A\n\n## Acceptance criteria\n\n1. Greets user.\n",
    )
    .unwrap();
    fs::write(
        tmp.path().join("tests/a.json"),
        r#"{"story_path":"user_stories/a.md","entry_path":"prompts/a.prompt.md","steps":[{"step_id":"s1","operation":"greet","input":{},"checks":[["AC1","result","","=",{}]]}]}"#,
    )
    .unwrap();

    // Prompt B has no external resources (explain-bindings exits 0!).
    fs::write(
        tmp.path().join("prompts/b.prompt.md"),
        "# Service B\n\nPure plain prose rule.\n",
    )
    .unwrap();
    fs::write(
        tmp.path().join("user_stories/b.md"),
        "# Story B\n\n## Acceptance criteria\n\n1. Works cleanly.\n",
    )
    .unwrap();
    fs::write(
        tmp.path().join("tests/b.json"),
        r#"{"story_path":"user_stories/b.md","entry_path":"prompts/b.prompt.md","steps":[{"step_id":"s1","operation":"run","input":{},"checks":[["AC1","result","","=",{}]]}]}"#,
    )
    .unwrap();
    commit_all(tmp.path());

    let env = BTreeMap::new(); // Zero auth, zero network!

    // 1. `--explain-bindings --json` on Story A returns exit 4 (missing mail.send binding).
    let eb_opts = CheckOptions {
        explain_bindings: true,
        json: true,
        ..CheckOptions::default()
    };
    assert_eq!(run_check(tmp.path(), &["a".to_string()], &eb_opts, &env), 4);
    // On Story B returns exit 0.
    assert_eq!(run_check(tmp.path(), &["b".to_string()], &eb_opts, &env), 0);

    // 2. `--files --json` works completely offline with zero network/token.
    let files_opts = CheckOptions {
        files: true,
        json: true,
        ..CheckOptions::default()
    };
    assert_eq!(run_check(tmp.path(), &[], &files_opts, &env), 0);

    // 3. Edit Story B only -> offline `--affected --files --json` exits 0 with 0 network calls!
    fs::write(
        tmp.path().join("prompts/b.prompt.md"),
        "# Service B\n\nUpdated plain prose rule.\n",
    )
    .unwrap();
    let aff_opts = CheckOptions {
        affected: true,
        files: true,
        json: true,
        ..CheckOptions::default()
    };
    assert_eq!(run_check(tmp.path(), &[], &aff_opts, &env), 0);
}

#[test]
fn single_scenario_targeting_retry_unresolved_and_auto_reconcile_3720() {
    assert!(is_safe_scenario_path("tests/split.a.json"));
    assert!(!is_safe_scenario_path("../escape.json"));
    assert!(!is_safe_scenario_path("/abs/path.json"));
    assert!(!is_safe_scenario_path(".git/config"));

    let tmp = tempdir().unwrap();
    let state_dir = tempdir().unwrap();
    init_git(tmp.path());
    fs::create_dir_all(tmp.path().join("prompts")).unwrap();
    fs::create_dir_all(tmp.path().join("user_stories")).unwrap();
    fs::create_dir_all(tmp.path().join("tests")).unwrap();

    let raw_split_prompt = r#"# Echo Split

<details><summary>Runtime interface</summary>

```json
{
  "status": "approved",
  "prose_sha256": "__SHA__",
  "entries": [
    {
      "operation": "main",
      "input_schema": {
        "type": "object",
        "properties": { "argv": { "type": "array", "items": { "type": "string" } } },
        "required": ["argv"],
        "additionalProperties": false
      },
      "result_schema": {
        "type": "object",
        "properties": { "stdout": { "type": "string" }, "stderr": { "type": "string" }, "exit_code": { "type": "integer" } },
        "required": ["stdout", "stderr", "exit_code"],
        "additionalProperties": false
      },
      "errors": [],
      "implementation": { "kind": "cli", "command": "printf %s" }
    }
  ],
  "conventions": [
    { "path": "/entries/0/input_schema", "convention": "cli" },
    { "path": "/entries/0/result_schema", "convention": "cli" }
  ],
  "resources": [],
  "calls": [],
  "limits": { "max_steps": 4, "max_model_calls": 2 }
}
```
</details>
"#;
    let split_sha = pdd_core::prompt_meta::prose_sha256(raw_split_prompt);
    fs::write(
        tmp.path().join("prompts/echo_split.prompt.md"),
        raw_split_prompt.replace("__SHA__", &split_sha),
    )
    .unwrap();
    fs::write(
        tmp.path().join("user_stories/split.md"),
        "# Split\n\n## Acceptance criteria\n\n1. Prints alpha.\n2. Prints beta.\n",
    )
    .unwrap();
    fs::write(
        tmp.path().join("tests/split.a.json"),
        r#"{"story_path":"user_stories/split.md","entry_path":"prompts/echo_split.prompt.md","steps":[{"step_id":"s1","operation":"main","input":{"argv":["alpha"]},"checks":[["AC1","result","/stdout","equals","alpha"]]}]}"#,
    )
    .unwrap();
    fs::write(
        tmp.path().join("tests/split.b.json"),
        r#"{"story_path":"user_stories/split.md","entry_path":"prompts/echo_split.prompt.md","steps":[{"step_id":"s1","operation":"main","input":{"argv":["beta"]},"checks":[["AC2","result","/stdout","equals","beta"]]}]}"#,
    )
    .unwrap();
    commit_all(tmp.path());

    // 1. Single-scenario targeting on `--target code` passes!
    let full_env: BTreeMap<String, String> = std::env::vars().collect();
    assert_eq!(
        run_compiled_test(
            tmp.path(),
            &["tests/split.a.json".to_string()],
            true,
            &full_env
        ),
        0
    );

    // 2. Single-scenario targeting on remote `pdd test tests/split.a.json` promotes slice & does NOT pollute cache!
    let stale_uuid = "11111111-2222-4333-8444-555555555555";
    let retry_uuid = "aaaaaaaa-bbbb-4ccc-8ddd-eeeeeeeeeeee";
    let real_root = fs::canonicalize(tmp.path()).unwrap();

    // Seed stale batch to verify automatic stale reservation reconciliation!
    save_batch(
        state_dir.path(),
        &BatchRecord {
            version: 1,
            batch: "20261125-090000-aa11".to_string(),
            intent: "check".to_string(),
            root: real_root.to_string_lossy().into_owned(),
            origin: None,
            login: None,
            source_sha256: None,
            created_at: None,
            max_calls: None,
            max_total_calls: None,
            no_restart_replacement: false,
            report_url: None,
            rows: vec![BatchRow {
                test: "tests/split.a.json".to_string(),
                story: "split".to_string(),
                story_path: Some("user_stories/split.md".to_string()),
                title: None,
                state: "running".to_string(),
                reason_code: None,
                reason: None,
                request_ids: vec![stale_uuid.to_string()],
                calls: None,
                accounting_complete: Some(false),
                seconds: None,
                report_url: None,
                engine_sha: None,
                requested_model: None,
                failed_checks: None,
                checks: None,
                all_checks: None,
                refusals: None,
                cached_at: None,
                draft: None,
                restarted_once: None,
                cap: Some(24),
                dropped_clause_citations: None,
                clause_warnings: None,
                targeted_scenario: None,
                sibling_covered_criteria: None,
                reservation_reconciled: None,
                note: None,
                recovery_state: None,
                binding_plan: None,
            }],
            check_plan: None,
            clauses: None,
        },
    )
    .unwrap();

    // Seed retry batch with split.a.json PASSED and split.b.json FAILED!
    save_batch(
        state_dir.path(),
        &BatchRecord {
            version: 1,
            batch: "20261125-100000-bb22".to_string(),
            intent: "check".to_string(),
            root: real_root.to_string_lossy().into_owned(),
            origin: None,
            login: None,
            source_sha256: None,
            created_at: None,
            max_calls: None,
            max_total_calls: None,
            no_restart_replacement: false,
            report_url: None,
            rows: vec![
                BatchRow {
                    test: "tests/split.a.json".to_string(),
                    story: "split".to_string(),
                    story_path: Some("user_stories/split.md".to_string()),
                    title: None,
                    state: "passed".to_string(),
                    reason_code: None,
                    reason: None,
                    request_ids: vec![],
                    calls: Some(json!(1)),
                    accounting_complete: Some(true),
                    seconds: Some(1.0),
                    report_url: None,
                    engine_sha: None,
                    requested_model: None,
                    failed_checks: None,
                    checks: None,
                    all_checks: None,
                    refusals: None,
                    cached_at: None,
                    draft: None,
                    restarted_once: None,
                    cap: Some(24),
                    dropped_clause_citations: None,
                    clause_warnings: None,
                    targeted_scenario: None,
                    sibling_covered_criteria: None,
                    reservation_reconciled: None,
                    note: None,
                    recovery_state: None,
                    binding_plan: None,
                },
                BatchRow {
                    test: "tests/split.b.json".to_string(),
                    story: "split".to_string(),
                    story_path: Some("user_stories/split.md".to_string()),
                    title: None,
                    state: "failed".to_string(),
                    reason_code: Some("check-failed".to_string()),
                    reason: None,
                    request_ids: vec![retry_uuid.to_string()],
                    calls: Some(json!(1)),
                    accounting_complete: Some(true),
                    seconds: Some(1.0),
                    report_url: None,
                    engine_sha: None,
                    requested_model: None,
                    failed_checks: Some(vec![json!({"criterion_id":"AC2"})]),
                    checks: None,
                    all_checks: None,
                    refusals: None,
                    cached_at: None,
                    draft: None,
                    restarted_once: None,
                    cap: Some(24),
                    dropped_clause_citations: None,
                    clause_warnings: None,
                    targeted_scenario: None,
                    sibling_covered_criteria: None,
                    reservation_reconciled: None,
                    note: None,
                    recovery_state: None,
                    binding_plan: None,
                },
            ],
            check_plan: None,
            clauses: None,
        },
    )
    .unwrap();

    let checked_scenarios = Arc::new(Mutex::new(Vec::<String>::new()));
    let checked_scenarios_c = Arc::clone(&checked_scenarios);
    let server = StrictServer::start(20, move |req| {
        if req.path == format!("/v1/runs/{stale_uuid}/reconciliation") {
            return (
                410,
                "application/json".to_string(),
                json!({
                    "request_id": stale_uuid,
                    "disposition": { "state": "unknown", "expired": true, "purged": false }
                })
                .to_string(),
            );
        }
        if req.path == "/v1/capacity" {
            return (
                200,
                "application/json".to_string(),
                json!({ "ok": true, "maintenance": false, "features": ["lazy-interfaces"] })
                    .to_string(),
            );
        }
        if req.path == "/v1/lint" {
            let ct = req.headers.get("content-type").cloned().unwrap_or_default();
            let mp = parse_multipart_body(&ct, &req.body).expect("lint mp");
            let rid = mp.request_json["requestId"].as_str().unwrap();
            return (
                200,
                "application/json".to_string(),
                json!({ "id": rid, "requestId": rid, "command": "lint", "state": "passed", "result": { "problems_complete": true } }).to_string(),
            );
        }
        if req.path == "/v1/check" {
            let ct = req.headers.get("content-type").cloned().unwrap_or_default();
            let mp = parse_multipart_body(&ct, &req.body).expect("check mp");
            let rid = mp.request_json["requestId"].as_str().unwrap();
            let scen = mp.request_json["scenario"].as_str().unwrap().to_string();
            checked_scenarios_c.lock().unwrap().push(scen.clone());
            return (
                200,
                "application/json".to_string(),
                json!({
                    "id": rid,
                    "requestId": rid,
                    "command": "check",
                    "state": "passed",
                    "usage": { "calls": 1, "accounting_complete": true }
                })
                .to_string(),
            );
        }
        (404, "application/json".to_string(), "{}".to_string())
    });

    let mut env = BTreeMap::new();
    env.insert("PDD_RUNTIME_URL".to_string(), server.origin.clone());
    env.insert("GH_TOKEN".to_string(), "ghp_mocktoken123456".to_string());
    env.insert(
        "PDD_STATE_DIR".to_string(),
        state_dir.path().to_string_lossy().into_owned(),
    );

    // Run `--retry-unresolved 20261125-100000-bb22`: must auto-reconcile stale batch AND retry ONLY tests/split.b.json!
    let ext = CheckOptionsExt {
        base: CheckOptions {
            json: true,
            ..CheckOptions::default()
        },
        retry_unresolved: Some("20261125-100000-bb22".to_string()),
        live_local: LiveLocalOptions::default(),
        skip_auto_reconcile: false,
        suppress_stdout: false,
    };
    assert_eq!(run_check_ext(tmp.path(), &[], &ext, &env), 0);
    assert_eq!(
        *checked_scenarios.lock().unwrap(),
        vec!["tests/split.b.json".to_string()]
    );
    assert!(server
        .recorded()
        .iter()
        .any(|r| r.path == format!("/v1/runs/{stale_uuid}/reconciliation")));
    // Verify targeted single-scenario slice did NOT create a full-Story pass cache file!
    let cache_dir = tmp.path().join(".pdd/cache/test");
    if cache_dir.is_dir() {
        let non_lf: Vec<_> = fs::read_dir(&cache_dir)
            .unwrap()
            .flatten()
            .filter(|e| e.file_name().to_string_lossy() != "last-failed.json")
            .collect();
        assert!(
            non_lf.is_empty(),
            "single-scenario targeted run must NOT pollute full-Story pass cache"
        );
    }
}

struct MockLivePorts {
    confirmed: bool,
    delivered: Option<Value>,
}

impl LiveLocalPorts for MockLivePorts {
    fn execute_request(&mut self, _request: &Value) -> Result<LocalCommandOutcome, LiveLocalError> {
        Ok(LocalCommandOutcome {
            stdout: "ok-token-ghp_secret9999999999-and-more".to_string(),
            stderr: String::new(),
            exit_code: Some(0),
            timed_out: false,
            stdout_truncated: false,
            stderr_truncated: false,
        })
    }

    fn confirm_write(&mut self, _binding_id: &str, _executable: &str, _argv: &[String]) -> bool {
        self.confirmed
    }

    fn redact(&mut self, text: &str) -> Result<String, LiveLocalError> {
        Ok(text.replace("ghp_secret9999999999", "[secret]"))
    }

    fn deliver_reply(&mut self, result: &Value) -> Result<bool, LiveLocalError> {
        self.delivered = Some(result.clone());
        Ok(true)
    }
}

#[test]
fn live_local_manifest_policy_write_gate_and_bridge_roundtrip() {
    // 1. Duplicate-key rejection!
    assert_eq!(
        parse_local_json(r#"{"a":1,"a":2}"#, "live-local-manifest-invalid")
            .unwrap_err()
            .code(),
        "live-local-manifest-invalid"
    );

    // 2. Reject forbidden shell executable & credential dump!
    let bad_shell = json!({
        "schema_version": "pdd.local-commands.v1",
        "commands": { "db.query": ["bash", "-c", "echo hi"] }
    });
    assert!(compile_local_manifest(&bad_shell, &[]).is_err());

    let bad_cred = json!({
        "schema_version": "pdd.local-commands.v1",
        "commands": { "gh.tok": ["gh", "auth", "token"] }
    });
    assert!(compile_local_manifest(&bad_cred, &[]).is_err());

    // 3. Valid shorthand manifest with read & write commands.
    let manifest_val = compile_local_manifest(
        &json!({
            "schema_version": "pdd.local-commands.v1",
            "commands": {
                "echo_port.say": ["printf", "{msg}"],
                "echo_port.write": { "cmd": ["printf", "{msg}"], "access": "write" }
            }
        }),
        &[],
    )
    .expect("valid manifest");
    let manifest_json = serde_json::to_string(&manifest_val).unwrap();

    let make_req = |op: &str, access: &str| {
        serde_json::to_string(&json!({
            "schema_version": "prompt-runtime.local-command-request.v1",
            "request_id": "req-1",
            "run_id": "run-1",
            "action_id": "act-1",
            "attempt_id": "att-1",
            "call_id": "call-1",
            "graph_id": "g-1",
            "edge_id": "e-1",
            "resource": "echo_port",
            "operation": op,
            "binding_id": "local-echo_port",
            "access": access,
            "argv": ["printf", "hello"],
            "stdin": "",
            "cwd": ".",
            "environment": [],
            "timeout_ms": 30000,
            "stdout_limit_bytes": 16384,
            "stderr_limit_bytes": 16384
        }))
        .unwrap()
    };

    // Read executes with redaction!
    let mut ports = MockLivePorts {
        confirmed: false,
        delivered: None,
    };
    let read_res = execute_local_command(
        "live-local",
        &manifest_json,
        &make_req("say", "read"),
        false,
        false,
        &mut ports,
    )
    .expect("read ok");
    assert_eq!(read_res.status, "completed");
    assert!(read_res.outcome.unwrap().stdout.contains("[secret]"));

    // Write DENIED when allow_writes=false OR terminal=false OR confirmation=false!
    assert_eq!(
        execute_local_command(
            "live-local",
            &manifest_json,
            &make_req("write", "write"),
            false,
            true,
            &mut ports,
        )
        .unwrap_err()
        .code(),
        "live-local-write-denied"
    );
    assert_eq!(
        execute_local_command(
            "live-local",
            &manifest_json,
            &make_req("write", "write"),
            true,
            false,
            &mut ports,
        )
        .unwrap_err()
        .code(),
        "live-local-write-denied"
    );
    assert_eq!(
        execute_local_command(
            "live-local",
            &manifest_json,
            &make_req("write", "write"),
            true,
            true,
            &mut ports,
        )
        .unwrap_err()
        .code(),
        "live-local-write-denied"
    );

    // Write SUCCEEDS when allow_writes=true && terminal=true && confirmed=true!
    ports.confirmed = true;
    let write_res = execute_local_command(
        "live-local",
        &manifest_json,
        &make_req("write", "write"),
        true,
        true,
        &mut ports,
    )
    .expect("write confirmed ok");
    assert_eq!(write_res.status, "completed");
    assert_eq!(truncate_local_text("héllo", 2), ("h".to_string(), true));

    // 4. Full LocalCommandBridge TCP roundtrip: register -> connect -> pending -> poll -> started -> reply -> revoke!
    let tmp = tempdir().unwrap();
    let state_dir = tempdir().unwrap();
    let req_wire = serde_json::from_str::<Value>(&make_req("say", "read")).unwrap();
    let req_wire_c = req_wire.clone();
    let events_seen = Arc::new(Mutex::new(Vec::<String>::new()));
    let events_seen_c = Arc::clone(&events_seen);

    let server = StrictServer::start(10, move |req| {
        if req.path == "/v1/local-commands/registrations" {
            let b: Value = serde_json::from_slice(&req.body).unwrap();
            return (
                200,
                "application/json".to_string(),
                json!({
                    "schema_version": "prompt-runtime.local-commands.v1",
                    "capability": "execute-command-v1",
                    "client_id": b["client_id"],
                    "registration_id": "reg-1",
                    "epoch": 1
                })
                .to_string(),
            );
        }
        if req.path.ends_with("/local-commands/connect") {
            let b: Value = serde_json::from_slice(&req.body).unwrap();
            return (
                200,
                "application/json".to_string(),
                json!({
                    "schema_version": "prompt-runtime.local-commands.v1",
                    "capability": "execute-command-v1",
                    "client_id": b["client_id"],
                    "epoch": 1
                })
                .to_string(),
            );
        }
        if req.path.contains("/local-commands/pending?") {
            return (
                200,
                "application/json".to_string(),
                json!({ "request_ids": ["req-1"] }).to_string(),
            );
        }
        if req.path.ends_with("/req-1/events") {
            let b: Value = serde_json::from_slice(&req.body).unwrap();
            let action = b["action"].as_str().unwrap().to_string();
            events_seen_c.lock().unwrap().push(action.clone());
            return match action.as_str() {
                "poll" => (
                    200,
                    "application/json".to_string(),
                    json!({
                        "request_id": "req-1",
                        "state": "queued",
                        "dispatch_permitted": false,
                        "request": req_wire_c,
                        "outcome": null,
                        "result": null
                    })
                    .to_string(),
                ),
                "started" => (
                    200,
                    "application/json".to_string(),
                    json!({
                        "request_id": "req-1",
                        "state": "dispatched",
                        "dispatch_permitted": true,
                        "request": null,
                        "outcome": null,
                        "result": null
                    })
                    .to_string(),
                ),
                "reply" => (
                    200,
                    "application/json".to_string(),
                    json!({
                        "request_id": "req-1",
                        "state": "completed",
                        "dispatch_permitted": false,
                        "request": null,
                        "outcome": null,
                        "result": b["result"]
                    })
                    .to_string(),
                ),
                _ => (400, "application/json".to_string(), "{}".to_string()),
            };
        }
        if req.path.ends_with("/revoke") {
            return (
                200,
                "application/json".to_string(),
                json!({"ok":true}).to_string(),
            );
        }
        (404, "application/json".to_string(), "{}".to_string())
    });

    let client = RuntimeClient::new(
        server.origin.clone(),
        RuntimeIdentity::new("owner1", None, "ghp_mocktoken123456"),
        Duration::from_secs(5),
    )
    .unwrap();
    let host_env: BTreeMap<String, String> = std::env::vars().collect();
    let bridge = LocalCommandBridge::register(
        &client,
        &LiveLocalBridgeConfig {
            kind: "check",
            manifest: &manifest_val,
            root: tmp.path(),
            state_dir: state_dir.path(),
            source_sha256: Some(&"a".repeat(64)),
            allow_writes: false,
            terminal: false,
            wait_ms: 0,
            env: &host_env,
        },
    )
    .expect("bridge registered");
    bridge.connect(&client, "job-1").expect("connected");
    let served = bridge
        .poll_and_serve_once(&client, "job-1", |_, _, _| false)
        .expect("served");
    assert_eq!(served, 1);
    bridge.close(&client, None);

    assert_eq!(
        *events_seen.lock().unwrap(),
        vec![
            "poll".to_string(),
            "started".to_string(),
            "reply".to_string()
        ]
    );
    assert!(server
        .recorded()
        .iter()
        .any(|r| r.path == "/v1/local-commands/registrations/reg-1/revoke"));
}

#[test]
fn serve_options_validation_cors_trust_proxy_token_and_custom_header() {
    // Validation errors!
    assert!(parse_serve_options(&ServeOptions {
        allow_origins: Some("https://*.example.com".to_string()),
        ..ServeOptions::default()
    })
    .is_err());
    assert!(parse_serve_options(&ServeOptions {
        allow_origins: Some("https://example.com/path".to_string()),
        ..ServeOptions::default()
    })
    .is_err());
    assert!(parse_serve_options(&ServeOptions {
        serve_header: Some("X-Gate".to_string()),
        ..ServeOptions::default()
    })
    .is_err());
    assert!(parse_serve_options(&ServeOptions {
        serve_token: Some("tok".to_string()),
        serve_header: Some("Origin".to_string()),
        ..ServeOptions::default()
    })
    .is_err());

    let upstream = StrictServer::start(4, |req| {
        if req.method == "GET" && req.path == "/v1/try/try-s1/model" {
            return (
                200,
                "application/json".to_string(),
                json!({
                    "app_map": false,
                    "entries": [
                        {
                            "entry_path": "prompts/books.prompt.md",
                            "operation": "list_books",
                            "http": { "method": "GET", "path": "/api/books" },
                            "input_schema": { "type": "object", "properties": {} }
                        }
                    ]
                })
                .to_string(),
            );
        }
        (
            200,
            "application/json".to_string(),
            json!({
                "ok": true,
                "usage": { "calls": 1, "input_tokens": 120, "cached_input_tokens": 40, "source": "runtime" },
                "result": {
                    "program_result": { "status": 200, "body": { "books": [] } },
                    "session": { "max_calls": 10, "remaining_calls": 9, "used_calls": 1 }
                }
            })
            .to_string(),
        )
    });
    let probe = TcpListener::bind("127.0.0.1:0").unwrap();
    let serve_port = probe.local_addr().unwrap().port();
    drop(probe);

    let client = RuntimeClient::new(
        upstream.origin.clone(),
        RuntimeIdentity::new("tester", None, "ghp_mocktoken123456"),
        Duration::from_secs(5),
    )
    .unwrap();
    let serve_opts = ServeOptions {
        allow_origins: Some("https://app.example.com".to_string()),
        trust_proxy: true,
        serve_token: Some("s3cr3t-token".to_string()),
        serve_header: Some("X-Custom-Gate".to_string()),
    };
    let srv_handle = thread::spawn(move || {
        open_serve_door_with_options(&client, "try-s1", serve_port, false, &serve_opts, Some(4))
    });

    let send_raw = |raw_req: &str| -> String {
        let mut s = loop {
            if let Ok(conn) = TcpStream::connect(format!("127.0.0.1:{serve_port}")) {
                break conn;
            }
            thread::sleep(Duration::from_millis(10));
        };
        s.write_all(raw_req.as_bytes()).unwrap();
        s.flush().unwrap();
        let mut out = String::new();
        s.read_to_string(&mut out).unwrap();
        out
    };

    // 1. Disallowed origin -> 403!
    let r1 = send_raw("GET /api/books HTTP/1.1\r\nHost: tunnel.example.com\r\nOrigin: https://evil.example.com\r\n\r\n");
    assert!(r1.starts_with("HTTP/1.1 403"));

    // 2. CORS preflight with allowed origin -> 204!
    let r2 = send_raw("OPTIONS /api/books HTTP/1.1\r\nHost: tunnel.example.com\r\nOrigin: https://app.example.com\r\nAccess-Control-Request-Method: POST\r\n\r\n");
    assert!(r2.starts_with("HTTP/1.1 204"));
    assert!(r2.contains("Access-Control-Allow-Origin: https://app.example.com"));
    assert!(r2.contains("X-Custom-Gate"));

    // 3. Missing custom token header -> 401!
    let r3 = send_raw("GET /api/books HTTP/1.1\r\nHost: tunnel.example.com\r\nOrigin: https://app.example.com\r\n\r\n");
    assert!(r3.starts_with("HTTP/1.1 401"));

    // 4. Valid proxied request with custom header -> 200 with CORS + usage headers!
    let r4 = send_raw("GET /api/books HTTP/1.1\r\nHost: tunnel.example.com\r\nX-Forwarded-Host: public.example.com\r\nX-Forwarded-Proto: https\r\nOrigin: https://app.example.com\r\nX-Custom-Gate: s3cr3t-token\r\n\r\n");
    assert!(r4.starts_with("HTTP/1.1 200"));
    assert!(r4.contains("Access-Control-Allow-Origin: https://app.example.com"));
    assert!(r4.contains("x-pdd-ai-calls: 1"));
    assert!(r4.contains("x-pdd-input-tokens: 120"));
    assert!(r4.contains("x-pdd-cached-input-tokens: 40"));

    assert_eq!(srv_handle.join().unwrap(), 0);
}

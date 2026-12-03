//! Regression tests for `pdd-runtime`:
//! - `clause_table` accepted (keeps citations) and HTTP 400 `invalid-request` clean fallback retry
//! - `--journeys --files --json` exit 2 when no root product journeys exist
//! - Read-only `saved_story_evidence` reader (`PDD_STATE_DIR/batches/`, per-story snapshots,
//!   zero `PDD_RUNTIME_URL` validation, zero state mutations).

use pdd_runtime::check::{run_check, CheckOptions};
use pdd_runtime::client::archive::{capture_source, CaptureSourceOptions};
use pdd_runtime::client::clauses::extract_prompt_clauses;
use pdd_runtime::client::saved_evidence::{read_saved_story_evidence, SavedStoryEvidenceInput};
use pdd_runtime::client::state::{load_batch, load_repo_state};
use serde_json::{json, Value};
use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpListener;
use std::path::Path;
use std::process::Command;
use std::sync::{Arc, Mutex};
use std::thread;
use tempfile::tempdir;

#[derive(Debug, Clone)]
struct MockReq {
    method: String,
    path: String,
    headers: HashMap<String, String>,
    body: Vec<u8>,
}

fn parse_multipart_request_json(content_type: &str, body: &[u8]) -> Result<Value, String> {
    let boundary = content_type
        .split(';')
        .find_map(|p| p.trim().strip_prefix("boundary="))
        .ok_or_else(|| format!("missing multipart boundary in {content_type}"))?;
    let delim = format!("--{boundary}");
    let delim_bytes = delim.as_bytes();
    let mut positions = Vec::new();
    let mut idx = 0usize;
    while idx + delim_bytes.len() <= body.len() {
        if &body[idx..idx + delim_bytes.len()] == delim_bytes {
            positions.push(idx);
            idx += delim_bytes.len();
        } else {
            idx += 1;
        }
    }
    for win in positions.windows(2) {
        let start = win[0] + delim_bytes.len();
        let end = win[1];
        if start + 2 > end || &body[start..start + 2] == b"--" {
            continue;
        }
        let part = &body[start..end];
        let part = part.strip_prefix(b"\r\n").unwrap_or(part);
        let part = part.strip_suffix(b"\r\n").unwrap_or(part);
        let Some(sep) = part.windows(4).position(|w| w == b"\r\n\r\n") else {
            continue;
        };
        let hdr = String::from_utf8_lossy(&part[..sep]);
        if hdr.contains("name=\"request\"") {
            return serde_json::from_slice(&part[sep + 4..]).map_err(|e| e.to_string());
        }
    }
    Err("missing request part".to_string())
}

struct MockRuntimeServer {
    origin: String,
}

impl MockRuntimeServer {
    fn start<F>(max_requests: usize, handler: F) -> Self
    where
        F: Fn(&MockReq) -> (u16, String, String) + Send + Sync + 'static,
    {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind mock server");
        let port = listener.local_addr().unwrap().port();
        let origin = format!("http://127.0.0.1:{port}");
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
                let req = MockReq {
                    method,
                    path,
                    headers,
                    body,
                };
                let (status, ct, resp_body) = h(&req);
                let resp = format!(
                    "HTTP/1.1 {status} OK\r\nContent-Type: {ct}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{resp_body}",
                    resp_body.len()
                );
                let _ = stream.write_all(resp.as_bytes());
                let _ = stream.flush();
            }
        });
        Self { origin }
    }
}

fn init_calc_repo(root: &Path) {
    for args in [
        &["init", "-q"][..],
        &["config", "user.email", "test@example.com"][..],
        &["config", "user.name", "Test User"][..],
    ] {
        assert!(Command::new("git")
            .args(args)
            .current_dir(root)
            .status()
            .unwrap()
            .success());
    }
    fs::create_dir_all(root.join("prompts")).unwrap();
    fs::create_dir_all(root.join("user_stories")).unwrap();
    fs::create_dir_all(root.join("tests")).unwrap();
    fs::write(
        root.join("prompts/calc.prompt.md"),
        r#"# Calculator

## Rules

Always return the exact arithmetic sum of `a` and `b`.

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
    for args in [&["add", "-A"][..], &["commit", "-q", "-m", "init"][..]] {
        assert!(Command::new("git")
            .args(args)
            .current_dir(root)
            .status()
            .unwrap()
            .success());
    }
}

#[test]
fn clause_table_accepted_keeps_citations_and_falls_back_on_http_400_invalid_request() {
    let tmp = tempdir().unwrap();
    init_calc_repo(tmp.path());

    let prompt_src = fs::read_to_string(tmp.path().join("prompts/calc.prompt.md")).unwrap();
    let expected_clauses = extract_prompt_clauses("prompts/calc.prompt.md", &prompt_src);
    assert!(!expected_clauses.is_empty());
    let first_clause_id = expected_clauses[0].id.clone();

    // (a) Server accepts clause_table -> sends clause_table once and keeps citations.
    {
        let state_dir = tempdir().unwrap();
        let check_reqs: Arc<Mutex<Vec<Value>>> = Arc::new(Mutex::new(Vec::new()));
        let check_reqs_c = Arc::clone(&check_reqs);
        let clause_id_c = first_clause_id.clone();

        let server = MockRuntimeServer::start(10, move |req| {
            if req.method == "GET" && req.path == "/v1/capacity" {
                return (
                    200,
                    "application/json".to_string(),
                    json!({
                        "ok": true,
                        "maintenance": false,
                        "engine_sha": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
                        "features": ["lint-tests", "clause-citations-v1"]
                    })
                    .to_string(),
                );
            }
            if req.method == "POST" && req.path == "/v1/lint" {
                let ct = req.headers.get("content-type").cloned().unwrap_or_default();
                let body_json = parse_multipart_request_json(&ct, &req.body).unwrap();
                let rid = body_json["requestId"].as_str().unwrap().to_string();
                return (
                    200,
                    "application/json".to_string(),
                    json!({
                        "id": rid,
                        "requestId": rid,
                        "command": "lint",
                        "state": "passed",
                        "result": { "ok": true, "problems_complete": true, "problems": [] }
                    })
                    .to_string(),
                );
            }
            if req.method == "POST" && req.path == "/v1/check" {
                let ct = req.headers.get("content-type").cloned().unwrap_or_default();
                let body_json = parse_multipart_request_json(&ct, &req.body).unwrap();
                let rid = body_json["requestId"].as_str().unwrap().to_string();
                check_reqs_c.lock().unwrap().push(body_json);
                return (
                    200,
                    "application/json".to_string(),
                    json!({
                        "id": rid,
                        "requestId": rid,
                        "command": "check",
                        "state": "failed",
                        "usage": { "calls": 1, "accounting_complete": true },
                        "result": {
                            "report": {
                                "steps": [{ "step_id": "s1", "clauses": [clause_id_c] }]
                            },
                            "checks": [{
                                "criterion_id": "AC1",
                                "step_id": "s1",
                                "status": "failed",
                                "target": "result",
                                "path": "/sum",
                                "op": "equals",
                                "expected": 5,
                                "actual": 4
                            }]
                        }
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

        let opts = CheckOptions {
            fresh: true,
            poll_ms: Some(10),
            ..CheckOptions::default()
        };
        assert_eq!(run_check(tmp.path(), &[], &opts, &env), 1);

        let sent = check_reqs.lock().unwrap().clone();
        assert_eq!(sent.len(), 1, "must send POST /v1/check exactly once");
        assert!(sent[0].get("clause_table").is_some());

        let repo_state = load_repo_state(state_dir.path(), &fs::canonicalize(tmp.path()).unwrap());
        let batch_id = repo_state.last_batch.expect("batch saved");
        let batch = load_batch(state_dir.path(), &batch_id).expect("load batch");
        let cites = batch.rows[0].failed_checks.as_ref().unwrap()[0]["clauses"]
            .as_array()
            .unwrap();
        assert_eq!(cites.len(), 1);
        assert_eq!(cites[0]["id"], first_clause_id);
    }

    // (b) Server returns HTTP 400 invalid-request on clause_table -> retries ONCE without
    //     clause_table using a fresh requestId and completes with `passed`.
    {
        let state_dir = tempdir().unwrap();
        let check_reqs: Arc<Mutex<Vec<Value>>> = Arc::new(Mutex::new(Vec::new()));
        let check_reqs_c = Arc::clone(&check_reqs);
        let accepted_rid: Arc<Mutex<String>> = Arc::new(Mutex::new(String::new()));
        let accepted_rid_c = Arc::clone(&accepted_rid);

        let server = MockRuntimeServer::start(12, move |req| {
            if req.method == "GET" && req.path == "/v1/capacity" {
                return (
                    200,
                    "application/json".to_string(),
                    json!({
                        "ok": true,
                        "maintenance": false,
                        "engine_sha": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
                        "features": ["lint-tests", "clause-citations-v1"]
                    })
                    .to_string(),
                );
            }
            if req.method == "POST" && req.path == "/v1/lint" {
                let ct = req.headers.get("content-type").cloned().unwrap_or_default();
                let body_json = parse_multipart_request_json(&ct, &req.body).unwrap();
                let rid = body_json["requestId"].as_str().unwrap().to_string();
                return (
                    200,
                    "application/json".to_string(),
                    json!({
                        "id": rid,
                        "requestId": rid,
                        "command": "lint",
                        "state": "passed",
                        "result": { "ok": true, "problems_complete": true, "problems": [] }
                    })
                    .to_string(),
                );
            }
            if req.method == "POST" && req.path == "/v1/check" {
                let ct = req.headers.get("content-type").cloned().unwrap_or_default();
                let body_json = parse_multipart_request_json(&ct, &req.body).unwrap();
                let has_clause_table = body_json.get("clause_table").is_some();
                let rid = body_json["requestId"].as_str().unwrap().to_string();
                check_reqs_c.lock().unwrap().push(body_json);
                if has_clause_table {
                    return (
                        400,
                        "application/json".to_string(),
                        json!({
                            "state": "refused",
                            "job_created": true,
                            "error": { "code": "invalid-request" }
                        })
                        .to_string(),
                    );
                }
                *accepted_rid_c.lock().unwrap() = rid.clone();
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
            if req.method == "GET" && req.path.starts_with("/v1/runs/") {
                let rid = accepted_rid_c.lock().unwrap().clone();
                assert_eq!(req.path, format!("/v1/runs/{rid}"));
                return (
                    200,
                    "application/json".to_string(),
                    json!({
                        "id": rid,
                        "requestId": rid,
                        "command": "check",
                        "state": "passed",
                        "usage": { "calls": 1, "accounting_complete": true },
                        "result": {
                            "checks": [{
                                "criterion_id": "AC1",
                                "step_id": "s1",
                                "status": "passed",
                                "passed": true
                            }]
                        }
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

        let opts = CheckOptions {
            fresh: true,
            poll_ms: Some(10),
            ..CheckOptions::default()
        };
        assert_eq!(run_check(tmp.path(), &[], &opts, &env), 0);

        let sent = check_reqs.lock().unwrap().clone();
        assert_eq!(
            sent.len(),
            2,
            "must send initial + single retry POST /v1/check"
        );
        assert!(sent[0].get("clause_table").is_some());
        assert!(sent[1].get("clause_table").is_none());
        let first_id = sent[0]["requestId"].as_str().unwrap();
        let retry_id = sent[1]["requestId"].as_str().unwrap();
        assert_ne!(first_id, retry_id, "retry must use a fresh requestId");

        let repo_state = load_repo_state(state_dir.path(), &fs::canonicalize(tmp.path()).unwrap());
        let batch_id = repo_state.last_batch.expect("batch saved");
        let batch = load_batch(state_dir.path(), &batch_id).expect("load batch");
        assert_eq!(batch.rows[0].state, "passed");
        assert_eq!(batch.rows[0].request_ids, vec![first_id, retry_id]);
    }
}

#[test]
fn journeys_files_exits_2_without_root_journeys_and_saved_evidence_enforces_owner_rules() {
    let tmp = tempdir().unwrap();
    init_calc_repo(tmp.path());

    // 1. `--journeys --files --json` exits 2 when no root product journeys exist.
    let opts = CheckOptions {
        journeys: Some(None),
        files: true,
        json: true,
        ..CheckOptions::default()
    };
    let env = BTreeMap::new();
    assert_eq!(run_check(tmp.path(), &[], &opts, &env), 2);

    // 2. Nonexistent PDD_STATE_DIR stays absent even with invalid PDD_RUNTIME_URL.
    let sandbox = tempdir().unwrap();
    let absent_state = sandbox.path().join("does-not-exist");
    let mut reader_env = BTreeMap::new();
    reader_env.insert(
        "PDD_STATE_DIR".to_string(),
        absent_state.to_string_lossy().into_owned(),
    );
    reader_env.insert(
        "PDD_RUNTIME_URL".to_string(),
        "invalid-reader-must-not-resolve-runtime".to_string(),
    );
    let empty_res = read_saved_story_evidence(
        &SavedStoryEvidenceInput {
            root: tmp.path(),
            comparison_root: Some(tmp.path()),
            any_root: false,
            limit: None,
        },
        &reader_env,
    );
    assert!(empty_res.stories.is_empty());
    assert!(empty_res.warnings.is_empty());
    assert!(!absent_state.exists());

    // 3. Saved check batch with per-story contract_snapshots marks only edited story stale,
    //    and rejects lint-only / mismatched / partial criteria batches.
    let real_repo = fs::canonicalize(tmp.path()).unwrap();
    let cap = capture_source(
        &real_repo,
        &CaptureSourceOptions {
            tests: Some(&["tests/calc.json".to_string()]),
            extra_paths: &[],
            extra_files: &[],
            app_map: None,
            exclude_fixture_projects: false,
        },
    )
    .unwrap();
    let snap_files: Vec<Value> = cap
        .sources()
        .iter()
        .map(|f| json!({ "path": f.path(), "sha256": f.sha256() }))
        .collect();

    let batch_id = "20261030-120000-ab12";
    let batch_dir = sandbox.path().join("state/batches").join(batch_id);
    fs::create_dir_all(&batch_dir).unwrap();
    let req_id = "11111111-1111-4111-8111-111111111111";
    let receipt = json!({
        "requestId": req_id,
        "id": req_id,
        "command": "check",
        "state": "passed",
        "usage": { "calls": 1 },
        "result": {
            "exitCode": 0,
            "refusals": [],
            "report": {
                "criterion_results": [{ "criterion_id": "AC1", "status": "passed" }],
                "samples": [{
                    "sample": 1,
                    "steps": [{ "step_id": "s1", "checks": [{ "criterion_id": "AC1", "passed": true }] }]
                }]
            }
        }
    });
    fs::write(
        batch_dir.join(format!("{req_id}.json")),
        serde_json::to_string(&receipt).unwrap(),
    )
    .unwrap();
    fs::write(
        batch_dir.join("batch.json"),
        serde_json::to_string(&json!({
            "version": 1,
            "batch": batch_id,
            "root": real_repo.to_string_lossy(),
            "intent": "check",
            "created_at": "2026-10-30T12:00:00.000Z",
            "source_sha256": cap.sha256(),
            "contract_snapshots": [{
                "story_path": "user_stories/calc.md",
                "tests": ["tests/calc.json"],
                "files": snap_files,
                "references": []
            }],
            "rows": [{
                "story": "user_stories/calc.md",
                "test": "tests/calc.json",
                "request_ids": [req_id],
                "state": "passed",
                "ended_at": 2000,
                "criteria_total": 1,
                "criterion_texts": { "AC1": "Adding 2 and 3 returns 5." },
                "steps": [{ "step_id": "s1", "entry_path": "prompts/calc.prompt.md", "operation": "add", "checks": [{ "criterion_id": "AC1" }] }]
            }]
        }))
        .unwrap(),
    )
    .unwrap();

    reader_env.insert(
        "PDD_STATE_DIR".to_string(),
        sandbox.path().join("state").to_string_lossy().into_owned(),
    );
    let current = read_saved_story_evidence(
        &SavedStoryEvidenceInput {
            root: &real_repo,
            comparison_root: Some(&real_repo),
            any_root: false,
            limit: None,
        },
        &reader_env,
    );
    assert_eq!(current.stories.len(), 1);
    assert!(current.stories[0].pass);
    assert!(current.stories[0].current);
    assert!(current.warnings.is_empty());

    // Edit story -> becomes pass=true, current=false (stale).
    fs::write(
        real_repo.join("user_stories/calc.md"),
        "# Calc\n\nModified.\n\n## Acceptance criteria\n\n1. Adding 2 and 3 returns 5.\n",
    )
    .unwrap();
    let stale = read_saved_story_evidence(
        &SavedStoryEvidenceInput {
            root: &real_repo,
            comparison_root: Some(&real_repo),
            any_root: false,
            limit: None,
        },
        &reader_env,
    );
    assert_eq!(stale.stories.len(), 1);
    assert!(stale.stories[0].pass);
    assert!(!stale.stories[0].current);
}

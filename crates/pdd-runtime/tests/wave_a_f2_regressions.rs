//! Comprehensive Fix Wave A Worker `f2-runtime-graph` regression tests covering EVERY assigned
//! P0, P1, and P2 defect across `crates/pdd-runtime/`:
//! - P0-03: Batch & receipt reconciliation (`complete_dispatched`, `#144` `complete_zero`, `not_started`, 410)
//! - P0-04 + P1-8: MCP `try_run` 202 envelope unwrap, `try_save_case` Short JSON cleanliness, `try_observe` schema & guards
//! - P0-07: `--live-local` Try servicing, real `simulated_resources`, 10s background heartbeat, `ownerCheck()`, SIGINT cancel
//! - P0-08: `--serve` `#143` implicit HTML Screen Stories, `/model`, `SCREEN_CSP`, `:param`, CSRF, EOF, >4 MiB 413
//! - P0-09 + R-12 + R-08: Per-story `dependency_closure`, `affected_stories` ordering, story markdown links, empty-repo exit 2
//! - P1-4: Fail-closed Gemini deny-all policy write
//! - P1-6: `#3703` single-scenario targeting cache, per-story hash key, `required_calls <= max_calls`, identity/nondeterminism
//! - P1-7: Fail-closed remote lint when both `lint.complete` & `problems_complete` are null/missing, `compatibility`, `inspect_program`
//! - P1-10: Inline `$contract`/`$seed`/`$simulation` collection & expansion
//! - P1-11 + P1-16 + P1-18 + R-14 + R-16 + P2-1 + P2-2: SSE early-stop & idle timeout, adaptive polling, AIMD concurrency,
//!   single total deadline on `/v1/version`, `clause_table` bridge re-register, `--request <UUID>`, unreachable runtime JSON exit 4.

use pdd_core::discovery::discover_project;
use pdd_runtime::ai_lint::prepare_readonly_sandbox;
use pdd_runtime::check::binding_plan::build_binding_plan;
use pdd_runtime::check::concurrency::{
    declaration_cache_eligibility, pass_identity_is_valid, pass_satisfies_max_calls,
    run_request_mode, AdaptiveConcurrency,
};
use pdd_runtime::check::outcome::{lint_fail_closed, LintFailClosedKind};
use pdd_runtime::check::reconcile::{project_check_reconciliation, reconcile_check_batch};
use pdd_runtime::check::{run_check, run_check_ext, CheckOptions, CheckOptionsExt};
use pdd_runtime::client::archive::{
    capture_source, compute_story_dependency_closure, CaptureSourceOptions,
};
use pdd_runtime::client::auth::RuntimeIdentity;
use pdd_runtime::client::contract_refs::{expand_source, ExpandFormat};
use pdd_runtime::client::state::{load_batch, save_batch, BatchRecord, BatchRow};
use pdd_runtime::client::{adaptive_poll_ms, parse_sse_stream_with_idle_timeout, RuntimeClient};
use pdd_runtime::direct::doors::{open_serve_door_with_options, SCREEN_CSP};
use pdd_runtime::direct::program::inspect_program;
use pdd_runtime::direct::serve_config::ServeOptions;
use pdd_runtime::direct::{
    is_interface_html_screen_prompt, run_try_ext, TryOptions, TryOptionsExt,
};
use pdd_runtime::live_local::bridge::{LiveLocalBridgeConfig, LocalCommandBridge};
use pdd_runtime::live_local::{compile_local_manifest, LiveLocalOptions};
use pdd_runtime::serve_mcp_io;
use serde_json::{json, Value};
use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::Path;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};
use tempfile::tempdir;

#[derive(Debug, Clone)]
struct RecordedHttp {
    method: String,
    path: String,
    headers: HashMap<String, String>,
    body: Vec<u8>,
}

struct TestHttpServer {
    origin: String,
    recorded: Arc<Mutex<Vec<RecordedHttp>>>,
}

impl TestHttpServer {
    fn start<F>(max_requests: usize, handler: F) -> Self
    where
        F: Fn(&RecordedHttp) -> (u16, String, String) + Send + Sync + 'static,
    {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        let origin = format!("http://127.0.0.1:{port}");
        let recorded = Arc::new(Mutex::new(Vec::new()));
        let rec_c = Arc::clone(&recorded);
        let h = Arc::new(handler);

        thread::spawn(move || {
            for _ in 0..max_requests {
                let Ok((mut stream, _)) = listener.accept() else {
                    break;
                };
                let rec_t = Arc::clone(&rec_c);
                let h_t = Arc::clone(&h);
                thread::spawn(move || {
                    let mut reader = BufReader::new(&stream);
                    let mut first = String::new();
                    if reader.read_line(&mut first).is_err() || first.trim().is_empty() {
                        return;
                    }
                    let parts: Vec<&str> = first.split_whitespace().collect();
                    let method = parts.first().copied().unwrap_or("GET").to_string();
                    let path = parts.get(1).copied().unwrap_or("/").to_string();
                    let mut headers = HashMap::new();
                    let mut cl = 0usize;
                    let mut line = String::new();
                    while reader.read_line(&mut line).unwrap_or(0) > 0 {
                        let t = line.trim();
                        if t.is_empty() {
                            break;
                        }
                        if let Some((k, v)) = t.split_once(':') {
                            let low = k.trim().to_ascii_lowercase();
                            let val = v.trim().to_string();
                            if low == "content-length" {
                                cl = val.parse().unwrap_or(0);
                            }
                            headers.insert(low, val);
                        }
                        line.clear();
                    }
                    let mut body = vec![0u8; cl];
                    if cl > 0 {
                        let _ = reader.read_exact(&mut body);
                    }
                    drop(reader);
                    let req = RecordedHttp {
                        method,
                        path,
                        headers,
                        body,
                    };
                    rec_t.lock().unwrap().push(req.clone());
                    let (status, ct, resp_body) = h_t(&req);
                    let raw = format!(
                        "HTTP/1.1 {status} OK\r\nContent-Type: {ct}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{resp_body}",
                        resp_body.len()
                    );
                    let _ = stream.write_all(raw.as_bytes());
                    let _ = stream.flush();
                });
            }
        });
        Self { origin, recorded }
    }

    fn requests(&self) -> Vec<RecordedHttp> {
        self.recorded.lock().unwrap().clone()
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
    for args in [&["add", "-A"][..], &["commit", "-q", "-m", "commit"][..]] {
        assert!(Command::new("git")
            .args(args)
            .current_dir(dir)
            .status()
            .unwrap()
            .success());
    }
}

fn extract_multipart_req_json(req: &RecordedHttp) -> Value {
    let ct = req.headers.get("content-type").cloned().unwrap_or_default();
    if ct.starts_with("application/json") {
        return serde_json::from_slice(&req.body).unwrap();
    }
    let body_str = String::from_utf8_lossy(&req.body);
    let idx = body_str
        .find("name=\"request\"")
        .expect("multipart request part");
    let after = &body_str[idx..];
    let json_start = after.find("\r\n\r\n").expect("header sep") + 4;
    let rest = &after[json_start..];
    let json_end = rest.find("\r\n--").expect("boundary end");
    serde_json::from_str(&rest[..json_end]).expect("valid request json")
}

fn write_single_story_repo(root: &Path, name: &str) {
    fs::create_dir_all(root.join("prompts")).unwrap();
    fs::create_dir_all(root.join("user_stories")).unwrap();
    fs::create_dir_all(root.join("tests")).unwrap();
    fs::write(
        root.join(format!("prompts/{name}.prompt.md")),
        format!(
            "# {name}\n\nComputes sum.\n\n<details><summary>Runtime interface</summary>\n\n```json\n{{\n  \"schema_version\": \"prompt-runtime.interface.v1\",\n  \"status\": \"approved\",\n  \"entries\": [{{ \"operation\": \"add\", \"input_schema\": {{ \"type\": \"object\", \"properties\": {{ \"a\": {{ \"type\": \"number\" }}, \"b\": {{ \"type\": \"number\" }} }} }}, \"result_schema\": {{ \"type\": \"object\", \"properties\": {{ \"sum\": {{ \"type\": \"number\" }} }} }} }}],\n  \"conventions\": [],\n  \"resources\": [],\n  \"calls\": []\n}}\n```\n</details>\n"
        ),
    )
    .unwrap();
    fs::write(
        root.join(format!("user_stories/{name}.md")),
        format!("# {name}\n\nAs a user, I want addition.\n\n## Acceptance criteria\n\n1. Adding 2 and 3 returns 5.\n"),
    )
    .unwrap();
    fs::write(
        root.join(format!("tests/{name}.json")),
        format!(
            "{{\n  \"story_path\": \"user_stories/{name}.md\",\n  \"entry_path\": \"prompts/{name}.prompt.md\",\n  \"steps\": [\n    {{ \"step_id\": \"s1\", \"operation\": \"add\", \"input\": {{ \"a\": 2, \"b\": 3 }}, \"checks\": [[\"AC1\", \"result\", \"/sum\", \"=\", 5]] }}\n  ]\n}}\n"
        ),
    )
    .unwrap();
}

#[test]
fn p0_03_reconcile_settles_complete_dispatched_and_complete_zero_with_retry_blocked_and_410_expired(
) {
    let state_dir = tempdir().unwrap();
    let repo_dir = tempdir().unwrap();
    let u_dispatched = "11111111-1111-4111-8111-111111111111";
    let u_zero = "22222222-2222-4222-8222-222222222222";
    let u_expired = "33333333-3333-4333-8333-333333333333";
    let batch_id = "20261127-120000-abcd";

    let make_row = |test: &str, uid: &str| BatchRow {
        test: test.to_string(),
        story: test.to_string(),
        story_path: None,
        title: None,
        state: "unknown".to_string(),
        reason_code: None,
        reason: None,
        request_ids: vec![uid.to_string()],
        calls: Some(Value::String("unknown".to_string())),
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
    };

    save_batch(
        state_dir.path(),
        &BatchRecord {
            version: 1,
            batch: batch_id.to_string(),
            intent: "check".to_string(),
            root: repo_dir.path().to_string_lossy().into_owned(),
            origin: None,
            login: None,
            source_sha256: None,
            created_at: Some(1),
            max_calls: None,
            max_total_calls: None,
            no_restart_replacement: false,
            report_url: None,
            rows: vec![
                make_row("tests/a.json", u_dispatched),
                make_row("tests/b.json", u_zero),
                make_row("tests/c.json", u_expired),
            ],
            check_plan: None,
            clauses: None,
        },
    )
    .unwrap();

    let server = TestHttpServer::start(10, move |req| {
        if req.path == format!("/v1/runs/{u_dispatched}/reconciliation") {
            return (
                200,
                "application/json".to_string(),
                json!({
                    "schema_version": "pdd-runtime.check-reconciliation.v1",
                    "read_only": true,
                    "request_id": u_dispatched,
                    "job_id": u_dispatched,
                    "command": "check",
                    "disposition": { "state": "passed", "verdict": "passed", "terminal": true, "expired": false, "purged": false },
                    "dispatch": { "status": "dispatched", "proven": true },
                    "accounting": { "status": "complete_dispatched", "accounting_complete": true, "calls": 3, "known_calls": 3, "unknown_calls": 0 },
                    "retry": { "blocked": true, "safe_next_action": "Terminal completed run; do not replay." },
                    "evidence": {
                        "proof_basis": ["report-complete", "ledger-trusted"],
                        "contradictions": [],
                        "report_status": "present",
                        "prepared_receipt_status": "valid",
                        "call_ledger_status": "trusted",
                        "provision_phase": "dispatched",
                        "accounting_custody": "protected",
                        "call_records_count": 3
                    },
                    "provenance": {}
                })
                .to_string(),
            );
        }
        if req.path == format!("/v1/runs/{u_zero}/reconciliation") {
            // #144 complete_zero with retry.blocked = true and dispatch.status = "not_started"!
            return (
                200,
                "application/json".to_string(),
                json!({
                    "schema_version": "pdd-runtime.check-reconciliation.v1",
                    "read_only": true,
                    "request_id": u_zero,
                    "job_id": u_zero,
                    "command": "check",
                    "disposition": { "state": "passed", "verdict": "passed", "terminal": true, "expired": false, "purged": false },
                    "dispatch": { "status": "not_started", "proven": true },
                    "accounting": { "status": "complete_zero", "accounting_complete": true, "calls": 0, "known_calls": 0, "unknown_calls": 0 },
                    "retry": { "blocked": true, "safe_next_action": "Zero-call terminal pass confirmed." },
                    "evidence": {
                        "proof_basis": ["prepared-receipt-zero"],
                        "contradictions": [],
                        "report_status": "present",
                        "prepared_receipt_status": "valid",
                        "call_ledger_status": "absent",
                        "provision_phase": "never_provisioned",
                        "accounting_custody": "protected",
                        "call_records_count": 0
                    },
                    "provenance": {}
                })
                .to_string(),
            );
        }
        if req.path == format!("/v1/runs/{u_expired}/reconciliation") {
            return (
                410,
                "application/json".to_string(),
                json!({ "error": { "code": "result-expired" } }).to_string(),
            );
        }
        (404, "application/json".to_string(), "{}".to_string())
    });

    // Direct 410 projection invariants: NEVER available:true or retry.blocked:false!
    let proj_410 = project_check_reconciliation(u_expired, 410, None);
    assert_eq!(proj_410["available"], false);
    assert_eq!(proj_410["read_only"], true);
    assert_eq!(proj_410["command"], "check");
    assert_eq!(proj_410["error_code"], "result-expired");
    assert_eq!(proj_410["accounting"]["accounting_complete"], false);
    assert_eq!(proj_410["retry"]["blocked"], true);
    assert!(proj_410["evidence"]["contradictions"]
        .as_array()
        .unwrap()
        .iter()
        .any(|c| c == "evidence-expired"));

    // Malformed 200 payload (missing schema_version / read_only / job_id) must fail closed!
    let proj_bad = project_check_reconciliation(
        u_dispatched,
        200,
        Some(&json!({ "request_id": u_dispatched, "disposition": { "state": "passed" } })),
    );
    assert_eq!(proj_bad["available"], false);
    assert_eq!(proj_bad["error_code"], "contradictory-reconciliation");
    assert_eq!(proj_bad["retry"]["blocked"], true);

    // Batch reconciliation settles BOTH complete_dispatched and complete_zero even with retry.blocked=true!
    let client = RuntimeClient::new(
        server.origin.clone(),
        RuntimeIdentity::new("tester", None, "ghp_mocktoken"),
        Duration::from_secs(5),
    )
    .unwrap();
    let batch_report = reconcile_check_batch(&client, state_dir.path(), batch_id).unwrap();
    assert_eq!(batch_report["settled_count"], 2);
    assert_eq!(batch_report["expired_count"], 1);
    assert_eq!(batch_report["cleared_count"], 3);
    assert_eq!(batch_report["remaining_unresolved_count"], 0);

    let saved = load_batch(state_dir.path(), batch_id).unwrap();
    assert_eq!(saved.rows[0].state, "passed");
    assert_eq!(saved.rows[0].calls, Some(json!(3)));
    assert_eq!(saved.rows[0].accounting_complete, Some(true));
    assert_eq!(saved.rows[1].state, "passed");
    assert_eq!(saved.rows[1].calls, Some(json!(0)));
    assert_eq!(saved.rows[1].accounting_complete, Some(true));
    // Expired receipt keeps accounting_complete: false and honest unknown calls!
    assert_eq!(saved.rows[2].accounting_complete, Some(false));
    assert_eq!(
        saved.rows[2].calls,
        Some(Value::String("unknown".to_string()))
    );
}

#[test]
fn p0_04_and_p1_8_mcp_async_202_envelope_unwrap_short_json_save_and_try_observe_guards() {
    let tmp = tempdir().unwrap();
    let state_dir = tempdir().unwrap();
    init_git(tmp.path());
    write_single_story_repo(tmp.path(), "calc");
    commit_all(tmp.path());

    let try_uuid = "aaaaaaaa-1111-4111-8111-111111111111";
    let run_uuid = "bbbbbbbb-2222-4222-8222-222222222222";
    let engine_sha = "1111111111111111111111111111111111111111";

    let server = TestHttpServer::start(25, move |req| {
        if req.path == "/v1/capacity" {
            return (
                200,
                "application/json".to_string(),
                json!({ "ok": true, "maintenance": false, "features": ["lazy-interfaces"] })
                    .to_string(),
            );
        }
        if req.path == "/v1/try" {
            return (
                200,
                "application/json".to_string(),
                json!({
                    "state": "passed",
                    "engine_sha": engine_sha,
                    "server_commit": "2222222222222222222222222222222222222222",
                    "result": {
                        "url": format!("https://runtime.promptdriven.ai/s/{try_uuid}"),
                        "session": { "id": try_uuid, "state": "open", "max_calls": 25, "remaining_calls": 25 }
                    }
                })
                .to_string(),
            );
        }
        if req.path == format!("/v1/try/{try_uuid}/model") {
            return (
                200,
                "application/json".to_string(),
                json!({
                    "engine_sha": engine_sha,
                    "server_commit": "2222222222222222222222222222222222222222",
                    "entries": [{ "entry_path": "prompts/calc.prompt.md", "operation": "add", "input_schema": { "type": "object" } }],
                    "calls": { "cap": 25, "used": 0, "remaining": 25 }
                })
                .to_string(),
            );
        }
        if req.path == format!("/v1/try/{try_uuid}/state") {
            return (
                200,
                "application/json".to_string(),
                json!({ "id": try_uuid, "world": { "total": 5 }, "actions": [] }).to_string(),
            );
        }
        if req.path == format!("/v1/try/{try_uuid}/call") {
            let body: Value = serde_json::from_slice(&req.body).unwrap();
            let rid = body["requestId"].as_str().unwrap().to_string();
            return (
                202,
                "application/json".to_string(),
                json!({ "id": rid, "requestId": rid, "command": "call", "state": "running" })
                    .to_string(),
            );
        }
        if req.path.starts_with("/v1/runs/") {
            let rid = req.path.trim_start_matches("/v1/runs/");
            // Exact live runtime.promptdriven.ai async 202 -> /v1/runs envelope (`output` + `report.action_id` + `proof`)!
            return (
                200,
                "application/json".to_string(),
                json!({
                    "id": rid,
                    "requestId": rid,
                    "command": "call",
                    "state": "passed",
                    "result": {
                        "exitCode": 0,
                        "input_world": {},
                        "output": { "sum": 5 },
                        "world": { "total": 5 },
                        "refusals": [],
                        "report": {
                            "action_id": "act-live-777",
                            "replayed": false,
                            "proof": { "huge_blob": "must-never-leak-into-tests-json" }
                        }
                    },
                    "usage": { "calls": 1 }
                })
                .to_string(),
            );
        }
        if req.path == format!("/v1/try/{try_uuid}/calls/{run_uuid}/observation") {
            return (
                200,
                "application/json".to_string(),
                json!({
                    "session_id": try_uuid,
                    "request_id": run_uuid,
                    "action_id": "act-live-777",
                    "state": "unknown",
                    "session_state": "open",
                    "engine_sha": engine_sha,
                    "server_commit": "2222222222222222222222222222222222222222"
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

    let reqs = [
        json!({ "jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": { "name": "try_open", "arguments": { "story": "calc" } } }),
        json!({ "jsonrpc": "2.0", "id": 2, "method": "tools/call", "params": { "name": "try_run", "arguments": { "story": "calc", "entry": "prompts/calc.prompt.md#add", "input": { "a": 2, "b": 3 } } } }),
        json!({ "jsonrpc": "2.0", "id": 3, "method": "tools/call", "params": { "name": "try_save_case", "arguments": { "story": "calc" } } }),
        // Invalid UUID must be rejected!
        json!({ "jsonrpc": "2.0", "id": 4, "method": "tools/call", "params": { "name": "try_observe", "arguments": { "try_id": "not-a-uuid", "run_id": run_uuid } } }),
        // Story mismatch must be rejected!
        json!({ "jsonrpc": "2.0", "id": 5, "method": "tools/call", "params": { "name": "try_observe", "arguments": { "try_id": try_uuid, "run_id": run_uuid, "story": "other-story" } } }),
        // Valid observation returns exact 0.1.54 schema with unknown_outcome=true, terminal=false!
        json!({ "jsonrpc": "2.0", "id": 6, "method": "tools/call", "params": { "name": "try_observe", "arguments": { "try_id": try_uuid, "run_id": run_uuid, "story": "calc" } } }),
    ];
    let stream_in: String = reqs.iter().map(|v| format!("{v}\n")).collect();
    let mut out = Vec::new();
    let mut err = Vec::new();
    assert_eq!(
        serve_mcp_io(
            tmp.path(),
            &env,
            BufReader::new(stream_in.as_bytes()),
            &mut out,
            &mut err
        ),
        0
    );
    let resps: Vec<Value> = String::from_utf8(out)
        .unwrap()
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();

    // try_run unwrapped async 202 envelope cleanly!
    let run_sc = &resps[1]["result"]["structuredContent"];
    assert_eq!(run_sc["result"], json!({ "sum": 5 }));
    assert_eq!(run_sc["action_id"], "act-live-777");
    assert_eq!(run_sc["replayed"], false);
    assert!(run_sc["result"].get("report").is_none());
    assert!(run_sc["result"].get("exitCode").is_none());

    // try_save_case wrote ONLY clean Short JSON tuple check (zero raw server report/proof blobs)!
    assert!(resps[2]["result"].get("isError").is_none());
    let saved_raw = fs::read_to_string(tmp.path().join("tests/calc.json")).unwrap();
    assert!(!saved_raw.contains("huge_blob"));
    assert!(!saved_raw.contains("exitCode"));
    let saved_doc: Value = serde_json::from_str(&saved_raw).unwrap();
    let step2 = &saved_doc["steps"][1];
    assert!(step2["checks"][0].is_array());
    assert_eq!(step2["checks"][0][4], json!({ "sum": 5 }));

    // try_observe UUID guard & story-mismatch guard & exact 0.1.54 schema!
    assert_eq!(resps[3]["result"]["isError"], true);
    assert!(resps[3]["result"]["content"][0]["text"]
        .as_str()
        .unwrap()
        .contains("invalid-try-id"));
    assert_eq!(resps[4]["result"]["isError"], true);
    assert!(resps[4]["result"]["content"][0]["text"]
        .as_str()
        .unwrap()
        .contains("story-mismatch"));
    let obs = &resps[5]["result"]["structuredContent"];
    assert_eq!(obs["try_id"], try_uuid);
    assert_eq!(obs["run_id"], run_uuid);
    assert_eq!(obs["action_id"], "act-live-777");
    assert_eq!(obs["state"], "unknown");
    assert_eq!(obs["session_state"], "open");
    assert_eq!(obs["terminal"], false);
    assert_eq!(obs["unknown_outcome"], true);
}

#[test]
fn p0_07_live_local_try_services_commands_heartbeat_owner_check_and_cancel() {
    let tmp = tempdir().unwrap();
    let state_dir = tempdir().unwrap();
    init_git(tmp.path());
    write_single_story_repo(tmp.path(), "calc");
    commit_all(tmp.path());

    // 1. Background heartbeat during slow command + ownerCheck + cancel DELETE /v1/try/{job}!
    let manifest_val = compile_local_manifest(
        &json!({
            "schema_version": "pdd.local-commands.v1",
            "commands": { "tool.slow": ["sleep", "0.18"] }
        }),
        &[],
    )
    .unwrap();
    let req_wire = json!({
        "schema_version": "prompt-runtime.local-command-request.v1",
        "request_id": "req-slow",
        "run_id": "run-1",
        "action_id": "act-1",
        "attempt_id": "att-1",
        "call_id": "call-1",
        "graph_id": "g-1",
        "edge_id": "e-1",
        "resource": "tool",
        "operation": "slow",
        "binding_id": "local-tool",
        "access": "read",
        "argv": ["sleep", "0.18"],
        "stdin": "",
        "cwd": ".",
        "environment": [],
        "timeout_ms": 30000,
        "stdout_limit_bytes": 16384,
        "stderr_limit_bytes": 16384
    });
    let req_wire_c = req_wire.clone();
    let reg_hits = Arc::new(AtomicUsize::new(0));
    let reg_hits_c = Arc::clone(&reg_hits);
    let delete_try_hits = Arc::new(AtomicUsize::new(0));
    let delete_try_hits_c = Arc::clone(&delete_try_hits);

    let server = TestHttpServer::start(30, move |req| {
        if req.path == "/v1/local-commands/registrations" {
            reg_hits_c.fetch_add(1, Ordering::SeqCst);
            let b: Value = serde_json::from_slice(&req.body).unwrap();
            return (
                200,
                "application/json".to_string(),
                json!({
                    "schema_version": "prompt-runtime.local-commands.v1",
                    "capability": "execute-command-v1",
                    "client_id": b["client_id"],
                    "registration_id": "reg-slow",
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
                json!({ "request_ids": ["req-slow"] }).to_string(),
            );
        }
        if req.path.ends_with("/req-slow/events") {
            let b: Value = serde_json::from_slice(&req.body).unwrap();
            return match b["action"].as_str().unwrap_or("") {
                "poll" => (
                    200,
                    "application/json".to_string(),
                    json!({
                        "request_id": "req-slow",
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
                        "request_id": "req-slow",
                        "state": "dispatched",
                        "dispatch_permitted": true,
                        "request": null,
                        "outcome": null,
                        "result": null
                    })
                    .to_string(),
                ),
                _ => (
                    200,
                    "application/json".to_string(),
                    json!({
                        "request_id": "req-slow",
                        "state": "completed",
                        "dispatch_permitted": false,
                        "request": null,
                        "outcome": null,
                        "result": b["result"]
                    })
                    .to_string(),
                ),
            };
        }
        if req.method == "DELETE" && req.path == "/v1/try/try-job-9" {
            delete_try_hits_c.fetch_add(1, Ordering::SeqCst);
            return (
                200,
                "application/json".to_string(),
                json!({"ok":true}).to_string(),
            );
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
    let owner_switched = Arc::new(AtomicUsize::new(0));
    let owner_switched_c = Arc::clone(&owner_switched);
    let bridge = LocalCommandBridge::register(
        &client,
        &LiveLocalBridgeConfig {
            kind: "try",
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
    .unwrap()
    .with_heartbeat_interval_ms(40)
    .with_owner_checker(move || {
        if owner_switched_c.load(Ordering::SeqCst) > 0 {
            Some("other-user".to_string())
        } else {
            Some("owner1".to_string())
        }
    });

    bridge.connect(&client, "try-job-9").unwrap();
    assert_eq!(
        bridge
            .poll_and_serve_once(&client, "try-job-9", |_, _, _| false)
            .unwrap(),
        1
    );
    // Initial register + >= 2 background heartbeats fired during 180ms sleep!
    assert!(
        reg_hits.load(Ordering::SeqCst) >= 3,
        "expected background heartbeats during slow command, saw {} registrations",
        reg_hits.load(Ordering::SeqCst)
    );

    // Owner switch fails closed with `live-local-owner-changed`!
    owner_switched.store(1, Ordering::SeqCst);
    assert_eq!(
        bridge.heartbeat(&client).unwrap_err().code(),
        "live-local-owner-changed"
    );

    // Cancel flag triggers close + DELETE /v1/try/{job}!
    owner_switched.store(0, Ordering::SeqCst);
    bridge.cancel_flag().store(true, Ordering::SeqCst);
    let _ = bridge.service_until_job_ends(&client, "try-job-9", |_, _, _| false);
    assert_eq!(delete_try_hits.load(Ordering::SeqCst), 1);

    // 2. Standard `run_try_ext --live-local` passes real `simulated_resources` in `resource_setup`
    // AND services local command bridge via `service_until_job_ends` (NEVER calling `close()` immediately!).
    let sim_tmp = tempdir().unwrap();
    let sim_state = tempdir().unwrap();
    init_git(sim_tmp.path());
    write_single_story_repo(sim_tmp.path(), "calc");
    fs::write(
        sim_tmp.path().join("tests/calc.json"),
        json!({
            "story_path": "user_stories/calc.md",
            "entry_path": "prompts/calc.prompt.md",
            "simulation": { "mail.send": { "action": "return", "value": { "sent": true } } },
            "steps": [{ "step_id": "s1", "operation": "add", "input": { "a": 2, "b": 3 }, "checks": [["AC1", "result", "/sum", "=", 5]] }]
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        sim_tmp.path().join("fallback.css"),
        "/* recovered fixture */",
    )
    .unwrap();
    commit_all(sim_tmp.path());
    let manifest_dir = tempdir().unwrap();
    let manifest_file = manifest_dir.path().join("manifest.json");
    fs::write(
        &manifest_file,
        json!({
            "schema_version": "pdd.local-commands.v1",
            "commands": { "tool.echo": ["printf", "cli-sub=hello\n"] }
        })
        .to_string(),
    )
    .unwrap();

    let try_open_resource_setup = Arc::new(Mutex::new(Value::Null));
    let try_open_rs_c = Arc::clone(&try_open_resource_setup);
    let try_cmd_replies = Arc::new(Mutex::new(Vec::<Value>::new()));
    let try_cmd_replies_c = Arc::clone(&try_cmd_replies);
    let pending_served = Arc::new(AtomicUsize::new(0));
    let pending_served_c = Arc::clone(&pending_served);
    let try_req_wire = json!({
        "schema_version": "prompt-runtime.local-command-request.v1",
        "request_id": "req-try-1",
        "run_id": "try-live-1",
        "action_id": "act-try-1",
        "attempt_id": "att-try-1",
        "call_id": "call-try-1",
        "graph_id": "g-try-1",
        "edge_id": "e-try-1",
        "resource": "tool",
        "operation": "echo",
        "binding_id": "local-tool",
        "access": "read",
        "argv": ["printf", "cli-sub=hello\n"],
        "stdin": "",
        "cwd": ".",
        "environment": [],
        "timeout_ms": 30000,
        "stdout_limit_bytes": 16384,
        "stderr_limit_bytes": 16384
    });
    let try_req_wire_c = try_req_wire.clone();

    let try_registrations = Arc::new(Mutex::new(std::collections::HashSet::new()));
    let try_registrations_c = try_registrations.clone();
    let try_srv = TestHttpServer::start(30, move |req| {
        if req.path == "/v1/capacity" {
            return (
                200,
                "application/json".to_string(),
                json!({
                    "ok": true,
                    "maintenance": false,
                    "features": ["owner-local-try-v1", "private-live-reports-v1"]
                })
                .to_string(),
            );
        }
        if req.path == "/v1/local-commands/registrations" {
            let b: Value = serde_json::from_slice(&req.body).unwrap();
            let client_id = b["client_id"].as_str().unwrap();
            try_registrations_c
                .lock()
                .unwrap()
                .insert(client_id.to_string());
            return (
                200,
                "application/json".to_string(),
                json!({
                    "schema_version": "prompt-runtime.local-commands.v1",
                    "capability": "execute-command-v1",
                    "client_id": b["client_id"],
                    "registration_id": format!("reg-{client_id}"),
                    "epoch": 1
                })
                .to_string(),
            );
        }
        if req.method == "POST" && req.path == "/v1/try" {
            let req_doc = extract_multipart_req_json(req);
            if !String::from_utf8_lossy(&req.body).contains("/* recovered fixture */") {
                return (422, "application/json".to_string(), json!({
                    "error": {"code": "dependency-file-unreadable", "details": {"path": "fallback.css"}}
                }).to_string());
            }
            *try_open_rs_c.lock().unwrap() = req_doc["resource_setup"].clone();
            return (
                200,
                "application/json".to_string(),
                json!({
                    "id": "try-live-1",
                    "session": { "id": "try-live-1", "state": "open" },
                    "ui_url": "https://runtime.promptdriven.ai/try/try-live-1",
                    "world": {}
                })
                .to_string(),
            );
        }
        if req.path == "/v1/runs/try-live-1" {
            let st = if pending_served_c.load(Ordering::SeqCst) > 0 {
                "stopped"
            } else {
                "open"
            };
            return (
                200,
                "application/json".to_string(),
                json!({
                    "id": "try-live-1",
                    "command": "try",
                    "state": "running",
                    "result": { "session": { "id": "try-live-1", "state": st } }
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
            let ids = if pending_served_c.load(Ordering::SeqCst) == 0 {
                json!(["req-try-1"])
            } else {
                json!([])
            };
            return (
                200,
                "application/json".to_string(),
                json!({ "request_ids": ids }).to_string(),
            );
        }
        if req.path.ends_with("/req-try-1/events") {
            let b: Value = serde_json::from_slice(&req.body).unwrap();
            return match b["action"].as_str().unwrap_or("") {
                "poll" => (
                    200,
                    "application/json".to_string(),
                    json!({
                        "request_id": "req-try-1",
                        "state": "queued",
                        "dispatch_permitted": false,
                        "request": try_req_wire_c,
                        "outcome": null,
                        "result": null
                    })
                    .to_string(),
                ),
                "started" => (
                    200,
                    "application/json".to_string(),
                    json!({
                        "request_id": "req-try-1",
                        "state": "dispatched",
                        "dispatch_permitted": true,
                        "request": null,
                        "outcome": null,
                        "result": null
                    })
                    .to_string(),
                ),
                _ => {
                    pending_served_c.fetch_add(1, Ordering::SeqCst);
                    try_cmd_replies_c.lock().unwrap().push(b["result"].clone());
                    (
                        200,
                        "application/json".to_string(),
                        json!({
                            "request_id": "req-try-1",
                            "state": "completed",
                            "dispatch_permitted": false,
                            "request": null,
                            "outcome": null,
                            "result": b["result"]
                        })
                        .to_string(),
                    )
                }
            };
        }
        if req.path.ends_with("/revoke") || req.method == "DELETE" {
            return (
                200,
                "application/json".to_string(),
                json!({"ok": true}).to_string(),
            );
        }
        (404, "application/json".to_string(), "{}".to_string())
    });
    let mut env = BTreeMap::new();
    env.insert("PDD_RUNTIME_URL".to_string(), try_srv.origin.clone());
    env.insert("GH_TOKEN".to_string(), "ghp_mocktoken123456".to_string());
    env.insert(
        "PDD_STATE_DIR".to_string(),
        sim_state.path().to_string_lossy().into_owned(),
    );
    let ext = TryOptionsExt {
        base: TryOptions {
            no_open: true,
            ..TryOptions::default()
        },
        serve_options: ServeOptions::default(),
        live_local: LiveLocalOptions {
            enabled: true,
            command_manifest: Some(manifest_file.to_string_lossy().into_owned()),
            allow_live_writes: false,
        },
    };
    assert_eq!(
        run_try_ext(sim_tmp.path(), &["calc".to_string()], &ext, &env),
        0
    );
    let rs = try_open_resource_setup.lock().unwrap().clone();
    let res_arr = rs["selection"]["resources"]
        .as_array()
        .expect("resources array");
    assert!(
        res_arr.iter().any(|r| r["resource"] == "mail"
            && r["mode"] == "fake"
            && r["location"] == "simulation"),
        "real simulated_resources must populate fake/simulation resource entry: {rs}"
    );
    assert!(
        res_arr
            .iter()
            .any(|r| r["resource"] == "tool" && r["mode"] == "real" && r["location"] == "local"),
        "local manifest resource entry missing: {rs}"
    );
    let replies = try_cmd_replies.lock().unwrap().clone();
    assert_eq!(try_registrations.lock().unwrap().len(), 2);
    assert_eq!(replies.len(), 1, "standard Try --live-local must execute local command instead of immediately closing bridge");
    assert_eq!(replies[0]["outcome"]["stdout"], "cli-sub=hello\n");
}

#[test]
fn p0_08_serve_implicit_html_screen_model_csp_param_routing_csrf_eof_and_4mib() {
    // 1. #143 implicit HTML screen prompt detection.
    let html_screen_prompt = r#"# Dashboard
<details><summary>Runtime interface</summary>
```json
{
  "schema_version": "prompt-runtime.interface.v1",
  "entries": [{
    "operation": "render",
    "input_schema": { "type": "object" },
    "result_schema": { "type": "object", "required": ["html"], "properties": { "html": { "type": "string" } } }
  }]
}
```
</details>"#;
    assert!(is_interface_html_screen_prompt(html_screen_prompt));

    let conflicting_http_prompt = r#"# Conflict
<details><summary>Runtime interface</summary>
```json
{
  "schema_version": "prompt-runtime.interface.v1",
  "entries": [
    { "operation": "home", "input_schema": { "title": "HTTP GET /", "type": "object" }, "result_schema": { "type": "object" } },
    { "operation": "render", "input_schema": { "type": "object" }, "result_schema": { "type": "object", "required": ["html"], "properties": { "html": { "type": "string" } } } }
  ]
}
```
</details>"#;
    assert!(!is_interface_html_screen_prompt(conflicting_http_prompt));

    // 2. Full serve door test: /model, GET / HTML + SCREEN_CSP, :param routing, CSRF guard, >4MiB 413, EOF 400!
    let upstream_calls = Arc::new(AtomicUsize::new(0));
    let upstream_calls_c = Arc::clone(&upstream_calls);
    let upstream = TestHttpServer::start(10, move |req| {
        if req.method == "GET" && req.path == "/v1/try/try-screen-1/model" {
            return (
                200,
                "application/json".to_string(),
                json!({
                    "app_map": true,
                    "entries": [
                        {
                            "entry_path": "prompts/items.prompt.md",
                            "operation": "get_item",
                            "http": { "method": "GET", "path": "/api/items/:id" },
                            "input_schema": {
                                "type": "object",
                                "properties": {
                                    "params": { "type": "object", "properties": { "id": { "type": "string" } } }
                                }
                            }
                        }
                    ]
                })
                .to_string(),
            );
        }
        if req.method == "GET" && req.path == "/v1/try/try-screen-1/screen/index.html" {
            return (
                200,
                "text/html; charset=utf-8".to_string(),
                "<!doctype html><main>Hello Screen</main>".to_string(),
            );
        }
        if req.method == "POST" && req.path == "/v1/try/try-screen-1/call" {
            upstream_calls_c.fetch_add(1, Ordering::SeqCst);
            let b: Value = serde_json::from_slice(&req.body).unwrap();
            assert_eq!(b["input"]["params"]["id"], "item-42");
            return (
                200,
                "application/json".to_string(),
                json!({
                    "state": "passed",
                    "usage": { "calls": 1 },
                    "result": {
                        "program_result": {
                            "status": 201,
                            "headers": { "x-item": "ok" },
                            "body": { "found": "item-42" }
                        }
                    }
                })
                .to_string(),
            );
        }
        (404, "application/json".to_string(), "{}".to_string())
    });

    let probe = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = probe.local_addr().unwrap().port();
    drop(probe);

    let client = RuntimeClient::new(
        upstream.origin.clone(),
        RuntimeIdentity::new("tester", None, "ghp_mocktoken"),
        Duration::from_secs(5),
    )
    .unwrap();
    let srv_handle = thread::spawn(move || {
        open_serve_door_with_options(
            &client,
            "try-screen-1",
            port,
            false,
            &ServeOptions::default(),
            Some(5),
        )
    });

    let send = |raw: &str| -> String {
        let mut s = loop {
            if let Ok(c) = TcpStream::connect(format!("127.0.0.1:{port}")) {
                break c;
            }
            thread::sleep(Duration::from_millis(10));
        };
        s.write_all(raw.as_bytes()).unwrap();
        s.flush().unwrap();
        let _ = s.shutdown(std::net::Shutdown::Write);
        let mut resp = String::new();
        let _ = s.read_to_string(&mut resp);
        resp
    };

    // Request 1: GET / serves text/html + SCREEN_CSP!
    let r_html = send(&format!("GET / HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\n\r\n"));
    assert!(r_html.starts_with("HTTP/1.1 200"));
    assert!(r_html.contains("Content-Type: text/html; charset=utf-8"));
    assert!(r_html.contains(&format!("Content-Security-Policy: {SCREEN_CSP}")));
    assert!(r_html.contains("<main>Hello Screen</main>"));

    // Request 2: :param route with sec-fetch-dest: document -> 403 CSRF!
    let r_csrf = send(&format!(
        "GET /api/items/item-42 HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nSec-Fetch-Dest: document\r\n\r\n"
    ));
    assert!(r_csrf.starts_with("HTTP/1.1 403"));

    // Request 3: :param route with sec-fetch-dest: empty -> 201 + x-item header + body!
    let r_ok = send(&format!(
        "GET /api/items/item-42 HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nSec-Fetch-Dest: empty\r\n\r\n"
    ));
    assert!(r_ok.starts_with("HTTP/1.1 201"));
    assert!(r_ok.contains("x-item: ok"));
    assert!(r_ok.contains("\"found\":\"item-42\""));

    // Request 4: Body > 4 MiB -> 413 Payload Too Large!
    let r_big = send(&format!(
        "POST /api/items/item-42 HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nContent-Length: 5000000\r\n\r\n"
    ));
    assert!(r_big.starts_with("HTTP/1.1 413"));

    // Request 5: Truncated EOF body -> 400 Bad Request (ZERO upstream call forwarded)!
    let r_eof = send(&format!(
        "POST /api/items/item-42 HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nContent-Length: 50\r\n\r\nabc"
    ));
    assert!(r_eof.starts_with("HTTP/1.1 400"));
    assert_eq!(upstream_calls.load(Ordering::SeqCst), 1);

    assert_eq!(srv_handle.join().unwrap(), 0);
}

#[test]
fn p0_09_r12_r08_per_story_dependency_closure_binding_plan_and_empty_repo_exit_2() {
    // 1. Per-story dependency closure isolates Story A from Story B (NOT whole-repo union!).
    let tmp = tempdir().unwrap();
    init_git(tmp.path());
    write_single_story_repo(tmp.path(), "alpha");
    write_single_story_repo(tmp.path(), "beta");
    // R-12: Story alpha links a second prompt from user_stories/alpha.md.
    fs::write(
        tmp.path().join("prompts/alpha-extra.prompt.md"),
        "# Alpha Extra\n\nExtra helper.\n",
    )
    .unwrap();
    fs::write(
        tmp.path().join("user_stories/alpha.md"),
        "# Alpha\n\n## Dependencies\n\n- [extra](../prompts/alpha-extra.prompt.md)\n\n## Acceptance criteria\n\n1. Adding 2 and 3 returns 5.\n",
    )
    .unwrap();
    commit_all(tmp.path());

    let closure_a =
        compute_story_dependency_closure(tmp.path(), &["tests/alpha.json".to_string()], None, true);
    assert!(closure_a.iter().any(|p| p == "tests/alpha.json"));
    assert!(closure_a.iter().any(|p| p == "prompts/alpha.prompt.md"));
    assert!(
        !closure_a.iter().any(|p| p.contains("beta")),
        "per-story closure must NOT include unrelated Story beta files: {closure_a:?}"
    );

    // R-12: binding_plan includes story markdown prompt link!
    let found = discover_project(tmp.path(), true).unwrap();
    let alpha_test = found
        .tests()
        .iter()
        .find(|t| t.path() == "tests/alpha.json")
        .unwrap();
    let bplan = build_binding_plan(tmp.path(), &found, alpha_test);
    assert!(
        bplan.steps[0]
            .closure
            .iter()
            .any(|p| p == "prompts/alpha-extra.prompt.md"),
        "binding_plan must include story-level markdown prompt link: {:?}",
        bplan.steps[0].closure
    );

    // R-08: Empty repo exits 2 for BOTH --files --json and --explain-bindings --json!
    let empty = tempdir().unwrap();
    init_git(empty.path());
    fs::write(empty.path().join("README.md"), "# Empty\n").unwrap();
    commit_all(empty.path());
    let env = BTreeMap::new();
    assert_eq!(
        run_check(
            empty.path(),
            &[],
            &CheckOptions {
                files: true,
                json: true,
                ..CheckOptions::default()
            },
            &env,
        ),
        2
    );
    assert_eq!(
        run_check(
            empty.path(),
            &[],
            &CheckOptions {
                explain_bindings: true,
                json: true,
                ..CheckOptions::default()
            },
            &env,
        ),
        2
    );
}

#[test]
fn p1_4_gemini_deny_all_policy_write_fails_closed() {
    let tmp = tempdir().unwrap();
    // Case 1: base_dir is a regular file -> create_dir_all fails closed!
    let file_path = tmp.path().join("not-a-dir");
    fs::write(&file_path, "x").unwrap();
    assert!(prepare_readonly_sandbox(&file_path, "gemini").is_err());

    // Case 2: base_dir is unwritable (on non-root Unix) -> write(gemini-deny-all.toml) fails closed!
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        if unsafe { libc::geteuid() } != 0 {
            let ro_dir = tmp.path().join("ro");
            fs::create_dir_all(ro_dir.join("work")).unwrap();
            fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o555)).unwrap();
            let res = prepare_readonly_sandbox(&ro_dir, "gemini");
            fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o755)).unwrap();
            assert!(
                res.is_err(),
                "unwritable gemini policy file must fail closed"
            );
        }
    }

    // Case 3: valid writable dir succeeds and writes policy!
    let ok_dir = tmp.path().join("ok");
    fs::create_dir_all(&ok_dir).unwrap();
    let (work, _out, policy) = prepare_readonly_sandbox(&ok_dir, "gemini").unwrap();
    assert!(work.is_dir());
    assert!(policy.unwrap().is_file());
}

#[test]
fn p1_6_single_scenario_cache_per_story_hash_max_calls_and_identity() {
    let tmp = tempdir().unwrap();
    let state_dir = tempdir().unwrap();
    init_git(tmp.path());
    write_single_story_repo(tmp.path(), "alpha");
    write_single_story_repo(tmp.path(), "beta");
    commit_all(tmp.path());

    let check_hits = Arc::new(AtomicUsize::new(0));
    let check_hits_c = Arc::clone(&check_hits);
    let server = TestHttpServer::start(20, move |req| {
        if req.path == "/v1/capacity" {
            return (
                200,
                "application/json".to_string(),
                json!({
                    "ok": true,
                    "maintenance": false,
                    "engine_sha": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
                })
                .to_string(),
            );
        }
        if req.path == "/v1/lint" {
            let b = extract_multipart_req_json(req);
            let rid = b["requestId"].as_str().unwrap();
            return (
                200,
                "application/json".to_string(),
                json!({
                    "id": rid,
                    "requestId": rid,
                    "command": "lint",
                    "state": "passed",
                    "result": { "problems_complete": true }
                })
                .to_string(),
            );
        }
        if req.path == "/v1/check" {
            check_hits_c.fetch_add(1, Ordering::SeqCst);
            let b = extract_multipart_req_json(req);
            let rid = b["requestId"].as_str().unwrap();
            return (
                200,
                "application/json".to_string(),
                json!({
                    "id": rid,
                    "requestId": rid,
                    "command": "check",
                    "state": "passed",
                    "engine_sha": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
                    "requested_model": "gpt-5",
                    "usage": { "calls": 2, "accounting_complete": true }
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

    // 1. Targeting Story alpha's ONLY test file writes the pass cache (#3703)!
    let opts = CheckOptions {
        max_calls: Some(24),
        poll_ms: Some(10),
        ..CheckOptions::default()
    };
    assert_eq!(
        run_check(tmp.path(), &["tests/alpha.json".to_string()], &opts, &env),
        0
    );
    assert_eq!(check_hits.load(Ordering::SeqCst), 1);

    // 2. Edit UNRELATED Story beta -> alpha's per-Story source hash is unchanged -> cache HIT even at --max-calls 10 (>= 2 calls)!
    fs::write(
        tmp.path().join("prompts/beta.prompt.md"),
        "# beta edited\n\nChanged unrelated prompt.\n",
    )
    .unwrap();
    let lower_cap_opts = CheckOptions {
        max_calls: Some(10),
        poll_ms: Some(10),
        ..CheckOptions::default()
    };
    assert_eq!(
        run_check(
            tmp.path(),
            &["tests/alpha.json".to_string()],
            &lower_cap_opts,
            &env,
        ),
        0
    );
    assert_eq!(
        check_hits.load(Ordering::SeqCst),
        1,
        "alpha pass cache must hit after editing unrelated beta and with max_calls=10 >= 2!"
    );

    // 3. Unit checks for identity validation, max_calls rule, and non-deterministic declarations!
    assert!(pass_identity_is_valid("aaaa", "gpt-5", Some("aaaa")));
    assert!(!pass_identity_is_valid("aaaa", "gpt-5", Some("bbbb")));
    assert!(!pass_identity_is_valid("unknown", "gpt-5", None));
    assert!(!pass_identity_is_valid("aaaa", "", None));
    assert!(declaration_cache_eligibility(Some(&json!({
        "simulation": { "llm.call": { "action": "ai" } }
    })))
    .is_err());
    assert!(declaration_cache_eligibility(Some(&json!({
        "simulation": { "clock.now": { "action": "live" } }
    })))
    .is_err());
    assert!(declaration_cache_eligibility(Some(&json!({
        "simulation": { "clock.now": { "action": "return", "value": "2026-01-01T00:00:00Z" } }
    })))
    .is_ok());
    let sample_row = BatchRow {
        test: "tests/a.json".to_string(),
        story: "a".to_string(),
        story_path: None,
        title: None,
        state: "passed".to_string(),
        reason_code: None,
        reason: None,
        request_ids: vec![],
        calls: Some(json!(3)),
        accounting_complete: Some(true),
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
    };
    assert!(pass_satisfies_max_calls(&sample_row, 24, 3));
    assert!(!pass_satisfies_max_calls(&sample_row, 24, 2));
}

#[test]
fn p1_7_fail_closed_remote_lint_null_complete_and_inspect_program() {
    // 1. Both lint.complete and problems_complete null/missing -> fail closed Incomplete (exit 5)!
    let ambiguous = json!({
        "state": "passed",
        "result": { "problems": [] }
    });
    let verdict = lint_fail_closed(&ambiguous, &[], None).expect("must fail closed");
    assert_eq!(verdict.kind, LintFailClosedKind::Incomplete);
    assert_eq!(verdict.code, "lint-incomplete");

    // 2. inspect_program fails closed (exit 125) when prompt missing from report.program.prompts!
    let tmp = tempdir().unwrap();
    init_git(tmp.path());
    write_single_story_repo(tmp.path(), "calc");
    commit_all(tmp.path());
    let captured = capture_source(
        tmp.path(),
        &CaptureSourceOptions {
            tests: Some(&[]),
            extra_paths: &["prompts/calc.prompt.md".to_string()],
            extra_files: &[],
            app_map: None,
            exclude_fixture_projects: false,
        },
    )
    .unwrap();
    let srv = TestHttpServer::start(4, |req| {
        assert_eq!(req.path, "/v1/lint");
        let b = extract_multipart_req_json(req);
        let rid = b["requestId"].as_str().unwrap();
        (
            200,
            "application/json".to_string(),
            json!({
                "id": rid,
                "requestId": rid,
                "command": "lint",
                "state": "passed",
                "result": {
                    "problems_complete": true,
                    "report": { "lint": { "complete": true }, "program": { "prompts": [] } }
                }
            })
            .to_string(),
        )
    });
    let client = RuntimeClient::new(
        srv.origin.clone(),
        RuntimeIdentity::new("tester", None, "ghp_mocktoken"),
        Duration::from_secs(5),
    )
    .unwrap();
    let err = inspect_program(&client, &captured, None, None).unwrap_err();
    assert_eq!(err.0, 125);
}

#[test]
fn p1_10_inline_contract_seed_and_simulation_expansion() {
    let tmp = tempdir().unwrap();
    init_git(tmp.path());
    fs::create_dir_all(tmp.path().join("contracts")).unwrap();
    fs::create_dir_all(tmp.path().join("seeds")).unwrap();
    fs::create_dir_all(tmp.path().join("sims")).unwrap();
    fs::create_dir_all(tmp.path().join("prompts")).unwrap();
    fs::create_dir_all(tmp.path().join("user_stories")).unwrap();
    fs::create_dir_all(tmp.path().join("tests")).unwrap();

    fs::write(
        tmp.path().join("contracts/types.md"),
        "# Types\n\n### SumOutput\n\n```json\n{\"type\":\"object\",\"properties\":{\"sum\":{\"type\":\"integer\"}}}\n```\n",
    )
    .unwrap();
    fs::write(
        tmp.path().join("seeds/base-world.json"),
        r#"{"counter":1,"nested":{"flag":false}}"#,
    )
    .unwrap();
    fs::write(
        tmp.path().join("sims/base-sim.json"),
        r#"{"db.read":{"action":"return","value":{"ok":true}}}"#,
    )
    .unwrap();
    fs::write(
        tmp.path().join("prompts/calc.prompt.md"),
        r#"# Calc
Adds numbers.
<details><summary>Runtime interface</summary>
```json
{
  "schema_version": "prompt-runtime.interface.v1",
  "status": "approved",
  "entries": [{
    "operation": "add",
    "input_schema": { "type": "object" },
    "result_schema": { "$contract": "contracts/types.md#SumOutput", "description": "Sum result" }
  }],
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
        tmp.path().join("user_stories/calc.md"),
        "# Calc\n\nAs a user, I want calc.\n\n## Acceptance criteria\n\n1. Returns 5.\n",
    )
    .unwrap();
    fs::write(
        tmp.path().join("tests/calc.json"),
        r#"{
  "schema_version": "prompt-runtime.program-scenario.v1",
  "story_path": "user_stories/calc.md",
  "criteria": [{ "id": "AC1", "text": "Returns 5." }],
  "initial_world": { "$seed": "seeds/base-world.json", "set": { "/nested/flag": true } },
  "$simulation": "sims/base-sim.json",
  "simulation": { "cache.get": { "action": "return", "value": null } },
  "steps": [{
    "step_id": "s1",
    "entry_path": "prompts/calc.prompt.md",
    "operation": "add",
    "input": {},
    "checks": [{ "criterion_id": "AC1", "target": "result", "path": "/sum", "op": "equals", "value": 5 }]
  }]
}
"#,
    )
    .unwrap();
    commit_all(tmp.path());

    let captured = capture_source(
        tmp.path(),
        &CaptureSourceOptions {
            tests: Some(&["tests/calc.json".to_string()]),
            extra_paths: &[],
            extra_files: &[],
            app_map: None,
            exclude_fixture_projects: true,
        },
    )
    .unwrap();

    // Prompt $contract expanded inline with description preserved!
    let prompt_file = captured
        .sources()
        .iter()
        .find(|f| f.path() == "prompts/calc.prompt.md")
        .unwrap();
    let prompt_str = std::str::from_utf8(prompt_file.bytes()).unwrap();
    assert!(!prompt_str.contains("\"$contract\""));
    assert!(prompt_str.contains("\"description\": \"Sum result\""));
    assert!(prompt_str.contains("\"type\": \"integer\""));

    // Scenario $simulation and $seed with JSON Pointer override expanded inline!
    let test_file = captured
        .sources()
        .iter()
        .find(|f| f.path() == "tests/calc.json")
        .unwrap();
    let test_doc: Value = serde_json::from_slice(test_file.bytes()).unwrap();
    assert!(test_doc.get("$simulation").is_none());
    assert_eq!(test_doc["simulation"]["db.read"]["action"], "return");
    assert_eq!(test_doc["simulation"]["cache.get"]["action"], "return");
    assert_eq!(test_doc["initial_world"]["counter"], 1);
    assert_eq!(test_doc["initial_world"]["nested"]["flag"], true);

    // Cycle detection fails closed with `contract-cycle`!
    fs::write(
        tmp.path().join("contracts/a.json"),
        r#"{"$contract":"contracts/b.json"}"#,
    )
    .unwrap();
    fs::write(
        tmp.path().join("contracts/b.json"),
        r#"{"$contract":"contracts/a.json"}"#,
    )
    .unwrap();
    let cyc_err = expand_source(
        tmp.path(),
        "contracts/a.json",
        r#"{"$contract":"contracts/b.json"}"#,
        ExpandFormat::JsonSchema,
    )
    .unwrap_err();
    assert_eq!(cyc_err.code, "contract-cycle");
}

#[test]
fn p1_11_p1_16_r14_r16_sse_early_stop_aimd_deadline_request_and_unreachable_json() {
    // 1. SSE early-stop on terminal event WITHOUT closing underlying stream + ignore empty data events!
    struct BlockingAfterTerminal {
        chunks: Vec<&'static [u8]>,
        idx: usize,
        block_forever: bool,
    }
    impl Read for BlockingAfterTerminal {
        fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
            if self.idx < self.chunks.len() {
                let c = self.chunks[self.idx];
                self.idx += 1;
                buf[..c.len()].copy_from_slice(c);
                return Ok(c.len());
            }
            if self.block_forever {
                thread::sleep(Duration::from_secs(10));
            }
            Ok(0)
        }
    }
    let started = Instant::now();
    let mut events = Vec::new();
    let res = parse_sse_stream_with_idle_timeout(
        BufReader::new(BlockingAfterTerminal {
            chunks: vec![
                b"event: keepalive\n\n",
                b"event: done\ndata: {\"state\":\"passed\",\"id\":\"r1\"}\n\n",
            ],
            idx: 0,
            block_forever: true,
        }),
        Duration::from_secs(2),
        |ev| events.push(ev.event.clone()),
    )
    .unwrap()
    .unwrap();
    assert_eq!(res["state"], "passed");
    assert_eq!(events, vec!["done".to_string()]);
    assert!(
        started.elapsed() < Duration::from_secs(1),
        "SSE parser must stop immediately on terminal event without waiting for socket close"
    );

    // 2. SSE idle timeout fires cleanly when stalled!
    let stall_err = parse_sse_stream_with_idle_timeout(
        BufReader::new(BlockingAfterTerminal {
            chunks: vec![b"event: progress\ndata: {\"state\":\"running\"}\n\n"],
            idx: 0,
            block_forever: true,
        }),
        Duration::from_millis(80),
        |_| {},
    )
    .unwrap_err();
    assert!(stall_err.contains("idle timeout"));

    // 3. Adaptive polling ramp: 250 -> 500 -> 1000!
    assert_eq!(adaptive_poll_ms(0, None), 250);
    assert_eq!(adaptive_poll_ms(1_999, None), 250);
    assert_eq!(adaptive_poll_ms(2_000, None), 500);
    assert_eq!(adaptive_poll_ms(5_999, None), 500);
    assert_eq!(adaptive_poll_ms(6_000, None), 1_000);
    assert_eq!(adaptive_poll_ms(0, Some(77)), 77);

    // 4. AIMD concurrency window halving & recovery!
    let mut aimd = AdaptiveConcurrency::new(4);
    assert_eq!(aimd.window(), 4);
    aimd.on_start();
    aimd.on_finish(true);
    assert_eq!(aimd.window(), 2);
    aimd.on_start();
    aimd.on_finish(false);
    assert_eq!(aimd.window(), 2); // needs 2 consecutive clean completions
    aimd.on_start();
    aimd.on_finish(false);
    assert_eq!(aimd.window(), 3);

    // 5. R-14: Single wall-clock total deadline across delayed headers + delayed body on `/v1/version`!
    let slow_listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let slow_port = slow_listener.local_addr().unwrap().port();
    thread::spawn(move || {
        if let Ok((mut s, _)) = slow_listener.accept() {
            let mut buf = [0u8; 512];
            let _ = s.read(&mut buf);
            thread::sleep(Duration::from_millis(120));
            let _ = s.write_all(
                b"HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: 20\r\n\r\n",
            );
            let _ = s.flush();
            thread::sleep(Duration::from_millis(450));
            let _ = s.write_all(b"{\"engine_sha\":\"abc\"}");
        }
    });
    let slow_client = RuntimeClient::new(
        format!("http://127.0.0.1:{slow_port}"),
        RuntimeIdentity::new("tester", None, "ghp_mocktoken"),
        Duration::from_secs(5),
    )
    .unwrap();
    let v_start = Instant::now();
    let v_err = slow_client
        .get_version_with_total_deadline(Duration::from_millis(250))
        .unwrap_err();
    let v_elapsed = v_start.elapsed();
    assert_eq!(v_err.code(), "timeout");
    assert!(
        v_elapsed < Duration::from_millis(450),
        "single total deadline must cap headers+body combined, took {v_elapsed:?}"
    );

    // 6. R-16: `pdd test --json` against unreachable runtime returns exit 4 (NOT 5)!
    let tmp = tempdir().unwrap();
    let state_dir = tempdir().unwrap();
    init_git(tmp.path());
    write_single_story_repo(tmp.path(), "calc");
    commit_all(tmp.path());
    let closed_port = {
        let l = TcpListener::bind("127.0.0.1:0").unwrap();
        l.local_addr().unwrap().port()
    };
    let mut env = BTreeMap::new();
    env.insert(
        "PDD_RUNTIME_URL".to_string(),
        format!("http://127.0.0.1:{closed_port}"),
    );
    env.insert("GH_TOKEN".to_string(), "ghp_mocktoken123456".to_string());
    env.insert(
        "PDD_STATE_DIR".to_string(),
        state_dir.path().to_string_lossy().into_owned(),
    );
    assert_eq!(
        run_check(
            tmp.path(),
            &[],
            &CheckOptions {
                json: true,
                ..CheckOptions::default()
            },
            &env,
        ),
        4
    );

    // 7. Read-only `run_request_mode` (--request <UUID>) issues ONLY GET /v1/runs/{uuid} with 0 POSTs!
    let req_uuid = "99999999-9999-4999-8999-999999999999";
    let req_srv = TestHttpServer::start(2, move |req| {
        assert_eq!(req.method, "GET");
        assert_eq!(req.path, format!("/v1/runs/{req_uuid}"));
        (
            200,
            "application/json".to_string(),
            json!({
                "id": req_uuid,
                "state": "passed",
                "scenario": "tests/calc.json",
                "usage": { "calls": 1 }
            })
            .to_string(),
        )
    });
    env.insert("PDD_RUNTIME_URL".to_string(), req_srv.origin.clone());
    assert_eq!(run_request_mode(tmp.path(), req_uuid, true, false, &env), 0);
    assert!(req_srv.requests().iter().all(|r| r.method == "GET"));

    // 8. P1-16: clause_table 400 fallback re-registers live_bridge!
    let mdir = tempdir().unwrap();
    let mfile = mdir.path().join("manifest.json");
    fs::write(
        &mfile,
        json!({
            "schema_version": "pdd.local-commands.v1",
            "commands": { "tool.ping": ["printf", "ok"] }
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        tmp.path().join("fallback.css"),
        "/* recovered check fixture */",
    )
    .unwrap();
    let reg_count = Arc::new(AtomicUsize::new(0));
    let reg_count_c = Arc::clone(&reg_count);
    let fb_srv = TestHttpServer::start(20, move |req| {
        if req.path == "/v1/capacity" {
            return (
                200,
                "application/json".to_string(),
                json!({
                    "ok": true,
                    "maintenance": false,
                    "features": [
                        "clause-citations-v1",
                        "owner-local-check-v1",
                        "private-live-reports-v1"
                    ]
                })
                .to_string(),
            );
        }
        if req.path == "/v1/lint" {
            let b = extract_multipart_req_json(req);
            let rid = b["requestId"].as_str().unwrap();
            return (
                200,
                "application/json".to_string(),
                json!({ "id": rid, "requestId": rid, "command": "lint", "state": "passed", "result": { "problems_complete": true } })
                    .to_string(),
            );
        }
        if req.path == "/v1/local-commands/registrations" {
            let n = reg_count_c.fetch_add(1, Ordering::SeqCst) + 1;
            let b: Value = serde_json::from_slice(&req.body).unwrap();
            return (
                200,
                "application/json".to_string(),
                json!({
                    "schema_version": "prompt-runtime.local-commands.v1",
                    "capability": "execute-command-v1",
                    "client_id": b["client_id"],
                    "registration_id": format!("reg-{n}"),
                    "epoch": n
                })
                .to_string(),
            );
        }
        if req.path.ends_with("/revoke") {
            return (
                200,
                "application/json".to_string(),
                json!({"ok":true}).to_string(),
            );
        }
        if req.path == "/v1/check" {
            let b = extract_multipart_req_json(req);
            let rid = b["requestId"].as_str().unwrap();
            if b.get("clause_table").is_some() {
                return (
                    400,
                    "application/json".to_string(),
                    json!({ "error": { "code": "invalid-request", "message": "clause_table rejected" } })
                        .to_string(),
                );
            }
            if !String::from_utf8_lossy(&req.body).contains("/* recovered check fixture */") {
                return (422, "application/json".to_string(), json!({
                    "error": {"code": "dependency-file-unreadable", "details": {"path": "fallback.css"}}
                }).to_string());
            }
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
    let mut fb_env = BTreeMap::new();
    fb_env.insert("PDD_RUNTIME_URL".to_string(), fb_srv.origin.clone());
    fb_env.insert("GH_TOKEN".to_string(), "ghp_mocktoken123456".to_string());
    fb_env.insert(
        "PDD_STATE_DIR".to_string(),
        state_dir.path().to_string_lossy().into_owned(),
    );
    let fb_ext = CheckOptionsExt {
        base: CheckOptions {
            fresh: true,
            poll_ms: Some(10),
            ..CheckOptions::default()
        },
        retry_unresolved: None,
        live_local: LiveLocalOptions {
            enabled: true,
            command_manifest: Some(mfile.to_string_lossy().into_owned()),
            allow_live_writes: false,
        },
        skip_auto_reconcile: true,
        suppress_stdout: false,
    };
    assert_eq!(run_check_ext(tmp.path(), &[], &fb_ext, &fb_env), 0);
    assert_eq!(
        reg_count.load(Ordering::SeqCst),
        3,
        "each fallback must register a fresh bridge before retrying"
    );
}

//! End-to-end loopback HTTP wire parity tests for `@promptdriven/runtime-client@2.0.0`:
//! - `GET /v1/version` sending `X-PDD-Features: product-parts-v1` + fail-closed product check
//! - `GET /v1/try/{id}/world?after=...` (200, 204, 409 world-cursor-reset, older-seq & epoch guards)
//! - `GET /v1/try/{id}/screen/api/action?id=...` (unconfirmed fail-closed + confirmed recovery)
//! - `GET /v1/try/{id}/tests`, `GET /v1/try/{id}/approvals`, `POST /v1/try/{id}/approvals/{id}`

use pdd_runtime::client::auth::RuntimeIdentity;
use pdd_runtime::client::RuntimeClient;
use pdd_runtime::direct::program::{recover_program_action, sync_program_world};
use pdd_runtime::direct::try_sync::{
    deliver_journaled_approval_answers, fetch_try_approvals, fetch_try_saved_tests,
    post_try_approval_answer, sync_try_session_once, TrySyncOutcome,
};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::io::{Read, Write};
use std::net::TcpListener;
use std::sync::{Arc, Mutex};
use std::thread;

#[derive(Debug, Clone)]
struct RecordedReq {
    method: String,
    target: String,
    headers: BTreeMap<String, String>,
    body: String,
}

type HandlerFn = Box<dyn Fn(&RecordedReq) -> (u16, String, String) + Send + Sync>;

struct MockServer {
    origin: String,
    recorded: Arc<Mutex<Vec<RecordedReq>>>,
    handle: Option<thread::JoinHandle<()>>,
}

impl MockServer {
    fn start(expected_requests: usize, handler: HandlerFn) -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind loopback");
        let port = listener.local_addr().expect("local_addr").port();
        let origin = format!("http://127.0.0.1:{port}");
        let recorded = Arc::new(Mutex::new(Vec::new()));
        let rec_clone = Arc::clone(&recorded);
        let handle = thread::spawn(move || {
            for _ in 0..expected_requests {
                let (mut stream, _) = listener.accept().expect("accept");
                let req = read_http_request(&mut stream);
                let (status, ct, body) = handler(&req);
                rec_clone.lock().expect("lock").push(req);
                let reason = match status {
                    200 => "OK",
                    204 => "No Content",
                    404 => "Not Found",
                    409 => "Conflict",
                    _ => "Error",
                };
                let resp = format!(
                    "HTTP/1.1 {status} {reason}\r\nContent-Type: {ct}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                    body.len()
                );
                let _ = stream.write_all(resp.as_bytes());
                let _ = stream.flush();
            }
        });
        Self {
            origin,
            recorded,
            handle: Some(handle),
        }
    }

    fn client(&self) -> RuntimeClient {
        let id = RuntimeIdentity::new("octocat", None, "test-token");
        RuntimeClient::new(self.origin.clone(), id, std::time::Duration::from_secs(10))
            .expect("client")
    }

    fn finish(mut self) -> Vec<RecordedReq> {
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
        self.recorded.lock().expect("lock").clone()
    }
}

fn read_http_request(stream: &mut std::net::TcpStream) -> RecordedReq {
    let mut buf = Vec::new();
    let mut chunk = [0u8; 4096];
    let mut header_end = None;
    let mut content_len = 0usize;
    loop {
        let n = stream.read(&mut chunk).expect("read");
        if n == 0 {
            break;
        }
        buf.extend_from_slice(&chunk[..n]);
        if header_end.is_none() {
            if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
                header_end = Some(pos + 4);
                let hdr_str = String::from_utf8_lossy(&buf[..pos]);
                for line in hdr_str.lines().skip(1) {
                    if let Some((k, v)) = line.split_once(':') {
                        if k.trim().eq_ignore_ascii_case("content-length") {
                            content_len = v.trim().parse().unwrap_or(0);
                        }
                    }
                }
            }
        }
        if let Some(end) = header_end {
            if buf.len() >= end + content_len {
                break;
            }
        }
    }
    let end = header_end.unwrap_or(buf.len());
    let hdr_str = String::from_utf8_lossy(&buf[..end]).to_string();
    let mut lines = hdr_str.lines();
    let req_line = lines.next().unwrap_or("");
    let mut parts = req_line.split_whitespace();
    let method = parts.next().unwrap_or("").to_string();
    let target = parts.next().unwrap_or("").to_string();
    let mut headers = BTreeMap::new();
    for line in lines {
        if let Some((k, v)) = line.split_once(':') {
            headers.insert(k.trim().to_ascii_lowercase(), v.trim().to_string());
        }
    }
    let body = String::from_utf8_lossy(&buf[end..buf.len().min(end + content_len)]).to_string();
    RecordedReq {
        method,
        target,
        headers,
        body,
    }
}

#[test]
fn version_endpoint_sends_x_pdd_features_and_gates_product_parts_v1() {
    let srv = MockServer::start(
        2,
        Box::new(|req| {
            assert_eq!(req.method, "GET");
            assert_eq!(req.target, "/v1/version");
            assert_eq!(
                req.headers.get("x-pdd-features").map(String::as_str),
                Some("product-parts-v1"),
                "GET /v1/version must send X-PDD-Features: product-parts-v1"
            );
            static CALLS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            let idx = CALLS.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            if idx == 0 {
                (
                    200,
                    "application/json".to_string(),
                    json!({"version": "1.0.0", "features": ["blob-sync-v1"]}).to_string(),
                )
            } else {
                (
                    200,
                    "application/json".to_string(),
                    json!({"version": "2.0.0", "features": ["blob-sync-v1", "product-parts-v1"]})
                        .to_string(),
                )
            }
        }),
    );
    let client = srv.client();

    // First call: server lacks product-parts-v1 -> fails closed with exit 5.
    let err = client
        .check_product_parts_support()
        .expect_err("must fail closed without product-parts-v1");
    assert_eq!(err.0, 5);
    assert!(
        err.1.contains("product-parts-v1") && err.1.contains("Nothing was uploaded"),
        "unexpected error: {}",
        err.1
    );

    // Second call: server advertises product-parts-v1 -> Ok.
    client
        .check_product_parts_support()
        .expect("must pass with product-parts-v1");

    let recorded = srv.finish();
    assert_eq!(recorded.len(), 2);
}

#[test]
fn cloud_unavailable_503_uses_access_check_failure() {
    let product_support_error = |code: &'static str| {
        let srv = MockServer::start(
            1,
            Box::new(move |_| {
                (
                    503,
                    "application/json".to_string(),
                    json!({"error": {"code": code}}).to_string(),
                )
            }),
        );
        let error = srv.client().check_product_parts_support().unwrap_err();
        srv.finish();
        error
    };

    let cloud_unavailable = product_support_error("cloud-unavailable");
    assert_eq!(cloud_unavailable.0, 5);
    assert_eq!(
        cloud_unavailable,
        product_support_error("access-check-unavailable")
    );
}

#[test]
fn program_world_sync_and_screen_action_recovery_wire_contract() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let data_file = tmp.path().join("world.json");
    let epoch_a = "0123456789abcdef0123456789abcdef";
    let epoch_b = "fedcba9876543210fedcba9876543210";
    let step = Arc::new(Mutex::new(0usize));
    let step_h = Arc::clone(&step);

    let srv = MockServer::start(
        7,
        Box::new(move |req| {
            let mut n = step_h.lock().expect("lock");
            *n += 1;
            match *n {
                // 1: initial sync_program_world ?after=0 -> 200 v1
                1 => {
                    assert_eq!(req.target, "/v1/try/try-42/world?after=0");
                    (
                        200,
                        "application/json".to_string(),
                        json!({"version": format!("{epoch_a}:1"), "world": {"count": 1}})
                            .to_string(),
                    )
                }
                // 2: sync_program_world ?after=epoch_a%3A1 -> 204 unchanged
                2 => {
                    assert_eq!(
                        req.target,
                        format!("/v1/try/try-42/world?after={epoch_a}%3A1")
                    );
                    (204, "application/json".to_string(), String::new())
                }
                // 3: sync_program_world -> 409 world-cursor-reset
                3 => (
                    409,
                    "application/json".to_string(),
                    json!({"error": {"code": "world-cursor-reset"}}).to_string(),
                ),
                // 4: automatic fallback retry ?after=0 -> new epoch_b:2
                4 => {
                    assert_eq!(req.target, "/v1/try/try-42/world?after=0");
                    (
                        200,
                        "application/json".to_string(),
                        json!({"version": format!("{epoch_b}:2"), "world": {"count": 2}})
                            .to_string(),
                    )
                }
                // 5: recover_program_action screen action unconfirmed -> fails closed
                5 => {
                    assert_eq!(req.target, "/v1/try/try-42/screen/api/action?id=act-99");
                    (
                        200,
                        "application/json".to_string(),
                        json!({"action": {"action_id": "act-99", "verdict": "running"}})
                            .to_string(),
                    )
                }
                // 6: recover_program_action screen action confirmed -> triggers world sync (#7)
                6 => {
                    assert_eq!(req.target, "/v1/try/try-42/screen/api/action?id=act-99");
                    (
                        200,
                        "application/json".to_string(),
                        json!({"action": {"action_id": "act-99", "verdict": "passed"}}).to_string(),
                    )
                }
                // 7: post-recovery world sync -> epoch_b:3
                7 => {
                    assert_eq!(
                        req.target,
                        format!("/v1/try/try-42/world?after={epoch_b}%3A2")
                    );
                    (
                        200,
                        "application/json".to_string(),
                        json!({"version": format!("{epoch_b}:3"), "world": {"count": 3}})
                            .to_string(),
                    )
                }
                other => panic!("unexpected request #{other}: {} {}", req.method, req.target),
            }
        }),
    );

    let client = srv.client();
    let mut rec = json!({"id": "try-42"});

    sync_program_world(&client, "try-42", &mut rec, Some(&data_file)).expect("initial sync");
    assert_eq!(rec["world_version"], format!("{epoch_a}:1"));
    assert_eq!(
        serde_json::from_str::<Value>(&std::fs::read_to_string(&data_file).unwrap()).unwrap(),
        json!({"count": 1})
    );

    sync_program_world(&client, "try-42", &mut rec, Some(&data_file)).expect("204 unchanged");
    assert_eq!(rec["world_version"], format!("{epoch_a}:1"));

    sync_program_world(&client, "try-42", &mut rec, Some(&data_file)).expect("409 cursor reset");
    assert_eq!(rec["world_version"], format!("{epoch_b}:2"));
    assert_eq!(
        serde_json::from_str::<Value>(&std::fs::read_to_string(&data_file).unwrap()).unwrap(),
        json!({"count": 2})
    );

    rec["pending"] = json!({"kind": "screen", "id": "act-99"});
    let err = recover_program_action(&client, "try-42", &mut rec, Some(&data_file))
        .expect_err("unconfirmed screen action must fail closed");
    assert_eq!(err.0, 3);
    assert!(err.1.contains("no action was repeated"));
    assert!(rec.get("pending").is_some(), "pending id must be kept");

    recover_program_action(&client, "try-42", &mut rec, Some(&data_file))
        .expect("confirmed screen action recovery");
    assert!(rec.get("pending").is_none(), "pending cleared after commit");
    assert_eq!(rec["world_version"], format!("{epoch_b}:3"));
    assert_eq!(
        serde_json::from_str::<Value>(&std::fs::read_to_string(&data_file).unwrap()).unwrap(),
        json!({"count": 3})
    );

    assert_eq!(srv.finish().len(), 7);
}

#[test]
fn try_saved_tests_and_approvals_wire_sync_and_post_answer() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let state_dir = tmp.path();

    let srv = MockServer::start(
        6,
        Box::new(|req| match (req.method.as_str(), req.target.as_str()) {
            ("GET", "/v1/try/try-77/tests") => (
                200,
                "application/json".to_string(),
                json!({
                    "tests": [{
                        "id": "case-1",
                        "name": "happy path",
                        "story_path": "stories/login.md",
                        "test": {"story_path": "stories/login.md", "steps": []}
                    }]
                })
                .to_string(),
            ),
            ("GET", "/v1/try/try-77/approvals") => (
                200,
                "application/json".to_string(),
                json!({
                    "approvals": [{
                        "id": "appr_01",
                        "state": "pending",
                        "prompt_path": "prompts/billing.prompt.md",
                        "prose_sha256": "abc123"
                    }]
                })
                .to_string(),
            ),
            ("POST", "/v1/try/try-77/approvals/appr_01") => {
                let body: Value = serde_json::from_str(&req.body).expect("json body");
                assert_eq!(body["state"], "done");
                (
                    200,
                    "application/json".to_string(),
                    json!({"ok": true}).to_string(),
                )
            }
            ("POST", "/v1/try/try-77/approvals/appr_conflict") => (
                409,
                "application/json".to_string(),
                json!({"error": {"message": "already decided"}}).to_string(),
            ),
            (m, t) => panic!("unexpected route: {m} {t}"),
        }),
    );

    let client = srv.client();

    // Direct fetch checks (#1, #2)
    let (out_t, tests) = fetch_try_saved_tests(&client, "try-77");
    assert_eq!(out_t, TrySyncOutcome::Ok);
    assert_eq!(tests.len(), 1);
    assert_eq!(tests[0].id, "case-1");

    let (out_a, approvals) = fetch_try_approvals(&client, "try-77");
    assert_eq!(out_a, TrySyncOutcome::Ok);
    assert_eq!(approvals.len(), 1);
    assert_eq!(approvals[0].id, "appr_01");

    // Non-blocking sync writes journals for both tests and noticed approvals (#3, #4)
    sync_try_session_once(&client, state_dir, "try-77", "login");
    let tests_journal: Value = serde_json::from_str(
        &std::fs::read_to_string(state_dir.join("tries/try-77.tests.json")).expect("tests journal"),
    )
    .expect("json");
    assert_eq!(tests_journal["case-1"]["name"], "happy path");
    let appr_journal_path = state_dir.join("tries/try-77.approvals.json");
    let mut appr_journal: Value =
        serde_json::from_str(&std::fs::read_to_string(&appr_journal_path).expect("appr journal"))
            .expect("json");
    assert_eq!(appr_journal["appr_01"]["noticed"], true);

    // Record person's terminal decision and deliver via POST /v1/try/try-77/approvals/appr_01 (#5)
    appr_journal["appr_01"]["state"] = json!("done");
    std::fs::write(
        &appr_journal_path,
        serde_json::to_string_pretty(&appr_journal).unwrap(),
    )
    .unwrap();
    let del = deliver_journaled_approval_answers(&client, state_dir, "try-77").expect("deliver");
    assert_eq!(del, TrySyncOutcome::Ok);
    let updated: Value =
        serde_json::from_str(&std::fs::read_to_string(&appr_journal_path).unwrap()).unwrap();
    assert_eq!(updated["appr_01"]["posted"], true);

    // Conflict (409) surfaces clear error (#6)
    let conflict = post_try_approval_answer(&client, "try-77", "appr_conflict", "declined")
        .expect_err("409 must error");
    assert!(conflict.contains("conflicts with the server decision"));

    assert_eq!(srv.finish().len(), 6);
}

#[test]
fn pr_3809_reconcile_format_labels_snapshot_commit_and_prefers_snapshot_over_server() {
    use pdd_runtime::check::reconcile::format_check_reconciliation;

    let make = |prov: Value| {
        json!({
            "request_id": "11111111-1111-4111-8111-111111111111",
            "http_status": 200,
            "disposition": { "state": "passed", "verdict": "passed" },
            "dispatch": { "status": "dispatched", "proven": true },
            "accounting": {
                "status": "complete",
                "accounting_complete": true,
                "calls": 2,
                "known_calls": 2,
                "unknown_calls": 0,
                "cap": 40
            },
            "retry": { "blocked": false },
            "evidence": { "proof_basis": ["receipt_store"], "contradictions": [] },
            "provenance": prov
        })
    };

    // 1. Legacy server_commit renders snapshot=<12>, never server=.
    let legacy = format_check_reconciliation(&make(json!({
        "source_sha256": "a".repeat(64),
        "engine_sha": "b".repeat(40),
        "server_commit": "c".repeat(40),
        "sources_consulted": ["receipt_store"]
    })));
    assert!(legacy.contains("Provenance: source=aaaaaaaaaaaa, engine=bbbbbbbbbbbb, snapshot=cccccccccccc, sources=receipt_store"), "{legacy}");
    assert!(!legacy.contains("server="), "{legacy}");

    // 2. Canonical snapshot_commit renders snapshot=<12>.
    let canonical = format_check_reconciliation(&make(json!({
        "source_sha256": "1".repeat(64),
        "engine_sha": "2".repeat(40),
        "snapshot_commit": "3".repeat(40)
    })));
    assert!(
        canonical.contains(
            "Provenance: source=111111111111, engine=222222222222, snapshot=333333333333"
        ),
        "{canonical}"
    );
    assert!(!canonical.contains("server="), "{canonical}");

    // 3. When both are present, snapshot_commit wins and only one snapshot= renders.
    let both = format_check_reconciliation(&make(json!({
        "engine_sha": "d".repeat(40),
        "snapshot_commit": "e".repeat(40),
        "server_commit": "f".repeat(40)
    })));
    assert!(
        both.contains("Provenance: engine=dddddddddddd, snapshot=eeeeeeeeeeee"),
        "{both}"
    );
    assert_eq!(both.matches("snapshot=").count(), 1, "{both}");
    assert!(!both.contains("server="), "{both}");

    // 4. Blank/control-only snapshot_commit falls back to server_commit with control chars stripped.
    let fallback = format_check_reconciliation(&make(json!({
        "snapshot_commit": " \n\t ",
        "server_commit": "\u{001b}1234567890ab\rcdef"
    })));
    assert!(
        fallback.contains("Provenance: snapshot=1234567890ab"),
        "{fallback}"
    );

    // 5. Neither present omits snapshot=.
    let neither = format_check_reconciliation(&make(json!({
        "source_sha256": "9".repeat(64),
        "engine_sha": "8".repeat(40)
    })));
    assert!(
        neither.contains("Provenance: source=999999999999, engine=888888888888"),
        "{neither}"
    );
    assert!(!neither.contains("snapshot="), "{neither}");
    assert!(!neither.contains("server="), "{neither}");
}

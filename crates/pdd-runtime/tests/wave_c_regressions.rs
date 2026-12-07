//! Wave C permanent regression tests covering:
//! - Item 1 (`R1-P0-1`): `BatchRecord.created_at` ISO-8601 string + Node `batch.json` compat
//! - Item 2 (`NEW-R3-01`): Direct prompt `inspect_program` / `run_program` omits `"paths"` on `/v1/lint`
//! - Item 5 (`R1-P1-3`): `#3522` omitted-criteria v1 `source_sha256`, `executable_interface_text` (`kind`),
//!   layout-preserving `$seed` expansion, and `coverage.runtime` exclusions
//! - Item 7 (`R1-P1-5`): 0-Story/1-prompt `--live-local` check before `NO_TESTS`
//! - Item 8 (`R1-P1-6`): `#3665` nested `result.report.samples[].steps[].checks[]` -> `failed_checks` + citations + warnings
//! - Item 9 (`R1-P1-7`): `--reconcile <BATCH>` & `--reconcile-stale` check local `already-resolved` before `gh auth`

use pdd_core::discovery::discover_project;
use pdd_core::scenario::compile_scenario_text;
use pdd_runtime::check::binding_plan::build_binding_coverage;
use pdd_runtime::check::render::render_text;
use pdd_runtime::check::{run_check_ext, CheckOptions, CheckOptionsExt};
use pdd_runtime::client::archive::{
    capture_source, executable_interface_text, CaptureSourceOptions,
};
use pdd_runtime::client::auth::RuntimeIdentity;
use pdd_runtime::client::clauses::extract_prompt_clauses;
use pdd_runtime::client::contract_refs::{expand_source, ExpandFormat};
use pdd_runtime::client::state::{load_batch, BatchRecord, SlotRecord};
use pdd_runtime::client::RuntimeClient;
use pdd_runtime::direct::program::{inspect_program, run_direct_program, ProgramOptions};
use pdd_runtime::direct::{run_try_ext, TryOptions, TryOptionsExt};
use pdd_runtime::live_local::LiveLocalOptions;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Write};
use std::net::TcpListener;
use std::path::Path;
use std::process::Command;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;
use tempfile::tempdir;

fn init_git(dir: &Path) {
    for args in [
        &["init", "-q", "-b", "main"][..],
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

struct CapturedReq {
    method: String,
    path: String,
    body: Vec<u8>,
}

struct MiniHttpServer {
    origin: String,
    stop: Arc<AtomicBool>,
    handle: Option<thread::JoinHandle<()>>,
}

impl MiniHttpServer {
    fn start<F>(handler: F) -> Self
    where
        F: Fn(&CapturedReq) -> (u16, String) + Send + Sync + 'static,
    {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        listener.set_nonblocking(true).unwrap();
        let stop = Arc::new(AtomicBool::new(false));
        let stop_bg = Arc::clone(&stop);
        let handler = Arc::new(handler);
        let handle = thread::spawn(move || {
            while !stop_bg.load(Ordering::SeqCst) {
                match listener.accept() {
                    Ok((mut stream, _)) => {
                        let _ = stream.set_nonblocking(false);
                        let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
                        let req = read_http_request(&mut stream);
                        let (status, body) = handler(&req);
                        let reason = match status {
                            200 => "OK",
                            400 => "Bad Request",
                            _ => "Error",
                        };
                        let resp = format!(
                            "HTTP/1.1 {status} {reason}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                            body.len()
                        );
                        let _ = stream.write_all(resp.as_bytes());
                        let _ = stream.flush();
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(5));
                    }
                    Err(_) => break,
                }
            }
        });
        Self {
            origin: format!("http://127.0.0.1:{}", addr.port()),
            stop,
            handle: Some(handle),
        }
    }
}

impl Drop for MiniHttpServer {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::SeqCst);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

fn read_http_request(stream: &mut std::net::TcpStream) -> CapturedReq {
    let mut buf = Vec::new();
    let mut chunk = [0u8; 4096];
    let mut header_end = None;
    let mut content_len = 0usize;
    loop {
        match stream.read(&mut chunk) {
            Ok(0) => break,
            Ok(n) => {
                buf.extend_from_slice(&chunk[..n]);
                if header_end.is_none() {
                    if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
                        header_end = Some(pos + 4);
                        let head = String::from_utf8_lossy(&buf[..pos]);
                        for line in head.lines() {
                            if let Some((k, v)) = line.split_once(':') {
                                if k.eq_ignore_ascii_case("content-length") {
                                    content_len = v.trim().parse().unwrap_or(0);
                                }
                            }
                        }
                    }
                }
                if let Some(he) = header_end {
                    if buf.len() >= he + content_len {
                        break;
                    }
                }
            }
            Err(_) => break,
        }
    }
    let he = header_end.unwrap_or(buf.len());
    let head_str = String::from_utf8_lossy(&buf[..he]);
    let first = head_str.lines().next().unwrap_or("GET / HTTP/1.1");
    let mut parts = first.split_whitespace();
    let method = parts.next().unwrap_or("GET").to_string();
    let path = parts.next().unwrap_or("/").to_string();
    let body = if he < buf.len() {
        buf[he..].to_vec()
    } else {
        Vec::new()
    };
    CapturedReq { method, path, body }
}

fn extract_multipart_request_json(body: &[u8]) -> Value {
    let text = String::from_utf8_lossy(body);
    let marker = "name=\"request\"";
    let start = text.find(marker).expect("multipart request field");
    let after = &text[start..];
    let body_start = after.find("\r\n\r\n").unwrap() + 4;
    let rest = &after[body_start..];
    let end = rest.find("\r\n--").unwrap_or(rest.len());
    serde_json::from_str(&rest[..end]).expect("valid request json")
}

#[cfg(unix)]
fn install_fake_gh(bin_dir: &Path) {
    use std::os::unix::fs::PermissionsExt;
    fs::create_dir_all(bin_dir).unwrap();
    let gh = bin_dir.join("gh");
    fs::write(
        &gh,
        "#!/bin/sh\nif [ \"$1\" = \"auth\" ] && [ \"$2\" = \"token\" ]; then\n  echo \"ghp_wave_c_test_token\"\n  exit 0\nfi\nif [ \"$1\" = \"api\" ]; then\n  echo '{\"login\":\"wavec-tester\"}'\n  exit 0\nfi\nexit 0\n",
    )
    .unwrap();
    let mut perms = fs::metadata(&gh).unwrap().permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&gh, perms).unwrap();
}

#[test]
fn item1_node_batch_json_iso_created_at_checks_object_and_details_render() {
    let state_dir = tempdir().unwrap();
    let batch_id = "20261027-162747-ib35";
    let batch_dir = state_dir.path().join("batches").join(batch_id);
    fs::create_dir_all(&batch_dir).unwrap();

    // Node 0.1.54 batch.json: ISO-8601 created_at & cached_at, object `checks`, `all_checks`, object `reason`.
    let node_batch = json!({
        "version": 1,
        "batch": batch_id,
        "intent": "check",
        "root": "/tmp/coffee-repo",
        "created_at": "2026-10-27T16:27:47.000Z",
        "rows": [{
            "test": "tests/place-order.json",
            "story": "place-order",
            "story_path": "user_stories/place-order.md",
            "title": "Place a coffee order",
            "state": "failed",
            "reason": { "code": "check-failed", "message": "total mismatch" },
            "request_ids": ["11111111-1111-4111-8111-111111111111"],
            "calls": 1,
            "accounting_complete": true,
            "cached_at": "2026-10-27T16:27:48.000Z",
            "checks": { "passed": 0, "total": 1 },
            "all_checks": [{
                "criterion_id": "AC1",
                "step_id": "order",
                "target": "result",
                "path": "/total",
                "op": "equals",
                "expected": 350,
                "actual": 400,
                "passed": false,
                "detail": "Expected total 350 but got 400."
            }]
        }]
    });
    fs::write(
        batch_dir.join("batch.json"),
        serde_json::to_string_pretty(&node_batch).unwrap(),
    )
    .unwrap();

    let rec = load_batch(state_dir.path(), batch_id).expect("must load Node 0.1.54 batch.json");
    assert_eq!(rec.created_at, Some(1_793_118_467));
    assert_eq!(rec.rows.len(), 1);
    assert_eq!(rec.rows[0].cached_at, Some(1_793_118_468));
    assert_eq!(rec.rows[0].reason.as_deref(), Some("total mismatch"));
    assert_eq!(rec.rows[0].all_checks.as_ref().unwrap().len(), 1);

    let plain = render_text(&rec.rows, Some(batch_id), None, false, &[]);
    assert!(!plain.contains("Checks for Place a coffee order (tests/place-order.json):"));

    let detailed = render_text(&rec.rows, Some(batch_id), None, true, &[]);
    assert!(
        detailed.contains("Checks for Place a coffee order (tests/place-order.json):"),
        "missing details header: {detailed}"
    );
    assert!(
        detailed.contains("/total"),
        "missing check path: {detailed}"
    );

    // Also verify numeric epoch seconds/ms and SlotRecord ISO-8601 compatibility.
    let int_batch: BatchRecord = serde_json::from_value(json!({
        "version": 1,
        "batch": "20261027-162747-aa11",
        "intent": "check",
        "root": "/tmp/r",
        "created_at": 1_793_118_467_000u64,
        "rows": []
    }))
    .unwrap();
    assert_eq!(int_batch.created_at, Some(1_793_118_467));

    let iso_slot: SlotRecord = serde_json::from_value(json!({
        "id": "slot-1",
        "state": "active",
        "pid": 1234,
        "kind": "check",
        "started_at": "2026-10-27T16:27:47.000Z",
        "updated_at": "2026-10-27T16:27:48.500Z"
    }))
    .unwrap();
    assert_eq!(iso_slot.started_at, 1_793_118_467_000);
    assert_eq!(iso_slot.updated_at, Some(1_793_118_468_500));
}

#[test]
fn item2_direct_prompt_lint_omits_paths_and_succeeds_on_live_shape_server() {
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let state = tmp.path().join("state");
    let bin = tmp.path().join("bin");
    fs::create_dir_all(repo.join("prompts")).unwrap();
    init_git(&repo);
    fs::write(
        repo.join("prompts/adder.prompt.md"),
        r#"# Adder CLI

Adds two integers from command-line arguments.

<details><summary>Runtime interface</summary>

```json
{
  "schema_version": "prompt-runtime.interface.v1",
  "status": "approved",
  "entries": [{
    "operation": "main",
    "input_schema": {
      "type": "object",
      "properties": { "argv": { "type": "array", "items": { "type": "string" } } },
      "required": ["argv"]
    },
    "result_schema": {
      "type": "object",
      "properties": {
        "stdout": { "type": "string" },
        "stderr": { "type": "string" },
        "exit_code": { "type": "integer" }
      },
      "required": ["stdout", "stderr", "exit_code"]
    }
  }],
  "conventions": [
    { "path": "/entries/0/input_schema", "convention": "cli" },
    { "path": "/entries/0/result_schema", "convention": "cli" }
  ],
  "resources": [],
  "calls": []
}
```
</details>
"#,
    )
    .unwrap();
    commit_all(&repo);

    let saw_paths_field = Arc::new(AtomicBool::new(false));
    let saw_paths_clone = Arc::clone(&saw_paths_field);
    let srv = MiniHttpServer::start(move |req| {
        if req.method == "GET" && req.path == "/v1/capacity" {
            // Even when server omits "lazy-interfaces" from /v1/capacity, runtime-client@2.0.0
            // ALWAYS sends `lazy_interfaces: true` unconditionally.
            return (200, json!({ "features": ["lint-tests"] }).to_string());
        }
        if req.method == "POST" && req.path == "/v1/lint" {
            let payload = extract_multipart_request_json(&req.body);
            assert_eq!(payload["lazy_interfaces"], Value::Bool(true));
            if payload.get("paths").is_some() {
                saw_paths_clone.store(true, Ordering::SeqCst);
                return (
                    400,
                    json!({ "error": { "code": "unsupported", "message": "Path-filtered lint is not implemented in this draft." } }).to_string(),
                );
            }
            let rid = payload["requestId"].as_str().unwrap();
            // Live-shape response without `report.program` section
            return (
                200,
                json!({
                    "id": rid,
                    "requestId": rid,
                    "command": "lint",
                    "state": "passed",
                    "result": {
                        "problems_complete": true,
                        "report": { "lint": { "complete": true } }
                    }
                })
                .to_string(),
            );
        }
        if req.method == "POST" && req.path == "/v1/try" {
            let payload = extract_multipart_request_json(&req.body);
            assert_eq!(payload["lazy_interfaces"], Value::Bool(true));
            let rid = payload["requestId"].as_str().unwrap();
            return (
                200,
                json!({
                    "id": rid,
                    "requestId": rid,
                    "command": "try",
                    "state": "passed",
                    "result": { "session": { "id": "sess-adder-1", "state": "running" } }
                })
                .to_string(),
            );
        }
        if req.method == "POST" && req.path == "/v1/try/sess-adder-1/call" {
            let body: Value = serde_json::from_slice(&req.body).unwrap();
            let argv = body["input"]["argv"].as_array().unwrap();
            assert_eq!(argv.len(), 2);
            return (
                200,
                json!({
                    "state": "passed",
                    "result": { "program_result": { "stdout": "15\n", "stderr": "", "exit_code": 0 } }
                })
                .to_string(),
            );
        }
        (404, "{}".to_string())
    });

    // 1. Direct unit call to `inspect_program`
    let captured = capture_source(
        &repo,
        &CaptureSourceOptions {
            tests: Some(&[]),
            extra_paths: &["prompts/adder.prompt.md".to_string()],
            extra_files: &[],
            app_map: None,
            exclude_fixture_projects: false,
        },
    )
    .unwrap();
    let client = RuntimeClient::new(
        srv.origin.clone(),
        RuntimeIdentity::new("tester", None, "ghp_mock"),
        Duration::from_secs(5),
    )
    .unwrap();
    inspect_program(&client, &captured, None, None)
        .expect("inspect_program must succeed without sending `paths`");
    assert!(!saw_paths_field.load(Ordering::SeqCst));

    // 2. Full `run_direct_program` (`pdd prompts/adder.prompt.md 7 8`)
    #[cfg(unix)]
    {
        install_fake_gh(&bin);
        let mut env = BTreeMap::new();
        env.insert(
            "HOME".to_string(),
            tmp.path().to_string_lossy().into_owned(),
        );
        env.insert(
            "PDD_STATE_DIR".to_string(),
            state.to_string_lossy().into_owned(),
        );
        env.insert("PDD_RUNTIME_URL".to_string(), srv.origin.clone());
        env.insert(
            "PATH".to_string(),
            format!("{}:/usr/bin:/bin", bin.display()),
        );
        let tail = vec!["7".to_string(), "8".to_string()];
        let rc = run_direct_program(
            &repo,
            "prompts/adder.prompt.md",
            &tail,
            &ProgramOptions::default(),
            &env,
        );
        assert_eq!(rc, 0);
        assert!(!saw_paths_field.load(Ordering::SeqCst));
    }
}

#[test]
fn item5_v1_omitted_criteria_sha_kind_strip_seed_layout_and_runtime_coverage() {
    let tmp = tempdir().unwrap();
    let repo = tmp.path();
    init_git(repo);
    fs::create_dir_all(repo.join("prompts")).unwrap();
    fs::create_dir_all(repo.join("user_stories")).unwrap();
    fs::create_dir_all(repo.join("tests")).unwrap();
    fs::create_dir_all(repo.join("contracts")).unwrap();

    // 1. `#3522` v1 scenario omitting top-level criteria & check.criterion_id -> `criterion_id` MUST appear first!
    let echo_story = "# Echo\n\n## Acceptance criteria\n\n1. Echo returns hello.\n";
    fs::write(repo.join("user_stories/echo.md"), echo_story).unwrap();
    let echo_template = "# Echo\n\n<details><summary>Runtime interface</summary>\n\n```json\n{\n  \"kind\": \"partial\",\n  \"status\": \"draft\",\n  \"prose_sha256\": \"__SHA__\",\n  \"limits\": { \"max_steps\": 1, \"max_model_calls\": 1 },\n  \"entries\": [{\n    \"operation\": \"echo\",\n    \"input_schema\": { \"type\": \"object\", \"properties\": {}, \"required\": [], \"additionalProperties\": false },\n    \"result_schema\": { \"type\": \"object\", \"properties\": { \"text\": { \"type\": \"string\" } }, \"required\": [\"text\"], \"additionalProperties\": false }\n  }]\n}\n```\n</details>\n";
    let echo_sha = pdd_core::prompt_meta::prose_sha256(echo_template);
    fs::write(
        repo.join("prompts/echo.prompt.md"),
        echo_template.replace("__SHA__", &echo_sha),
    )
    .unwrap();
    // Valid native-only prompt -> counted in `native_only`
    fs::write(
        repo.join("prompts/native.prompt.md"),
        "---\nkind: native-only\nreason: Uses OS signals directly.\n---\n# Native\n",
    )
    .unwrap();
    // Stale/invalid-interface prompt -> MUST stay in `total` but NOT be counted in `checkable` or `native_only`
    fs::write(
        repo.join("prompts/broken.prompt.md"),
        r#"# Broken

<details><summary>Runtime interface</summary>

```json
{
  "status": "approved",
  "entries": []
}
```
</details>
"#,
    )
    .unwrap();
    let v1_raw = r#"{
  "schema_version": "prompt-runtime.program-scenario.v1",
  "story_path": "user_stories/echo.md",
  "initial_world": {},
  "steps": [
    {
      "step_id": "call-echo",
      "entry_path": "prompts/echo.prompt.md",
      "operation": "echo",
      "input": {},
      "checks": [
        {
          "target": "result",
          "path": "/text",
          "op": "equals",
          "value": "hello"
        }
      ]
    }
  ]
}
"#;
    fs::write(repo.join("tests/echo.json"), v1_raw).unwrap();
    fs::write(
        repo.join("contracts/seed.json"),
        "{\n  \"menu\": {\n    \"latte\": 350\n  },\n  \"orders\": [1, 2]\n}\n",
    )
    .unwrap();
    commit_all(repo);

    let compiled = compile_scenario_text(
        v1_raw,
        "tests/echo.json",
        Some("user_stories/echo.md"),
        Some(echo_story),
    )
    .unwrap();
    assert!(compiled.changed());
    let cap = capture_source(
        repo,
        &CaptureSourceOptions {
            tests: Some(&["tests/echo.json".to_string()]),
            ..CaptureSourceOptions::default()
        },
    )
    .unwrap();
    let captured_test = cap
        .sources()
        .iter()
        .find(|s| s.path() == "tests/echo.json")
        .unwrap();
    let captured_str = std::str::from_utf8(captured_test.bytes()).unwrap();
    assert_eq!(captured_str, compiled.text());
    let chk_pos = captured_str.find("\"checks\"").unwrap();
    let chk_slice = &captured_str[chk_pos..];
    assert!(
        chk_slice.find("\"criterion_id\"").unwrap() < chk_slice.find("\"target\"").unwrap(),
        "v1 omitted-criteria binding must put criterion_id before target: {chk_slice}"
    );

    // 2. `executable_interface_text` strips `"kind": "partial",` (-18 bytes) without reformatting!
    let raw_prompt = fs::read_to_string(repo.join("prompts/echo.prompt.md")).unwrap();
    let stripped = executable_interface_text(&raw_prompt);
    assert!(!stripped.contains("\"kind\""));
    assert_eq!(
        raw_prompt.len() - stripped.len(),
        "\"kind\": \"partial\",".len()
    );

    // 3. Layout-preserving `$seed` expansion keeps `seed.json` layout instead of re-indenting entire scenario!
    let scenario_with_seed = "{\n  \"initial_world\": {\n    \"$seed\": \"contracts/seed.json\",\n    \"set\": { \"/orders\": [] }\n  }\n}\n";
    let expanded = expand_source(
        repo,
        "tests/seed-test.json",
        scenario_with_seed,
        ExpandFormat::Scenario,
    )
    .unwrap();
    assert!(
        expanded.text.contains(
            "\"initial_world\": {\n  \"menu\": {\n    \"latte\": 350\n  },\n  \"orders\": []\n}"
        ),
        "must preserve seed.json layout verbatim: {}",
        expanded.text
    );

    // 4. `coverage.runtime` counts valid checkable & native-only and skips stale/invalid prompts (`1 / 1 / 3`)
    let found = discover_project(repo, true).unwrap();
    let cov = build_binding_coverage(repo, &found, found.tests());
    assert_eq!(cov["runtime"]["total"], 3);
    assert_eq!(cov["runtime"]["checkable"], 1);
    assert_eq!(cov["runtime"]["native_only"], 1);
}

#[test]
fn item7_solo_prompt_repo_live_local_rejects_before_no_tests_with_zero_network_hits() {
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("solo");
    fs::create_dir_all(repo.join("prompts")).unwrap();
    init_git(&repo);
    fs::write(repo.join("prompts/solo.prompt.md"), "# Solo\nSay hi.\n").unwrap();
    commit_all(&repo);

    let hits = Arc::new(AtomicUsize::new(0));
    let hits_clone = Arc::clone(&hits);
    let srv = MiniHttpServer::start(move |_| {
        hits_clone.fetch_add(1, Ordering::SeqCst);
        (500, "unexpected".to_string())
    });

    let mut env = BTreeMap::new();
    env.insert(
        "HOME".to_string(),
        tmp.path().to_string_lossy().into_owned(),
    );
    env.insert(
        "PDD_STATE_DIR".to_string(),
        tmp.path().join("state").to_string_lossy().into_owned(),
    );
    env.insert("PDD_RUNTIME_URL".to_string(), srv.origin.clone());

    let ext = TryOptionsExt {
        base: TryOptions {
            no_open: true,
            ..TryOptions::default()
        },
        live_local: LiveLocalOptions {
            enabled: true,
            command_manifest: Some("/does/not/exist/manifest.json".to_string()),
            allow_live_writes: false,
        },
        ..TryOptionsExt::default()
    };

    assert_eq!(run_try_ext(&repo, &[], &ext, &env), 2);
    assert_eq!(run_try_ext(&repo, &[".".to_string()], &ext, &env), 2);
    assert_eq!(hits.load(Ordering::SeqCst), 0);
}

#[cfg(unix)]
#[test]
fn item8_nested_sample_step_checks_populate_failed_checks_clauses_and_warnings() {
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let state = tmp.path().join("state");
    let bin = tmp.path().join("bin");
    install_fake_gh(&bin);
    fs::create_dir_all(repo.join("prompts")).unwrap();
    fs::create_dir_all(repo.join("user_stories")).unwrap();
    fs::create_dir_all(repo.join("tests")).unwrap();
    init_git(&repo);

    let shout_prompt = "# Shout\n\nTurns input text into uppercase.\n\n## Rules\n\n- Leading and trailing spaces are removed.\n- Characters that are not letters are removed before printing.\n\n## Dependencies\n\nNone.\n";
    fs::write(repo.join("prompts/shout.prompt.md"), shout_prompt).unwrap();
    fs::write(
        repo.join("user_stories/shout.md"),
        "# Shout\n\n## Acceptance criteria\n\n1. Letters are uppercased.\n2. Digits stay in output.\n",
    )
    .unwrap();
    let clauses = extract_prompt_clauses("prompts/shout.prompt.md", shout_prompt);
    let offending = clauses
        .iter()
        .find(|c| c.line == 8 && c.text.contains("Characters that are not letters"))
        .expect("offending clause at line 8")
        .clone();
    fs::write(
        repo.join("tests/shout.json"),
        serde_json::to_string_pretty(&json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": "user_stories/shout.md",
            "criteria": [
                { "id": "AC1", "text": "Letters are uppercased." },
                { "id": "AC2", "text": "Digits stay in output." }
            ],
            "initial_world": {},
            "steps": [
                {
                    "step_id": "word",
                    "entry_path": "prompts/shout.prompt.md",
                    "operation": "shout",
                    "input": { "text": "abc" },
                    "checks": [{ "criterion_id": "AC1", "target": "result", "path": "/stdout", "op": "equals", "value": "ABC\n" }]
                },
                {
                    "step_id": "code",
                    "entry_path": "prompts/shout.prompt.md",
                    "operation": "shout",
                    "input": { "text": "a1" },
                    "checks": [{ "criterion_id": "AC2", "target": "result", "path": "/stdout", "op": "equals", "value": "A1\n" }]
                }
            ]
        }))
        .unwrap(),
    )
    .unwrap();
    commit_all(&repo);

    let offending_id = offending.id.clone();
    let captured_check_req: Arc<Mutex<Option<Value>>> = Arc::new(Mutex::new(None));
    let captured_check_clone = Arc::clone(&captured_check_req);
    let srv = MiniHttpServer::start(move |req| {
        if req.method == "GET" && req.path == "/v1/capacity" {
            return (
                200,
                json!({ "features": ["lazy-interfaces", "clause-citations-v1"] }).to_string(),
            );
        }
        if req.method == "POST" && req.path == "/v1/lint" {
            let payload = extract_multipart_request_json(&req.body);
            let rid = payload["requestId"].as_str().unwrap();
            return (
                200,
                json!({
                    "id": rid,
                    "requestId": rid,
                    "command": "lint",
                    "state": "passed",
                    "result": { "problems_complete": true, "report": { "lint": { "complete": true } } }
                })
                .to_string(),
            );
        }
        if req.method == "POST" && req.path == "/v1/check" {
            let payload = extract_multipart_request_json(&req.body);
            *captured_check_clone.lock().unwrap() = Some(payload.clone());
            let rid = payload["requestId"].as_str().unwrap();
            // Failing check lives ONLY under `result.report.samples[].steps[].checks[]` (no top-level failed_checks!).
            return (
                200,
                json!({
                    "id": rid,
                    "requestId": rid,
                    "command": "check",
                    "state": "failed",
                    "usage": { "calls": 1, "accounting_complete": true },
                    "result": {
                        "report": {
                            "samples": [{
                                "sample": 1,
                                "steps": [
                                    {
                                        "step_id": "word",
                                        "checks": [{
                                            "criterion_id": "AC1",
                                            "target": "result",
                                            "path": "/stdout",
                                            "op": "equals",
                                            "expected": "ABC\n",
                                            "actual": "ABC\n",
                                            "passed": true
                                        }]
                                    },
                                    {
                                        "step_id": "code",
                                        "clauses": [offending_id, "cl-sha256-0000000000000000"],
                                        "checks": [{
                                            "criterion_id": "AC2",
                                            "target": "result",
                                            "path": "/stdout",
                                            "op": "equals",
                                            "expected": "A1\n",
                                            "actual": "A\n",
                                            "passed": false,
                                            "detail": "Expected A1\\n, got A\\n."
                                        }]
                                    }
                                ]
                            }]
                        }
                    }
                })
                .to_string(),
            );
        }
        (404, "{}".to_string())
    });

    let mut env = BTreeMap::new();
    env.insert(
        "HOME".to_string(),
        tmp.path().to_string_lossy().into_owned(),
    );
    env.insert(
        "PDD_STATE_DIR".to_string(),
        state.to_string_lossy().into_owned(),
    );
    env.insert("PDD_RUNTIME_URL".to_string(), srv.origin.clone());
    env.insert(
        "PATH".to_string(),
        format!("{}:/usr/bin:/bin", bin.display()),
    );

    let ext = CheckOptionsExt {
        base: CheckOptions {
            json: true,
            ..CheckOptions::default()
        },
        skip_auto_reconcile: true,
        ..CheckOptionsExt::default()
    };
    let rc = run_check_ext(&repo, &["shout".to_string()], &ext, &env);
    assert_eq!(rc, 1);

    let check_req = captured_check_req.lock().unwrap().clone().unwrap();
    assert!(check_req["clause_table"].is_array());

    // Inspect persisted summary.json & batch.json written by `run_check_ext`.
    let batches_dir = state.join("batches");
    let batch_entry = fs::read_dir(&batches_dir)
        .unwrap()
        .flatten()
        .next()
        .expect("saved batch dir");
    let summary: Value =
        serde_json::from_str(&fs::read_to_string(batch_entry.path().join("summary.json")).unwrap())
            .unwrap();
    let row = &summary["rows"][0];
    let fc = row["failed_checks"]
        .as_array()
        .expect("failed_checks array");
    assert_eq!(fc.len(), 1, "expected 1 failed check, got {fc:?}");
    assert_eq!(fc[0]["step_id"], "code");
    assert_eq!(
        fc[0]["clauses"],
        json!([serde_json::to_value(&offending).unwrap()])
    );
    let warnings = summary["warnings"].as_array().expect("warnings array");
    assert!(
        warnings.iter().any(|w| w.as_str().is_some_and(|s| s
            .to_ascii_lowercase()
            .contains("dropped 1 unknown clause citation"))),
        "missing unknown clause citation warning in top-level warnings: {warnings:?}"
    );
}

#[test]
fn item9_reconcile_already_resolved_batch_and_stale_skip_gh_auth_and_network() {
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let state = tmp.path().join("state");
    let empty_bin = tmp.path().join("empty-bin");
    fs::create_dir_all(&repo).unwrap();
    fs::create_dir_all(&empty_bin).unwrap();
    init_git(&repo);
    fs::write(repo.join("README.md"), "# Repo\n").unwrap();
    commit_all(&repo);
    let real_repo = fs::canonicalize(&repo).unwrap();

    let batch_id = "20261107-182617-8r61";
    let batch_dir = state.join("batches").join(batch_id);
    fs::create_dir_all(&batch_dir).unwrap();
    fs::write(
        batch_dir.join("batch.json"),
        serde_json::to_string_pretty(&json!({
            "version": 1,
            "batch": batch_id,
            "intent": "check",
            "root": real_repo.to_string_lossy(),
            "created_at": "2026-11-07T18:26:17.000Z",
            "rows": [{
                "test": "tests/place-order.json",
                "story": "place-order",
                "state": "passed",
                "calls": 1,
                "accounting_complete": true,
                "request_ids": ["11111111-1111-4111-8111-111111111111"]
            }]
        }))
        .unwrap(),
    )
    .unwrap();

    // Place a failing canary `gh` ahead of `/usr/bin:/bin` so `git` works while any `gh` call fails & logs.
    let gh_log = tmp.path().join("gh-called.log");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let gh_spy = empty_bin.join("gh");
        fs::write(
            &gh_spy,
            format!(
                "#!/bin/sh\necho \"$@\" >> \"{}\"\nexit 99\n",
                gh_log.display()
            ),
        )
        .unwrap();
        let mut perms = fs::metadata(&gh_spy).unwrap().permissions();
        perms.set_mode(0o755);
        fs::set_permissions(&gh_spy, perms).unwrap();
    }
    let mut no_net_env = BTreeMap::new();
    no_net_env.insert(
        "HOME".to_string(),
        tmp.path().to_string_lossy().into_owned(),
    );
    no_net_env.insert(
        "PDD_STATE_DIR".to_string(),
        state.to_string_lossy().into_owned(),
    );
    no_net_env.insert(
        "PDD_RUNTIME_URL".to_string(),
        "http://127.0.0.1:9".to_string(),
    );
    no_net_env.insert(
        "PATH".to_string(),
        format!("{}:/usr/bin:/bin", empty_bin.display()),
    );

    let reconcile_batch_ext = CheckOptionsExt {
        base: CheckOptions {
            reconcile: Some(batch_id.to_string()),
            json: true,
            ..CheckOptions::default()
        },
        ..CheckOptionsExt::default()
    };
    assert_eq!(
        run_check_ext(&repo, &[], &reconcile_batch_ext, &no_net_env),
        0
    );

    let reconcile_stale_ext = CheckOptionsExt {
        base: CheckOptions {
            reconcile_stale: true,
            json: true,
            ..CheckOptions::default()
        },
        ..CheckOptionsExt::default()
    };
    assert_eq!(
        run_check_ext(&repo, &[], &reconcile_stale_ext, &no_net_env),
        0
    );
    assert!(
        !gh_log.exists(),
        "already-resolved --reconcile / --reconcile-stale must never invoke gh"
    );
}

/// #3964: `$contract` expansion replaces values in place, so every key keeps its
/// authoring position (like the JS assignment), in schemas and in prompt interfaces.
#[test]
fn contract_expansion_keeps_key_positions() {
    let dir = tempdir().unwrap();
    let repo = dir.path();
    fs::create_dir_all(repo.join("contracts")).unwrap();
    fs::write(
        repo.join("contracts/item.json"),
        r#"{"type":"object","properties":{"z":{"type":"string"},"a":{"type":"number"}},"required":["z"]}"#,
    )
    .unwrap();
    let keys = |v: &Value| v.as_object().unwrap().keys().cloned().collect::<Vec<_>>();
    let schema = r#"{"type":"object","properties":{"zeta":{"description":"d","$contract":"contracts/item.json","title":"Z"},"alpha":{"type":"array","items":{"$contract":"contracts/item.json"},"minItems":1}},"required":["zeta"],"additionalProperties":false}"#;

    let out = expand_source(repo, "schemas/s.json", schema, ExpandFormat::JsonSchema).unwrap();
    let doc: Value = serde_json::from_str(&out.text).unwrap();
    assert_eq!(
        keys(&doc),
        ["type", "properties", "required", "additionalProperties"]
    );
    assert_eq!(keys(&doc["properties"]), ["zeta", "alpha"]);
    assert_eq!(
        keys(&doc["properties"]["zeta"]),
        ["type", "properties", "required", "description", "title"]
    );
    assert_eq!(keys(&doc["properties"]["zeta"]["properties"]), ["z", "a"]);
    assert_eq!(
        keys(&doc["properties"]["alpha"]),
        ["type", "items", "minItems"]
    );

    let prompt = format!(
        "# P\n\n<details><summary>Runtime interface</summary>\n\n```json\n{{\"world_schema\":{schema},\"entries\":[{{\"name\":\"op\",\"input_schema\":{{\"$contract\":\"contracts/item.json\"}},\"kind\":\"command\"}}],\"version\":1}}\n```\n\n</details>\n"
    );
    let out = expand_source(repo, "prompts/p.prompt.md", &prompt, ExpandFormat::Prompt).unwrap();
    let start = out.text.find("```json").unwrap() + 7;
    let end = out.text[start..].find("```").unwrap() + start;
    let iface: Value = serde_json::from_str(&out.text[start..end]).unwrap();
    assert_eq!(keys(&iface), ["world_schema", "entries", "version"]);
    assert_eq!(
        keys(&iface["world_schema"]),
        ["type", "properties", "required", "additionalProperties"]
    );
    assert_eq!(keys(&iface["entries"][0]), ["name", "input_schema", "kind"]);
}

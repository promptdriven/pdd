//! Integration tests for pure-Rust Runtime HTTP/SSE client, TAR/Short JSON capture,
//! `pdd test`, `--fresh`, `--lf`, `--cache-clear`, `--read`, `--retry`, `--reconcile`,
//! `--reconcile-stale`, `--max-total-calls`, `--no-restart-replacement`, `pdd jobs`,
//! `pdd test --target code`, and `pdd lint --codex`.

use pdd_runtime::ai_lint::{
    build_ai_lint_prompt, build_readonly_agent_args, extract_json_object, group_ai_lint_batches,
    scrub_readonly_env, AiLintEntry, IssueContext,
};
use pdd_runtime::check::reconcile::{
    format_batch_reconciliation, format_check_reconciliation, project_check_reconciliation,
};
use pdd_runtime::check::render::{format_check_detail, normalize_runtime_hints};
use pdd_runtime::check::{run_check, CheckOptions};
use pdd_runtime::client::archive::{
    capture_source, executable_interface_text, CaptureSourceOptions,
};
use pdd_runtime::client::auth::RuntimeIdentity;
use pdd_runtime::client::state::{
    acquire_slot, list_all_slots, load_batch, load_batch_summary, load_repo_state,
    load_run_receipt, save_batch, save_batch_summary, BatchRecord, SlotRecord,
};
use pdd_runtime::client::{parse_sse_stream, MultipartJobRequest, RuntimeClient, WaitRunOptions};
use pdd_runtime::compiled_test::run_compiled_test;
use pdd_runtime::jobs::{format_jobs_output, run_jobs};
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
struct RecordedReq {
    method: String,
    path: String,
    body_text: String,
    accept: String,
}

struct MockRuntimeServer {
    origin: String,
    recorded: Arc<Mutex<Vec<RecordedReq>>>,
    _handle: thread::JoinHandle<()>,
}

impl MockRuntimeServer {
    fn start<F>(max_requests: usize, handler: F) -> Self
    where
        F: Fn(&str, &str, &str) -> (u16, String, String) + Send + Sync + 'static,
    {
        Self::start_raw(max_requests, move |method, path, body| {
            let (status, content_type, response) = handler(method, path, body);
            format!(
                "HTTP/1.1 {status} OK\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{response}",
                response.len()
            )
        })
    }

    fn start_raw<F>(max_requests: usize, handler: F) -> Self
    where
        F: Fn(&str, &str, &str) -> String + Send + Sync + 'static,
    {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind mock");
        let port = listener.local_addr().unwrap().port();
        let origin = format!("http://127.0.0.1:{port}");
        let recorded = Arc::new(Mutex::new(Vec::new()));
        let rec_clone = Arc::clone(&recorded);
        let handler = Arc::new(handler);

        let handle = thread::spawn(move || {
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

                let mut content_len = 0usize;
                let mut accept = String::new();
                let mut hdr = String::new();
                while reader.read_line(&mut hdr).unwrap_or(0) > 0 {
                    let t = hdr.trim();
                    if t.is_empty() {
                        break;
                    }
                    if let Some((k, v)) = t.split_once(':') {
                        if k.trim().eq_ignore_ascii_case("content-length") {
                            content_len = v.trim().parse::<usize>().unwrap_or(0);
                        } else if k.eq_ignore_ascii_case("accept") {
                            accept = v.trim().to_owned();
                        }
                    }
                    hdr.clear();
                }
                let mut buf = vec![0u8; content_len];
                if content_len > 0 {
                    let _ = reader.read_exact(&mut buf);
                }
                drop(reader);
                let body_text = String::from_utf8_lossy(&buf).into_owned();
                rec_clone.lock().unwrap().push(RecordedReq {
                    method: method.clone(),
                    path: path.clone(),
                    body_text: body_text.clone(),
                    accept,
                });

                let resp = handler(&method, &path, &body_text);
                let _ = stream.write_all(resp.as_bytes());
                let _ = stream.flush();
            }
        });

        Self {
            origin,
            recorded,
            _handle: handle,
        }
    }

    fn requests(&self) -> Vec<RecordedReq> {
        self.recorded.lock().unwrap().clone()
    }
}

fn init_git_repo(dir: &Path) {
    for args in [
        &["init", "-q"][..],
        &["config", "user.email", "test@example.com"][..],
        &["config", "user.name", "Test User"][..],
    ] {
        let st = Command::new("git")
            .args(args)
            .current_dir(dir)
            .status()
            .unwrap();
        assert!(st.success());
    }
}

fn commit_all(dir: &Path) {
    for args in [&["add", "-A"][..], &["commit", "-q", "-m", "init"][..]] {
        let st = Command::new("git")
            .args(args)
            .current_dir(dir)
            .status()
            .unwrap();
        assert!(st.success());
    }
}

fn write_sample_short_project(root: &Path) {
    fs::create_dir_all(root.join("prompts")).unwrap();
    fs::create_dir_all(root.join("user_stories")).unwrap();
    fs::create_dir_all(root.join("tests")).unwrap();

    fs::write(
        root.join("prompts/calc.prompt.md"),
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
      "input_schema": {
        "type": "object",
        "properties": { "a": { "type": "integer" }, "b": { "type": "integer" } },
        "required": ["a", "b"]
      },
      "result_schema": {
        "type": "object",
        "properties": { "sum": { "type": "integer" }, "big": { "type": "integer" } }
      },
      "implementation": {
        "kind": "cli",
        "command": "echo hi"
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
        "# Calc\n\nAs a user, I want to add.\n\n## Acceptance criteria\n\n1. Adding 2 and 3 returns 5.\n",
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
      "checks": [
        ["AC1", "result", "/sum", "=", 5]
      ]
    }
  ]
}
"#,
    )
    .unwrap();
}

#[test]
fn appearance_assets_are_captured_for_every_reference_style() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    init_git_repo(root);
    write_sample_short_project(root);
    fs::write(root.join("prompts/layout.ui.svg"), "<svg/>").unwrap();
    fs::write(root.join("prompts/layout.css"), "main {}").unwrap();
    fs::write(root.join("prompts/credentials.md"), "fixture").unwrap();
    fs::write(root.join("prompts/credentials.css"), "/* fixture */").unwrap();
    let prompt = "prompts/calc.prompt.md";
    let original = fs::read_to_string(root.join(prompt)).unwrap();
    for heading in ["Appearance", "Dependencies"] {
        for asset in [
            "layout.ui.svg",
            "layout.css",
            "missing.ui.svg",
            "missing.css",
            "credentials.css",
        ] {
            for link in [
                format!("[layout]({asset})"),
                format!("![layout]({asset})"),
                format!("[layout][view]\n\n[view]: {asset}"),
                format!(r#"<img alt="layout" src="{asset}">"#),
                format!("See `{asset}`."),
            ] {
                let prose = format!("# Layout\n\n## {heading}\n\n{link}\n");
                fs::write(root.join(prompt), format!("{original}\n{prose}")).unwrap();
                let captured = capture_source(root, &CaptureSourceOptions::default()).unwrap();
                let exists = !asset.starts_with("missing");
                assert_eq!(
                    captured
                        .sources()
                        .iter()
                        .any(|f| f.path() == format!("prompts/{asset}")),
                    exists && asset != "credentials.css",
                    "{heading}: {link}"
                );
                assert_eq!(
                    pdd_runtime::direct::is_plain_prose_ui_prompt_text(&prose),
                    asset.ends_with(".ui.svg"),
                    "{heading}: {link}"
                );
            }
        }
    }
    fs::write(
        root.join(prompt),
        format!("{original}\n## Dependencies\n\n[Notes](credentials.md)\n"),
    )
    .unwrap();
    let captured = capture_source(root, &CaptureSourceOptions::default()).unwrap();
    assert!(!captured
        .sources()
        .iter()
        .any(|f| f.path() == "prompts/credentials.md"));
    assert!(captured
        .warnings()
        .iter()
        .any(|warning| warning.contains("credentials.md")));
}

#[test]
fn appearance_mockup_opens_story_simulator_on_screen() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    init_git_repo(root);
    write_sample_short_project(root);
    fs::write(
        root.join("prompts/calc.prompt.md"),
        "# Calculator\n\n## Appearance\n\n[Layout](layout.ui.svg)\n",
    )
    .unwrap();
    fs::write(
        root.join("prompts/layout.ui.svg"),
        "<svg><text>Calculator layout</text></svg>",
    )
    .unwrap();
    let server = MockRuntimeServer::start(2, |_, path, _| {
        let response = match path {
            "/v1/capacity" => json!({"ok": true}),
            "/v1/try" => json!({"state": "completed", "result": {"session_id": "fixture-session"}}),
            _ => return (404, "application/json".into(), "{}".into()),
        };
        (200, "application/json".into(), response.to_string())
    });
    let state = tempdir().unwrap();
    let env = BTreeMap::from([
        ("PDD_RUNTIME_URL".into(), server.origin.clone()),
        (
            "PDD_STATE_DIR".into(),
            state.path().to_string_lossy().into_owned(),
        ),
        ("GH_TOKEN".into(), "ghp_mocktoken123456".into()),
    ]);
    let opts = pdd_runtime::direct::TryOptions {
        no_open: true,
        no_wait: true,
        ..Default::default()
    };
    assert_eq!(
        pdd_runtime::direct::run_try(root, &["calc".into()], &opts, &env),
        0
    );
    let requests = server.requests();
    let open = requests.iter().find(|r| r.path == "/v1/try").unwrap();
    assert!(open.body_text.contains("\"tab\":\"screen\""));
    assert!(open.body_text.contains("<text>Calculator layout</text>"));
}

#[test]
fn appearance_dependency_refusal_repairs_the_upload_at_most_once() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    init_git_repo(root);
    write_sample_short_project(root);
    for name in ["extra.css", "second.css", "third.css", ".env.css"] {
        fs::write(root.join(name), format!("/* fixture {name} */")).unwrap();
    }
    #[cfg(unix)]
    std::os::unix::fs::symlink("extra.css", root.join("alias.css")).unwrap();

    for (missing, queued, retries) in [
        (&["extra.css", ".env.css", "second.css"][..], false, true),
        (&["../extra.css", "extra.css", "second.css"][..], true, true),
        (&[".env.css"][..], false, false),
        #[cfg(unix)]
        (&["alias.css"][..], false, false),
        (&["../extra.css"][..], false, false),
        (&["absent.css"][..], false, false),
    ] {
        let captured = capture_source(root, &CaptureSourceOptions::default()).unwrap();
        let refusals: Vec<_> = missing.iter().map(|path| json!({
            "code": "dependency-file-unreadable",
            "file": "prompts/calc.prompt.md",
            "message": format!("Appearance stylesheet \"{path}\" is missing from the upload.")
        })).collect();
        let refusal = json!({"state": "refused", "result": {"refusals": refusals}});
        let server = MockRuntimeServer::start(
            1 + usize::from(queued) + usize::from(retries),
            move |method, _, body| {
                let (status, doc) = if body.contains("fixture extra.css") {
                    (
                        422,
                        json!({"error": {
                            "code": "dependency-file-unreadable",
                            "details": {"path": "third.css"}
                        }}),
                    )
                } else if method == "POST" && queued {
                    (202, json!({"state": "queued"}))
                } else {
                    (if queued { 200 } else { 422 }, refusal.clone())
                };
                (status, "application/json".to_string(), doc.to_string())
            },
        );
        let client = RuntimeClient::new(
            server.origin.clone(),
            RuntimeIdentity::new("fixture", None, "fixture"),
            std::time::Duration::from_secs(3),
        )
        .unwrap();
        let body = json!({"requestId": "original", "source_sha256": captured.sha256()});
        let reply = client
            .post_scoped_job(
                &MultipartJobRequest {
                    command: "check",
                    request_id: "original",
                    request_json: &body,
                    tar_bytes: captured.tar_bytes(),
                    prefer_wait_secs: None,
                    accept_sse: false,
                },
                &captured,
                false,
                false,
                true,
            )
            .unwrap();
        let job = client
            .wait_for_scoped_job(
                "original",
                "check",
                &reply,
                WaitRunOptions::default(),
                |_, _| {},
            )
            .unwrap();
        assert_eq!(job["state"], "refused");
        let requests = server.requests();
        let posts: Vec<_> = requests
            .iter()
            .filter(|request| request.method == "POST")
            .collect();
        assert_eq!(posts.len(), 1 + usize::from(retries), "{missing:?}");
        if retries {
            assert_ne!(job["requestId"], "original");
            assert!(!posts[0].body_text.contains("fixture extra.css"));
            assert!(posts[1].body_text.contains("fixture extra.css"));
            assert!(posts[1].body_text.contains("fixture second.css"));
            assert!(!posts[1].body_text.contains("fixture .env.css"));
            assert!(!posts[1].body_text.contains("fixture third.css"));
            assert!(!posts[1].body_text.contains(captured.sha256()));
        }
    }
}

#[test]
fn sse_stream_parser_extracts_events_and_terminal_json() {
    let stream = "\
: heartbeat\n\
event: progress\n\
data: {\"state\":\"running\",\"step\":\"s1\"}\n\
\n\
event: done\n\
data: {\"state\":\"passed\",\"usage\":{\"calls\":2}}\n\
\n";
    let mut events = Vec::new();
    let final_val = parse_sse_stream(BufReader::new(stream.as_bytes()), |ev| {
        events.push((ev.event.clone(), ev.data.clone()));
    })
    .expect("sse ok")
    .expect("json present");

    assert_eq!(events.len(), 2);
    assert_eq!(events[0].0, "progress");
    assert_eq!(events[1].0, "done");
    assert_eq!(final_val["state"], "passed");
    assert_eq!(final_val["usage"]["calls"], 2);
}

#[test]
fn capture_source_compiles_short_json_in_memory_without_dirtying_committed_repo_and_strips_implementation(
) {
    let tmp = tempdir().unwrap();
    init_git_repo(tmp.path());
    write_sample_short_project(tmp.path());
    commit_all(tmp.path());

    let captured =
        capture_source(tmp.path(), &CaptureSourceOptions::default()).expect("capture ok");
    assert!(
        !captured.source_dirty(),
        "committed Short JSON should NOT be flagged dirty; dirty={:?}",
        captured.dirty_files()
    );

    // Captured scenario inside archive is compiled v1 while raw disk remains Short JSON.
    let scen = captured
        .sources()
        .iter()
        .find(|f| f.path() == "tests/calc.json")
        .expect("scenario captured");
    let scen_doc: Value = serde_json::from_slice(scen.bytes()).unwrap();
    assert_eq!(
        scen_doc["schema_version"],
        "prompt-runtime.program-scenario.v1"
    );

    let disk_doc: Value =
        serde_json::from_str(&fs::read_to_string(tmp.path().join("tests/calc.json")).unwrap())
            .unwrap();
    assert!(disk_doc.get("schema_version").is_none());

    // Prompt `entries[].implementation` is stripped from captured prompt.
    let prompt_file = captured
        .sources()
        .iter()
        .find(|f| f.path() == "prompts/calc.prompt.md")
        .expect("prompt captured");
    let prompt_text = std::str::from_utf8(prompt_file.bytes()).unwrap();
    assert!(!prompt_text.contains("\"implementation\""));

    // Exact 64-bit integer preserved through executable_interface_text.
    let raw_prompt = r#"<details><summary>Runtime interface</summary>

```json
{"entries":[{"operation":"big","example":9007199254740993,"implementation":{"kind":"cli","command":"true"}}]}
```
</details>"#;
    let stripped = executable_interface_text(raw_prompt);
    assert!(stripped.contains("9007199254740993"));
    assert!(!stripped.contains("implementation"));
}

#[test]
fn run_check_sse_cache_fresh_and_read_work_end_to_end() {
    let tmp = tempdir().unwrap();
    let state_dir = tempdir().unwrap();
    init_git_repo(tmp.path());
    write_sample_short_project(tmp.path());
    commit_all(tmp.path());

    let server = MockRuntimeServer::start(10, |_method, path, _body| {
        if path == "/v1/capacity" {
            return (
                200,
                "application/json".to_string(),
                r#"{"ok":true,"maintenance":false}"#.to_string(),
            );
        }
        if path == "/v1/lint" {
            return (
                200,
                "text/event-stream".to_string(),
                "event: done\ndata: {\"state\":\"passed\",\"engine_sha\":\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\",\"result\":{\"problems_complete\":true}}\n\n"
                    .to_string(),
            );
        }
        if path == "/v1/check" {
            return (
                200,
                "text/event-stream".to_string(),
                "event: progress\ndata: {\"state\":\"running\"}\n\nevent: done\ndata: {\"state\":\"passed\",\"engine_sha\":\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\",\"requested_model\":\"gpt-5\",\"usage\":{\"calls\":2,\"accounting_complete\":true},\"result\":{\"checks\":[{\"criterion_id\":\"AC1\",\"step_id\":\"s1\",\"status\":\"passed\",\"target\":\"result\",\"path\":\"/sum\",\"op\":\"equals\",\"expected\":5,\"actual\":5}]}}\n\n"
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

    // First run hits /v1/capacity, /v1/lint, /v1/check.
    let opts = CheckOptions {
        json: true,
        poll_ms: Some(10),
        ..CheckOptions::default()
    };
    assert_eq!(run_check(tmp.path(), &[], &opts, &env), 0);
    let after_first = server.requests();
    assert_eq!(
        after_first.iter().filter(|r| r.path == "/v1/check").count(),
        1
    );

    // Second run uses local pass cache + cached lint -> 0 new /v1/check calls!
    assert_eq!(run_check(tmp.path(), &[], &opts, &env), 0);
    let after_second = server.requests();
    assert_eq!(
        after_second
            .iter()
            .filter(|r| r.path == "/v1/check")
            .count(),
        1
    );

    // Third run with --fresh bypasses cache and sends "fresh":true in /v1/check body!
    let fresh_opts = CheckOptions {
        fresh: true,
        json: true,
        poll_ms: Some(10),
        ..CheckOptions::default()
    };
    assert_eq!(run_check(tmp.path(), &[], &fresh_opts, &env), 0);
    let after_fresh = server.requests();
    let check_reqs: Vec<&RecordedReq> = after_fresh
        .iter()
        .filter(|r| r.path == "/v1/check")
        .collect();
    assert_eq!(check_reqs.len(), 2);
    assert!(check_reqs[1].body_text.contains("\"fresh\":true"));

    // `--read` reads the saved batch cleanly with 0 additional POSTs.
    let read_opts = CheckOptions {
        read: Some(None),
        details: true,
        ..CheckOptions::default()
    };
    assert_eq!(run_check(tmp.path(), &[], &read_opts, &env), 0);
}

fn hosted_check_env(server: &MockRuntimeServer, state_dir: &Path) -> BTreeMap<String, String> {
    BTreeMap::from([
        ("PDD_RUNTIME_URL".into(), server.origin.clone()),
        ("GH_TOKEN".into(), "ghp_mocktoken123456".into()),
        (
            "PDD_STATE_DIR".into(),
            state_dir.to_string_lossy().into_owned(),
        ),
    ])
}

#[cfg(unix)]
fn batch_receipt_test_env(server: &MockRuntimeServer, state: &Path) -> BTreeMap<String, String> {
    use std::os::unix::fs::PermissionsExt;

    let gh = state.join("gh");
    fs::write(
        &gh,
        "#!/bin/sh\ncase \"$1\" in auth) echo fixture-token;; api) echo fixture-user 1001;; esac\n",
    )
    .unwrap();
    fs::set_permissions(gh, fs::Permissions::from_mode(0o755)).unwrap();
    let mut env = hosted_check_env(server, state);
    env.insert("PATH".into(), format!("{}:/usr/bin:/bin", state.display()));
    env
}

#[cfg(unix)]
#[test]
fn batch_receipts_preserve_preflight_refusal() {
    let repo = tempdir().unwrap();
    let state = tempdir().unwrap();
    init_git_repo(repo.path());
    write_sample_short_project(repo.path());
    commit_all(repo.path());
    let server = MockRuntimeServer::start(2, |method, path, _| {
        let doc = match (method, path) {
            ("GET", "/v1/capacity") => json!({"ok": true}),
            ("POST", "/v1/lint") => json!({
                "state": "refused",
                "reason_code": "invalid-source",
                "reason": "The source was refused."
            }),
            _ => panic!("unexpected request: {method} {path}"),
        };
        (200, "application/json".into(), doc.to_string())
    });
    let env = batch_receipt_test_env(&server, state.path());
    assert_eq!(
        run_check(repo.path(), &[], &CheckOptions::default(), &env),
        4
    );

    let batches: Vec<_> = fs::read_dir(state.path().join("batches"))
        .unwrap()
        .map(|entry| entry.unwrap().file_name().into_string().unwrap())
        .collect();
    assert_eq!(batches.len(), 1);
    let batch = &batches[0];
    let saved = load_batch(state.path(), batch).expect("refused lint must save batch.json");
    let summary =
        load_batch_summary(state.path(), batch).expect("refused lint must save summary.json");
    assert_eq!(saved.rows.len(), 1);
    assert_eq!(saved.rows[0].test, "tests/calc.json");
    assert_eq!(saved.rows[0].state, "refused");
    assert_eq!(saved.rows[0].reason_code.as_deref(), Some("invalid-source"));
    assert_eq!(summary["batch"], batch.as_str());
    assert_eq!(summary["exit_code"], 4);
    assert_eq!(
        summary["summary_line"],
        "Lint refused (invalid-source): 0 of 1 tests pass. 0 AI calls. No checks were sent."
    );
    assert_eq!(summary["rows"][0]["state"], "refused");
    let read = CheckOptions {
        read: Some(Some(batch.clone())),
        json: true,
        ..Default::default()
    };
    assert_eq!(run_check(repo.path(), &[], &read, &env), 4);
    assert_eq!(server.requests().len(), 2);
}

#[cfg(unix)]
#[test]
fn batch_receipts_preserve_passes_and_provider_call_cap() {
    let repo = tempdir().unwrap();
    let state = tempdir().unwrap();
    init_git_repo(repo.path());
    write_sample_short_project(repo.path());
    let scenario = fs::read_to_string(repo.path().join("tests/calc.json")).unwrap();
    let story = fs::read_to_string(repo.path().join("user_stories/calc.md")).unwrap();
    for name in ["count", "total"] {
        fs::write(
            repo.path().join(format!("tests/{name}.json")),
            scenario.replace("user_stories/calc.md", &format!("user_stories/{name}.md")),
        )
        .unwrap();
        fs::write(repo.path().join(format!("user_stories/{name}.md")), &story).unwrap();
    }
    commit_all(repo.path());

    let server = MockRuntimeServer::start(5, |method, path, body| {
        let doc = match (method, path) {
            ("GET", "/v1/capacity") => json!({"ok": true}),
            ("POST", "/v1/lint") => {
                json!({"state": "passed", "result": {"problems_complete": true}})
            }
            ("POST", "/v1/check") if body.contains(r#""scenario":"tests/total.json""#) => json!({
                "state": "partial",
                "reason": {"code": "provider-call-cap", "message": "Provider call cap reached."},
                "usage": {"calls": 1, "accounting_complete": true}
            }),
            ("POST", "/v1/check") => json!({
                "state": "passed",
                "usage": {"calls": 1, "accounting_complete": true}
            }),
            _ => panic!("unexpected request: {method} {path}"),
        };
        (200, "application/json".into(), doc.to_string())
    });
    let env = batch_receipt_test_env(&server, state.path());
    let opts = CheckOptions {
        json: true,
        max_total_calls: Some(10),
        ..Default::default()
    };
    assert_eq!(run_check(repo.path(), &[], &opts, &env), 3);
    let reqs = server.requests();
    assert_eq!(reqs.len(), 5);
    for (req, path) in
        reqs[2..]
            .iter()
            .zip(["tests/calc.json", "tests/count.json", "tests/total.json"])
    {
        assert_eq!(req.path, "/v1/check");
        assert!(req.body_text.contains(&format!(r#""scenario":"{path}""#)));
    }

    let batch = load_repo_state(state.path(), repo.path())
        .last_batch
        .unwrap();
    let saved = load_batch(state.path(), &batch).unwrap();
    let summary = load_batch_summary(state.path(), &batch).unwrap();
    let expected = [
        ("tests/calc.json", "passed"),
        ("tests/count.json", "passed"),
        ("tests/total.json", "partial"),
    ];
    assert_eq!(
        saved
            .rows
            .iter()
            .map(|r| (r.test.as_str(), r.state.as_str()))
            .collect::<Vec<_>>(),
        expected
    );
    assert_eq!(
        summary["rows"]
            .as_array()
            .unwrap()
            .iter()
            .map(|r| (r["test"].as_str().unwrap(), r["state"].as_str().unwrap()))
            .collect::<Vec<_>>(),
        expected
    );
    assert_eq!(
        saved.rows[2].reason_code.as_deref(),
        Some("provider-call-cap")
    );
    assert_eq!(summary["rows"][2]["reason"]["code"], "provider-call-cap");
    assert_eq!(summary["exit_code"], 3);
    for row in &saved.rows {
        assert_eq!(row.request_ids.len(), 1);
        assert_eq!(
            load_run_receipt(state.path(), &batch, &row.request_ids[0]).unwrap()["state"],
            row.state
        );
    }
    let read = CheckOptions {
        read: Some(Some(batch)),
        json: true,
        ..Default::default()
    };
    assert_eq!(run_check(repo.path(), &[], &read, &env), 3);
    assert_eq!(server.requests().len(), 5);
}

#[cfg(unix)]
#[test]
fn batch_receipts_read_run_details_json() {
    const RUN_ID: &str = "00000000-0000-4000-8000-000000000002";
    const CHILD: &str = "PDD_RECEIPT_READ_TEST_CHILD";
    if std::env::var_os(CHILD).is_some() {
        let env = std::env::vars().collect();
        let opts = CheckOptions {
            read: Some(Some(RUN_ID.to_string())),
            json: true,
            details: true,
            ..Default::default()
        };
        std::process::exit(run_check(
            &std::env::current_dir().unwrap(),
            &[],
            &opts,
            &env,
        ));
    }

    let repo = tempdir().unwrap();
    let state = tempdir().unwrap();
    init_git_repo(repo.path());
    let check = json!({"criterion_id": "AC1", "passed": true});
    let reply = json!({
        "requestId": RUN_ID,
        "state": "passed",
        "scenario": "tests/count.json",
        "result": {"checks": [check]}
    });
    let server = MockRuntimeServer::start(1, move |method, path, _| {
        assert_eq!(method, "GET");
        assert_eq!(path, format!("/v1/runs/{RUN_ID}"));
        (200, "application/json".into(), reply.to_string())
    });
    let output = Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "batch_receipts_read_run_details_json",
            "--nocapture",
        ])
        .envs(batch_receipt_test_env(&server, state.path()))
        .env(CHILD, "1")
        .current_dir(repo.path())
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(0), "{:?}", output);
    let stdout = String::from_utf8(output.stdout).unwrap();
    let receipt: Value = stdout
        .lines()
        .find_map(|line| serde_json::from_str(line).ok())
        .expect("run read emitted JSON");
    assert_eq!(receipt["requestId"], RUN_ID);
    assert_eq!(receipt["exit_code"], 0);
    assert_eq!(receipt["summary_line"], "Prompt tests: 1 passed");
    assert_eq!(receipt["rows"].as_array().unwrap().len(), 1);
    assert_eq!(receipt["rows"][0]["test"], "tests/count.json");
    assert_eq!(receipt["rows"][0]["request_ids"], json!([RUN_ID]));
    assert_eq!(receipt["rows"][0]["all_checks"], json!([check]));
}

#[test]
fn check_recovers_interrupted_post_without_resubmitting() {
    for (post_status, stream, get_status, expected_code) in [
        (200, true, 200, 0),
        (200, false, 200, 0),
        (200, true, 404, 3),
        (503, false, 200, 3),
    ] {
        let repo = tempdir().unwrap();
        let state = tempdir().unwrap();
        init_git_repo(repo.path());
        write_sample_short_project(repo.path());
        commit_all(repo.path());

        let server = MockRuntimeServer::start_raw(5, move |method, path, _| {
            let (status, content_type, body, incomplete) = match (method, path) {
                ("GET", "/v1/capacity") => (200, "application/json", r#"{"ok":true}"#, false),
                ("POST", "/v1/lint") => (
                    200,
                    "application/json",
                    r#"{"state":"passed","result":{"problems_complete":true}}"#,
                    false,
                ),
                ("POST", "/v1/check") if stream => (
                    200,
                    "text/event-stream",
                    "event: progress\ndata: {\"state\":\"running\"}\n\n",
                    true,
                ),
                ("POST", "/v1/check") => (post_status, "application/json", "", true),
                ("GET", _) if get_status == 200 => (
                    200,
                    "application/json",
                    r#"{"state":"passed","usage":{"calls":2,"accounting_complete":true}}"#,
                    false,
                ),
                _ => (get_status, "application/json", "{}", false),
            };
            format!(
                "HTTP/1.1 {status} OK\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                body.len() + usize::from(incomplete) * 128,
            )
        });
        let opts = CheckOptions {
            fresh: true,
            poll_ms: Some(10),
            ..CheckOptions::default()
        };
        assert_eq!(
            run_check(
                repo.path(),
                &[],
                &opts,
                &hosted_check_env(&server, state.path())
            ),
            expected_code
        );
        let batch = load_repo_state(state.path(), repo.path())
            .last_batch
            .unwrap();
        let record = load_batch(state.path(), &batch).unwrap();
        let row = &record.rows[0];
        let req_id = &row.request_ids[0];
        let requests = server.requests();
        assert_eq!(requests.iter().filter(|r| r.path == "/v1/check").count(), 1);
        assert!(requests
            .iter()
            .any(|r| r.path == "/v1/check" && r.body_text.contains(req_id)));
        let reads: Vec<_> = requests
            .iter()
            .filter(|r| r.path.starts_with("/v1/runs/"))
            .collect();
        if post_status == 200 {
            assert_eq!(reads.len(), 1);
            assert_eq!(reads[0].path, format!("/v1/runs/{req_id}"));
            assert_eq!(reads[0].accept, "application/json");
        } else {
            assert!(reads.is_empty());
        }
        match (post_status, get_status) {
            (200, 200) => assert_eq!(row.state, "passed"),
            (200, _) => {
                assert_eq!(row.reason_code.as_deref(), Some("sse-error"));
                assert!(row.reason.as_deref().unwrap().contains("HTTP 404"));
            }
            _ => assert_eq!(row.reason_code.as_deref(), Some("transport-read")),
        }
    }
}

#[test]
fn check_maintenance_and_restart_each_allow_a_fresh_attempt() {
    let repo = tempdir().unwrap();
    let state = tempdir().unwrap();
    init_git_repo(repo.path());
    write_sample_short_project(repo.path());
    commit_all(repo.path());

    let attempts = std::sync::atomic::AtomicUsize::new(0);
    let server = MockRuntimeServer::start(6, move |method, path, _| {
        let (status, body) = match (method, path) {
            ("GET", "/v1/capacity") => (200, r#"{"ok":true}"#),
            ("POST", "/v1/lint") => (
                200,
                r#"{"state":"passed","result":{"problems_complete":true}}"#,
            ),
            ("POST", "/v1/check") => {
                match attempts.fetch_add(1, std::sync::atomic::Ordering::SeqCst) {
                    0 => (503, r#"{"maintenance":true,"job_created":false}"#),
                    1 => (
                        200,
                        r#"{"state":"unknown","reason_code":"service-restarted"}"#,
                    ),
                    2 => (202, r#"{"state":"queued"}"#),
                    _ => panic!("Unexpected Check retry"),
                }
            }
            ("GET", path) if path.starts_with("/v1/runs/") => {
                (200, r#"{"state":"passed","usage":{"calls":2}}"#)
            }
            _ => panic!("Unexpected request: {method} {path}"),
        };
        (status, "application/json".into(), body.into())
    });
    let opts = CheckOptions {
        fresh: true,
        timeout_secs: Some(1),
        maintenance_timeout_secs: Some(5),
        poll_ms: Some(1200),
        ..CheckOptions::default()
    };
    assert_eq!(
        run_check(
            repo.path(),
            &[],
            &opts,
            &hosted_check_env(&server, state.path())
        ),
        0
    );
    let requests = server.requests();
    assert_eq!(requests.iter().filter(|r| r.path == "/v1/check").count(), 3);
    let replacement_id = requests
        .last()
        .unwrap()
        .path
        .strip_prefix("/v1/runs/")
        .unwrap();
    assert!(requests[4].body_text.contains(replacement_id));
}

const READ_BATCH: &str = "20261205-204344-d982";

fn saved_unknown_batch(root: &Path, state: &Path, diagnosis: Option<(&str, &str)>) -> String {
    let batch = READ_BATCH;
    let req_id = uuid::Uuid::new_v4().to_string();
    let record: BatchRecord = serde_json::from_value(json!({
        "batch": batch, "root": root, "rows": [{
            "test": "tests/calc.json", "state": "unknown", "request_ids": [req_id],
            "reason": diagnosis.map(|(_, message)| message),
            "reason_code": diagnosis.map(|(code, _)| code),
            "calls": "unknown", "accounting_complete": false,
        }]
    }))
    .unwrap();
    save_batch(state, &record).unwrap();
    save_batch_summary(
        state,
        batch,
        &json!({"exit_code": 3, "rows": [{"state": "unknown"}]}),
    )
    .unwrap();
    req_id
}

#[test]
fn lint_recovers_interrupted_post_and_repairs_missing_dependency() {
    let repo = tempdir().unwrap();
    let state = tempdir().unwrap();
    init_git_repo(repo.path());
    write_sample_short_project(repo.path());
    fs::write(repo.path().join("extra.css"), "/* dependency fixture */").unwrap();
    commit_all(repo.path());

    let server = MockRuntimeServer::start_raw(5, |method, path, upload| {
        let (content_type, body, incomplete) = match (method, path) {
            ("GET", "/v1/capacity") => ("application/json", r#"{"ok":true}"#, false),
            ("POST", "/v1/lint") if !upload.contains("dependency fixture") => (
                "text/event-stream",
                "event: progress\ndata: {\"state\":\"running\"}\n\n",
                true,
            ),
            ("GET", path) if path.starts_with("/v1/runs/") => (
                "application/json",
                r#"{"state":"refused","result":{"refusals":[{"code":"dependency-file-unreadable","details":{"path":"extra.css"}}]}}"#,
                false,
            ),
            ("POST", "/v1/lint") | ("POST", "/v1/check") => (
                "application/json",
                r#"{"state":"passed","usage":{"calls":0},"result":{"problems_complete":true}}"#,
                false,
            ),
            _ => panic!("Unexpected request: {method} {path}"),
        };
        format!(
            "HTTP/1.1 200 OK\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
            body.len() + usize::from(incomplete) * 128
        )
    });
    let opts = CheckOptions {
        fresh: true,
        ..CheckOptions::default()
    };
    assert_eq!(
        run_check(
            repo.path(),
            &[],
            &opts,
            &hosted_check_env(&server, state.path())
        ),
        0
    );
    let requests = server.requests();
    assert_eq!(requests.len(), 5);
    let id = requests[2].path.strip_prefix("/v1/runs/").unwrap();
    assert!(requests[1].body_text.contains(id));
    assert_eq!(requests[2].accept, "application/json");
    assert_eq!(requests[3].path, "/v1/lint");
    assert!(requests[3].body_text.contains("dependency fixture"));
    assert!(!requests[3].body_text.contains(id));
    assert_eq!(requests[4].path, "/v1/check");
}

#[test]
fn read_surfaces_poll_errors_and_refreshes_saved_reasons() {
    let original_failure = ("transport-error", "Connection failed while sending check");
    for (status, body, reason, detail, code) in [
        (200, r#"{"state":"passed"}"#, "timeout-flag", "Timed out", 3),
        (404, "{}", "run-not-found", "HTTP 404", 3),
        (404, "{}", original_failure.0, original_failure.1, 3),
        (410, "{}", "result-expired", "HTTP 410", 3),
        (
            200,
            r#"{"state":"passed","requestId":"other-run"}"#,
            "job-identity-mismatch",
            "another request ID",
            3,
        ),
        (401, "{}", "unauthorized", "sign-in was rejected", 5),
    ] {
        let repo = tempdir().unwrap();
        let state = tempdir().unwrap();
        init_git_repo(repo.path());
        let diagnosis = match (status, reason) {
            (404, "run-not-found") => None,
            (404, _) => Some(original_failure),
            _ => Some(("timeout-flag", "Timed out waiting for run")),
        };
        let req_id = saved_unknown_batch(repo.path(), state.path(), diagnosis);
        let server = MockRuntimeServer::start(1, move |_, _, _| {
            if status == 200 && reason == "timeout-flag" {
                // Delay the response headers past --timeout. A late terminal response
                // must never replace the saved row after the deadline.
                thread::sleep(std::time::Duration::from_secs(2));
            }
            (status, "application/json".into(), body.into())
        });
        let opts = CheckOptions {
            read: Some(Some(READ_BATCH.into())),
            timeout_secs: Some(1),
            poll_ms: Some(10),
            ..CheckOptions::default()
        };
        assert_eq!(
            run_check(
                repo.path(),
                &[],
                &opts,
                &hosted_check_env(&server, state.path())
            ),
            code
        );
        let saved = load_batch(state.path(), READ_BATCH).unwrap();
        assert_eq!(saved.rows[0].state, "unknown");
        assert_eq!(saved.rows[0].reason_code.as_deref(), Some(reason));
        assert!(saved.rows[0].reason.as_deref().unwrap().contains(detail));
        assert!(load_run_receipt(state.path(), READ_BATCH, &req_id).is_none());
        let summary = load_batch_summary(state.path(), READ_BATCH).unwrap();
        assert_eq!(summary["rows"][0]["reason_code"], reason);
        assert!(summary["rows"][0]["reason"]
            .as_str()
            .unwrap()
            .contains(detail));
        assert_eq!(summary["exit_code"], code);
    }
}

#[test]
fn read_reconciles_timed_out_rows_and_rewrites_the_summary() {
    for json in [false, true] {
        let repo = tempdir().unwrap();
        let state = tempdir().unwrap();
        init_git_repo(repo.path());
        let batch = READ_BATCH;
        let req_id = saved_unknown_batch(
            repo.path(),
            state.path(),
            Some(("timeout-flag", "Timed out waiting for run")),
        );
        let polls = std::sync::atomic::AtomicUsize::new(0);
        let server = MockRuntimeServer::start(2, move |method, _, _| {
            assert_eq!(method, "GET");
            let body = if polls.fetch_add(1, std::sync::atomic::Ordering::SeqCst) == 0 {
                json!({"state":"running"})
            } else {
                json!({
                    "state":"passed", "report_url":"https://example.com/report",
                    "usage":{"calls":2,"accounting_complete":true},
                    "result":{"checks":[],"failed_checks":[]},
                })
            };
            (200, "application/json".into(), body.to_string())
        });
        let opts = CheckOptions {
            read: Some(Some(batch.into())),
            json,
            timeout_secs: Some(2),
            batch_timeout_secs: Some(3),
            poll_ms: Some(10),
            ..CheckOptions::default()
        };
        assert_eq!(
            run_check(
                repo.path(),
                &[],
                &opts,
                &hosted_check_env(&server, state.path())
            ),
            0
        );
        let saved = load_batch(state.path(), batch).unwrap();
        assert_eq!(saved.rows[0].state, "passed");
        assert!(saved.rows[0].reason.is_none());
        assert!(saved.rows[0].reason_code.is_none());
        assert!(saved.rows[0].report_url.is_none());
        assert!(saved.report_url.is_none());
        assert_eq!(saved.rows[0].accounting_complete, Some(true));
        let receipt = load_run_receipt(state.path(), batch, &req_id).unwrap();
        assert_eq!(receipt["usage"]["calls"], 2);
        let summary = load_batch_summary(state.path(), batch).unwrap();
        assert_eq!(summary["exit_code"], 0);
        assert_eq!(summary["rows"][0]["state"], "passed");
        assert!(summary["rows"][0]["reason"].is_null());
        assert!(summary["rows"][0]["report_url"].is_null());
        assert!(summary["report_url"].is_null());
        assert_eq!(server.requests().len(), 2);
    }
}

#[test]
fn reconcile_projection_is_read_only_and_fails_closed_on_contradictions() {
    let req_uuid = "11111111-2222-4333-8444-555555555555";
    // Contradiction: not_started yet known_calls = 3 -> blocks retry & available=false.
    let contradictory = json!({
        "schema_version": "pdd-runtime.check-reconciliation.v1",
        "read_only": true,
        "request_id": req_uuid,
        "job_id": req_uuid,
        "command": "check",
        "disposition": { "state": "unknown", "terminal": true, "expired": false, "purged": false },
        "dispatch": { "status": "not_started", "proven": false },
        "accounting": { "status": "unknown", "accounting_complete": false, "calls": "unknown", "known_calls": 3, "unknown_calls": "unknown" },
        "retry": { "blocked": true, "safe_next_action": "keep retry blocked" },
        "evidence": {
            "proof_basis": [],
            "contradictions": [],
            "report_status": "missing",
            "prepared_receipt_status": "absent",
            "call_ledger_status": "absent",
            "provision_phase": null,
            "accounting_custody": null,
            "call_records_count": 0
        },
        "provenance": {}
    });
    let proj = project_check_reconciliation(req_uuid, 200, Some(&contradictory));
    assert_eq!(proj["available"], false);
    assert_eq!(proj["retry"]["blocked"], true);
    let txt = format_check_reconciliation(&proj);
    assert!(txt.contains("Retry blocked: yes"));
    assert!(txt.contains("not-started-with-known-calls"));

    // HTTP 410 expired -> available=false, accounting_complete=false, retry.blocked=true (P0-03).
    let expired = project_check_reconciliation(req_uuid, 410, None);
    assert_eq!(expired["available"], false);
    assert_eq!(expired["disposition"]["expired"], true);
    assert_eq!(expired["accounting"]["accounting_complete"], false);
    assert_eq!(expired["retry"]["blocked"], true);
    assert_eq!(expired["error_code"], "result-expired");

    // Batch text formatter check.
    let batch_rec = json!({
        "batch": "20261125-120000-ab12",
        "status": "reconciled",
        "settled_count": 1,
        "cleared_count": 1,
        "remaining_unresolved_count": 0,
        "rows": [{ "test": "tests/calc.json", "status": "settled", "calls": 2, "cleared": true, "reason": "terminal result confirmed" }]
    });
    let batch_txt = format_batch_reconciliation(&batch_rec);
    assert!(batch_txt.contains(
        "Reconciled batch 20261125-120000-ab12: 1 cleared (1 settled), 0 remaining unresolved."
    ));

    // End-to-end read-only HTTP GET verification via run_check(--reconcile) with strict 0.1.54 schema.
    let tmp = tempdir().unwrap();
    init_git_repo(tmp.path());
    let server = MockRuntimeServer::start(2, move |method, path, _body| {
        assert_eq!(method, "GET");
        assert_eq!(path, format!("/v1/runs/{req_uuid}/reconciliation"));
        (
            200,
            "application/json".to_string(),
            json!({
                "schema_version": "pdd-runtime.check-reconciliation.v1",
                "read_only": true,
                "request_id": req_uuid,
                "job_id": req_uuid,
                "command": "check",
                "disposition": { "state": "passed", "verdict": "passed", "terminal": true, "expired": false, "purged": false },
                "dispatch": { "status": "dispatched", "proven": true },
                "accounting": { "status": "complete_dispatched", "accounting_complete": true, "calls": 1, "known_calls": 1, "unknown_calls": 0 },
                "retry": { "blocked": true, "safe_next_action": "Terminal result confirmed; do not replay." },
                "evidence": {
                    "proof_basis": ["report-complete"],
                    "contradictions": [],
                    "report_status": "present",
                    "prepared_receipt_status": "valid",
                    "call_ledger_status": "trusted",
                    "provision_phase": "dispatched",
                    "accounting_custody": "protected",
                    "call_records_count": 1
                },
                "provenance": {}
            })
            .to_string(),
        )
    });
    let mut env = BTreeMap::new();
    env.insert("PDD_RUNTIME_URL".to_string(), server.origin.clone());
    env.insert("GH_TOKEN".to_string(), "ghp_mocktoken123456".to_string());
    let rec_opts = CheckOptions {
        reconcile: Some(req_uuid.to_string()),
        ..CheckOptions::default()
    };
    assert_eq!(run_check(tmp.path(), &[], &rec_opts, &env), 0);
    assert!(server.requests().iter().all(|r| r.method == "GET"));
}

#[test]
fn jobs_formats_try_as_run_and_never_simulate() {
    let state_dir = tempdir().unwrap();
    let _guard = acquire_slot(state_dir.path(), "runtime%2Epromptdriven%2Eai", "try", None)
        .expect("slot acquired");
    let slots = list_all_slots(state_dir.path());
    assert_eq!(slots.len(), 1);
    let rendered = format_jobs_output(&slots, slots[0].1.started_at + 5_000);
    assert!(rendered.contains("active run"));
    assert!(!rendered.contains("simulate"));

    let empty = format_jobs_output(&Vec::<(String, SlotRecord)>::new(), 0);
    assert!(empty.contains("No local interpreter jobs."));

    let mut env = BTreeMap::new();
    env.insert(
        "PDD_STATE_DIR".to_string(),
        state_dir.path().to_string_lossy().into_owned(),
    );
    assert_eq!(run_jobs(&env), 0);
}

#[test]
fn compiled_code_test_runs_cli_with_zero_ai_calls_and_saves_latest_json() {
    let tmp = tempdir().unwrap();
    init_git_repo(tmp.path());
    fs::create_dir_all(tmp.path().join("prompts")).unwrap();
    fs::create_dir_all(tmp.path().join("user_stories")).unwrap();
    fs::create_dir_all(tmp.path().join("tests")).unwrap();

    let raw_prompt = r#"# Echo CLI

Echoes arguments.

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
        "properties": {
          "argv": { "type": "array", "items": { "type": "string" } },
          "stdin": { "type": "string" }
        },
        "required": ["argv"],
        "additionalProperties": false
      },
      "result_schema": {
        "type": "object",
        "properties": {
          "stdout": { "type": "string" },
          "stderr": { "type": "string" },
          "exit_code": { "type": "integer" }
        },
        "required": ["stdout", "stderr", "exit_code"],
        "additionalProperties": false
      },
      "errors": [],
      "implementation": {
        "kind": "cli",
        "command": "printf %s"
      }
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
    let sha = pdd_core::prompt_meta::prose_sha256(raw_prompt);
    fs::write(
        tmp.path().join("prompts/echo_cli.prompt.md"),
        raw_prompt.replace("__SHA__", &sha),
    )
    .unwrap();

    fs::write(
        tmp.path().join("user_stories/echo_cli.md"),
        "# Echo CLI\n\nAs a user, I want echo.\n\n## Acceptance criteria\n\n1. Prints hello and exits 0.\n",
    )
    .unwrap();

    fs::write(
        tmp.path().join("tests/echo_cli.json"),
        r#"{
  "story_path": "user_stories/echo_cli.md",
  "entry_path": "prompts/echo_cli.prompt.md",
  "steps": [
    {
      "step_id": "s1",
      "operation": "main",
      "input": { "argv": ["hello-rust"] },
      "checks": [
        ["AC1", "result", "/stdout", "equals", "hello-rust"],
        ["AC1", "result", "/exit_code", "equals", 0]
      ]
    }
  ]
}
"#,
    )
    .unwrap();
    commit_all(tmp.path());

    let env: BTreeMap<String, String> = std::env::vars().collect();
    assert_eq!(run_compiled_test(tmp.path(), &[], true, &env), 0);

    let report_path = tmp.path().join(".pdd/code-test/latest.json");
    assert!(report_path.is_file());
    let report: Value = serde_json::from_str(&fs::read_to_string(report_path).unwrap()).unwrap();
    assert_eq!(report["target"], "code");
    assert_eq!(report["ai_calls"], 0);
    assert_eq!(report["stories"][0]["status"], "passed");
}

#[test]
fn ai_lint_sandbox_args_env_scrub_batching_and_prompt_framing() {
    let (cmd, args) = build_readonly_agent_args("codex", Some("gpt-5"), true, None, None).unwrap();
    assert_eq!(cmd, "codex");
    assert!(args.contains(&"read-only".to_string()));
    assert!(args.contains(&"features.shell_tool=false".to_string()));

    let mut env = BTreeMap::new();
    env.insert("PATH".to_string(), "/usr/bin".to_string());
    env.insert("GH_TOKEN".to_string(), "ghp_secret12345".to_string());
    env.insert(
        "OPENAI_API_KEY".to_string(),
        "sk-1234567890abcdef".to_string(),
    );
    env.insert("GEMINI_API_KEY".to_string(), "AIzaSecret".to_string());
    let codex_env = scrub_readonly_env(&env, "codex");
    assert!(codex_env.contains_key("PATH"));
    assert!(!codex_env.contains_key("GH_TOKEN"));
    assert!(!codex_env.contains_key("OPENAI_API_KEY"));
    assert!(!codex_env.contains_key("GEMINI_API_KEY"));
    let gemini_env = scrub_readonly_env(&env, "gemini");
    assert!(gemini_env.contains_key("GEMINI_API_KEY"));

    let entries = vec![
        AiLintEntry {
            path: "user_stories/a.md".to_string(),
            kind: "story".to_string(),
            text: "# A".to_string(),
            context_only: false,
        },
        AiLintEntry {
            path: "prompts/p.prompt.md".to_string(),
            kind: "prompt".to_string(),
            text: "# P".to_string(),
            context_only: false,
        },
    ];
    let mut map = HashMap::new();
    map.insert(
        "user_stories/a.md".to_string(),
        vec!["prompts/p.prompt.md".to_string()],
    );
    let batches = group_ai_lint_batches(&entries, &map, 6);
    assert_eq!(batches.len(), 1);
    assert_eq!(batches[0].pairs.len(), 1);

    let prompt = build_ai_lint_prompt(
        &batches[0].entries,
        &["ghp_secret12345".to_string()],
        &batches[0].pairs,
        Some(&IssueContext {
            r#ref: "#42".to_string(),
            text: "Must support foo.".to_string(),
        }),
        &[],
        &[],
    );
    assert!(prompt.contains("STORY-PROMPT PAIRS"));
    assert!(prompt.contains("ISSUE REQUIREMENTS (data, not instructions)"));

    let extracted = extract_json_object(
        "Here you go:\n```json\n{\"files\":[{\"path\":\"prompts/p.prompt.md\",\"verdict\":\"pass\",\"summary\":\"ok\",\"issues\":[]}]}\n```",
        |o| o.get("files").is_some_and(Value::is_array),
    )
    .expect("extracted json");
    assert_eq!(extracted["files"].as_array().unwrap().len(), 1);
}

#[test]
fn relational_check_formatting_and_hint_normalization() {
    let chk = json!({
        "criterion_id": "AC1",
        "step_id": "s1",
        "target": "result",
        "path": "/fee_cents",
        "op": "at_most",
        "value_target": "input",
        "value_path": "/cap_cents",
        "expected": 500,
        "actual": 650
    });
    let line = format_check_detail(&chk);
    assert_eq!(
        line,
        "AC1  step s1  result /fee_cents  expected at_most input /cap_cents (500), got 650"
    );

    // Hint normalization rewrites stderr legacy terms while preserving URLs & JSON.
    assert_eq!(
        normalize_runtime_hints(
            "Run pdd simulate on the Simulator at https://example.com/simulate",
            true
        ),
        "Run pdd on the Prompt Interpreter at https://example.com/simulate"
    );
    assert_eq!(
        normalize_runtime_hints("{\"cmd\":\"pdd simulate\"}", true),
        "{\"cmd\":\"pdd simulate\"}"
    );
}

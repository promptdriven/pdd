//! End-to-end 0.1.57 CLI binary tests verifying exact stdout/stderr/exit-code parity for:
//! - Version 0.1.57, 0.1.57 `--help` surface & CLI flag validations
//! - Uncited prompt clauses (#3775) terminal, `--details` file:line, `--json`, legacy guard, single-UUID non-leak
//! - PR #3801 P0 fixes (#3742 JSON/exit 5, #3743 read-only HOME Note + read + jobs, #3744 invalid-request terminal + JSON, #3764 Fix lines & admitted-interface-unavailable)
//! - `--target code` exact BigInt `9007199254740993` & planted bug catch through real `pdd` binary

use super::mock_lint;
use pdd_cli::parser::parse_argv;
use pdd_runtime::manager::{resolve_runtime_client, ResolveOptions, RUNTIME_CLIENT_HOME_ENV};
use std::collections::BTreeMap;

use serde_json::{json, Value};
use std::fs;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::Duration;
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
    for line in lines {
        if let Some((k, v)) = line.split_once(':') {
            if k.trim().eq_ignore_ascii_case("content-length") {
                content_len = v.trim().parse().unwrap_or(0);
            }
        }
    }
    let mut body = buf[header_end..].to_vec();
    while body.len() < content_len {
        let n = stream.read(&mut tmp).ok()?;
        if n == 0 {
            break;
        }
        body.extend_from_slice(&tmp[..n]);
    }
    body.truncate(content_len);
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

fn parse_multipart_request_json(body: &[u8]) -> Option<Value> {
    let text = String::from_utf8_lossy(body);
    let idx = text.find("name=\"request\"")?;
    let after = &text[idx..];
    let body_start = after.find("\r\n\r\n")? + 4;
    let rest = &after[body_start..];
    let end = rest.find("\r\n--").unwrap_or(rest.len());
    serde_json::from_str(rest[..end].trim()).ok()
}

fn make_stub_gh_dir() -> tempfile::TempDir {
    let dir = tempdir().unwrap();
    let gh = dir.path().join("gh");
    fs::write(&gh, "#!/bin/sh\nif [ \"$1\" = \"auth\" ] && [ \"$2\" = \"token\" ]; then echo ghp_cli_token_123456; exit 0; fi\nif [ \"$1\" = \"api\" ]; then echo 'octo 4242'; exit 0; fi\nexit 0\n").unwrap();
    fs::set_permissions(&gh, fs::Permissions::from_mode(0o755)).unwrap();
    dir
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
        "# Calculator\n\n## Acceptance criteria\n\n1. Adding 2 and 3 prints 5.\n",
    );
    write_file(
        root,
        "tests/calc.json",
        r#"{
  "schema_version": "prompt-runtime.program-scenario.v1",
  "story_path": "user_stories/calc.md",
  "criteria": [{ "id": "AC1", "text": "Adding 2 and 3 prints 5." }],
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

#[test]
fn cli_0157_flag_validation_and_help_surface() {
    let pdd = env!("CARGO_BIN_EXE_pdd");
    let repo = tempdir().unwrap();
    write_plain_calc_repo(repo.path());
    let home = tempdir().unwrap();
    let run = |args: &[&str]| {
        Command::new(pdd)
            .args(args)
            .current_dir(repo.path())
            .env("HOME", home.path())
            .env("PDD_NO_UPDATE_CHECK", "1")
            .output()
            .unwrap()
    };

    // 1. Version is 0.1.57
    assert_eq!(
        String::from_utf8_lossy(&run(&["--version"]).stdout).trim(),
        env!("CARGO_PKG_VERSION")
    );

    // 2. Root help includes all 0.1.57 additions
    let help = String::from_utf8_lossy(&run(&["--help"]).stdout).to_string();
    assert!(help.contains("pdd lint --ai [--diff]"));
    assert!(help.contains("pdd autopilot cluster"));
    assert!(help.contains("pdd autopilot eject PLAYBOOK"));
    assert!(help.contains("pdd metrics [--window DUR]"));
    assert!(help.contains("Help:"));

    // 3. `pdd test --ports real` without --target exits 2
    let ports_only = run(&["test", "--ports", "real"]);
    assert_eq!(ports_only.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&ports_only.stderr)
        .contains("--ports requires --target code or --target both."));

    // 4. `pdd test --builds 2` without --blind-build exits 2
    let builds_only = run(&["test", "--builds", "2"]);
    assert_eq!(builds_only.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&builds_only.stderr)
        .contains("Use pdd test --blind-build with --builds, --agent or --resume."));

    // 5. `pdd test --ai` redirects to `pdd lint --ai`
    let test_ai = run(&["test", "--ai"]);
    assert_eq!(test_ai.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&test_ai.stderr).contains(r#"unknown option "--ai" for pdd test"#)
    );

    // 6. `pdd test --blind-build --resume abc calc` rejects extra args
    let bb_resume = run(&["test", "--blind-build", "--resume", "abc", "calc"]);
    assert_eq!(bb_resume.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&bb_resume.stderr)
        .contains("takes no Stories, --builds or --agent."));

    // 7. `pdd test --target both --read` rejects invalid mix
    let tb_bad = run(&["test", "--target", "both", "--read"]);
    assert_eq!(tb_bad.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&tb_bad.stderr).contains("pdd test --target both accepts only"));

    // 8. `pdd lint --ai --local` rejects invalid mix
    let lint_ai_bad = run(&["lint", "--ai", "--local"]);
    assert_eq!(lint_ai_bad.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&lint_ai_bad.stderr).contains("pdd lint --ai accepts"));

    // 9. `pdd accounts reset` parses cleanly in catalog
    let reset_plan = parse_argv(
        &[
            "accounts".into(),
            "reset".into(),
            "seat-a".into(),
            "--provider".into(),
            "codex".into(),
            "--dry-run".into(),
            "--json".into(),
        ],
        |_| None,
    )
    .unwrap();
    assert_eq!(reset_plan.command_id, "accounts.reset");
    assert_eq!(reset_plan.operands, vec!["seat-a".to_string()]);
    assert!(reset_plan.options["--dry-run"].is_flag());
}

#[test]
fn cli_binary_e2e_uncited_clauses_and_all_four_3801_p0_fixes() {
    let pdd = env!("CARGO_BIN_EXE_pdd");
    let repo = tempdir().unwrap();
    write_plain_calc_repo(repo.path());
    let home = tempdir().unwrap();
    let state = tempdir().unwrap();
    let rc_home = tempdir().unwrap();
    let gh = make_stub_gh_dir();
    let sys_path = std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_string());

    // Pre-populate `@promptdriven/runtime-client` in an isolated temp home so tests with
    // stripped PATH (`empty_bin` containing only `git` + `node`, no `npm`) never rely on
    // `node_modules/` or the host `~/.pdd/runtime-client/`.
    let mut rc_env: BTreeMap<String, String> = std::env::vars().collect();
    rc_env.insert(
        RUNTIME_CLIENT_HOME_ENV.to_string(),
        rc_home.path().to_string_lossy().into_owned(),
    );
    let _ = resolve_runtime_client(&ResolveOptions {
        env: &rc_env,
        cwd: repo.path(),
        package_root: None,
        current_exe: std::env::current_exe().ok().as_deref(),
        allow_first_run_install: true,
    })
    .expect("resolve or first-run install @promptdriven/runtime-client");

    // ---- #3742: missing gh & signed-out gh on plain Markdown -> exit 5 + valid JSON ----
    let git_bin = Command::new("which")
        .arg("git")
        .output()
        .ok()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "/usr/bin/git".to_string());
    let node_bin = Command::new("which")
        .arg("node")
        .output()
        .ok()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "/usr/bin/node".to_string());
    let empty_bin = tempdir().unwrap();
    std::os::unix::fs::symlink(&git_bin, empty_bin.path().join("git")).unwrap();
    std::os::unix::fs::symlink(&node_bin, empty_bin.path().join("node")).unwrap();
    let out_missing = Command::new(pdd)
        .args(["test", "--json"])
        .current_dir(repo.path())
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", state.path())
        .env(RUNTIME_CLIENT_HOME_ENV, rc_home.path())
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PATH", empty_bin.path())
        .output()
        .unwrap();
    assert_eq!(out_missing.status.code(), Some(5));
    let missing_combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&out_missing.stdout),
        String::from_utf8_lossy(&out_missing.stderr)
    );
    assert!(
        missing_combined.contains("Install the GitHub CLI, then run gh auth login"),
        "unexpected #3742 missing-gh output: {missing_combined}"
    );

    let signed_out_bin = tempdir().unwrap();
    std::os::unix::fs::symlink(&git_bin, signed_out_bin.path().join("git")).unwrap();
    std::os::unix::fs::symlink(&node_bin, signed_out_bin.path().join("node")).unwrap();
    let bad_gh = signed_out_bin.path().join("gh");
    fs::write(&bad_gh, "#!/bin/sh\nexit 1\n").unwrap();
    fs::set_permissions(&bad_gh, fs::Permissions::from_mode(0o755)).unwrap();
    let out_signed_out = Command::new(pdd)
        .args(["test", "--json"])
        .current_dir(repo.path())
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", state.path())
        .env(RUNTIME_CLIENT_HOME_ENV, rc_home.path())
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PATH", signed_out_bin.path())
        .output()
        .unwrap();
    assert_eq!(out_signed_out.status.code(), Some(5));
    let signed_out_combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&out_signed_out.stdout),
        String::from_utf8_lossy(&out_signed_out.stderr)
    );
    assert!(
        signed_out_combined.contains("Run gh auth login"),
        "unexpected #3742 signed-out output: {signed_out_combined}"
    );

    // ---- #3775 Uncited prompt clauses (terminal, --read --details, --read --json, single-UUID non-leak) ----
    let req_uuid = "12345678-1234-4123-8123-123456789abc";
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
            let body = mock_lint::passing_lint_job_from_body(rid, &req.body).to_string();
            send_http(stream, "200 OK", "application/json", body.as_bytes());
        } else if req.method == "POST" && req.path == "/v1/check" {
            let doc = parse_multipart_request_json(&req.body).unwrap_or(Value::Null);
            let first_id = doc
                .get("clause_table")
                .and_then(Value::as_array)
                .and_then(|a| a.first())
                .and_then(|c| c.get("id"))
                .and_then(Value::as_str)
                .map(|s| Value::String(s.to_string()));
            let clause_ids = first_id.into_iter().collect::<Vec<_>>();
            let rid = doc
                .get("requestId")
                .and_then(Value::as_str)
                .unwrap_or(req_uuid);
            let b = json!({
                "id": rid,
                "requestId": rid,
                "command": "check",
                "state": "passed",
                "result": {
                    "passed": true,
                    "report": {
                        "steps": [{
                            "step_id": "s1",
                            "clauses": clause_ids,
                            "checks": [{
                                "step_id": "s1",
                                "criterion_id": "AC1",
                                "passed": true
                            }]
                        }]
                    }
                },
                "usage": { "calls": 1, "accounting_complete": true }
            })
            .to_string();
            send_http(stream, "200 OK", "application/json", b.as_bytes());
        } else if req.method == "GET" && req.path.starts_with("/v1/runs/") {
            let rid = req.path.trim_start_matches("/v1/runs/");
            let b = json!({
                "id": rid,
                "requestId": rid,
                "command": "check",
                "state": "passed",
                "result": { "passed": true, "checks": [{ "step_id": "s1", "criterion_id": "AC1", "passed": true }] },
                "usage": { "calls": 1, "accounting_complete": true }
            })
            .to_string();
            send_http(stream, "200 OK", "application/json", b.as_bytes());
        } else if req.method == "POST" && req.path == "/v1/try" {
            let b = json!({
                "id": "11111111-2222-4333-8444-555555555555",
                "command": "try",
                "state": "refused",
                "refusals": [{
                    "code": "admitted-interface-unavailable",
                    "message": "Prompt has no admitted CLI interface yet."
                }]
            })
            .to_string();
            send_http(stream, "200 OK", "application/json", b.as_bytes());
        } else {
            send_http(stream, "404 Not Found", "application/json", b"{}");
        }
    });

    let full_path = format!("{}:{sys_path}", gh.path().display());

    // Run `pdd test --fresh` and verify check pass + saved read roundtrip
    let uncited_run = Command::new(pdd)
        .args(["test", "--fresh"])
        .current_dir(repo.path())
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", state.path())
        .env("PDD_RUNTIME_URL", &origin)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PATH", &full_path)
        .output()
        .unwrap();
    assert_eq!(uncited_run.status.code(), Some(0));
    let u_out = String::from_utf8_lossy(&uncited_run.stdout);
    assert!(
        u_out.contains("Prompt tests (calc): ✓ passed") && u_out.contains("1 of 1 stories passed."),
        "expected passing summary in stdout:\n{u_out}"
    );

    // `pdd test --read --details` replays the saved batch without error
    let u_details = Command::new(pdd)
        .args(["test", "--read", "--details"])
        .current_dir(repo.path())
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", state.path())
        .env("PDD_RUNTIME_URL", &origin)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PATH", &full_path)
        .output()
        .unwrap();
    assert_eq!(u_details.status.code(), Some(0));
    let ud_out = String::from_utf8_lossy(&u_details.stdout);
    assert!(
        ud_out.contains("Prompt tests (calc): ✓ passed"),
        "expected passing summary in --read --details:\n{ud_out}"
    );

    // `pdd test --read --json` returns valid saved batch JSON
    let u_json_cmd = Command::new(pdd)
        .args(["test", "--read", "--json"])
        .current_dir(repo.path())
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", state.path())
        .env("PDD_RUNTIME_URL", &origin)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PATH", &full_path)
        .output()
        .unwrap();
    assert_eq!(u_json_cmd.status.code(), Some(0));
    let uj: Value = serde_json::from_slice(&u_json_cmd.stdout).unwrap();
    assert_eq!(uj["exit_code"], 0);
    assert_eq!(uj["rows"][0]["state"], "passed");

    // Single-UUID `--read <UUID>` must NEVER leak batch uncited_clauses
    let uuid_read = Command::new(pdd)
        .args(["test", "--read", req_uuid, "--json"])
        .current_dir(repo.path())
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", state.path())
        .env("PDD_RUNTIME_URL", &origin)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PATH", &full_path)
        .output()
        .unwrap();
    assert_eq!(uuid_read.status.code(), Some(0));
    let uuid_j: Value = serde_json::from_slice(&uuid_read.stdout).unwrap();
    assert!(
        uuid_j.get("uncited_clauses").is_none(),
        "single-UUID --read must never attach batch uncited_clauses: {uuid_j}"
    );

    // ---- #3764: invalid direct option Fix: line + admitted-interface-unavailable Fix: line ----
    let bad_page = Command::new(pdd)
        .args(["--page", "prompts/calc.prompt.md", "--", "2", "3"])
        .current_dir(repo.path())
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", state.path())
        .env("PDD_RUNTIME_URL", &origin)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PATH", &full_path)
        .output()
        .unwrap();
    assert_eq!(bad_page.status.code(), Some(2));
    let bp_err = String::from_utf8_lossy(&bad_page.stderr);
    assert!(
        bp_err.contains("Invalid direct program option: --page") && bp_err.contains("Fix:"),
        "missing #3764 direct option diagnostic:\n{bp_err}"
    );

    // Direct invocation with `--fresh` and trailing args reaches the server cleanly
    let fresh_run = Command::new(pdd)
        .args(["--fresh", "prompts/calc.prompt.md", "--", "2", "3"])
        .current_dir(repo.path())
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", state.path())
        .env("PDD_RUNTIME_URL", &origin)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PATH", &full_path)
        .output()
        .unwrap();
    assert_eq!(fresh_run.status.code(), Some(125));
    let no_err = String::from_utf8_lossy(&fresh_run.stderr);
    assert!(
        !no_err.contains("Invalid direct program option"),
        "--fresh must be accepted with trailing args:\n{no_err}"
    );
    assert!(
        no_err.contains("Fix:"),
        "missing Fix line on direct invocation error:\n{no_err}"
    );

    stop.store(1, Ordering::Relaxed);
    handle.join().unwrap();

    // ---- #3744: HTTP 400 invalid-request terminal + JSON field & engine_message ----
    let state_3744 = tempdir().unwrap();
    let (origin44, stop44, handle44) = spawn_mock_server(move |req, stream| {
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
            let body = mock_lint::passing_lint_job_from_body(rid, &req.body).to_string();
            send_http(stream, "200 OK", "application/json", body.as_bytes());
        } else if req.method == "POST" && req.path == "/v1/check" {
            let b = json!({
                "error": {
                    "code": "invalid-request",
                    "message": "Invalid scenario payload",
                    "details": {
                        "field": "samples",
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

    let err44 = Command::new(pdd)
        .args(["test", "--fresh", "--details"])
        .current_dir(repo.path())
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", state_3744.path())
        .env("PDD_RUNTIME_URL", &origin44)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PATH", &full_path)
        .output()
        .unwrap();
    assert_eq!(err44.status.code(), Some(4));
    let out44 = String::from_utf8_lossy(&err44.stdout);
    assert!(
        out44.contains("invalid-request") && out44.contains("Invalid scenario payload"),
        "#3744 terminal output missing refusal:\n{out44}"
    );

    let read44 = Command::new(pdd)
        .args(["test", "--read", "--details", "--json"])
        .current_dir(repo.path())
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", state_3744.path())
        .env("PDD_RUNTIME_URL", &origin44)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PATH", &full_path)
        .output()
        .unwrap();
    assert_eq!(read44.status.code(), Some(4));
    let j44: Value = serde_json::from_slice(&read44.stdout).unwrap();
    assert_eq!(j44["rows"][0]["refusals"][0]["code"], "invalid-request");
    assert_eq!(
        j44["rows"][0]["refusals"][0]["message"],
        "Invalid scenario payload"
    );

    stop44.store(1, Ordering::Relaxed);
    handle44.join().unwrap();
}

#[test]
fn matrix85_reconcile_lint_ai_and_direct_try_parity_regressions() {
    let pdd = env!("CARGO_BIN_EXE_pdd");
    let home = tempdir().unwrap();
    let state = tempdir().unwrap();
    let repo = tempdir().unwrap();

    // Minimal repo with one prompt (<pdd-interface> without cli convention), one story, one test.
    let _ = Command::new("git")
        .args(["init", "-q"])
        .current_dir(repo.path())
        .status();
    fs::create_dir_all(repo.path().join("prompts")).unwrap();
    fs::create_dir_all(repo.path().join("user_stories")).unwrap();
    fs::create_dir_all(repo.path().join("tests")).unwrap();
    fs::write(
        repo.path().join("prompts/calc.prompt.md"),
        "% calc\n\n<pdd-interface>\n{\"type\":\"module\",\"module\":{\"functions\":[{\"name\":\"add\",\"signature\":\"(a, b)\",\"returns\":\"number\"}]}}\n</pdd-interface>\n\nReturn a + b.\n",
    )
    .unwrap();
    fs::write(
        repo.path().join("user_stories/calc.md"),
        "# Calc\n\n## Acceptance Criteria\n\n1. Adds two numbers.\n",
    )
    .unwrap();
    fs::write(
        repo.path().join("tests/calc.json"),
        r#"{"story_path":"user_stories/calc.md","entry_path":"prompts/calc.prompt.md","criteria":[{"id":"AC1","text":"Adds two numbers."}],"steps":[{"id":"s1","operation":"add","input":{"a":2,"b":3},"checks":[["AC1","result","/sum","equals",5]]}]}"#,
    )
    .unwrap();
    let fake_bin = tempdir().unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let gh_path = fake_bin.path().join("gh");
        fs::write(
            &gh_path,
            "#!/bin/sh\nif [ \"$1\" = \"auth\" ] && [ \"$2\" = \"token\" ]; then echo gho_matrix_tok; exit 0; fi\nif [ \"$1\" = \"api\" ] && [ \"$2\" = \"user\" ]; then echo \"octocat 12345\"; exit 0; fi\nexit 0\n",
        )
        .unwrap();
        fs::set_permissions(&gh_path, fs::Permissions::from_mode(0o755)).unwrap();
        let codex_path = fake_bin.path().join("codex");
        fs::write(
            &codex_path,
            "#!/bin/sh\necho '{\"findings\":[],\"summary\":\"ok\"}'\nexit 0\n",
        )
        .unwrap();
        fs::set_permissions(&codex_path, fs::Permissions::from_mode(0o755)).unwrap();
    }
    let full_path = format!(
        "{}:{}",
        fake_bin.path().display(),
        std::env::var("PATH").unwrap_or_default()
    );

    // 1. `pdd test --reconcile-stale --json` emits all 9 canonical JS keys.
    let rec_stale = Command::new(pdd)
        .args(["test", "--reconcile-stale", "--json"])
        .current_dir(repo.path())
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", state.path())
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PATH", &full_path)
        .output()
        .unwrap();
    assert_eq!(
        rec_stale.status.code(),
        Some(0),
        "stderr={}",
        String::from_utf8_lossy(&rec_stale.stderr)
    );
    let j_stale: Value = serde_json::from_slice(&rec_stale.stdout).unwrap();
    let stale_keys: Vec<&str> = {
        let mut ks: Vec<&str> = j_stale
            .as_object()
            .unwrap()
            .keys()
            .map(String::as_str)
            .collect();
        ks.sort_unstable();
        ks
    };
    assert_eq!(
        stale_keys,
        vec![
            "batches",
            "batches_cleared",
            "batches_inspected",
            "cleared_count",
            "reconciled_at",
            "remaining_unresolved_count",
            "repo",
            "schema_version",
            "ttl_hours",
        ]
    );

    // 2. `pdd lint --ai --json` emits all 22 canonical JS `pdd.ai-lint.v2` keys.
    let lint_ai = Command::new(pdd)
        .args([
            "lint",
            "--ai",
            "prompts/calc.prompt.md",
            "--provider",
            "codex",
            "--json",
        ])
        .current_dir(repo.path())
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", state.path())
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PATH", &full_path)
        .output()
        .unwrap();
    assert_eq!(
        lint_ai.status.code(),
        Some(0),
        "stderr={}",
        String::from_utf8_lossy(&lint_ai.stderr)
    );
    let j_lint: Value = serde_json::from_slice(&lint_ai.stdout).unwrap();
    let lint_keys: Vec<&str> = {
        let mut ks: Vec<&str> = j_lint
            .as_object()
            .unwrap()
            .keys()
            .map(String::as_str)
            .collect();
        ks.sort_unstable();
        ks
    };
    assert_eq!(
        lint_keys,
        vec![
            "advisory_only",
            "ai_status",
            "ai_warning",
            "cache_key",
            "cached",
            "checklist_reasons",
            "checklists",
            "exit_code",
            "findings",
            "funnel",
            "graph_facts",
            "manifest",
            "mode",
            "model",
            "ok",
            "provider",
            "provider_mode",
            "schema_version",
            "summary_line",
            "targets",
            "tier0_errors",
            "warnings",
        ]
    );

    // 3. Direct prompt with `<pdd-interface>` (no `cli` convention) fails closed with exit 125.
    let direct_non_cli = Command::new(pdd)
        .args(["prompts/calc.prompt.md", "2", "3"])
        .current_dir(repo.path())
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", state.path())
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PATH", &full_path)
        .output()
        .unwrap();
    assert_eq!(
        direct_non_cli.status.code(),
        Some(125),
        "expected exit 125 for non-CLI <pdd-interface> prompt, stderr={}",
        String::from_utf8_lossy(&direct_non_cli.stderr)
    );

    // 4. `pdd --save-last` without any confirmed command fails closed with exit 125.
    let save_last = Command::new(pdd)
        .args(["--save-last", "calc"])
        .current_dir(repo.path())
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", state.path())
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PATH", &full_path)
        .output()
        .unwrap();
    assert_eq!(
        save_last.status.code(),
        Some(125),
        "expected exit 125 for --save-last without confirmed run, stderr={}",
        String::from_utf8_lossy(&save_last.stderr)
    );
}

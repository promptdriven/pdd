use super::mock_lint;
use pdd_cli::parse_argv;
#[cfg(unix)]
use serde_json::{json, Value};
#[cfg(unix)]
use std::collections::BTreeMap;
#[cfg(unix)]
use std::fs;
#[cfg(unix)]
use std::io::{BufRead, BufReader, Read, Write};
#[cfg(unix)]
use std::net::TcpListener;
#[cfg(unix)]
use std::path::{Path, PathBuf};
#[cfg(unix)]
use std::process::Command;
#[cfg(unix)]
use std::thread;
#[cfg(unix)]
use std::time::Duration;
#[cfg(unix)]
use tempfile::tempdir;

#[cfg(unix)]
fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

#[cfg(unix)]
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

#[cfg(unix)]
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

#[cfg(unix)]
fn write_demo_repo(root: &Path) {
    fs::create_dir_all(root.join("prompts")).unwrap();
    fs::create_dir_all(root.join("user_stories")).unwrap();
    fs::create_dir_all(root.join("tests/fixtures")).unwrap();

    fs::write(
        root.join("prompts/calc.prompt.md"),
        "# Calculator\n\nAdds two integers cleanly.\n",
    )
    .unwrap();
    fs::write(
        root.join("user_stories/calc.md"),
        "# Calc\n\nAs a developer, I want to add two integers so I get their sum.\n\n## Acceptance criteria\n\n1. Adding 2 and 3 returns 5.\n",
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
    fs::write(
        root.join("tests/fixtures/sample.json"),
        r#"{"fixture":true}"#,
    )
    .unwrap();
}

#[cfg(unix)]
fn private_interpreter_test_path(state: &Path) -> String {
    use std::os::unix::fs::PermissionsExt;
    let gh = state.join("gh");
    fs::write(
        &gh,
        "#!/bin/sh\nif [ \"$1\" = auth ] && [ \"$2\" = token ]; then printf 'fixture-interpreter-token\\n'; exit 0; fi\nif [ \"$1\" = api ]; then printf 'alice 123\\n'; exit 0; fi\nprintf 'alice 123\\n'\n",
    )
    .unwrap();
    fs::set_permissions(&gh, fs::Permissions::from_mode(0o700)).unwrap();
    format!(
        "{}:{}",
        state.display(),
        std::env::var("PATH").unwrap_or_default()
    )
}

#[cfg(unix)]
fn extract_request_json(body: &[u8]) -> Value {
    if let Ok(parsed) = serde_json::from_slice::<Value>(body) {
        return parsed;
    }
    let text = String::from_utf8_lossy(body);
    if let Some(idx) = text.find("name=\"request\"") {
        let after = &text[idx..];
        if let Some(start) = after.find("\r\n\r\n") {
            let rest = &after[start + 4..];
            let end = rest.find("\r\n--").unwrap_or(rest.len());
            if let Ok(parsed) = serde_json::from_str(rest[..end].trim()) {
                return parsed;
            }
        }
    }
    Value::Null
}

#[cfg(unix)]
#[test]
fn interpreter_selection_reaches_check_remote_lint_and_direct_dispatch() {
    let project = tempdir().unwrap();
    init_git_repo(project.path());
    write_demo_repo(project.path());
    commit_all(project.path());
    let pkg_root = workspace_root();
    let cases = [
        (
            &["test", "--account", " work-codex "][..],
            "/v1/check",
            409,
            "reauth_required",
            "pdd accounts add --provider codex --label work-codex --replace",
        ),
        (
            &["lint", "--remote"],
            "/v1/lint",
            429,
            "usage_limit_reached",
            "Try again after 2030-01-02T03:04:05Z",
        ),
        (
            &["--account", "work-codex", "calc", "--no-open"],
            "/v1/try",
            403,
            "interpreter_disabled",
            "is disabled",
        ),
        (
            &[".", "--no-open"],
            "/v1/try",
            404,
            "not_found",
            "is inaccessible",
        ),
        (
            &[
                "--account",
                "work-codex",
                "prompts/calc.prompt.md",
                "--no-open",
            ],
            "/v1/lint",
            403,
            "access_denied",
            "is inaccessible",
        ),
    ];
    for (args, job, status, code, expected) in cases {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let origin = format!("http://{}", listener.local_addr().unwrap());
        let (sender, receiver) = std::sync::mpsc::channel();
        thread::spawn(move || {
            for stream in listener.incoming() {
                let Ok(mut stream) = stream else { break };
                stream
                    .set_read_timeout(Some(Duration::from_secs(10)))
                    .unwrap();
                let mut reader = BufReader::new(&stream);
                let mut first_line = String::new();
                if reader.read_line(&mut first_line).unwrap_or(0) == 0 {
                    continue;
                }
                let Some(path) = first_line.split_whitespace().nth(1) else {
                    continue;
                };
                let mut headers = BTreeMap::new();
                loop {
                    let mut line = String::new();
                    if reader.read_line(&mut line).unwrap_or(0) == 0 || line.trim().is_empty() {
                        break;
                    }
                    if let Some((name, value)) = line.split_once(':') {
                        headers.insert(name.to_ascii_lowercase(), value.trim().to_string());
                    }
                }
                let mut body = vec![
                    0;
                    headers
                        .get("content-length")
                        .and_then(|len| len.parse().ok())
                        .unwrap_or_default()
                ];
                if !body.is_empty() && reader.read_exact(&mut body).is_err() {
                    continue;
                }
                let req_json = extract_request_json(&body);
                let rid = req_json
                    .get("requestId")
                    .and_then(Value::as_str)
                    .unwrap_or("aaaaaaaa-aaaa-4aaa-8aaa-aaaaaaaaaaaa")
                    .to_string();
                let (response_status, reply) = match path {
                    "/v1/capacity" => (200, json!({"ok": true, "features": ["lazy-interfaces"]})),
                    path if path == job => (
                        status,
                        json!({"error": {
                            "code": code, "message": "credential-from-server-message",
                            "cooling_until": "2030-01-02T03:04:05Z"
                        }}),
                    ),
                    "/v1/lint" => (200, mock_lint::passing_lint_job_from_body(&rid, &body)),
                    _ => (404, json!({"code": "unexpected_request"})),
                };
                let text = reply.to_string();
                let _ = write!(
                    stream,
                    "HTTP/1.1 {response_status} X\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{text}",
                    text.len()
                );
                if path == job {
                    let _ = sender.send((headers.remove("x-pdd-interpreter-account"), req_json));
                    break;
                }
            }
        });
        let state = tempdir().unwrap();
        let env_label = if args.contains(&"--account") {
            "wrong-default"
        } else {
            "work-codex"
        };
        let output = Command::new(env!("CARGO_BIN_EXE_pdd"))
            .args(args)
            .current_dir(project.path())
            .env("HOME", state.path())
            .env("PATH", private_interpreter_test_path(state.path()))
            .env("PDD_STATE_DIR", state.path())
            .env("PDD_PACKAGE_ROOT", &pkg_root)
            .env("PDD_RUNTIME_URL", origin)
            .env("PDD_INTERPRETER_ACCOUNT", env_label)
            .env_remove("GH_TOKEN")
            .env_remove("PDD_RUNTIME_TOKEN")
            .env_remove("GH_FORCE_TTY")
            .env("PDD_NO_UPDATE_CHECK", "1")
            .output()
            .unwrap();
        assert!(!output.status.success(), "{args:?}");
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        let text = format!("{stdout}\n{stderr}");
        assert!(text.contains(expected), "{args:?}: {text}");
        assert!(!text.contains("credential-from-server-message"));
        let (account, request_json) = receiver.recv_timeout(Duration::from_secs(5)).unwrap();
        assert_eq!(account.as_deref(), Some("work-codex"), "{args:?}");
        assert_eq!(
            request_json["interpreter_account"], "work-codex",
            "{args:?}"
        );
    }
}

#[cfg(unix)]
#[test]
fn invalid_private_interpreter_selection_stops_before_http() {
    let root = tempdir().unwrap();
    init_git_repo(root.path());
    write_demo_repo(root.path());
    commit_all(root.path());
    let pkg_root = workspace_root();
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    listener.set_nonblocking(true).unwrap();
    let origin = format!("http://{}", listener.local_addr().unwrap());
    let cases = [
        (
            &["lint", "--account", "work-codex"][..],
            "work-codex",
            Some("pdd lint --remote"),
        ),
        (&["test", "--account", " "], "work-codex", None),
        (
            &["lint", "--remote", "--account", "bob\r\ncarol"],
            "work-codex",
            Some("nonblank account label"),
        ),
        (
            &["--account", "", "prompts/calc.prompt.md"],
            "work-codex",
            None,
        ),
        (&["test"], " ", Some("nonblank account label")),
    ];
    for (args, label, expected) in cases {
        let output = Command::new(env!("CARGO_BIN_EXE_pdd"))
            .args(args)
            .current_dir(root.path())
            .env("HOME", root.path())
            .env("PATH", private_interpreter_test_path(root.path()))
            .env("PDD_STATE_DIR", root.path().join("state"))
            .env("PDD_PACKAGE_ROOT", &pkg_root)
            .env("PDD_RUNTIME_URL", &origin)
            .env("PDD_INTERPRETER_ACCOUNT", label)
            .env_remove("GH_TOKEN")
            .env_remove("PDD_RUNTIME_TOKEN")
            .env("PDD_NO_UPDATE_CHECK", "1")
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(2), "{args:?}: {stderr}");
        assert!(!stderr.is_empty(), "{args:?}");
        if let Some(expected) = expected {
            assert!(stderr.contains(expected), "{args:?}: {stderr}");
        }
    }
    assert_eq!(
        listener.accept().unwrap_err().kind(),
        std::io::ErrorKind::WouldBlock
    );
}

#[test]
fn private_account_prefix_preserves_standalone_prompt_arguments() {
    let argv = [
        "--account",
        "work-codex",
        "prompts/demo.prompt.md",
        "--",
        "--account",
        "program-value",
    ]
    .map(str::to_string);
    let plan = parse_argv(&argv, |_| None).unwrap();
    assert_eq!(
        plan.options
            .get("--account")
            .and_then(|value| value.as_str()),
        Some("work-codex")
    );
    assert_eq!(
        plan.operands,
        ["prompts/demo.prompt.md", "--account", "program-value"]
    );
}

#[cfg(unix)]
#[test]
fn private_account_bypasses_story_pass_cache_and_offline_commands_ignore_env() {
    let project = tempdir().unwrap();
    init_git_repo(project.path());
    write_demo_repo(project.path());
    commit_all(project.path());
    let pkg_root = workspace_root();
    let state = tempdir().unwrap();

    // Offline commands ignore even a blank PDD_INTERPRETER_ACCOUNT fallback.
    let offline = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(["test", "--files"])
        .current_dir(project.path())
        .env("HOME", state.path())
        .env("PATH", private_interpreter_test_path(state.path()))
        .env("PDD_STATE_DIR", state.path())
        .env("PDD_PACKAGE_ROOT", &pkg_root)
        .env("PDD_INTERPRETER_ACCOUNT", " ")
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .unwrap();
    assert_eq!(
        offline.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&offline.stderr)
    );

    type RecordedCheck = (Option<String>, Value);
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let origin = format!("http://{}", listener.local_addr().unwrap());
    let seen_checks: std::sync::Arc<std::sync::Mutex<Vec<RecordedCheck>>> =
        std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    let seen_bg = std::sync::Arc::clone(&seen_checks);
    thread::spawn(move || {
        for stream in listener.incoming() {
            let Ok(mut stream) = stream else { break };
            let _ = stream.set_read_timeout(Some(Duration::from_secs(10)));
            let mut reader = BufReader::new(&stream);
            let mut first_line = String::new();
            if reader.read_line(&mut first_line).unwrap_or(0) == 0 {
                continue;
            }
            let Some(path) = first_line.split_whitespace().nth(1) else {
                continue;
            };
            let mut headers = BTreeMap::new();
            loop {
                let mut line = String::new();
                if reader.read_line(&mut line).unwrap_or(0) == 0 || line.trim().is_empty() {
                    break;
                }
                if let Some((name, value)) = line.split_once(':') {
                    headers.insert(name.to_ascii_lowercase(), value.trim().to_string());
                }
            }
            let mut body = vec![
                0;
                headers
                    .get("content-length")
                    .and_then(|len| len.parse().ok())
                    .unwrap_or_default()
            ];
            if !body.is_empty() && reader.read_exact(&mut body).is_err() {
                continue;
            }
            let req_json = extract_request_json(&body);
            let rid = req_json
                .get("requestId")
                .and_then(Value::as_str)
                .unwrap_or("aaaaaaaa-aaaa-4aaa-8aaa-aaaaaaaaaaaa")
                .to_string();
            let (response_status, reply) = match path {
                "/v1/capacity" => (
                    200,
                    json!({
                        "ok": true,
                        "engine_sha": mock_lint::MOCK_ENGINE_SHA,
                        "features": ["lazy-interfaces"]
                    }),
                ),
                "/v1/lint" => (200, mock_lint::passing_lint_job_from_body(&rid, &body)),
                "/v1/check" => {
                    seen_bg.lock().unwrap().push((
                        headers.remove("x-pdd-interpreter-account"),
                        req_json.clone(),
                    ));
                    (
                        200,
                        json!({
                            "id": rid,
                            "requestId": rid,
                            "command": "check",
                            "state": "passed",
                            "engine_sha": mock_lint::MOCK_ENGINE_SHA,
                            "result": {
                                "passed": true,
                                "checks": [{ "criterion_id": "AC1", "passed": true }],
                                "failed_checks": [],
                                "report": { "evaluation": { "requested_model": "gpt-5.4" } }
                            },
                            "usage": {
                                "calls": 1,
                                "accounting_complete": true,
                                "requested_model": "gpt-5.4"
                            }
                        }),
                    )
                }
                _ => (404, json!({"code": "unexpected_request"})),
            };
            let text = reply.to_string();
            let _ = write!(
                stream,
                "HTTP/1.1 {response_status} X\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{text}",
                text.len()
            );
        }
    });

    let run_test = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_pdd"))
            .args(args)
            .current_dir(project.path())
            .env("HOME", state.path())
            .env("PATH", private_interpreter_test_path(state.path()))
            .env("PDD_STATE_DIR", state.path())
            .env("PDD_PACKAGE_ROOT", &pkg_root)
            .env("PDD_RUNTIME_URL", &origin)
            .env_remove("GH_TOKEN")
            .env_remove("PDD_RUNTIME_TOKEN")
            .env_remove("CI")
            .env_remove("PDD_INTERPRETER_ACCOUNT")
            .env_remove("GH_FORCE_TTY")
            .env("PDD_NO_UPDATE_CHECK", "1")
            .output()
            .unwrap()
    };

    // First normal run populates the local pass cache.
    let first = run_test(&["test"]);
    assert_eq!(
        first.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&first.stderr)
    );
    assert_eq!(seen_checks.lock().unwrap().len(), 1);
    assert_eq!(seen_checks.lock().unwrap()[0].0, None);
    assert!(seen_checks.lock().unwrap()[0]
        .1
        .get("interpreter_account")
        .is_none());

    // Second normal run reuses the local pass cache (0 additional /v1/check calls).
    let cached = run_test(&["test"]);
    assert_eq!(
        cached.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&cached.stderr)
    );
    assert_eq!(seen_checks.lock().unwrap().len(), 1);

    // Selecting a private account bypasses local pass cache reuse and forwards both header and JSON field.
    let private_run = run_test(&["test", "--account", "work-codex"]);
    assert_eq!(
        private_run.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&private_run.stderr)
    );
    let checks = seen_checks.lock().unwrap();
    assert_eq!(checks.len(), 2);
    assert_eq!(checks[1].0.as_deref(), Some("work-codex"));
    assert_eq!(checks[1].1["interpreter_account"], "work-codex");
}

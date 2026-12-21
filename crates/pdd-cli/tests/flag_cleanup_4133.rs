//! Flags that `pdd` refuses or parses differently (#4133): unsupported runtime-client forms
//! fail closed with exit 2 before any network call, retired direct-run / `pdd lint` flags are
//! unknown options before or after a prompt file, `--serve [PORT]` accepts `0` while refusing
//! leading zeros, and ordinary program arguments after a prompt file still pass through.

#[path = "parity/mock_lint.rs"]
mod mock_lint;

use pdd_cli::parse_argv;
use std::io::ErrorKind;
use std::net::TcpListener;
use std::path::Path;
use std::process::{Command, Output};
use tempfile::tempdir;

fn args(words: &[&str]) -> Vec<String> {
    words.iter().map(|w| w.to_string()).collect()
}

fn run_pdd(cwd: &Path, home: &Path, origin: &str, words: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(words)
        .current_dir(cwd)
        .env("HOME", home)
        .env("PDD_STATE_DIR", home.join("state"))
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PDD_RUNTIME_URL", origin)
        .output()
        .unwrap()
}

#[test]
fn unsupported_and_retired_flags_exit_2_without_network() {
    let repo = tempdir().unwrap();
    let home = tempdir().unwrap();
    let status = Command::new("git")
        .args(["init", "-q"])
        .current_dir(repo.path())
        .status()
        .unwrap();
    assert!(status.success());
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    listener.set_nonblocking(true).unwrap();
    let origin = format!("http://{}", listener.local_addr().unwrap());

    let cases: &[(&[&str], &str)] = &[
        (
            &["test", "--retry-unresolved", "20261125-100000-ab12"],
            "pdd test --reconcile <BATCH>",
        ),
        (&["test", "--retry-unresolved"], "pdd test --retry <BATCH>"),
        (&["test", "--lf", "--fresh"], "pdd test --cache-clear"),
        (
            &["test", "--lf", "--cache-clear"],
            "cannot be combined with --fresh or --cache-clear",
        ),
        (
            &["test", "calc", "--fresh", "--lf", "--json"],
            "--cache-clear",
        ),
        (&["--agent", "codex", "."], "unknown option \"--agent\""),
        (&[".", "--verbose"], "unknown option \"--verbose\""),
        (
            &[".", "--app-map", "map.json"],
            "unknown option \"--app-map\"",
        ),
        (&["lint", "--verbose"], "unknown option \"--verbose\""),
        (
            &["prompts/app.prompt.md", "--agent", "codex"],
            "unknown option \"--agent\"",
        ),
        (
            &["prompts/app.prompt.md", "--page", "--app-map", "map.json"],
            "unknown option \"--app-map\"",
        ),
        (
            &["prompts/app.prompt.md", "--serve", "070"],
            "Invalid value \"070\" for --serve",
        ),
        (
            &["run", "prompts/app.prompt.md"],
            "Unknown command \"run\". Run pdd --help to see the commands.",
        ),
    ];
    for (words, expected) in cases {
        let out = run_pdd(repo.path(), home.path(), &origin, words);
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(2), "{words:?}: {err}");
        assert!(err.contains(expected), "{words:?}: {err}");
        assert!(out.stdout.is_empty(), "{words:?}");
    }
    match listener.accept() {
        Err(e) if e.kind() == ErrorKind::WouldBlock => {}
        other => panic!("refused flags must not reach the runtime: {other:?}"),
    }
}

#[test]
fn serve_accepts_zero_and_bare_flag_and_refuses_leading_zeros() {
    let zero = parse_argv(&args(&[".", "--serve", "0"]), |_| None).unwrap();
    assert_eq!(zero.local, "runtime-try");
    assert_eq!(zero.options["--serve"].as_str(), Some("0"));

    let top = parse_argv(&args(&[".", "--serve", "65535"]), |_| None).unwrap();
    assert_eq!(top.options["--serve"].as_str(), Some("65535"));

    let bare = parse_argv(&args(&[".", "--serve"]), |_| None).unwrap();
    assert!(bare.options["--serve"].is_flag());

    for port in ["070", "00", "65536"] {
        let err = parse_argv(&args(&[".", "--serve", port]), |_| None)
            .expect_err(&format!("--serve {port} must be refused"));
        assert_eq!(err.exit_code, 2, "--serve {port}");
    }
}

#[test]
fn trailing_retired_options_and_bad_ports_say_no_like_the_prefix_forms() {
    for argv in [
        &["prompts/app.prompt.md", "--agent", "codex"][..],
        &["prompts/app.prompt.md", "--app-map", "map.json"],
        &["prompts/app.prompt.md", "--page", "--agent", "codex"],
        &["prompts/app.prompt.md", "--serve", "070"],
        &["prompts/app.prompt.md", "--serve", "65536"],
        &["prompts/app.prompt.md", "--no-open", "--serve", "00"],
        &["--agent", "codex", "prompts/app.prompt.md"],
        &["--serve", "070", "prompts/app.prompt.md"],
    ] {
        let err =
            parse_argv(&args(argv), |_| None).expect_err(&format!("{argv:?} must be refused"));
        assert_eq!(err.exit_code, 2, "{argv:?}");
    }
}

#[test]
fn ordinary_program_arguments_after_a_prompt_file_still_pass_through() {
    let cases: &[(&[&str], &[&str])] = &[
        (
            &["prompts/calc.prompt.md", "add", "1", "2"],
            &["prompts/calc.prompt.md", "add", "1", "2"],
        ),
        (
            &["prompts/calc.prompt.md", "--verbose"],
            &["prompts/calc.prompt.md", "--verbose"],
        ),
        (
            &["prompts/calc.prompt.md", "add", "--agent", "codex"],
            &["prompts/calc.prompt.md", "add", "--agent", "codex"],
        ),
        (
            &["prompts/calc.prompt.md", "--agent", "codex", "add"],
            &["prompts/calc.prompt.md", "--agent", "codex", "add"],
        ),
        (
            &["prompts/calc.prompt.md", "--", "--agent", "codex"],
            &["prompts/calc.prompt.md", "--agent", "codex"],
        ),
        (
            &["prompts/calc.prompt.md", "--serve", "070", "add"],
            &["prompts/calc.prompt.md", "--serve", "070", "add"],
        ),
        (
            &["prompts/calc.prompt.md", "--tab", "4"],
            &["prompts/calc.prompt.md", "--tab", "4"],
        ),
    ];
    for (argv, operands) in cases {
        let plan =
            parse_argv(&args(argv), |_| None).unwrap_or_else(|e| panic!("{argv:?}: {}", e.message));
        assert_eq!(plan.local, "runtime-try", "{argv:?}");
        assert_eq!(plan.operands, *operands, "{argv:?}");
        assert!(plan.options.is_empty(), "{argv:?}: {:?}", plan.options);
    }

    let session = parse_argv(
        &args(&["prompts/app.prompt.md", "--serve", "0", "--no-open"]),
        |_| None,
    )
    .unwrap();
    assert_eq!(session.operands, ["prompts/app.prompt.md"]);
    assert_eq!(session.options["--serve"].as_str(), Some("0"));
    assert!(session.options["--no-open"].is_flag());
}

/// Regression tests for #3278: diagnostic (non-certifying, non-caching) `--step` selector.
mod diagnostic_step_3278 {
    use super::mock_lint;
    use pdd_cli::completion::render_completion;
    use pdd_cli::dispatch::build_test_check_options;
    use pdd_cli::{parse_argv, OptionValue};
    use serde_json::{json, Value};
    use std::fs;
    use std::io::{ErrorKind, Read, Write};
    use std::net::{TcpListener, TcpStream};
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::sync::{Arc, Mutex};
    use std::thread;
    use std::time::Duration;
    use tempfile::{tempdir, TempDir};

    #[cfg(unix)]
    use std::os::unix::fs::PermissionsExt;

    struct Sandbox {
        _dir: TempDir,
        home: PathBuf,
        state: PathBuf,
        bin: PathBuf,
    }

    fn sandbox() -> Sandbox {
        let dir = tempdir().unwrap();
        let home = dir.path().join("home");
        let bin = dir.path().join("bin");
        fs::create_dir_all(&home).unwrap();
        fs::create_dir_all(&bin).unwrap();
        #[cfg(unix)]
        {
            let gh = bin.join("gh");
            fs::write(
            &gh,
            "#!/bin/sh\nif [ \"$1\" = auth ] && [ \"$2\" = token ]; then echo ghp_fake_token_123456; exit 0; fi\nif [ \"$1\" = api ]; then echo '{\"login\":\"octo\",\"id\":4242}'; exit 0; fi\nexit 0\n",
        )
        .unwrap();
            fs::set_permissions(&gh, fs::Permissions::from_mode(0o755)).unwrap();
        }
        Sandbox {
            home,
            state: dir.path().join("state"),
            bin,
            _dir: dir,
        }
    }

    fn git(dir: &Path, args: &[&str]) {
        let st = Command::new("git")
            .args(args)
            .current_dir(dir)
            .status()
            .unwrap();
        assert!(st.success(), "git {args:?}");
    }

    fn init_git(dir: &Path) {
        git(dir, &["init", "-q"]);
        git(dir, &["config", "user.email", "test@example.com"]);
        git(dir, &["config", "user.name", "Test User"]);
    }

    fn commit_all(dir: &Path) {
        git(dir, &["add", "-A"]);
        git(dir, &["commit", "-q", "-m", "fixture"]);
    }

    fn write_file(root: &Path, rel: &str, content: &str) {
        let abs = root.join(rel);
        fs::create_dir_all(abs.parent().unwrap()).unwrap();
        fs::write(abs, content).unwrap();
    }

    fn write_multistep_project(root: &Path) {
        init_git(root);
        write_file(
            root,
            "prompts/orders.prompt.md",
            concat!(
                "# Orders\n\n",
                "Handles order placement and cancellation.\n\n",
                "## Rules\n\n",
                "### `place`\n\n",
                "Return `{ \"status\": \"placed\" }` for any item.\n\n",
                "### `cancel`\n\n",
                "Return `{ \"status\": \"cancelled\" }` for any order.\n",
            ),
        );
        write_file(
        root,
        "user_stories/orders.md",
        concat!(
            "# Order lifecycle\n\n",
            "As a cashier, I want to place and cancel orders, so that the queue stays accurate.\n\n",
            "## Acceptance criteria\n\n",
            "1. **place-order** Placing an order returns status \"placed\".\n",
            "2. **cancel-order** Cancelling an order returns status \"cancelled\".\n",
        ),
    );
        write_file(
            root,
            "tests/orders.json",
            &serde_json::to_string_pretty(&json!({
                "entry_path": "prompts/orders.prompt.md",
                "steps": [
                    {
                        "id": "s1",
                        "op": "place",
                        "input": { "item": "latte" },
                        "checks": {
                            "place-order": [["result", "/status", "=", "placed"]]
                        }
                    },
                    {
                        "id": "s2",
                        "op": "cancel",
                        "input": { "order_id": "ord-1" },
                        "checks": {
                            "cancel-order": [["result", "/status", "=", "cancelled"]]
                        }
                    }
                ]
            }))
            .unwrap(),
        );
        commit_all(root);
    }

    fn run_pdd(
        cwd: &Path,
        sb: &Sandbox,
        origin: &str,
        client_path: Option<&Path>,
        args: &[&str],
    ) -> (i32, String, String) {
        let path = format!(
            "{}:{}",
            sb.bin.display(),
            std::env::var("PATH").unwrap_or_default()
        );
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_pdd"));
        cmd.args(args)
            .current_dir(cwd)
            .env("HOME", &sb.home)
            .env("XDG_CONFIG_HOME", sb.home.join("config"))
            .env("PDD_STATE_DIR", &sb.state)
            .env("PDD_RUNTIME_URL", origin)
            .envs(mock_lint::HOSTED_TEST_ENV)
            .env("PATH", path)
            .env_remove("GH_TOKEN")
            .env_remove("GITHUB_TOKEN");
        if let Some(cp) = client_path {
            cmd.env("PDD_RUNTIME_CLIENT_PATH", cp);
        }
        let out = cmd.output().unwrap();
        (
            out.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    }

    #[derive(Clone, Debug)]
    struct Seen {
        method: String,
        path: String,
        json: Value,
        tar_files: Vec<(String, Vec<u8>)>,
    }

    fn read_request(stream: &mut TcpStream) -> Option<(String, String, Vec<u8>)> {
        let _ = stream.set_read_timeout(Some(Duration::from_secs(10)));
        let mut buf = Vec::new();
        let mut tmp = [0u8; 8192];
        let header_end = loop {
            let n = stream.read(&mut tmp).ok()?;
            if n == 0 {
                return None;
            }
            buf.extend_from_slice(&tmp[..n]);
            if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
                break pos + 4;
            }
        };
        let head = String::from_utf8_lossy(&buf[..header_end]).to_string();
        let mut lines = head.split("\r\n");
        let first: Vec<String> = lines.next()?.split_whitespace().map(String::from).collect();
        let len = lines
            .filter_map(|l| l.split_once(':'))
            .find(|(k, _)| k.trim().eq_ignore_ascii_case("content-length"))
            .and_then(|(_, v)| v.trim().parse::<usize>().ok())
            .unwrap_or(0);
        let mut body = buf[header_end..].to_vec();
        while body.len() < len {
            let n = stream.read(&mut tmp).ok()?;
            if n == 0 {
                break;
            }
            body.extend_from_slice(&tmp[..n]);
        }
        body.truncate(len);
        Some((first.first()?.clone(), first.get(1)?.clone(), body))
    }

    fn request_json(body: &[u8]) -> Value {
        if let Ok(v) = serde_json::from_slice::<Value>(body) {
            return v;
        }
        let text = String::from_utf8_lossy(body);
        let Some(idx) = text.find("name=\"request\"") else {
            return Value::Null;
        };
        let after = &text[idx..];
        let Some(start) = after.find("\r\n\r\n") else {
            return Value::Null;
        };
        let rest = &after[start + 4..];
        let end = rest.find("\r\n--").unwrap_or(rest.len());
        serde_json::from_str(rest[..end].trim()).unwrap_or(Value::Null)
    }

    fn fake_runtime<F>(check: F) -> (String, Arc<Mutex<Vec<Seen>>>)
    where
        F: Fn(&Value, &[(String, Vec<u8>)]) -> (String, Value) + Send + Sync + 'static,
    {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let origin = format!("http://{}", listener.local_addr().unwrap());
        let seen = Arc::new(Mutex::new(Vec::new()));
        let seen_bg = Arc::clone(&seen);
        let check = Arc::new(check);
        thread::spawn(move || {
            for stream in listener.incoming() {
                let Ok(mut stream) = stream else { break };
                let seen = Arc::clone(&seen_bg);
                let check = Arc::clone(&check);
                thread::spawn(move || {
                    let Some((method, path, body)) = read_request(&mut stream) else {
                        return;
                    };
                    let doc = request_json(&body);
                    let tar_files = mock_lint::extract_multipart_source_tar(&body)
                        .map(|tar| mock_lint::untar_files(&tar))
                        .unwrap_or_default();
                    seen.lock().unwrap().push(Seen {
                        method: method.clone(),
                        path: path.clone(),
                        json: doc.clone(),
                        tar_files: tar_files.clone(),
                    });
                    let rid = doc
                        .get("requestId")
                        .and_then(Value::as_str)
                        .unwrap_or("aaaaaaaa-aaaa-4aaa-8aaa-aaaaaaaaaaaa")
                        .to_string();
                    let (status, reply) = match (method.as_str(), path.as_str()) {
                        ("GET", "/v1/capacity") => ("200 OK", json!({"ok": true, "features": []})),
                        ("POST", "/v1/lint") => {
                            ("200 OK", mock_lint::passing_lint_job(&rid, &tar_files))
                        }
                        ("POST", "/v1/check") => {
                            let (state, checks) = check(&doc, &tar_files);
                            let failed: Vec<Value> = checks
                                .as_array()
                                .map(|a| {
                                    a.iter()
                                        .filter(|c| c["passed"] == json!(false))
                                        .cloned()
                                        .collect()
                                })
                                .unwrap_or_default();
                            let step_id = checks
                                .as_array()
                                .and_then(|a| a.first())
                                .and_then(|c| c["step_id"].as_str())
                                .unwrap_or("s1");
                            (
                                "200 OK",
                                json!({
                                    "id": rid,
                                    "requestId": rid,
                                    "command": "check",
                                    "state": state,
                                    "result": {
                                        "passed": state == "passed",
                                        "checks": checks,
                                        "failed_checks": failed,
                                        "report": {
                                            "samples": [{
                                                "sample": 1,
                                                "steps": [{
                                                    "step_id": step_id,
                                                    "verdict": state,
                                                    "checks": checks
                                                }]
                                            }]
                                        }
                                    },
                                    "usage": {"calls": 1, "accounting_complete": true}
                                }),
                            )
                        }
                        _ => ("404 Not Found", json!({})),
                    };
                    let body = reply.to_string();
                    let head = format!(
                    "HTTP/1.1 {status}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                    body.len()
                );
                    let _ = stream.write_all(head.as_bytes());
                    let _ = stream.write_all(body.as_bytes());
                });
            }
        });
        (origin, seen)
    }

    #[test]
    fn diagnostic_step_story_vectors_and_help_contract() {
        // 1. Parser Story vectors
        let single = parse_argv(
            &[
                "test",
                "--step",
                "s1",
                "tests/orders.json",
                "--max-calls",
                "5",
            ]
            .map(String::from),
            |_| None,
        )
        .unwrap();
        assert_eq!(single.command_id, "check");
        assert_eq!(single.local, "runtime-check");
        assert_eq!(single.operands, vec!["tests/orders.json"]);
        assert_eq!(
            single.options.get("--step"),
            Some(&OptionValue::List(vec!["s1".to_string()]))
        );
        assert_eq!(
            single
                .options
                .get("--max-calls")
                .and_then(OptionValue::as_str),
            Some("5")
        );
        let opts = build_test_check_options(&single);
        assert_eq!(opts.steps, vec!["s1".to_string()]);
        assert_eq!(opts.max_calls, Some(5));

        let repeated = parse_argv(
            &["test", "orders", "--step", "s1", "--step", "s2", "--json"].map(String::from),
            |_| None,
        )
        .unwrap();
        assert_eq!(
            repeated.options.get("--step"),
            Some(&OptionValue::List(vec!["s1".to_string(), "s2".to_string()]))
        );
        assert_eq!(
            build_test_check_options(&repeated).steps,
            vec!["s1".to_string(), "s2".to_string()]
        );

        let blank = parse_argv(&["test", "orders", "--step", ""].map(String::from), |_| {
            None
        })
        .expect_err("blank --step must be rejected");
        assert_eq!(blank.exit_code, 2);

        // 2. Help & shell completion contract
        let sb = sandbox();
        let repo = tempdir().unwrap();
        let (code, help, err) = run_pdd(
            repo.path(),
            &sb,
            "http://127.0.0.1:9",
            None,
            &["test", "--help"],
        );
        assert_eq!(code, 0, "{err}");
        assert_eq!(err, "");
        assert!(help.contains("--step ID"), "{help}");
        assert!(
            help.lines().count() <= 30,
            "pdd test --help exceeded 30 lines ({}):\n{help}",
            help.lines().count()
        );
        for line in help.lines() {
            assert!(
                line.chars().count() <= 79,
                "pdd test --help line over 79 cols: {line:?}"
            );
        }

        let (code, full, err) = run_pdd(
            repo.path(),
            &sb,
            "http://127.0.0.1:9",
            None,
            &["test", "--help", "--all"],
        );
        assert_eq!(code, 0, "{err}");
        assert_eq!(err, "");
        assert!(full.contains("--step STEP_ID"), "{full}");
        assert!(full.contains("diagnostic subset"), "{full}");

        for shell in ["bash", "zsh"] {
            let script = render_completion(shell).unwrap();
            assert!(
                script.contains("--step"),
                "{shell} completion missing --step"
            );
        }

        // 3. Replay Story scenario JSON files directly against parse_argv and the real pdd binary.
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let parser_doc: Value = serde_json::from_str(
            &fs::read_to_string(repo_root.join("test/runtime/diagnostic-step-selection.json"))
                .unwrap(),
        )
        .unwrap();
        for step in parser_doc["steps"].as_array().unwrap() {
            let id = step["id"].as_str().unwrap();
            let argv: Vec<String> = step["input"]["argv"]
                .as_array()
                .unwrap()
                .iter()
                .map(|v| v.as_str().unwrap().to_string())
                .collect();
            if let Some(expected_err) = step.get("expected_error").and_then(Value::as_str) {
                assert_eq!(expected_err, "command_input_error", "{id}");
                let err = parse_argv(&argv, |_| None).expect_err(&format!("{id} should fail"));
                assert_eq!(err.exit_code, 2, "{id}");
            } else {
                let plan =
                    parse_argv(&argv, |_| None).unwrap_or_else(|e| panic!("{id}: {}", e.message));
                let mut opts_json = serde_json::Map::new();
                for (k, v) in &plan.options {
                    let val = match v {
                        OptionValue::Flag => Value::Bool(true),
                        OptionValue::Text(s) => Value::String(s.clone()),
                        OptionValue::List(items) => json!(items),
                    };
                    opts_json.insert(k.clone(), val);
                }
                let result = json!({
                    "commandId": plan.command_id,
                    "local": plan.local,
                    "operands": plan.operands,
                    "options": opts_json,
                });
                for (_criterion, checks) in step["checks"].as_object().unwrap() {
                    for check in checks.as_array().unwrap() {
                        let pointer = check[1].as_str().unwrap();
                        let op = check[2].as_str().unwrap();
                        let want = &check[3];
                        let actual = result
                            .pointer(pointer)
                            .unwrap_or_else(|| panic!("{id} missing {pointer}"));
                        assert_eq!(op, "=", "{id}");
                        assert_eq!(actual, want, "{id} {pointer}");
                    }
                }
            }
        }

        let cli_doc: Value = serde_json::from_str(
            &fs::read_to_string(repo_root.join("test/runtime/diagnostic-step-selection.cli.json"))
                .unwrap(),
        )
        .unwrap();
        for step in cli_doc["steps"].as_array().unwrap() {
            let id = step["id"].as_str().unwrap();
            let argv: Vec<&str> = step["input"]["argv"]
                .as_array()
                .unwrap()
                .iter()
                .map(|v| v.as_str().unwrap())
                .collect();
            let (code, stdout, stderr) =
                run_pdd(repo.path(), &sb, "http://127.0.0.1:9", None, &argv);
            let result = json!({
                "exit_code": code,
                "stdout": stdout,
                "stderr": stderr,
            });
            for (_criterion, checks) in step["checks"].as_object().unwrap() {
                for check in checks.as_array().unwrap() {
                    if check[0].as_str() != Some("result") {
                        continue;
                    }
                    let pointer = check[1].as_str().unwrap();
                    let op = check[2].as_str().unwrap();
                    let want = &check[3];
                    let actual = result.pointer(pointer).unwrap();
                    match op {
                        "=" => assert_eq!(actual, want, "{id} {pointer}"),
                        "contains" => assert!(
                            actual.as_str().unwrap().contains(want.as_str().unwrap()),
                            "{id} {pointer}: {actual} does not contain {want}"
                        ),
                        other => panic!("unexpected op {other} in {id}"),
                    }
                }
            }
        }
    }

    #[test]
    fn diagnostic_step_rejects_incompatible_modes_without_network() {
        let repo = tempdir().unwrap();
        write_multistep_project(repo.path());
        let sb = sandbox();
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        listener.set_nonblocking(true).unwrap();
        let origin = format!("http://{}", listener.local_addr().unwrap());

        let cases: &[&[&str]] = &[
            &["test", "--step", "s1"],
            &["test", "orders", "other", "--step", "s1"],
            &["test", "orders", "--step", "s1", "--lf"],
            &["test", "orders", "--step", "s1", "--fresh"],
            &["test", "orders", "--step", "s1", "--cache-clear"],
            &["test", "orders", "--step", "s1", "--affected"],
            &["test", "orders", "--step", "s1", "--base", "HEAD"],
            &["test", "orders", "--step", "s1", "--journeys"],
            &["test", "orders", "--step", "s1", "--read"],
            &[
                "test",
                "orders",
                "--step",
                "s1",
                "--retry",
                "20261216-120000-ab12",
            ],
            &[
                "test",
                "orders",
                "--step",
                "s1",
                "--reconcile",
                "20261216-120000-ab12",
            ],
            &["test", "orders", "--step", "s1", "--reconcile-stale"],
            &["test", "orders", "--step", "s1", "--files"],
            &["test", "orders", "--step", "s1", "--explain-bindings"],
            &[
                "test",
                "orders",
                "--step",
                "s1",
                "--live-local",
                "--command-manifest",
                "/tmp/m.json",
            ],
            &["test", "orders", "--step", "s1", "--target", "code"],
            &["test", "orders", "--step", "s1", "--target", "both"],
            &["test", "orders", "--step", "s1", "--blind-build"],
            &["test", "orders", "--step", "s1", "--jit"],
            &[
                "test",
                "--step",
                "s1",
                "--screen",
                "http://127.0.0.1:8080",
                "--drawing",
                "views/a.ui.svg",
            ],
            &[
                "test",
                "--step",
                "s1",
                "--request",
                "11111111-1111-4111-8111-111111111111",
            ],
        ];

        for argv in cases {
            let (code, out, err) = run_pdd(repo.path(), &sb, &origin, None, argv);
            assert_eq!(code, 2, "{argv:?}: stdout={out} stderr={err}");
            assert!(out.is_empty(), "{argv:?}: stdout={out}");
            assert!(!err.trim().is_empty(), "{argv:?}: expected stderr guidance");
        }

        match listener.accept() {
            Err(e) if e.kind() == ErrorKind::WouldBlock => {}
            other => panic!("incompatible --step flags must not reach network: {other:?}"),
        }
    }

    #[cfg(unix)]
    #[test]
    fn diagnostic_step_packaged_cli_forwards_to_stubbed_runtime_client_without_records_or_cache() {
        let repo = tempdir().unwrap();
        write_multistep_project(repo.path());
        let sb = sandbox();

        // Create a minimal stubbed @promptdriven/runtime-client package.
        let stub = tempdir().unwrap();
        let client_dir = stub.path().join("client");
        let capture_file = stub.path().join("captured.json");
        fs::create_dir_all(client_dir.join("src/runtime")).unwrap();
        fs::write(
            client_dir.join("package.json"),
            r#"{"name":"@promptdriven/runtime-client","version":"2.4.1","type":"module"}"#,
        )
        .unwrap();
        fs::write(
            client_dir.join("src/index.mjs"),
            "export * from './runtime/index.mjs';\n",
        )
        .unwrap();
        fs::write(
        client_dir.join("src/runtime/index.mjs"),
        format!(
            r#"import fs from 'node:fs';
export async function runCheck(input, ports) {{
  fs.writeFileSync({capture:?}, JSON.stringify({{
    words: input.words,
    options: input.options,
    cache: input.cache
  }}));
  const steps = Array.isArray(input.options?.['--step']) ? input.options['--step'] : [];
  const row = {{
    story: 'orders',
    test: 'tests/orders.json',
    state: 'partial',
    diagnostic_subset: true,
    selected_steps: steps,
    checks: {{ passed: steps.length, total: steps.length }},
    reason: {{ code: 'diagnostic-subset', message: 'diagnostic subset, not a full Story pass' }}
  }};
  const exitCode = ports.exitCodeFor([row], input.options, {{ outcomeOverall: () => 'partial' }});
  if (input.options?.['--json']) {{
    ports.stdout.write(JSON.stringify({{
      diagnostic_subset: true,
      selected_steps: steps,
      exit_code: exitCode,
      summary_line: `Prompt tests (orders): diagnostic subset, not a full Story pass · selected steps: ${{steps.join(', ')}}`,
      rows: [row],
      warnings: []
    }}) + '\n');
  }} else {{
    ports.stdout.write(`Prompt tests (orders): diagnostic subset, not a full Story pass · selected steps: ${{steps.join(', ')}}\n`);
  }}
  return exitCode;
}}
"#,
            capture = capture_file.display().to_string()
        ),
    )
    .unwrap();

        // 1. Single --step with explicit call limits on a multi-step scenario JSON.
        let (code, out, err) = run_pdd(
            repo.path(),
            &sb,
            "http://127.0.0.1:9",
            Some(&client_dir),
            &[
                "test",
                "--step",
                "s1",
                "tests/orders.json",
                "--max-calls",
                "5",
                "--max-total-calls",
                "12",
                "--json",
            ],
        );
        assert_eq!(code, 3, "diagnostic subset must not exit 0: {out}\n{err}");
        let captured: Value =
            serde_json::from_str(&fs::read_to_string(&capture_file).unwrap()).unwrap();
        assert_eq!(captured["words"], json!(["tests/orders.json"]));
        assert_eq!(captured["options"]["--step"], json!(["s1"]));
        assert_eq!(captured["options"]["--max-calls"], json!(5));
        assert_eq!(captured["options"]["--max-total-calls"], json!(12));
        assert_eq!(captured["cache"], json!(false));

        let report: Value = serde_json::from_str(out.trim()).unwrap();
        assert_eq!(report["diagnostic_subset"], json!(true));
        assert_eq!(report["selected_steps"], json!(["s1"]));
        assert_eq!(report["rows"][0]["state"], json!("partial"));
        assert!(
            !repo.path().join(".pdd/records").exists(),
            "--step must never write .pdd/records/"
        );
        assert!(
            !repo.path().join(".pdd/cache/test").exists(),
            "--step must never write .pdd/cache/test/"
        );

        // 2. Repeated --step values forward in order.
        let (code, out, err) = run_pdd(
            repo.path(),
            &sb,
            "http://127.0.0.1:9",
            Some(&client_dir),
            &["test", "orders", "--step", "s1", "--step", "s2"],
        );
        assert_eq!(code, 3, "{out}\n{err}");
        assert!(
            out.contains("diagnostic subset, not a full Story pass"),
            "{out}"
        );
        assert!(out.contains("selected steps: s1, s2"), "{out}");
        let captured: Value =
            serde_json::from_str(&fs::read_to_string(&capture_file).unwrap()).unwrap();
        assert_eq!(captured["options"]["--step"], json!(["s1", "s2"]));
        assert_eq!(captured["cache"], json!(false));
        assert!(!repo.path().join(".pdd/records").exists());
    }

    #[cfg(unix)]
    #[test]
    fn diagnostic_step_end_to_end_with_real_runtime_client_is_non_certifying_and_non_caching() {
        let repo = tempdir().unwrap();
        write_multistep_project(repo.path());
        let sb = sandbox();

        let original_scenario = fs::read_to_string(repo.path().join("tests/orders.json")).unwrap();
        // Ignore .pdd/cache/ like a real PDD repo and pre-seed both a verification record
        // and a test cache sentinel to verify neither is overwritten.
        write_file(repo.path(), ".gitignore", ".pdd/cache/\n");
        commit_all(repo.path());
        let existing_record = "{\"schema_version\":1,\"prompt\":\"prompts/orders.prompt.md\",\"sentinel\":\"keep-record\"}\n";
        write_file(
            repo.path(),
            ".pdd/records/prompts/orders.json",
            existing_record,
        );
        let existing_cache = "{\"sentinel\":\"keep-cache\"}\n";
        write_file(repo.path(), ".pdd/cache/test/sentinel.json", existing_cache);

        let (origin, seen) = fake_runtime(|_req, tar_files| {
            let scenario = tar_files
                .iter()
                .find(|(p, _)| p == "tests/orders.json")
                .and_then(|(_, b)| serde_json::from_slice::<Value>(b).ok())
                .unwrap_or(Value::Null);
            let cid = scenario["steps"][0]["checks"][0]["criterion_id"]
                .as_str()
                .unwrap_or("AC1")
                .to_string();
            (
                "passed".to_string(),
                json!([
                    {
                        "step_id": "s1",
                        "criterion_id": cid,
                        "target": "result",
                        "path": "/status",
                        "op": "equals",
                        "expected": "placed",
                        "actual": "placed",
                        "passed": true
                    }
                ]),
            )
        });

        // 1. JSON mode: selects only s1, preserves --max-calls 5, leaves files/cache/records untouched.
        let (code, out, err) = run_pdd(
            repo.path(),
            &sb,
            &origin,
            None,
            &[
                "test",
                "--step",
                "s1",
                "tests/orders.json",
                "--max-calls",
                "5",
                "--json",
            ],
        );
        assert_eq!(
        code, 0,
        "passing diagnostic subset step should exit 0 while reporting partial state: {out}\n{err}"
    );
        let report: Value =
            serde_json::from_str(out.trim()).unwrap_or_else(|e| panic!("{e}: {out}\n{err}"));
        assert_eq!(report["diagnostic_subset"], json!(true), "{report}");
        assert_eq!(report["selected_steps"], json!(["s1"]), "{report}");
        assert_eq!(
            report["rows"][0]["diagnostic_subset"],
            json!(true),
            "{report}"
        );
        assert_eq!(
            report["rows"][0]["selected_steps"],
            json!(["s1"]),
            "{report}"
        );
        assert_eq!(report["rows"][0]["state"], json!("partial"), "{report}");
        assert_eq!(
            report["rows"][0]["reason"]["code"],
            json!("diagnostic-subset"),
            "{report}"
        );
        assert!(
            report["summary_line"]
                .as_str()
                .is_some_and(|s| s.contains("diagnostic subset, not a full Story pass")
                    && s.contains("selected steps: s1")),
            "{report}"
        );
        assert!(
            report.get("stories").is_none(),
            "diagnostic subset must not attach whole-Story reporting summary: {report}"
        );

        // Verify the uploaded tar projected only step s1 and forwarded max_calls=5.
        let checks: Vec<Seen> = seen
            .lock()
            .unwrap()
            .iter()
            .filter(|s| s.method == "POST" && s.path == "/v1/check")
            .cloned()
            .collect();
        assert_eq!(checks.len(), 1, "expected exactly 1 /v1/check request");
        assert_eq!(
            checks[0].json["max_calls"],
            json!(5),
            "{:?}",
            checks[0].json
        );
        let uploaded_scenario: Value = checks[0]
            .tar_files
            .iter()
            .find(|(p, _)| p == "tests/orders.json")
            .map(|(_, b)| serde_json::from_slice(b).unwrap())
            .expect("uploaded tar should include projected tests/orders.json");
        let uploaded_step_ids: Vec<&str> = uploaded_scenario["steps"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|s| s["step_id"].as_str())
            .collect();
        assert_eq!(uploaded_step_ids, vec!["s1"]);

        // Verify authored scenario, verification record, and test cache stayed completely untouched.
        assert_eq!(
            fs::read_to_string(repo.path().join("tests/orders.json")).unwrap(),
            original_scenario
        );
        assert_eq!(
            fs::read_to_string(repo.path().join(".pdd/records/prompts/orders.json")).unwrap(),
            existing_record
        );
        assert_eq!(
            fs::read_to_string(repo.path().join(".pdd/cache/test/sentinel.json")).unwrap(),
            existing_cache
        );
        let cache_entries: Vec<String> = fs::read_dir(repo.path().join(".pdd/cache/test"))
            .unwrap()
            .filter_map(|e| e.ok()?.file_name().into_string().ok())
            .collect();
        assert_eq!(
            cache_entries,
            vec!["sentinel.json".to_string()],
            "diagnostic --step must not create pass cache files: {cache_entries:?}"
        );

        // 2. Human-readable mode prints the clear diagnostic banner.
        let (code, out, err) = run_pdd(
            repo.path(),
            &sb,
            &origin,
            None,
            &[
                "test",
                "--step",
                "s1",
                "tests/orders.json",
                "--max-calls",
                "5",
            ],
        );
        assert_eq!(code, 0, "{out}\n{err}");
        assert!(
            out.contains("diagnostic subset, not a full Story pass"),
            "missing diagnostic banner in stdout:\n{out}\n{err}"
        );
        assert!(out.contains("selected steps: s1"), "{out}");

        // 3. Unknown step_id is refused locally (exit 4) listing available step IDs, with 0 new /v1/check POSTs.
        let posts_before = seen
            .lock()
            .unwrap()
            .iter()
            .filter(|s| s.method == "POST" && s.path == "/v1/check")
            .count();
        let (code, out, err) = run_pdd(
            repo.path(),
            &sb,
            &origin,
            None,
            &["test", "--step", "missing-step", "tests/orders.json"],
        );
        assert_eq!(code, 4, "unknown step_id must exit 4: {out}\n{err}");
        let combined = format!("{out}\n{err}");
        assert!(combined.contains("missing-step"), "{combined}");
        assert!(
            combined.contains("s1") && combined.contains("s2"),
            "{combined}"
        );
        let posts_after = seen
            .lock()
            .unwrap()
            .iter()
            .filter(|s| s.method == "POST" && s.path == "/v1/check")
            .count();
        assert_eq!(
            posts_after, posts_before,
            "unknown step_id must not POST /v1/check"
        );

        // 4. Stateful prerequisite omission (--step s2 referencing s1) is refused locally (exit 4, 0 POSTs).
        write_file(
            repo.path(),
            "user_stories/stateful.md",
            concat!(
            "# Stateful orders\n\n",
            "As a cashier, I want to chain order steps, so that cancel uses the placed order.\n\n",
            "## Acceptance criteria\n\n",
            "1. **place-order** Placing returns an order id.\n",
            "2. **cancel-order** Cancelling the placed order returns cancelled.\n",
        ),
        );
        write_file(
            repo.path(),
            "tests/stateful.json",
            &serde_json::to_string_pretty(&json!({
                "entry_path": "prompts/orders.prompt.md",
                "steps": [
                    {
                        "id": "s1",
                        "op": "place",
                        "input": { "item": "latte" },
                        "checks": { "place-order": [["result", "/status", "=", "placed"]] }
                    },
                    {
                        "id": "s2",
                        "op": "cancel",
                        "input": { "order_id": { "$step": "s1#/status" } },
                        "checks": { "cancel-order": [["result", "/status", "=", "cancelled"]] }
                    }
                ]
            }))
            .unwrap(),
        );
        let (code, out, err) = run_pdd(
            repo.path(),
            &sb,
            &origin,
            None,
            &["test", "--step", "s2", "tests/stateful.json"],
        );
        assert_eq!(
            code, 4,
            "omitted prerequisite step must exit 4: {out}\n{err}"
        );
        let combined = format!("{out}\n{err}");
        assert!(
            combined.contains("s1") || combined.contains("prerequisite"),
            "{combined}"
        );
        let posts_after_prereq = seen
            .lock()
            .unwrap()
            .iter()
            .filter(|s| s.method == "POST" && s.path == "/v1/check")
            .count();
        assert_eq!(
            posts_after_prereq, posts_before,
            "omitted prerequisite must not POST /v1/check"
        );

        // 5. Ambiguous multi-companion Story operand is refused locally (exit 4, 0 POSTs).
        write_file(
            repo.path(),
            "tests/orders.extra.json",
            &serde_json::to_string_pretty(&json!({
                "entry_path": "prompts/orders.prompt.md",
                "steps": [
                    {
                        "id": "s3",
                        "op": "place",
                        "input": { "item": "tea" },
                        "checks": { "place-order": [["result", "/status", "=", "placed"]] }
                    }
                ]
            }))
            .unwrap(),
        );
        let (code, out, err) = run_pdd(
            repo.path(),
            &sb,
            &origin,
            None,
            &["test", "--step", "s1", "orders"],
        );
        assert_eq!(
            code, 4,
            "ambiguous multi-companion Story must exit 4: {out}\n{err}"
        );
        let combined = format!("{out}\n{err}");
        assert!(combined.contains("one unambiguous scenario"), "{combined}");
        let posts_after_ambig = seen
            .lock()
            .unwrap()
            .iter()
            .filter(|s| s.method == "POST" && s.path == "/v1/check")
            .count();
        assert_eq!(
            posts_after_ambig, posts_before,
            "ambiguous Story must not POST /v1/check"
        );
    }
}

/// Regression tests for #4277: expose `--single-request` on `pdd test`, fail closed before
/// dispatch when the loaded `@promptdriven/runtime-client` lacks `runCheck.supportsSingleRequest === true`,
/// and keep `--no-restart-replacement` unchanged.
mod single_request_4277 {
    use pdd_cli::completion::render_completion;
    use pdd_cli::dispatch::build_test_check_options;
    use pdd_cli::{parse_argv, OptionValue};
    use serde_json::json;
    use std::fs;
    use std::io::ErrorKind;
    use std::net::TcpListener;
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use tempfile::{tempdir, TempDir};

    #[cfg(unix)]
    use std::os::unix::fs::PermissionsExt;

    struct Sandbox {
        _dir: TempDir,
        home: PathBuf,
        state: PathBuf,
        bin: PathBuf,
    }

    fn sandbox() -> Sandbox {
        let dir = tempdir().unwrap();
        let home = dir.path().join("home");
        let bin = dir.path().join("bin");
        fs::create_dir_all(&home).unwrap();
        fs::create_dir_all(&bin).unwrap();
        #[cfg(unix)]
        {
            let gh = bin.join("gh");
            fs::write(
                &gh,
                "#!/bin/sh\nif [ \"$1\" = auth ] && [ \"$2\" = token ]; then echo ghp_fake_token_123456; exit 0; fi\nif [ \"$1\" = api ]; then echo '{\"login\":\"octo\",\"id\":4242}'; exit 0; fi\nexit 0\n",
            )
            .unwrap();
            fs::set_permissions(&gh, fs::Permissions::from_mode(0o755)).unwrap();
        }
        Sandbox {
            home,
            state: dir.path().join("state"),
            bin,
            _dir: dir,
        }
    }

    fn write_project(root: &Path) {
        let st = Command::new("git")
            .args(["init", "-q"])
            .current_dir(root)
            .status()
            .unwrap();
        assert!(st.success());
        for args in [
            &["config", "user.email", "test@example.com"][..],
            &["config", "user.name", "Test User"],
        ] {
            assert!(Command::new("git")
                .args(args)
                .current_dir(root)
                .status()
                .unwrap()
                .success());
        }
        let write = |rel: &str, body: &str| {
            let p = root.join(rel);
            fs::create_dir_all(p.parent().unwrap()).unwrap();
            fs::write(p, body).unwrap();
        };
        write(
            "prompts/orders.prompt.md",
            "# Orders\n\nHandles orders.\n\n## Rules\n\n### `place`\n\nReturn `{ \"status\": \"placed\" }`.\n",
        );
        write(
            "user_stories/orders.md",
            "# Orders\n\n## Acceptance criteria\n\n1. **place-order** Placing returns \"placed\".\n",
        );
        write(
            "tests/orders.json",
            &serde_json::to_string_pretty(&json!({
                "entry_path": "prompts/orders.prompt.md",
                "steps": [{
                    "id": "s1",
                    "op": "place",
                    "input": { "item": "tea" },
                    "checks": { "place-order": [["result", "/status", "=", "placed"]] }
                }]
            }))
            .unwrap(),
        );
        assert!(Command::new("git")
            .args(["add", "-A"])
            .current_dir(root)
            .status()
            .unwrap()
            .success());
        assert!(Command::new("git")
            .args(["commit", "-q", "-m", "fixture"])
            .current_dir(root)
            .status()
            .unwrap()
            .success());
    }

    fn run_pdd(cwd: &Path, sb: &Sandbox, origin: &str, args: &[&str]) -> (i32, String, String) {
        let path = format!(
            "{}:{}",
            sb.bin.display(),
            std::env::var("PATH").unwrap_or_default()
        );
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_pdd"));
        cmd.args(args)
            .current_dir(cwd)
            .env("HOME", &sb.home)
            .env("XDG_CONFIG_HOME", sb.home.join("config"))
            .env("PDD_STATE_DIR", &sb.state)
            .env("PDD_RUNTIME_URL", origin)
            .env("PDD_NO_UPDATE_CHECK", "1")
            .env("PDD_TELEMETRY", "0")
            .env("PDD_RUNTIME_CLIENT_NO_BG_REFRESH", "1")
            .env("PDD_RUNTIME_CLIENT_NO_INSTALL", "1")
            .env("PATH", path)
            .env_remove("GH_TOKEN")
            .env_remove("GITHUB_TOKEN");
        let out = cmd.output().unwrap();
        (
            out.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    }

    #[test]
    fn single_request_help_parser_and_completion_contract() {
        let repo = tempdir().unwrap();
        let path_env = std::env::var("PATH").unwrap_or_default();

        // Isolated offline help check matching issue #4277 acceptance criteria.
        for args in [
            &["test", "--single-request", "--help"][..],
            &["test", "--no-restart-replacement", "--help"][..],
        ] {
            let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
                .args(args)
                .current_dir(repo.path())
                .env_clear()
                .env("PATH", &path_env)
                .env("HOME", "/dev/null")
                .env("PDD_TELEMETRY", "0")
                .env("PDD_OFFLINE", "1")
                .env("PDD_NO_UPDATE_CHECK", "1")
                .output()
                .unwrap();
            let stdout = String::from_utf8_lossy(&out.stdout);
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert_eq!(out.status.code(), Some(0), "{args:?}: {stderr}");
            assert!(stderr.is_empty(), "{args:?}: unexpected stderr: {stderr}");
            assert!(stdout.contains("Usage: pdd test"), "{args:?}: {stdout}");
            assert!(
                stdout.lines().count() <= 30,
                "{args:?} exceeded 30 lines ({}):\n{stdout}",
                stdout.lines().count()
            );
            for line in stdout.lines() {
                assert!(
                    line.chars().count() <= 79,
                    "{args:?} line exceeded 79 cols: {line:?}"
                );
            }
        }

        // Full help documents both flags cleanly.
        let sb = sandbox();
        let (code, full, err) = run_pdd(
            repo.path(),
            &sb,
            "http://127.0.0.1:9",
            &["test", "--help", "--all"],
        );
        assert_eq!(code, 0, "{err}");
        assert!(full.contains("--single-request"), "{full}");
        assert!(full.contains("--no-restart-replacement"), "{full}");

        // Parser and CheckOptions build independently for --single-request and --no-restart-replacement.
        let single_plan = parse_argv(
            &[
                "test",
                "tests/orders.json",
                "--single-request",
                "--cache-clear",
            ]
            .map(String::from),
            |_| None,
        )
        .unwrap();
        assert_eq!(
            single_plan.options.get("--single-request"),
            Some(&OptionValue::Flag)
        );
        let single_opts = build_test_check_options(&single_plan);
        assert!(single_opts.single_request);
        assert!(!single_opts.no_restart_replacement);
        assert!(single_opts.cache_clear);

        let restart_plan = parse_argv(
            &["test", "tests/orders.json", "--no-restart-replacement"].map(String::from),
            |_| None,
        )
        .unwrap();
        let restart_opts = build_test_check_options(&restart_plan);
        assert!(!restart_opts.single_request);
        assert!(restart_opts.no_restart_replacement);

        for shell in ["bash", "zsh"] {
            let script = render_completion(shell).unwrap();
            assert!(
                script.contains("--single-request"),
                "{shell} completion missing --single-request"
            );
        }
    }

    #[test]
    fn single_request_rejects_incompatible_modes_without_network() {
        let repo = tempdir().unwrap();
        write_project(repo.path());
        let sb = sandbox();
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        listener.set_nonblocking(true).unwrap();
        let origin = format!("http://{}", listener.local_addr().unwrap());

        let cases: &[&[&str]] = &[
            &["test", "--single-request", "--files"],
            &["test", "--single-request", "--affected", "--files"],
            &["test", "--single-request", "--read"],
            &[
                "test",
                "--single-request",
                "--retry",
                "20261220-120000-ab12",
            ],
            &[
                "test",
                "--single-request",
                "--reconcile",
                "20261220-120000-ab12",
            ],
            &["test", "--single-request", "--reconcile-stale"],
            &["test", "--single-request", "--explain-bindings"],
            &["test", "--single-request", "--target", "code"],
            &["test", "--single-request", "--target", "both"],
            &["test", "--single-request", "--blind-build"],
            &["test", "--single-request", "--jit"],
            &[
                "test",
                "--single-request",
                "--screen",
                "http://127.0.0.1:8080",
                "--drawing",
                "views/a.ui.svg",
            ],
            &[
                "test",
                "--single-request",
                "--request",
                "11111111-1111-4111-8111-111111111111",
            ],
        ];
        for argv in cases {
            let (code, out, err) = run_pdd(repo.path(), &sb, &origin, argv);
            assert_eq!(code, 2, "{argv:?}: stdout={out} stderr={err}");
            assert!(out.is_empty(), "{argv:?}: stdout={out}");
            assert!(!err.trim().is_empty(), "{argv:?}: expected stderr guidance");
        }
        match listener.accept() {
            Err(e) if e.kind() == ErrorKind::WouldBlock => {}
            other => {
                panic!("incompatible --single-request flags must not reach network: {other:?}")
            }
        }
    }

    #[cfg(unix)]
    #[test]
    fn single_request_launcher_forwards_boolean_and_fails_closed_on_legacy_client() {
        use serde_json::Value;

        let repo = tempdir().unwrap();
        write_project(repo.path());
        let sb = sandbox();
        let stub = tempdir().unwrap();
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let launcher = repo_root.join("bin/pdd.mjs");
        let runner = repo_root.join("runtime-jit/runtime-runner.mjs");

        let write_client = |dir: &Path, version: &str, capture: &Path, support_line: &str| {
            fs::create_dir_all(dir.join("src/runtime")).unwrap();
            fs::write(
                dir.join("package.json"),
                format!(
                    r#"{{"name":"@promptdriven/runtime-client","version":"{version}","type":"module"}}"#
                ),
            )
            .unwrap();
            fs::write(
                dir.join("src/index.mjs"),
                "export * from './runtime/index.mjs';\n",
            )
            .unwrap();
            fs::write(
                dir.join("src/runtime/index.mjs"),
                format!(
                    r#"import fs from 'node:fs';
export async function runCheck(input, ports) {{
  fs.writeFileSync({capture:?}, JSON.stringify({{
    words: input.words,
    options: input.options,
    cache: input.cache
  }}));
  const row = {{
    story: 'orders',
    test: 'tests/orders.json',
    state: 'passed',
    checks: {{ passed: 1, total: 1 }}
  }};
  if (input.options?.['--json']) {{
    ports.stdout.write(JSON.stringify({{ exit_code: 0, rows: [row], warnings: [] }}) + '\n');
  }}
  return 0;
}}
{support_line}
"#,
                    capture = capture.display().to_string(),
                ),
            )
            .unwrap();
        };

        let run_via_launcher = |client_dir: &Path, args: &[&str]| -> (i32, String, String) {
            let path = format!(
                "{}:{}",
                sb.bin.display(),
                std::env::var("PATH").unwrap_or_default()
            );
            let out = Command::new("node")
                .arg(&launcher)
                .args(args)
                .current_dir(repo.path())
                .env("HOME", &sb.home)
                .env("XDG_CONFIG_HOME", sb.home.join("config"))
                .env("PDD_STATE_DIR", &sb.state)
                .env("PDD_NATIVE_BIN", env!("CARGO_BIN_EXE_pdd"))
                .env("PDD_RUNTIME_RUNNER_PATH", &runner)
                .env("PDD_RUNTIME_CLIENT_PATH", client_dir)
                .env("PDD_RUNTIME_URL", "http://127.0.0.1:9")
                .env("PDD_NO_UPDATE_CHECK", "1")
                .env("PDD_TELEMETRY", "0")
                .env("PDD_NO_OPEN", "1")
                .env("PDD_RUNTIME_CLIENT_NO_BG_REFRESH", "1")
                .env("PDD_RUNTIME_CLIENT_NO_INSTALL", "1")
                .env("PATH", path)
                .env_remove("GH_TOKEN")
                .env_remove("GITHUB_TOKEN")
                .output()
                .unwrap();
            (
                out.status.code().unwrap_or(-1),
                String::from_utf8_lossy(&out.stdout).into_owned(),
                String::from_utf8_lossy(&out.stderr).into_owned(),
            )
        };

        // 1. Capable client receives exact boolean forwarding for --single-request without altering --no-restart-replacement.
        let capable_dir = stub.path().join("capable");
        let capable_capture = stub.path().join("capable-capture.json");
        write_client(
            &capable_dir,
            "2.6.0",
            &capable_capture,
            "Object.defineProperty(runCheck, 'supportsSingleRequest', { value: true });",
        );

        let (code, out, err) = run_via_launcher(
            &capable_dir,
            &[
                "test",
                "tests/orders.json",
                "--single-request",
                "--cache-clear",
                "--max-calls",
                "5",
                "--max-total-calls",
                "12",
                "--json",
            ],
        );
        assert_eq!(code, 0, "stdout={out}\nstderr={err}");
        let captured: Value =
            serde_json::from_str(&fs::read_to_string(&capable_capture).unwrap()).unwrap();
        assert_eq!(captured["options"]["--single-request"], json!(true));
        assert_eq!(captured["options"]["--cache-clear"], json!(true));
        assert_eq!(captured["options"]["--max-calls"], json!(5));
        assert_eq!(captured["options"]["--max-total-calls"], json!(12));
        assert!(captured["options"]
            .get("--no-restart-replacement")
            .is_none());

        // Control: --no-restart-replacement forwards cleanly without setting --single-request.
        let _ = fs::remove_file(&capable_capture);
        let (code, out, err) = run_via_launcher(
            &capable_dir,
            &[
                "test",
                "tests/orders.json",
                "--no-restart-replacement",
                "--cache-clear",
                "--json",
            ],
        );
        assert_eq!(code, 0, "stdout={out}\nstderr={err}");
        let captured: Value =
            serde_json::from_str(&fs::read_to_string(&capable_capture).unwrap()).unwrap();
        assert_eq!(captured["options"]["--no-restart-replacement"], json!(true));
        assert!(captured["options"].get("--single-request").is_none());

        // 2. Legacy clients lacking runCheck.supportsSingleRequest === true refuse fail-closed BEFORE dispatch.
        for (label, support_line) in [
            ("missing", ""),
            (
                "false",
                "Object.defineProperty(runCheck, 'supportsSingleRequest', { value: false });",
            ),
            (
                "nonbool",
                "Object.defineProperty(runCheck, 'supportsSingleRequest', { value: 'true' });",
            ),
        ] {
            let legacy_dir = stub.path().join(format!("legacy-{label}"));
            let legacy_capture = stub.path().join(format!("legacy-{label}-capture.json"));
            write_client(&legacy_dir, "2.4.1", &legacy_capture, support_line);

            let (code, out, err) = run_via_launcher(
                &legacy_dir,
                &[
                    "test",
                    "tests/orders.json",
                    "--single-request",
                    "--cache-clear",
                ],
            );
            assert_eq!(
                code, 5,
                "legacy ({label}) must fail closed with exit 5 before dispatch: stdout={out}\nstderr={err}"
            );
            assert!(out.is_empty(), "legacy ({label}) stdout={out}");
            assert!(
                err.contains("--single-request")
                    && err.contains("supportsSingleRequest")
                    && err.contains("pdd update"),
                "legacy ({label}) stderr={err}"
            );
            assert!(
                !legacy_capture.exists(),
                "legacy ({label}) must NEVER dispatch to runCheck"
            );

            // Control: legacy client without --single-request still dispatches normally.
            let (code, out, err) = run_via_launcher(
                &legacy_dir,
                &[
                    "test",
                    "tests/orders.json",
                    "--no-restart-replacement",
                    "--json",
                ],
            );
            assert_eq!(
                code, 0,
                "legacy control ({label}): stdout={out}\nstderr={err}"
            );
            assert!(
                legacy_capture.exists(),
                "legacy control ({label}) should dispatch"
            );
        }
    }

    #[cfg(unix)]
    #[test]
    fn single_request_packaged_launcher_injected_fake_client_offline_acceptance_suite() {
        use serde_json::Value;
        use std::io::{Read, Write};
        use std::sync::{Arc, Mutex};
        use std::thread;
        use std::time::Duration;

        let repo = tempdir().unwrap();
        write_project(repo.path());
        // Add a second step to orders.json (so cap=1 is below the 2-step floor) and a second scenario beta.json.
        let write = |rel: &str, body: &str| {
            let p = repo.path().join(rel);
            fs::create_dir_all(p.parent().unwrap()).unwrap();
            fs::write(p, body).unwrap();
        };
        write(
            "prompts/orders.prompt.md",
            "# Orders\n\nHandles orders.\n\n## Rules\n\n### `place`\nReturn `{ \"status\": \"placed\" }`.\n\n### `cancel`\nReturn `{ \"status\": \"cancelled\" }`.\n",
        );
        write(
            "user_stories/orders.md",
            "# Orders\n\n## Acceptance criteria\n\n1. **place-order** Placing returns \"placed\".\n2. **cancel-order** Cancelling returns \"cancelled\".\n",
        );
        write(
            "tests/orders.json",
            &serde_json::to_string_pretty(&json!({
                "entry_path": "prompts/orders.prompt.md",
                "steps": [
                    {
                        "id": "s1",
                        "op": "place",
                        "input": { "item": "tea" },
                        "checks": { "place-order": [["result", "/status", "=", "placed"]] }
                    },
                    {
                        "id": "s2",
                        "op": "cancel",
                        "input": { "order_id": "ord-1" },
                        "checks": { "cancel-order": [["result", "/status", "=", "cancelled"]] }
                    }
                ]
            }))
            .unwrap(),
        );
        write(
            "user_stories/beta.md",
            "# Beta\n\n## Acceptance criteria\n\n1. **beta-ok** Placing returns \"placed\".\n",
        );
        write(
            "tests/beta.json",
            &serde_json::to_string_pretty(&json!({
                "entry_path": "prompts/orders.prompt.md",
                "steps": [
                    {
                        "id": "b1",
                        "op": "place",
                        "input": { "item": "coffee" },
                        "checks": { "beta-ok": [["result", "/status", "=", "placed"]] }
                    }
                ]
            }))
            .unwrap(),
        );
        for args in [&["add", "-A"][..], &["commit", "-q", "-m", "two scenarios"]] {
            assert!(Command::new("git")
                .args(args)
                .current_dir(repo.path())
                .status()
                .unwrap()
                .success());
        }

        let sb = sandbox();
        let stub = tempdir().unwrap();
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let launcher = repo_root.join("bin/pdd.mjs");
        let runner = repo_root.join("runtime-jit/runtime-runner.mjs");

        // Injected fake @promptdriven/runtime-client implementing the strict single-request protocol
        // over HTTP against our localhost mock server (zero external runtime-client install needed).
        let client_dir = stub.path().join("fake-client");
        fs::create_dir_all(client_dir.join("src/runtime")).unwrap();
        fs::write(
            client_dir.join("package.json"),
            r#"{"name":"@promptdriven/runtime-client","version":"2.6.0","type":"module"}"#,
        )
        .unwrap();
        fs::write(
            client_dir.join("src/index.mjs"),
            "export * from './runtime/index.mjs';\n",
        )
        .unwrap();
        fs::write(
            client_dir.join("src/runtime/index.mjs"),
            r#"import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';

export async function runCheck(input, ports) {
  const opts = input.options ?? {};
  const singleRequest = opts['--single-request'] === true;
  const words = Array.isArray(input.words) ? input.words : [];
  if (singleRequest && words.length > 1) {
    ports.stderr.write('--single-request requires one scenario. Select one test path, for example pdd test tests/example.json --single-request.\n');
    return 2;
  }
  const target = words[0] ?? 'tests/orders.json';
  const scenario = JSON.parse(fs.readFileSync(path.join(input.cwd, target), 'utf8'));
  const stepCount = Array.isArray(scenario.steps) ? scenario.steps.length : 1;
  for (const flag of ['--max-calls', '--max-total-calls']) {
    if (typeof opts[flag] === 'number' && opts[flag] < stepCount) {
      const msg = `Check requires at least ${stepCount} AI calls for its selected steps, but has ${flag} ${opts[flag]}. No Check was sent.`;
      const row = {
        story: 'orders',
        test: target,
        state: 'not run',
        unsent: true,
        calls: 0,
        reason: { code: 'minimum-call-budget', message: msg },
      };
      if (opts['--json']) {
        ports.stdout.write(JSON.stringify({ exit_code: 5, rows: [row], warnings: [] }) + '\n');
      } else {
        ports.stderr.write(`${msg}\n`);
      }
      return 5;
    }
  }
  const origin = (ports.env?.PDD_RUNTIME_URL ?? 'http://127.0.0.1:9').replace(/\/$/, '');
  const fetchFn = ports.fetch ?? globalThis.fetch;
  let lastReply = null;
  for (let attempt = 1; attempt <= 2; attempt += 1) {
    const requestId = crypto.randomUUID();
    const res = await fetchFn(`${origin}/v1/check`, {
      method: 'POST',
      headers: { 'content-type': 'application/json' },
      body: JSON.stringify({
        requestId,
        test: target,
        single_request: singleRequest,
        no_restart_replacement: opts['--no-restart-replacement'] === true,
        cache_clear: opts['--cache-clear'] === true,
        max_calls: opts['--max-calls'] ?? null,
        max_total_calls: opts['--max-total-calls'] ?? null,
      }),
    });
    const doc = await res.json();
    lastReply = doc;
    const isZeroWorkCapacity = doc.state === 'refused'
      && doc.dispatch === 'not_started'
      && doc.job_created === false
      && doc.accounting_complete === true
      && doc.usage?.accounting_complete === true
      && doc.usage?.calls === 0
      && doc.usage?.provider_calls === 0;
    const isCapacity = doc.state === 'refused'
      && Array.isArray(doc.result?.refusals)
      && doc.result.refusals.some(r => r.code === 'server-full');
    if (isCapacity) {
      if (isZeroWorkCapacity) {
        if (singleRequest) {
          const row = { story: 'orders', test: target, state: 'refused', calls: 0, accounting_complete: true, request_id: requestId };
          if (opts['--json']) ports.stdout.write(JSON.stringify({ exit_code: 4, rows: [row], warnings: [] }) + '\n');
          return 4;
        }
        continue;
      }
      const row = {
        story: 'orders',
        test: target,
        state: 'partial',
        calls: 'unknown',
        accounting_complete: false,
        why: 'The Check capacity response does not prove complete zero-work accounting. Usage is unknown.',
        request_id: requestId,
      };
      if (opts['--json']) ports.stdout.write(JSON.stringify({ exit_code: 3, rows: [row], warnings: [] }) + '\n');
      return 3;
    }
    const row = {
      story: 'orders',
      test: target,
      state: doc.state ?? 'passed',
      calls: doc.usage?.calls ?? 0,
      accounting_complete: doc.usage?.accounting_complete === true,
      checks: { passed: stepCount, total: stepCount },
      request_id: requestId,
    };
    if (opts['--json']) ports.stdout.write(JSON.stringify({ exit_code: 0, rows: [row], warnings: [] }) + '\n');
    return 0;
  }
  if (opts['--json']) ports.stdout.write(JSON.stringify({ exit_code: 4, rows: [{ test: target, state: 'refused', calls: 0, lastReply }], warnings: [] }) + '\n');
  return 4;
}
Object.defineProperty(runCheck, 'supportsSingleRequest', { value: true });
"#,
        )
        .unwrap();

        #[derive(Clone)]
        enum MockMode {
            ZeroWorkThenPass,
            ConflictingUsageThenPass,
            ImmediateSuccess,
        }

        let start_server = |mode: MockMode| -> (String, Arc<Mutex<Vec<Value>>>) {
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let origin = format!("http://{}", listener.local_addr().unwrap());
            let posts: Arc<Mutex<Vec<Value>>> = Arc::new(Mutex::new(Vec::new()));
            let posts_bg = Arc::clone(&posts);
            thread::spawn(move || {
                for stream in listener.incoming() {
                    let Ok(mut stream) = stream else { break };
                    let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
                    let mut buf = Vec::new();
                    let mut tmp = [0u8; 4096];
                    let header_end = loop {
                        let Ok(n) = stream.read(&mut tmp) else {
                            break 0;
                        };
                        if n == 0 {
                            break 0;
                        }
                        buf.extend_from_slice(&tmp[..n]);
                        if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
                            break pos + 4;
                        }
                    };
                    if header_end == 0 {
                        continue;
                    }
                    let head = String::from_utf8_lossy(&buf[..header_end]).to_string();
                    let len = head
                        .split("\r\n")
                        .filter_map(|l| l.split_once(':'))
                        .find(|(k, _)| k.trim().eq_ignore_ascii_case("content-length"))
                        .and_then(|(_, v)| v.trim().parse::<usize>().ok())
                        .unwrap_or(0);
                    let mut body = buf[header_end..].to_vec();
                    while body.len() < len {
                        let Ok(n) = stream.read(&mut tmp) else { break };
                        if n == 0 {
                            break;
                        }
                        body.extend_from_slice(&tmp[..n]);
                    }
                    body.truncate(len);
                    let req_json: Value = serde_json::from_slice(&body).unwrap_or(Value::Null);
                    let attempt = {
                        let mut guard = posts_bg.lock().unwrap();
                        guard.push(req_json.clone());
                        guard.len()
                    };
                    let rid = req_json["requestId"]
                        .as_str()
                        .unwrap_or("00000000-0000-4000-8000-000000000000");
                    let reply = match (&mode, attempt) {
                        (MockMode::ZeroWorkThenPass, 1) => json!({
                            "id": rid,
                            "requestId": rid,
                            "command": "check",
                            "state": "refused",
                            "dispatch": "not_started",
                            "job_created": false,
                            "accounting_complete": true,
                            "result": { "refusals": [{ "code": "server-full", "details": { "retryable": true, "retry_after": 1 } }] },
                            "usage": { "calls": 0, "provider_calls": 0, "accounting_complete": true }
                        }),
                        (MockMode::ConflictingUsageThenPass, 1) => json!({
                            "id": rid,
                            "requestId": rid,
                            "command": "check",
                            "state": "refused",
                            "dispatch": "not_started",
                            "job_created": false,
                            "accounting_complete": false,
                            "result": { "refusals": [{ "code": "server-full", "details": { "retryable": true, "retry_after": 1 } }] },
                            "usage": { "calls": 0, "unknown_calls": 1, "accounting_complete": false }
                        }),
                        _ => json!({
                            "id": rid,
                            "requestId": rid,
                            "command": "check",
                            "state": "passed",
                            "usage": { "calls": 3, "accounting_complete": true }
                        }),
                    };
                    let payload = reply.to_string();
                    let resp = format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                        payload.len(),
                        payload
                    );
                    let _ = stream.write_all(resp.as_bytes());
                }
            });
            (origin, posts)
        };

        let run_via_launcher = |origin: &str, args: &[&str]| -> (i32, String, String) {
            let path = format!(
                "{}:{}",
                sb.bin.display(),
                std::env::var("PATH").unwrap_or_default()
            );
            let out = Command::new("node")
                .arg(&launcher)
                .args(args)
                .current_dir(repo.path())
                .env("HOME", &sb.home)
                .env("XDG_CONFIG_HOME", sb.home.join("config"))
                .env("PDD_STATE_DIR", &sb.state)
                .env("PDD_NATIVE_BIN", env!("CARGO_BIN_EXE_pdd"))
                .env("PDD_RUNTIME_RUNNER_PATH", &runner)
                .env("PDD_RUNTIME_CLIENT_PATH", &client_dir)
                .env("PDD_RUNTIME_URL", origin)
                .env("PDD_NO_UPDATE_CHECK", "1")
                .env("PDD_TELEMETRY", "0")
                .env("PDD_NO_OPEN", "1")
                .env("PDD_RUNTIME_CLIENT_NO_BG_REFRESH", "1")
                .env("PDD_RUNTIME_CLIENT_NO_INSTALL", "1")
                .env("PATH", path)
                .env_remove("GH_TOKEN")
                .env_remove("GITHUB_TOKEN")
                .output()
                .unwrap();
            (
                out.status.code().unwrap_or(-1),
                String::from_utf8_lossy(&out.stdout).into_owned(),
                String::from_utf8_lossy(&out.stderr).into_owned(),
            )
        };

        // 1. Complete zero-work capacity refusal stops at 1 POST (exit 4, calls=0).
        let (origin, posts) = start_server(MockMode::ZeroWorkThenPass);
        let (code, out, err) = run_via_launcher(
            &origin,
            &[
                "test",
                "tests/orders.json",
                "--single-request",
                "--cache-clear",
                "--json",
            ],
        );
        assert_eq!(code, 4, "stdout={out}\nstderr={err}");
        assert_eq!(posts.lock().unwrap().len(), 1);
        let doc: Value = serde_json::from_str(out.trim()).unwrap();
        assert_eq!(doc["rows"][0]["calls"], json!(0));
        assert_eq!(doc["rows"][0]["state"], json!("refused"));

        // 2. Missing/conflicting usage stops at 1 POST (exit 3, calls="unknown").
        let (origin, posts) = start_server(MockMode::ConflictingUsageThenPass);
        let (code, out, err) = run_via_launcher(
            &origin,
            &[
                "test",
                "tests/orders.json",
                "--single-request",
                "--cache-clear",
                "--json",
            ],
        );
        assert_eq!(code, 3, "stdout={out}\nstderr={err}");
        assert_eq!(posts.lock().unwrap().len(), 1);
        let doc: Value = serde_json::from_str(out.trim()).unwrap();
        assert_eq!(doc["rows"][0]["calls"], json!("unknown"));
        assert_eq!(doc["rows"][0]["accounting_complete"], json!(false));
        assert_eq!(doc["rows"][0]["state"], json!("partial"));

        // 3. Single success succeeds (exit 0, calls=3) and forwards both caps.
        let (origin, posts) = start_server(MockMode::ImmediateSuccess);
        let (code, out, err) = run_via_launcher(
            &origin,
            &[
                "test",
                "tests/orders.json",
                "--single-request",
                "--cache-clear",
                "--max-calls",
                "7",
                "--max-total-calls",
                "9",
                "--json",
            ],
        );
        assert_eq!(code, 0, "stdout={out}\nstderr={err}");
        {
            let seen = posts.lock().unwrap();
            assert_eq!(seen.len(), 1);
            assert_eq!(seen[0]["max_calls"], json!(7));
            assert_eq!(seen[0]["max_total_calls"], json!(9));
            assert_eq!(seen[0]["single_request"], json!(true));
        }
        let doc: Value = serde_json::from_str(out.trim()).unwrap();
        assert_eq!(doc["rows"][0]["calls"], json!(3));
        assert_eq!(doc["rows"][0]["state"], json!("passed"));

        // 4. Both --max-calls and --max-total-calls caps are enforced below the 2-step floor (0 POSTs).
        for flag in ["--max-calls", "--max-total-calls"] {
            let (origin, posts) = start_server(MockMode::ImmediateSuccess);
            let (code, out, err) = run_via_launcher(
                &origin,
                &[
                    "test",
                    "tests/orders.json",
                    "--single-request",
                    "--cache-clear",
                    flag,
                    "1",
                    "--json",
                ],
            );
            assert_eq!(code, 5, "{flag}=1: stdout={out}\nstderr={err}");
            assert_eq!(
                posts.lock().unwrap().len(),
                0,
                "{flag}=1 must submit 0 POSTs"
            );
            let doc: Value = serde_json::from_str(out.trim()).unwrap();
            assert_eq!(doc["rows"][0]["state"], json!("not run"));
            assert_eq!(doc["rows"][0]["unsent"], json!(true));
            assert_eq!(
                doc["rows"][0]["reason"]["code"],
                json!("minimum-call-budget")
            );
            assert!(
                doc["rows"][0]["reason"]["message"]
                    .as_str()
                    .is_some_and(|m| m.contains(flag)),
                "{flag} missing in cap message: {doc}"
            );
        }

        // 5. Multi-scenario selection is rejected under --single-request (exit 2, 0 POSTs).
        let (origin, posts) = start_server(MockMode::ImmediateSuccess);
        let (code, _out, err) = run_via_launcher(
            &origin,
            &[
                "test",
                "tests/orders.json",
                "tests/beta.json",
                "--single-request",
                "--cache-clear",
            ],
        );
        assert_eq!(code, 2, "stderr={err}");
        assert!(
            err.contains("--single-request requires one scenario"),
            "{err}"
        );
        assert_eq!(posts.lock().unwrap().len(), 0);

        // 6 & 7. Ordinary mode AND --no-restart-replacement preserve two-ID proven-zero-work recovery.
        for (label, extra) in [
            ("ordinary", &[][..]),
            ("no-restart-replacement", &["--no-restart-replacement"][..]),
        ] {
            let (origin, posts) = start_server(MockMode::ZeroWorkThenPass);
            let mut argv = vec!["test", "tests/orders.json", "--cache-clear", "--json"];
            argv.extend_from_slice(extra);
            let (code, out, err) = run_via_launcher(&origin, &argv);
            assert_eq!(code, 0, "{label}: stdout={out}\nstderr={err}");
            let seen = posts.lock().unwrap();
            assert_eq!(seen.len(), 2, "{label} must perform 2-POST recovery");
            assert_ne!(
                seen[0]["requestId"], seen[1]["requestId"],
                "{label} must use two distinct request IDs"
            );
            let doc: Value = serde_json::from_str(out.trim()).unwrap();
            assert_eq!(doc["rows"][0]["calls"], json!(3));
        }
    }
}

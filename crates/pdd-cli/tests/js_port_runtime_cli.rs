//! Ports of JS `pdd test` and direct-run CLI tests to the real Rust `pdd` binary: result
//! lines and `criterion_coverage` in `--json` and `--read`, paid `--affected` dispatch
//! membership and option rejection, `--target code` step rules, `--target both` exit
//! handling, `--blind-build` and `--live-local` refusals, direct runs (`pdd <prompt>`,
//! `pdd --product`), saved-batch isolation, `--lf --fresh`, and `pdd -VV`.
//! Every hosted call goes to a loopback fake runtime (`PDD_RUNTIME_URL`).
#![allow(dead_code, unused_imports)]

#[path = "parity/mock_lint.rs"]
mod mock_lint;

#[path = "parity/verification_records.rs"]
mod verification_records;

use pdd_cli::parse_argv;
use pdd_cli::parser::ResolvedDirectTarget;
use serde_json::{json, Value};
use std::fs;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};
use tempfile::{tempdir, TempDir};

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

/// One recorded request: method, path and the request JSON (plain JSON or multipart `request`).
#[derive(Clone, Debug)]
struct Seen {
    method: String,
    path: String,
    json: Value,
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

/// Loopback fake runtime. `check` maps the `/v1/check` request JSON to `(state, checks)`.
/// The accept thread is left running; the listener dies with the test process.
fn fake_runtime<F>(check: F) -> (String, Arc<Mutex<Vec<Seen>>>)
where
    F: Fn(&Value) -> (String, Value) + Send + Sync + 'static,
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
                seen.lock().unwrap().push(Seen {
                    method: method.clone(),
                    path: path.clone(),
                    json: doc.clone(),
                });
                let rid = doc
                    .get("requestId")
                    .and_then(Value::as_str)
                    .unwrap_or("aaaaaaaa-aaaa-4aaa-8aaa-aaaaaaaaaaaa")
                    .to_string();
                let (status, reply) = match (method.as_str(), path.as_str()) {
                    ("GET", "/v1/capacity") => ("200 OK", json!({"ok": true, "features": []})),
                    ("POST", "/v1/lint") => {
                        ("200 OK", mock_lint::passing_lint_job_from_body(&rid, &body))
                    }
                    ("POST", "/v1/check") => {
                        let (state, checks) = check(&doc);
                        let failed: Vec<Value> = checks
                            .as_array()
                            .map(|a| {
                                a.iter()
                                    .filter(|c| c["passed"] == json!(false))
                                    .cloned()
                                    .collect()
                            })
                            .unwrap_or_default();
                        (
                            "200 OK",
                            json!({"id": rid, "requestId": rid, "command": "check", "state": state,
                                "result": {"passed": state == "passed", "checks": checks, "failed_checks": failed,
                                    "report": checks.is_object().then_some(checks)},
                                "usage": {"calls": 1, "accounting_complete": true}}),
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

fn check_posts(seen: &Arc<Mutex<Vec<Seen>>>) -> Vec<Value> {
    seen.lock()
        .unwrap()
        .iter()
        .filter(|s| s.method == "POST" && s.path == "/v1/check")
        .map(|s| s.json.clone())
        .collect()
}

/// Sandbox HOME, state folder and a fake `gh` on PATH.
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
    let gh = bin.join("gh");
    fs::write(
        &gh,
        "#!/bin/sh\nif [ \"$1\" = auth ] && [ \"$2\" = token ]; then echo ghp_fake_token_123456; exit 0; fi\nif [ \"$1\" = api ]; then echo '{\"login\":\"octo\",\"id\":4242}'; exit 0; fi\nexit 0\n",
    )
    .unwrap();
    fs::set_permissions(&gh, fs::Permissions::from_mode(0o755)).unwrap();
    Sandbox {
        home,
        state: dir.path().join("state"),
        bin,
        _dir: dir,
    }
}

fn pdd(cwd: &Path, sb: &Sandbox, origin: &str, args: &[&str]) -> (i32, String, String) {
    let path = format!(
        "{}:{}",
        sb.bin.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(args)
        .current_dir(cwd)
        .env("HOME", &sb.home)
        .env("XDG_CONFIG_HOME", sb.home.join("config"))
        .env("PDD_STATE_DIR", &sb.state)
        .env("PDD_RUNTIME_URL", origin)
        .envs(mock_lint::HOSTED_TEST_ENV)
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
}

fn parse_json(stdout: &str) -> Value {
    serde_json::from_str(stdout.trim()).unwrap_or_else(|e| panic!("{e}: {stdout}"))
}

/// A plain-prompt Story project: one prompt, Story and test per name.
fn plain_project(root: &Path, names: &[&str]) {
    init_git(root);
    for name in names {
        write_file(
            root,
            &format!("prompts/{name}.prompt.md"),
            &format!("# {name}\n\n## Rules\n- Print the sum of the two numbers.\n"),
        );
        write_file(
            root,
            &format!("user_stories/{name}.md"),
            &format!(
                "# {name}\n\n## Acceptance criteria\n1. Adding 2 and 3 prints 5.\n2. It exits 0.\n"
            ),
        );
        let doc = json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": format!("user_stories/{name}.md"),
            "initial_world": {},
            "steps": [{
                "step_id": "s1",
                "entry_path": format!("prompts/{name}.prompt.md"),
                "operation": "main",
                "input": {"argv": ["2", "3"]},
                "checks": [
                    {"criterion_id": "AC1", "target": "result", "path": "/stdout", "op": "equals", "value": "5\n"},
                    {"criterion_id": "AC2", "target": "result", "path": "/exit_code", "op": "equals", "value": 0}
                ]
            }]
        });
        write_file(
            root,
            &format!("tests/{name}.json"),
            &serde_json::to_string_pretty(&doc).unwrap(),
        );
    }
    commit_all(root);
}

fn runtime_checks(passed: bool) -> Value {
    json!([
        {"step_id": "s1", "criterion_id": "AC1", "target": "result", "path": "/stdout", "op": "equals",
         "expected": "5\n", "actual": if passed { "5\n" } else { "6\n" }, "passed": passed},
        {"step_id": "s1", "criterion_id": "AC2", "target": "result", "path": "/exit_code", "op": "equals",
         "expected": 0, "actual": 0, "passed": true},
        {"step_id": "s1", "criterion_id": "AC2", "target": "result", "path": "/exitCode", "op": "equals",
         "expected": 0, "actual": 0, "passed": true}
    ])
}

/// JS: prompt-tests-line.vectors, pr-current-head-output, pr-current-head-read.
/// `pdd test --json` gives each row a "Prompt tests (story): " line and a total
/// "Prompt tests: " line, never "Runtime check"; `criterion_coverage` counts checks per
/// criterion and marks exit-code-only criteria; `--read` repeats it without a new Check.
#[test]
fn test_json_and_read_keep_prompt_tests_lines_and_criterion_coverage() {
    for (passed, exit, mark) in [(true, 0, "✓"), (false, 1, "✗")] {
        let repo = tempdir().unwrap();
        plain_project(repo.path(), &["calc"]);
        let sb = sandbox();
        let (origin, seen) = fake_runtime(move |_| {
            let state = if passed { "passed" } else { "failed" };
            (state.to_string(), runtime_checks(passed))
        });

        let (code, out, err) = pdd(repo.path(), &sb, &origin, &["test", "--json"]);
        assert_eq!(code, exit, "stdout={out}\nstderr={err}");
        let doc = parse_json(&out);
        let row = &doc["rows"][0];
        let row_line = row["summary_line"].as_str().unwrap();
        let total_line = doc["summary_line"].as_str().unwrap();
        assert!(row_line.starts_with("Prompt tests (calc"), "{row_line}");
        assert!(
            total_line.starts_with(&format!("Prompt tests: {mark} ")),
            "{total_line}"
        );
        assert!(!out.contains("Runtime check"), "{out}");
        let ac1_id = pdd_core::scenario::criterion_content_id(
            "Adding 2 and 3 prints 5.",
            "user_stories/calc.md",
        );
        let ac2_id =
            pdd_core::scenario::criterion_content_id("It exits 0.", "user_stories/calc.md");
        let coverage = row["criterion_coverage"].clone();
        assert_eq!(
            coverage,
            json!([
                {"criterion_id": ac1_id, "check_count": 1, "exit_code_only": false},
                {"criterion_id": ac2_id, "check_count": 1, "exit_code_only": true}
            ]),
            "{out}"
        );

        let posts = check_posts(&seen).len();
        assert_eq!(posts, 1);
        let batch = doc["batch"].as_str().unwrap().to_string();
        let (code, out, err) = pdd(
            repo.path(),
            &sb,
            &origin,
            &["test", "--read", &batch, "--json"],
        );
        assert_eq!(code, exit, "stdout={out}\nstderr={err}");
        assert_eq!(parse_json(&out)["rows"][0]["criterion_coverage"], coverage);
        let (code, text, _) = pdd(repo.path(), &sb, &origin, &["test", "--read", &batch]);
        assert_eq!(code, exit);
        assert!(
            text.contains("Prompt tests (calc): ") || text.contains("Prompt tests: "),
            "{text}"
        );
        assert!(!text.contains("Runtime check"), "{text}");
        assert_eq!(
            check_posts(&seen).len(),
            posts,
            "saved reads never run checks"
        );
    }
}

fn scenarios(posts: &[Value]) -> Vec<String> {
    let mut v: Vec<String> = posts
        .iter()
        .filter_map(|p| p["scenario"].as_str().map(String::from))
        .collect();
    v.sort();
    v
}

/// A/B/C project for `--affected`: A has two test variants.
fn affected_project(root: &Path) {
    plain_project(root, &["A", "B", "C"]);
    let doc = fs::read_to_string(root.join("tests/A.json")).unwrap();
    write_file(root, "tests/A.recorded.json", &doc);
    commit_all(root);
}

#[test]
fn affected_base_matches_online_and_offline_selection_on_diverged_branches() {
    let repo = tempdir().unwrap();
    let root = repo.path();
    affected_project(root);
    git(root, &["checkout", "-b", "release"]);
    let base_path = root.join("prompts/C.prompt.md");
    let base_prompt = fs::read_to_string(&base_path).unwrap();
    fs::write(&base_path, format!("{base_prompt}\nBase branch change.\n")).unwrap();
    commit_all(root);
    git(root, &["checkout", "-"]);
    let pr_path = root.join("prompts/A.prompt.md");
    let pr_prompt = fs::read_to_string(&pr_path).unwrap();
    fs::write(&pr_path, format!("{pr_prompt}\nTopic branch change.\n")).unwrap();
    commit_all(root);

    let sb = sandbox();
    let (origin, seen) = fake_runtime(|_| ("passed".to_string(), runtime_checks(true)));
    let expected = ["tests/A.json", "tests/A.recorded.json"];
    let (code, out, err) = pdd(
        root,
        &sb,
        &origin,
        &[
            "test",
            "--affected",
            "--base",
            "release",
            "--files",
            "--json",
        ],
    );
    assert_eq!(code, 0, "{out}\n{err}");
    assert_eq!(parse_json(&out)["affected_tests"], json!(expected));
    assert!(check_posts(&seen).is_empty());

    for args in [
        vec!["test", "--base", "release"],
        vec!["test", "--affected", "--base"],
        vec!["test", "--affected", "--base", "missing-ref"],
        vec!["test", "--affected", "--base", "missing-ref", "--files"],
    ] {
        let (code, out, err) = pdd(root, &sb, &origin, &args);
        assert_eq!(code, 2, "{args:?}\n{out}\n{err}");
        assert!(out.is_empty(), "{out}");
    }
    assert!(check_posts(&seen).is_empty());

    let (code, out, err) = pdd(
        root,
        &sb,
        &origin,
        &["test", "--affected", "--base", "release", "--json"],
    );
    assert_eq!(code, 0, "{out}\n{err}");
    assert_eq!(scenarios(&check_posts(&seen)), expected);
}

/// JS: affected-story-selection.vectors (dispatch membership), affected-checks.formal.
/// Paid `pdd test --affected` sends Checks only for tests whose prompt, Story or test
/// changed (every variant of that Story), and falls back to every test when nothing changed.
#[test]
fn affected_dispatches_every_variant_of_changed_stories_only() {
    let all = vec![
        "tests/A.json",
        "tests/A.recorded.json",
        "tests/B.json",
        "tests/C.json",
    ];
    let cases: Vec<(Option<&str>, Vec<&str>)> = vec![
        (
            Some("prompts/A.prompt.md"),
            vec!["tests/A.json", "tests/A.recorded.json"],
        ),
        (Some("user_stories/B.md"), vec!["tests/B.json"]),
        (Some("tests/C.json"), vec!["tests/C.json"]),
        (None, all.clone()),
    ];
    for (changed, expected) in cases {
        let repo = tempdir().unwrap();
        affected_project(repo.path());
        if let Some(path) = changed {
            let abs = repo.path().join(path);
            let mut text = fs::read_to_string(&abs).unwrap();
            if path.ends_with(".json") {
                text = text.replace("\"s1\"", "\"s1b\"");
            } else {
                text.push_str("\n- Keep the output on one line.\n");
            }
            fs::write(abs, text).unwrap();
        }
        let sb = sandbox();
        let (origin, seen) = fake_runtime(|_| ("passed".to_string(), runtime_checks(true)));
        let (code, out, err) = pdd(repo.path(), &sb, &origin, &["test", "--affected", "--json"]);
        assert_eq!(code, 0, "{changed:?}: stdout={out}\nstderr={err}");
        assert_eq!(
            scenarios(&check_posts(&seen)),
            expected,
            "{changed:?}: {err}"
        );
        let doc = parse_json(&out);
        assert_eq!(doc["check_selection"]["mode"], "affected", "{out}");
        let mut rows: Vec<String> = doc["rows"]
            .as_array()
            .unwrap()
            .iter()
            .map(|r| r["test"].as_str().unwrap().to_string())
            .collect();
        rows.sort();
        assert_eq!(rows, expected);
    }
}

/// JS: affected-story-selection.vectors `invalid-option-combinations` and
/// `public-help-completion-and-docs`. Bad `--affected` mixes exit 2 before any state write
/// or network call; help and bash completion publish the flag.
#[test]
fn affected_rejects_bad_option_mixes_before_state_or_network() {
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../test/affected-checks/affected-story-selection-cases.json");
    let cases: Value = serde_json::from_str(&fs::read_to_string(fixture).unwrap()).unwrap();
    let case = cases["cases"]
        .as_array()
        .unwrap()
        .iter()
        .find(|c| c["id"] == "invalid-option-combinations")
        .unwrap();
    assert_eq!(case["expected"]["exit_code"], 2);
    let repo = tempdir().unwrap();
    affected_project(repo.path());
    let form = cases["cases"]
        .as_array()
        .unwrap()
        .iter()
        .find(|c| c["id"] == "public-help-completion-and-docs")
        .unwrap()["given"]["new_form"]
        .as_str()
        .unwrap()
        .to_string();
    let sb = sandbox();
    let (code, help, _) = pdd(repo.path(), &sb, CLOSED, &["test", "--help", "--all"]);
    assert_eq!(code, 0);
    assert!(
        help.split_whitespace()
            .collect::<Vec<_>>()
            .join(" ")
            .contains(&form),
        "{help}"
    );
    let (code, completion, _) = pdd(repo.path(), &sb, CLOSED, &["completion", "bash"]);
    assert_eq!(code, 0);
    assert!(completion.contains("--affected"));
    let mut rejected = Vec::new();
    let mut accepted = Vec::new();
    for command in case["given"]["commands"].as_array().unwrap() {
        let args: Vec<&str> = command
            .as_array()
            .unwrap()
            .iter()
            .map(|a| a.as_str().unwrap())
            .collect();
        let sb = sandbox();
        let (origin, seen) = fake_runtime(|_| ("passed".to_string(), runtime_checks(true)));
        let (code, _, err) = pdd(repo.path(), &sb, &origin, &args);
        let clean = code == 2 && !sb.state.exists() && seen.lock().unwrap().is_empty();
        if clean {
            rejected.push(args.join(" "));
        } else {
            accepted.push(format!("{} -> {code} {}", args.join(" "), err.trim()));
        }
    }
    // Rust rejects these mixes. `--affected A` and `--affected --lf` still run (Rust gap).
    for expected in [
        "test --affected --read",
        "test --affected --retry saved",
        "test --affected --fill-hash",
        "test --affected --lint",
        "test --affected --explain-bindings",
        "test --affected --journeys",
        "test --affected --screen http://localhost/",
    ] {
        assert!(
            rejected.iter().any(|r| r == expected),
            "{expected} not rejected; accepted={accepted:?}"
        );
    }
}

const ECHO_APP: &str =
    "import sys\ndata = sys.stdin.read()\nsys.stdout.write(sys.argv[1] + data)\n";

/// A `--target code` project: plain prompt (no Runtime interface), command from `pdd.json`.
fn code_project(root: &Path, command: Option<&str>, change: impl Fn(&mut Value)) {
    init_git(root);
    write_file(root, "app.py", ECHO_APP);
    write_file(
        root,
        "prompts/app.prompt.md",
        "# app\n\nPrint the first argument, then stdin.\n",
    );
    write_file(
        root,
        "user_stories/demo.md",
        "# Demo\n\n## Acceptance criteria\n\n1. A result.\n",
    );
    if let Some(cmd) = command {
        let cfg = json!({"code": {"commands": {"prompts/app.prompt.md": cmd}}});
        write_file(root, "pdd.json", &cfg.to_string());
    }
    let mut doc = json!({
        "schema_version": "prompt-runtime.program-scenario.v1",
        "story_path": "user_stories/demo.md",
        "criteria": [{"id": "AC1", "text": "A result."}],
        "initial_world": {}, "simulation": {}, "context": [],
        "steps": [{
            "step_id": "one", "entry_path": "prompts/app.prompt.md", "operation": "main",
            "input": {"argv": ["hello"], "stdin": "\n"},
            "checks": [
                {"criterion_id": "AC1", "target": "result", "path": "/stdout", "op": "equals", "value": "hello\n"},
                {"criterion_id": "AC1", "target": "result", "path": "/exit_code", "op": "equals", "value": 0},
                {"criterion_id": "AC1", "target": "result", "path": "/stderr", "op": "equals", "value": ""}
            ]
        }]
    });
    change(&mut doc);
    write_file(root, "tests/demo.json", &doc.to_string());
    commit_all(root);
}

const CLOSED: &str = "http://127.0.0.1:1";

fn code_run(root: &Path, sb: &Sandbox, extra: &[&str]) -> (i32, Value, String) {
    let mut args = vec!["test", "--target", "code"];
    args.extend_from_slice(extra);
    args.push("--json");
    let (code, out, err) = pdd(root, sb, CLOSED, &args);
    (code, parse_json(&out), err)
}

/// JS: compiled-story-tests (#3641 plain prompts). A plain prompt takes its command from
/// `pdd.json`; a mismatch fails with expected vs actual; a missing command is not run (exit 5)
/// and names the `pdd.json` setting; a shell-like command is never launched.
#[test]
fn target_code_plain_prompt_runs_pdd_json_command() {
    let sb = sandbox();
    let ok = tempdir().unwrap();
    code_project(ok.path(), Some("python3 app.py"), |_| {});
    let (code, data, err) = code_run(ok.path(), &sb, &["demo"]);
    assert_eq!(code, 0, "{data}\n{err}");
    assert_eq!(data["stories"][0]["status"], "passed");
    assert_eq!(data["ai_calls"], 0);

    let bad = tempdir().unwrap();
    code_project(bad.path(), Some("python3 app.py"), |d| {
        d["steps"][0]["checks"][0]["value"] = json!("wrong");
    });
    let (code, data, _) = code_run(bad.path(), &sb, &["demo"]);
    assert_eq!(code, 1, "{data}");
    assert_eq!(data["stories"][0]["status"], "failed");
    let stdout_check = data["stories"][0]["steps"][0]["checks"]
        .as_array()
        .unwrap()
        .iter()
        .find(|c| c["path"] == "/stdout")
        .unwrap()
        .clone();
    assert_eq!(stdout_check["status"], "failed");
    assert_eq!(stdout_check["expected"], "wrong");
    assert_eq!(stdout_check["actual"], "hello\n");

    for missing in [None, Some("{not json")] {
        let root = tempdir().unwrap();
        code_project(root.path(), None, |_| {});
        if let Some(raw) = missing {
            write_file(root.path(), "pdd.json", raw);
            commit_all(root.path());
        }
        let (code, data, _) = code_run(root.path(), &sb, &["demo"]);
        assert_eq!(code, 5, "{missing:?}: {data}");
        let step = &data["stories"][0]["steps"][0];
        assert_eq!(step["status"], "not run");
        let reason = step["reason"].as_str().unwrap();
        assert!(
            reason.contains("no Runtime interface") && reason.contains("pdd.json"),
            "{reason}"
        );
    }

    let unsafe_root = tempdir().unwrap();
    code_project(
        unsafe_root.path(),
        Some("python3 app.py; touch BAD"),
        |_| {},
    );
    let (_, data, _) = code_run(unsafe_root.path(), &sb, &["demo"]);
    assert_eq!(data["stories"][0]["steps"][0]["status"], "not run");
    assert!(!unsafe_root.path().join("BAD").exists());
}

/// JS: compiled-story-tests. Expected-error steps never pass silently; a launch exception
/// leaves that step not run while later steps still run; an untested Story cannot pass.
#[test]
fn target_code_expected_error_launch_failure_and_untested_story() {
    let sb = sandbox();
    let root = tempdir().unwrap();
    code_project(root.path(), Some("python3 app.py"), |d| {
        d["steps"][0]["expected_error"] = json!("bad-input");
    });
    let (code, data, _) = code_run(root.path(), &sb, &["demo"]);
    assert_ne!(code, 0, "{data}");
    assert_eq!(data["stories"][0]["status"], "not run");

    let root = tempdir().unwrap();
    code_project(root.path(), Some("python3 app.py"), |d| {
        let mut later = d["steps"][0].clone();
        later["step_id"] = json!("later");
        d["steps"][0]["input"]["argv"] = json!(["bad\u{0}arg"]);
        d["steps"].as_array_mut().unwrap().push(later);
    });
    let (code, data, _) = code_run(root.path(), &sb, &["demo"]);
    assert_ne!(code, 0, "{data}");
    let steps = &data["stories"][0]["steps"];
    assert_eq!(steps[0]["status"], "not run");
    assert!(
        steps[0]["reason"]
            .as_str()
            .unwrap()
            .contains("Command did not complete"),
        "{steps}"
    );
    assert_eq!(steps[1]["status"], "passed");
    let saved: Value = serde_json::from_str(
        &fs::read_to_string(root.path().join(".pdd/code-test/latest.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(saved, data);

    let root = tempdir().unwrap();
    code_project(root.path(), Some("python3 app.py"), |_| {});
    write_file(
        root.path(),
        "user_stories/other.md",
        "# Other\n\n## Acceptance criteria\n\n1. Another result.\n",
    );
    commit_all(root.path());
    let (code, out, err) = pdd(
        root.path(),
        &sb,
        CLOSED,
        &["test", "--target", "code", "--json"],
    );
    assert_ne!(code, 0, "{out}\n{err}");
    assert!(
        (out.clone() + &err).to_lowercase().contains("other"),
        "{out}\n{err}"
    );
}

/// A passing run leaves committable records. Repeating it after committing the record stays
/// clean. A `.pdd/.gitignore` symlink is refused and its target is never written.
#[test]
fn target_code_reports_clean_and_refuses_gitignore_symlink() {
    let sb = sandbox();
    let root = tempdir().unwrap();
    code_project(root.path(), Some("python3 app.py"), |_| {});
    let (code, data, err) = code_run(root.path(), &sb, &["demo"]);
    assert_eq!(code, 0, "{err}");
    assert_eq!(data["dirty"], false);
    let record_path = root.path().join(".pdd/records/prompts/app.json");
    let first = fs::read(&record_path).unwrap();
    commit_all(root.path());
    let (code, data, err) = code_run(root.path(), &sb, &["demo"]);
    assert_eq!(code, 0, "{err}");
    assert_eq!(data["dirty"], false);
    assert_eq!(fs::read(&record_path).unwrap(), first);
    let (code, text, _) = pdd(
        root.path(),
        &sb,
        CLOSED,
        &["test", "--target", "code", "demo"],
    );
    assert_eq!(code, 0);
    assert!(
        text.lines().any(|l| l.starts_with("PASSED")
            && l.contains("user_stories/demo.md")
            && l.ends_with("clean")),
        "{text}"
    );

    let guard = root.path().join("OUTSIDE_IGNORE");
    fs::write(&guard, "keep\n").unwrap();
    fs::remove_file(root.path().join(".pdd/.gitignore")).unwrap();
    std::os::unix::fs::symlink(&guard, root.path().join(".pdd/.gitignore")).unwrap();
    let (code, _, err) = pdd(
        root.path(),
        &sb,
        CLOSED,
        &["test", "--target", "code", "demo"],
    );
    assert_eq!(code, 1);
    assert!(err.contains("symbolic link"), "{err}");
    assert_eq!(fs::read_to_string(&guard).unwrap(), "keep\n");
}

/// JS: target-both-3296 (3741 empty rows). When the interpreter side reports no rows and
/// exits with a code other than 0/1, `--target both` shows the code results and returns
/// that exit code.
#[test]
fn target_both_keeps_interpreter_exit_when_no_rows_come_back() {
    let sb = sandbox();
    let root = tempdir().unwrap();
    code_project(root.path(), Some("python3 app.py"), |_| {});
    let (code, out, err) = pdd(
        root.path(),
        &sb,
        CLOSED,
        &["test", "--target", "both", "demo"],
    );
    assert!(!matches!(code, 0 | 1), "{code}: {out}\n{err}");
    assert!(out.lines().any(|l| l.starts_with("Target both: ")), "{out}");
    assert!(
        out.contains("interpreter not run") && out.contains("ECONNREFUSED"),
        "{out}"
    );
    // And when the interpreter fails before emitting any rows (no gh auth), `--target both`
    // still preserves the interpreter exit code and prints the no-results notice.
    let no_auth_out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(["test", "--target", "both", "demo"])
        .current_dir(root.path())
        .env("HOME", &sb.home)
        .env("PDD_STATE_DIR", &sb.state)
        .env("PDD_RUNTIME_URL", CLOSED)
        .envs(mock_lint::HOSTED_TEST_ENV)
        .env_remove("GH_TOKEN")
        .env_remove("GITHUB_TOKEN")
        .env_remove("PDD_RUNTIME_TOKEN")
        .env("PATH", "/usr/bin:/bin")
        .output()
        .unwrap();
    let no_auth_code = no_auth_out.status.code().unwrap_or(1);
    let no_auth_stdout = String::from_utf8_lossy(&no_auth_out.stdout);
    assert!(
        !matches!(no_auth_code, 0 | 1),
        "{no_auth_code}: {no_auth_stdout}"
    );
    assert!(
        no_auth_stdout.contains(&format!("did not report results (exit {no_auth_code})")),
        "{no_auth_stdout}"
    );
}

const MARK_APP: &str = "import sys\nopen('EXECUTED', 'w').write('yes')\ndata = sys.stdin.read()\nsys.stdout.write(sys.argv[1] + data)\n";

/// A `--target code` project whose prompt embeds a Runtime interface (JS `project()`).
fn iface_project(root: &Path, iface_change: impl Fn(&mut Value), change: impl Fn(&mut Value)) {
    init_git(root);
    write_file(root, "app.py", MARK_APP);
    write_file(root, ".gitignore", "EXECUTED\n");
    let mut iface = json!({
        "status": "draft", "prose_sha256": "HASH",
        "entries": [{
            "operation": "main",
            "implementation": {"kind": "cli", "command": "python3 app.py"},
            "input_schema": {"type": "object", "properties": {"argv": {"type": "array", "items": {"type": "string"}}, "stdin": {"type": "string"}}, "required": ["argv"], "additionalProperties": false},
            "result_schema": {"type": "object", "properties": {"stdout": {"type": "string"}, "stderr": {"type": "string"}, "exit_code": {"type": "integer"}}, "required": ["stdout", "stderr", "exit_code"], "additionalProperties": false},
            "errors": ["bad-input"]
        }],
        "resources": [],
        "conventions": [{"path": "/entries/0/input_schema", "convention": "cli"}, {"path": "/entries/0/result_schema", "convention": "cli"}],
        "calls": [],
        "limits": {"max_steps": 4, "max_model_calls": 2}
    });
    iface_change(&mut iface);
    let prompt = format!(
        "# app\n\n<details><summary>Runtime interface</summary>\n\n```json\n{iface}\n```\n</details>\n"
    );
    let sha = pdd_core::prompt_meta::prose_sha256(&prompt);
    write_file(root, "prompts/app.prompt.md", &prompt.replace("HASH", &sha));
    write_file(
        root,
        "user_stories/demo.md",
        "# Demo\n\n## Acceptance criteria\n\n1. A result.\n",
    );
    let mut doc = json!({
        "schema_version": "prompt-runtime.program-scenario.v1",
        "story_path": "user_stories/demo.md",
        "criteria": [{"id": "AC1", "text": "A result."}],
        "initial_world": {}, "simulation": {}, "context": [],
        "steps": [{
            "step_id": "one", "entry_path": "prompts/app.prompt.md", "operation": "main",
            "input": {"argv": ["hello"], "stdin": "\n"},
            "checks": [
                {"criterion_id": "AC1", "target": "result", "path": "/stdout", "op": "equals", "value": "hello\n"},
                {"criterion_id": "AC1", "target": "result", "path": "/exit_code", "op": "equals", "value": 0},
                {"criterion_id": "AC1", "target": "result", "path": "/stderr", "op": "equals", "value": ""}
            ]
        }]
    });
    change(&mut doc);
    write_file(root, "tests/demo.json", &doc.to_string());
    commit_all(root);
}

type Edit = fn(&mut Value);

/// JS: compiled-story-tests (bounded unsupported bindings and checks, different Story or
/// partial coverage, stale interfaces, native-only, simulation overrides, malformed
/// containers). None of these can pass; the marked ones never launch the command.
#[test]
fn target_code_never_passes_unsupported_steps() {
    let sb = sandbox();
    let keep: Edit = |_| {};
    let cases: Vec<(&str, Edit, Edit, bool)> = vec![
        (
            "no implementation",
            |i| i["entries"][0]["implementation"] = Value::Null,
            keep,
            false,
        ),
        (
            "http kind",
            |i| {
                i["entries"][0]["implementation"] =
                    json!({"kind": "http", "command": "python3 app.py"})
            },
            keep,
            false,
        ),
        (
            "resources",
            |i| i["resources"] = json!([{"name": "db", "kind": "port"}]),
            keep,
            false,
        ),
        (
            "stale prose hash",
            |i| i["prose_sha256"] = json!("0".repeat(64)),
            keep,
            false,
        ),
        (
            "unknown status",
            |i| i["status"] = json!("unknown"),
            keep,
            false,
        ),
        (
            "native-only",
            |i| {
                i["kind"] = json!("native-only");
                i["reason"] = json!("The hardware port requires a physical device.");
            },
            keep,
            true,
        ),
        (
            "initial_world",
            keep,
            |d| d["initial_world"] = json!({"x": 1}),
            false,
        ),
        (
            "simulation",
            keep,
            |d| d["simulation"] = json!({"x": 1}),
            false,
        ),
        (
            "world check",
            keep,
            |d| d["steps"][0]["checks"][0]["target"] = json!("world"),
            false,
        ),
        (
            "other path",
            keep,
            |d| d["steps"][0]["checks"][0]["path"] = json!("/other"),
            false,
        ),
        (
            "unknown op",
            keep,
            |d| d["steps"][0]["checks"][0]["op"] = json!("matches"),
            false,
        ),
        (
            "no checks",
            keep,
            |d| d["steps"][0]["checks"] = json!([]),
            false,
        ),
        (
            "number argv",
            keep,
            |d| d["steps"][0]["input"]["argv"] = json!([3]),
            false,
        ),
        (
            "other Story",
            keep,
            |d| d["story_path"] = json!("user_stories/other.md"),
            false,
        ),
        (
            "unknown scoped criterion",
            keep,
            |d| d["criteria_scope"] = json!(["AC2"]),
            true,
        ),
        (
            "exemption without a reason",
            keep,
            |d| d["check_exemptions"] = json!([{"criterion_id": "AC1"}]),
            true,
        ),
        (
            "simulation override",
            keep,
            |d| d["steps"][0]["simulation_overrides"] = json!({"anything": {"action": "fixture"}}),
            true,
        ),
        (
            "world array",
            keep,
            |d| d["initial_world"] = json!([]),
            true,
        ),
    ];
    for (name, iface_change, change, never_launch) in cases {
        let root = tempdir().unwrap();
        iface_project(root.path(), iface_change, change);
        let (code, out, err) = pdd(
            root.path(),
            &sb,
            CLOSED,
            &["test", "--target", "code", "demo", "--json"],
        );
        assert_ne!(code, 0, "{name}: {out}\n{err}");
        if let Ok(data) = serde_json::from_str::<Value>(out.trim()) {
            assert_ne!(data["stories"][0]["status"], "passed", "{name}: {out}");
        }
        if never_launch {
            assert!(!root.path().join("EXECUTED").exists(), "{name} launched");
        }
    }
    let ok = tempdir().unwrap();
    iface_project(
        ok.path(),
        |_| {},
        |d| {
            d["steps"][0]["simulation_overrides"] = json!({});
            d["criteria_scope"] = json!(["AC1"]);
        },
    );
    let (code, out, err) = pdd(
        ok.path(),
        &sb,
        CLOSED,
        &["test", "--target", "code", "demo", "--json"],
    );
    assert_eq!(code, 0, "{out}\n{err}");
}

/// JS: compiled-story-tests (plain-text failure, report clean vs modified).
/// Text output names the scenario, step, criterion, path and expected vs actual; a
/// modified working tree is reported as dirty.
#[test]
fn target_code_text_failure_lines_and_dirty_source() {
    let sb = sandbox();
    let root = tempdir().unwrap();
    iface_project(
        root.path(),
        |_| {},
        |d| {
            d["steps"][0]["checks"][0]["value"] = json!("23.00\n");
        },
    );
    let (code, text, _) = pdd(
        root.path(),
        &sb,
        CLOSED,
        &["test", "--target", "code", "demo"],
    );
    assert_eq!(code, 1, "{text}");
    assert!(
        text.lines()
            .any(|l| l.starts_with("FAILED") && l.contains("user_stories/demo.md")),
        "{text}"
    );
    assert!(
        text.contains(
            "tests/demo.json · step one · AC1 /stdout: expected \"23.00\\n\", actual \"hello\\n\""
        ),
        "{text}"
    );

    let (_, data, _) = code_run(root.path(), &sb, &["demo"]);
    assert_eq!(data["dirty"], false);
    fs::write(root.path().join("app.py"), format!("{MARK_APP}\n")).unwrap();
    let (_, data, _) = code_run(root.path(), &sb, &["demo"]);
    assert_eq!(data["dirty"], true);
}

/// JS: compiled-story-tests (directory selections, nested invocation directory).
/// An untested Story inside a selected folder is listed once as not run; selectors that
/// leave the repository or name nothing exit 2.
#[test]
fn target_code_directory_selection_and_bounds() {
    let sb = sandbox();
    let root = tempdir().unwrap();
    code_project(root.path(), Some("python3 app.py"), |_| {});
    write_file(
        root.path(),
        "user_stories/scope/missing.md",
        "# Missing\n\n## Acceptance criteria\n\n1. Missing.\n",
    );
    commit_all(root.path());
    for (selectors, exit) in [
        (vec!["."], 1),
        (vec!["user_stories/"], 1),
        (vec!["user_stories/scope"], 5),
        (vec![".", "user_stories/", "demo"], 1),
    ] {
        let mut args = vec!["test", "--target", "code"];
        args.extend(selectors.iter().copied());
        args.push("--json");
        let (code, out, err) = pdd(root.path(), &sb, CLOSED, &args);
        assert_eq!(code, exit, "{selectors:?}: {err}");
        let data = parse_json(&out);
        let missing: Vec<&Value> = data["stories"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|s| s["story"] == "user_stories/scope/missing.md")
            .collect();
        assert_eq!(missing.len(), 1, "{selectors:?}: {out}");
        assert_eq!(missing[0]["status"], "not run");
    }
    let nested = root.path().join("user_stories");
    for (cwd, selector) in [
        (root.path(), "user_stories/scope/missing.md"),
        (nested.as_path(), "/"),
        (nested.as_path(), "../../"),
        (nested.as_path(), "tests/demo.json"),
    ] {
        let (code, out, _) = pdd(
            cwd,
            &sb,
            CLOSED,
            &["test", "--target", "code", selector, "--json"],
        );
        assert_eq!(code, 2, "{selector}: {out}");
    }
}

// ---- blind build and live-local (JS blind-build, live-local-host) ----

fn bb_write(root: &Path, rel: &str, content: &str) {
    let abs = root.join(rel);
    if let Some(parent) = abs.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(abs, content).unwrap();
}

fn bb_git(dir: &Path, args: &[&str]) {
    let st = Command::new("git")
        .args(args)
        .current_dir(dir)
        .status()
        .unwrap();
    assert!(st.success(), "git {args:?}");
}

fn bb_commit(dir: &Path) {
    bb_git(dir, &["add", "-A"]);
    bb_git(
        dir,
        &[
            "-c",
            "user.email=t@example.com",
            "-c",
            "user.name=t",
            "commit",
            "-qm",
            "fixture",
        ],
    );
}

/// No HTTP may reach the runtime: a listener nobody accepts on; a queued connection means a network call.
struct BbNoNetwork {
    listener: TcpListener,
    origin: String,
}

impl BbNoNetwork {
    fn new() -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        listener.set_nonblocking(true).unwrap();
        let origin = format!("http://{}", listener.local_addr().unwrap());
        Self { listener, origin }
    }

    fn assert_untouched(&self, label: &str) {
        assert!(
            self.listener.accept().is_err(),
            "{label}: the runtime was contacted"
        );
    }
}

/// A one-entry CLI Story (plain prompt + pdd.json command) and a fake agent configured in HOME.
struct BbProject {
    _tmp: TempDir,
    repo: PathBuf,
    home: PathBuf,
    tmpdir: PathBuf,
    calls: PathBuf,
    mode: PathBuf,
}

fn bb_project() -> BbProject {
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let home = tmp.path().join("home");
    let tmpdir = tmp.path().join("tmp");
    let agent_dir = tmp.path().join("agent");
    for d in [&repo, &home, &tmpdir, &agent_dir] {
        fs::create_dir_all(d).unwrap();
    }
    bb_git(&repo, &["init", "-q"]);
    bb_write(
        &repo,
        "prompts/shout.prompt.md",
        "# Shout\n\nPrint the word in capitals.\n",
    );
    bb_write(
        &repo,
        "user_stories/shout.md",
        "# Shout\n\n## Acceptance criteria\n\n1. A word comes back in capitals.\n",
    );
    bb_write(
        &repo,
        "tests/shout.json",
        r#"{"schema_version":"prompt-runtime.program-scenario.v1","story_path":"user_stories/shout.md",
"criteria":[{"id":"AC1","text":"A word comes back in capitals."}],"initial_world":{},"simulation":{},"context":[],
"steps":[{"step_id":"one","entry_path":"prompts/shout.prompt.md","operation":"main","input":{"argv":["hi"]},
"checks":[{"criterion_id":"AC1","target":"result","path":"/stdout","op":"equals","value":"HI\n"},
{"criterion_id":"AC1","target":"result","path":"/exit_code","op":"equals","value":0}]}]}"#,
    );
    bb_write(
        &repo,
        "pdd.json",
        r#"{"code":{"targets":{"prompts/shout.prompt.md":{"kind":"cli","command":["sh","app.sh"]}}}}"#,
    );
    bb_commit(&repo);

    let calls = agent_dir.join("calls");
    let mode = agent_dir.join("mode");
    fs::write(&mode, "fail").unwrap();
    let script = agent_dir.join("agent.sh");
    fs::write(
        &script,
        format!(
            "#!/bin/sh\ncat >/dev/null\npwd >> '{calls}'\nmode=$(cat '{mode}')\n\
             if [ \"$mode\" = fail ]; then echo '{{\"status\":\"working\",\"done\":[],\"doing\":\"x\",\"stuck_on\":null}}' > pdd-progress.json; exit 1; fi\n\
             exit 0\n",
            calls = calls.display(),
            mode = mode.display()
        ),
    )
    .unwrap();
    fs::set_permissions(&script, fs::Permissions::from_mode(0o755)).unwrap();
    bb_write(
        &home,
        ".config/pdd/agents.json",
        &serde_json::json!({"agents": [{"name": "fake", "command": ["sh", script.to_string_lossy()]}]})
            .to_string(),
    );
    BbProject {
        _tmp: tmp,
        repo,
        home,
        tmpdir,
        calls,
        mode,
    }
}

impl BbProject {
    fn run(&self, args: &[&str], runtime: &str) -> (i32, String, String) {
        let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
            .args(args)
            .current_dir(&self.repo)
            .env("HOME", &self.home)
            .env("TMPDIR", &self.tmpdir)
            .env("PDD_STATE_DIR", self.home.join("state"))
            .env("PDD_RUNTIME_URL", runtime)
            .envs(mock_lint::HOSTED_TEST_ENV)
            .env_remove("GH_TOKEN")
            .env_remove("GITHUB_TOKEN")
            .output()
            .unwrap();
        (
            out.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    }

    fn agent_calls(&self) -> usize {
        fs::read_to_string(&self.calls)
            .map(|s| s.lines().count())
            .unwrap_or(0)
    }
}

#[test]
fn blind_build_refuses_bad_agents_options_and_resume_ids_before_any_agent_runs() {
    let p = bb_project();
    let net = BbNoNetwork::new();
    // Planted repo state must never be reached through `--resume ..`.
    bb_write(&p.repo, ".pdd/state.json", r#"{"rogue":true}"#);
    for (id, content) in [
        ("badjson", "{not json"),
        ("incomplete", r#"{"rogue":true}"#),
    ] {
        bb_write(
            &p.repo,
            &format!(".pdd/blind-build/{id}/state.json"),
            content,
        );
    }
    // (args, words that must appear in stderr)
    let cases: &[(&[&str], &str)] = &[
        (
            &["--blind-build", "--agent", "nobody", "shout"],
            "Unknown agent: nobody",
        ),
        // Option values arrive as text: `--builds 2` reaches the agent check.
        (
            &[
                "--blind-build",
                "--builds",
                "2",
                "--timeout",
                "5",
                "--agent",
                "no-such-agent",
                "shout",
            ],
            "Unknown agent: no-such-agent",
        ),
        (
            &[
                "--blind-build",
                "--target",
                "code",
                "--agent",
                "no-such-agent",
                "shout",
            ],
            "Unknown agent: no-such-agent",
        ),
        (&["--blind-build", "--lf"], "accepts only"),
        (
            &["--blind-build", "--target", "both", "shout"],
            "--target code",
        ),
        // Exit 2 and silence are what matter; the parser rejects the value before the blind build does.
        (
            &["--blind-build", "--target", "interpreter", "shout"],
            "pdd",
        ),
        (
            &["--blind-build", "--resume", "x", "shout"],
            "takes no Stories",
        ),
        (&["--lint", "--blind-build"], "--lint"),
        (
            &[
                "--live-local",
                "--command-manifest",
                "manifest.json",
                "--blind-build",
            ],
            "--live-local",
        ),
        (
            &["--blind-build", "--resume", "missing"],
            "Unknown blind build run: missing",
        ),
        (
            &["--blind-build", "--resume", "."],
            "Unknown blind build run: .",
        ),
        (
            &["--blind-build", "--resume", "badjson"],
            "state is invalid",
        ),
        (
            &["--blind-build", "--resume", "incomplete"],
            "state is invalid",
        ),
        (&["--builds", "2", "shout"], "--blind-build"),
        (&["--agent", "codex", "shout"], "--blind-build"),
        (&["--resume", "abc"], "--blind-build"),
        (&["--target", "code", "--builds", "2"], "--blind-build"),
    ];
    for (args, words) in cases {
        let mut argv = vec!["test"];
        argv.extend_from_slice(args);
        let (code, stdout, stderr) = p.run(&argv, &net.origin);
        assert_eq!(code, 2, "{argv:?}: {stdout}{stderr}");
        assert!(stdout.is_empty(), "{argv:?} printed: {stdout}");
        assert!(stderr.contains(words), "{argv:?}: {stderr}");
        assert!(!stderr.contains("--builds must be"), "{argv:?}: {stderr}");
        assert!(!stderr.contains("Check plan:"), "{argv:?}: {stderr}");
    }
    // `--resume ..` stays inside .pdd/blind-build: exit 2, never a run.
    let (code, _, stderr) = p.run(&["test", "--blind-build", "--resume", ".."], &net.origin);
    assert_eq!(code, 2, "{stderr}");
    assert!(!stderr.contains("internal error"), "{stderr}");
    assert_eq!(p.agent_calls(), 0, "no agent may run on a refused command");
    net.assert_untouched("blind build refusals");
}

#[test]
fn blind_build_needs_a_cli_entry_and_resume_refuses_changed_prompts() {
    let p = bb_project();
    let net = BbNoNetwork::new();
    // An unfinished build leaves a resumable run.
    let (code, stdout, stderr) = p.run(
        &[
            "test",
            "--blind-build",
            "--agent",
            "fake",
            "--json",
            "shout",
        ],
        &net.origin,
    );
    assert_eq!(code, 1, "{stdout}{stderr}");
    assert_eq!(p.agent_calls(), 1);
    let report: serde_json::Value = serde_json::from_str(stdout.trim()).unwrap();
    assert_eq!(report["builds"][0]["finished"], false);
    let id = report["id"].as_str().unwrap().to_string();
    assert!(p
        .repo
        .join(format!(".pdd/blind-build/{id}/state.json"))
        .is_file());

    // The prompts change: resume refuses and runs no agent.
    fs::write(p.mode.as_path(), "ok").unwrap();
    bb_write(
        &p.repo,
        "prompts/shout.prompt.md",
        "# Shout\n\nPrint the word in capitals, twice.\n",
    );
    let (code, _, stderr) = p.run(&["test", "--blind-build", "--resume", &id], &net.origin);
    assert_eq!(code, 2, "{stderr}");
    assert!(stderr.contains("prompts changed"), "{stderr}");
    assert_eq!(p.agent_calls(), 1);

    // Without a command for the entry there is nothing to build.
    fs::remove_file(p.repo.join("pdd.json")).unwrap();
    let (code, _, stderr) = p.run(
        &["test", "--blind-build", "--agent", "fake", "shout"],
        &net.origin,
    );
    assert_eq!(code, 2, "{stderr}");
    assert_eq!(p.agent_calls(), 1, "no agent runs without a CLI entry");
    net.assert_untouched("blind build");
}

/// The calc Story project with an approved Runtime interface (the shape the Rust tests use).
fn ll_calc_repo(root: &Path) {
    bb_git(root, &["init", "-q"]);
    bb_write(
        root,
        "prompts/calc.prompt.md",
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
      "input_schema": {"type": "object", "properties": {"a": {"type": "integer"}, "b": {"type": "integer"}}, "required": ["a", "b"]},
      "result_schema": {"type": "object", "properties": {"sum": {"type": "integer"}}}
    }
  ],
  "conventions": [],
  "resources": [],
  "calls": []
}
```
</details>
"#,
    );
    bb_write(
        root,
        "user_stories/calc.md",
        "# Calc\n\nAs a user, I want to add.\n\n## Acceptance criteria\n\n1. Adding 2 and 3 returns 5.\n",
    );
    bb_write(
        root,
        "tests/calc.json",
        r#"{"story_path":"user_stories/calc.md","entry_path":"prompts/calc.prompt.md",
"steps":[{"step_id":"s1","operation":"add","input":{"a":2,"b":3},"checks":[["AC1","result","/sum","=",5]]}]}"#,
    );
    bb_commit(root);
}

// ---- direct runs, product, read isolation, version (JS direct-prompt-run and others) ----

#[derive(Clone, Debug)]
struct PdReq {
    method: String,
    path: String,
    bearer: Option<String>,
    body: String,
}

struct PdServer {
    origin: String,
    log: Arc<Mutex<Vec<PdReq>>>,
    stop: Arc<AtomicBool>,
}

impl Drop for PdServer {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
    }
}

impl PdServer {
    fn reqs(&self) -> Vec<PdReq> {
        self.log.lock().unwrap().clone()
    }
    fn count(&self, method: &str, path: &str) -> usize {
        self.reqs()
            .iter()
            .filter(|r| r.method == method && r.path == path)
            .count()
    }
}

fn pd_read(stream: &mut TcpStream) -> Option<PdReq> {
    let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
    let mut buf = Vec::new();
    let mut tmp = [0u8; 8192];
    let end = loop {
        let n = stream.read(&mut tmp).ok()?;
        if n == 0 {
            return None;
        }
        buf.extend_from_slice(&tmp[..n]);
        if let Some(p) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
            break p + 4;
        }
    };
    let head = String::from_utf8_lossy(&buf[..end]).to_string();
    let mut lines = head.split("\r\n");
    let first: Vec<String> = lines.next()?.split_whitespace().map(String::from).collect();
    let mut cl = 0usize;
    let mut bearer = None;
    for l in lines {
        if let Some((k, v)) = l.split_once(':') {
            if k.trim().eq_ignore_ascii_case("content-length") {
                cl = v.trim().parse().unwrap_or(0);
            }
            if k.trim().eq_ignore_ascii_case("authorization") {
                bearer = v.trim().strip_prefix("Bearer ").map(String::from);
            }
        }
    }
    let mut body = buf[end..].to_vec();
    while body.len() < cl {
        let n = stream.read(&mut tmp).ok()?;
        if n == 0 {
            break;
        }
        body.extend_from_slice(&tmp[..n]);
    }
    Some(PdReq {
        method: first.first()?.clone(),
        path: first.get(1)?.clone(),
        bearer,
        body: String::from_utf8_lossy(&body).into_owned(),
    })
}

/// Loopback fake runtime. The handler returns (status, body); a body starting with
/// `LOCATION ` becomes a redirect header instead.
fn pd_server<F>(h: F) -> PdServer
where
    F: Fn(&PdReq) -> (u16, String) + Send + Sync + 'static,
{
    let l = TcpListener::bind("127.0.0.1:0").unwrap();
    let origin = format!("http://{}", l.local_addr().unwrap());
    l.set_nonblocking(true).unwrap();
    let log = Arc::new(Mutex::new(Vec::new()));
    let stop = Arc::new(AtomicBool::new(false));
    let (lg, st, h) = (log.clone(), stop.clone(), Arc::new(h));
    thread::spawn(move || {
        while !st.load(Ordering::Relaxed) {
            match l.accept() {
                Ok((mut s, _)) => {
                    let _ = s.set_nonblocking(false);
                    let (lg, h) = (lg.clone(), h.clone());
                    thread::spawn(move || {
                        if let Some(r) = pd_read(&mut s) {
                            lg.lock().unwrap().push(r.clone());
                            let (code, b) = h(&r);
                            let resp = match b.strip_prefix("LOCATION ") {
                                Some(loc) => format!(
                                    "HTTP/1.1 {code} X\r\nLocation: {loc}/v1/version\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
                                ),
                                None => format!(
                                    "HTTP/1.1 {code} X\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{b}",
                                    b.len()
                                ),
                            };
                            let _ = s.write_all(resp.as_bytes());
                        }
                    });
                }
                Err(_) => thread::sleep(Duration::from_millis(5)),
            }
        }
    });
    PdServer { origin, log, stop }
}

fn pd_git(dir: &Path, args: &[&str]) {
    assert!(Command::new("git")
        .args(args)
        .current_dir(dir)
        .status()
        .unwrap()
        .success());
}

fn pd_repo(files: &[(&str, &str)]) -> tempfile::TempDir {
    let d = tempdir().unwrap();
    pd_git(d.path(), &["init", "-q"]);
    for (p, c) in files {
        let a = d.path().join(p);
        fs::create_dir_all(a.parent().unwrap()).unwrap();
        fs::write(a, c).unwrap();
    }
    pd_git(d.path(), &["add", "-A"]);
    pd_git(
        d.path(),
        &[
            "-c",
            "user.email=t@example.invalid",
            "-c",
            "user.name=t",
            "commit",
            "-qm",
            "init",
            "--allow-empty",
        ],
    );
    d
}

/// Fake `gh` on PATH: `auth token` prints a test token, `api user` prints the login.
fn pd_gh(login: &str, token: &str) -> tempfile::TempDir {
    let d = tempdir().unwrap();
    let gh = d.path().join("gh");
    fs::write(
        &gh,
        format!("#!/bin/sh\nif [ \"$1\" = auth ]; then echo {token}; exit 0; fi\nif [ \"$1\" = api ]; then echo '{login} 1001'; exit 0; fi\nexit 0\n"),
    )
    .unwrap();
    fs::set_permissions(&gh, fs::Permissions::from_mode(0o755)).unwrap();
    d
}

struct PdOut {
    code: i32,
    out: String,
    err: String,
}

fn pd_run(cwd: &Path, args: &[&str], home: &Path, state: &Path, gh: &Path, origin: &str) -> PdOut {
    let sys_path = std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_string());
    let o = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(args)
        .current_dir(cwd)
        .env("HOME", home)
        .env("PDD_STATE_DIR", state)
        .env("PDD_RUNTIME_URL", origin)
        .envs(mock_lint::HOSTED_TEST_ENV)
        .env("PDD_NO_OPEN", "1")
        .env("PATH", format!("{}:{sys_path}", gh.display()))
        .env_remove("GH_TOKEN")
        .env_remove("GITHUB_TOKEN")
        .stdin(Stdio::null())
        .output()
        .unwrap();
    PdOut {
        code: o.status.code().unwrap_or(-1),
        out: String::from_utf8_lossy(&o.stdout).into(),
        err: String::from_utf8_lossy(&o.stderr).into(),
    }
}

fn pd_multipart_json(body: &str) -> Value {
    let Some(i) = body.find("name=\"request\"") else {
        return serde_json::from_str(body).unwrap_or(Value::Null);
    };
    let rest = &body[i..];
    let Some(s) = rest.find("\r\n\r\n") else {
        return Value::Null;
    };
    let rest = &rest[s + 4..];
    let e = rest.find("\r\n--").unwrap_or(rest.len());
    serde_json::from_str(rest[..e].trim()).unwrap_or(Value::Null)
}

const PD_UI: &str = "# Counter\n\n## Operations and ports\n\n- `sync render({ state }) -> { state, html }`\n- `sync handle_event({ state, event }) -> { state, html }`\n";
const PD_MATH: &str = "# Math\n\n## Operations and ports\n\n- `sync add({ a, b }) -> { sum }`\n";
const PD_TOOL: &str = "# Tool\n\nCLI tool.\n\n<details><summary>Runtime interface</summary>\n\n```json\n{\"schema_version\":\"prompt-runtime.interface.v1\",\"status\":\"draft\",\"entries\":[{\"operation\":\"main\",\"input_schema\":{\"type\":\"object\",\"properties\":{\"argv\":{\"type\":\"array\",\"items\":{\"type\":\"string\"}}},\"required\":[\"argv\"]},\"result_schema\":{\"type\":\"object\",\"properties\":{\"stdout\":{\"type\":\"string\"},\"stderr\":{\"type\":\"string\"},\"exit_code\":{\"type\":\"integer\"}}}}],\"conventions\":[{\"path\":\"/entries/0/input_schema\",\"convention\":\"cli\"},{\"path\":\"/entries/0/result_schema\",\"convention\":\"cli\"}],\"resources\":[],\"calls\":[]}\n```\n</details>\n";
const PD_TRY_ID: &str = "44444444-4444-4444-8444-444444444444";

fn pd_story(t: &str) -> String {
    format!("# {t}\n\nAs a user, I want {t}, so that it works.\n\n## Acceptance criteria\n\n1. It works.\n")
}

fn pd_test_doc(entry: &str, story: &str, op: &str) -> Value {
    json!({
        "story_path": format!("user_stories/{story}.md"),
        "entry_path": entry,
        "steps": [{ "step_id": "s1", "operation": op, "input": {}, "checks": [["AC1", "result", "/x", "=", 0]] }]
    })
}

/// Try/product fake runtime: `features` is what `/v1/version` advertises.
fn pd_try_server(features: &'static [&'static str]) -> PdServer {
    pd_server(move |r: &PdReq| {
        if r.path == "/v1/capacity" {
            return (200, json!({"ok": true}).to_string());
        }
        if r.path == "/v1/version" {
            return (200, json!({ "features": features }).to_string());
        }
        if r.method == "POST" && r.path == "/v1/try" {
            return (
                200,
                json!({"state": "completed", "result": {"id": PD_TRY_ID, "url": "https://try.example.invalid/1"}}).to_string(),
            );
        }
        if r.method == "POST" && r.path.ends_with("/reopen") {
            return (
                200,
                json!({"state": "completed", "result": {"url": "https://try.example.invalid/1"}})
                    .to_string(),
            );
        }
        (200, json!({"ok": true}).to_string())
    })
}

fn pd_try_tabs(srv: &PdServer) -> Vec<String> {
    srv.reqs()
        .iter()
        .filter(|r| r.method == "POST" && r.path == "/v1/try")
        .map(|r| {
            pd_multipart_json(&r.body)["tab"]
                .as_str()
                .unwrap_or("")
                .to_string()
        })
        .collect()
}

fn pd_calc_repo(second_story: bool) -> tempfile::TempDir {
    let t1 = json!({"schema_version": "prompt-runtime.program-scenario.v1", "story_path": "user_stories/calc.md", "steps": [
        {"step_id": "s1", "entry_path": "prompts/calc.prompt.md", "operation": "main", "input": {"argv": ["2", "3"]},
         "checks": [{"criterion_id": "AC1", "target": "result", "path": "/stdout", "op": "equals", "value": "5\n"}]},
        {"step_id": "s2", "entry_path": "prompts/calc.prompt.md", "operation": "main", "input": {"argv": ["1", "1"]},
         "checks": [{"criterion_id": "AC1", "target": "result", "path": "/stdout", "op": "equals", "value": "2\n"}]}]})
    .to_string();
    let t2 = t1.replace("user_stories/calc.md", "user_stories/calc2.md");
    let mut files: Vec<(&str, &str)> = vec![
        ("prompts/calc.prompt.md", "# Calculator\n\n## Rules\n- Always add the two numbers exactly.\n- Reject negative inputs with an error.\n"),
        ("user_stories/calc.md", "# Calculator\n\n## Acceptance criteria\n- AC1: Adding 2 and 3 prints 5.\n"),
        ("tests/calc.json", &t1),
    ];
    if second_story {
        files.push((
            "user_stories/calc2.md",
            "# Calculator two\n\n## Acceptance criteria\n- AC1: Adding 2 and 3 prints 5.\n",
        ));
        files.push(("tests/calc2.json", &t2));
    }
    pd_repo(&files)
}

/// Check fake runtime. `legacy`: the old fail-only server cites clauses only on the failed step.
/// `fail_calc2`: while set, the calc2 Story fails.
fn pd_check_server(legacy: bool, fail_calc2: Arc<AtomicBool>) -> PdServer {
    pd_server(move |r: &PdReq| {
        if r.path == "/v1/capacity" {
            return (
                200,
                json!({"ok": true, "features": ["clause-citations-v1"]}).to_string(),
            );
        }
        let doc = pd_multipart_json(&r.body);
        let rid = doc["requestId"]
            .as_str()
            .unwrap_or("12345678-1234-4123-8123-123456789abc")
            .to_string();
        if r.path == "/v1/lint" {
            return (
                200,
                mock_lint::passing_lint_job_from_body(&rid, r.body.as_bytes()).to_string(),
            );
        }
        if r.path != "/v1/check" {
            return (404, "{}".to_string());
        }
        let first_clause = doc["clause_table"][0]["id"].clone();
        let failed = legacy
            || (fail_calc2.load(Ordering::SeqCst)
                && doc["scenario"]
                    .as_str()
                    .is_some_and(|s| s.contains("calc2")));
        let pass = json!({"step_id": "s1", "criterion_id": "AC1", "passed": true, "target": "result", "path": "/stdout", "op": "equals", "expected": "5\n", "actual": "5\n"});
        let second = json!({"step_id": "s2", "criterion_id": "AC1", "passed": !failed, "target": "result", "path": "/stdout", "op": "equals", "expected": "2\n", "actual": if failed { "3\n" } else { "2\n" }});
        let steps = if legacy {
            json!([{"step_id": "s1", "checks": [pass]}, {"step_id": "s2", "clauses": [first_clause], "checks": [second]}])
        } else {
            json!([{"step_id": "s1", "clauses": [first_clause], "checks": [pass]}, {"step_id": "s2", "clauses": [], "checks": [second]}])
        };
        (200, json!({"id": rid, "requestId": rid, "command": "check", "state": if failed { "failed" } else { "passed" },
            "result": {"passed": !failed, "checks": [pass, second], "report": {"samples": [{"sample": 1, "steps": steps}]}},
            "usage": {"calls": 1, "accounting_complete": true}}).to_string())
    })
}

#[test]
fn target_code_grades_authored_companion_checks_and_requires_suite_coverage() {
    let sb = sandbox();
    let root = tempdir().unwrap();
    iface_project(root.path(), |_| {}, |_| {});
    let original = root.path().join("tests/demo.json");
    let mut first: Value = serde_json::from_slice(&fs::read(&original).unwrap()).unwrap();
    fs::remove_file(original).unwrap();
    write_file(
        root.path(),
        "user_stories/checkout.md",
        "# Checkout\n\n## Acceptance criteria\n\n1. Prints the receipt.\n2. Exits successfully.\n",
    );
    fs::remove_file(root.path().join("user_stories/demo.md")).unwrap();
    first["story_path"] = json!("user_stories/checkout.md");
    first["criteria"] = json!([
        {"id": "receipt", "text": "Prints the receipt."},
        {"id": "status", "text": "Exits successfully."}
    ]);
    first["criteria_scope"] = json!(["receipt"]);
    first["steps"][0]["checks"] = json!([
        {"criterion_id": "receipt", "target": "result", "path": "/stdout", "op": "equals", "value": "hello\n"}
    ]);
    let mut second = first.clone();
    second["criteria_scope"] = json!(["status"]);
    second["steps"][0]["checks"] = json!([
        {"criterion_id": "status", "target": "result", "path": "/exit_code", "op": "equals", "value": 0}
    ]);
    let first_path = "tests/checkout.part1.json";
    let second_path = "tests/checkout.part2.json";
    write_file(root.path(), first_path, &first.to_string());
    write_file(root.path(), second_path, &second.to_string());

    for target in ["checkout", first_path] {
        let (code, out, err) = pdd(
            root.path(),
            &sb,
            CLOSED,
            &["test", "--target", "code", target, "--json"],
        );
        assert_eq!(code, 0, "{target}: {out}\n{err}");
    }

    second["steps"][0]["checks"][0]["value"] = json!(1);
    write_file(root.path(), second_path, &second.to_string());
    let (code, out, err) = pdd(
        root.path(),
        &sb,
        CLOSED,
        &["test", "--target", "code", "checkout"],
    );
    assert_eq!(code, 1, "{out}\n{err}");
    assert!(out.contains("expected 1, actual 0"), "{out}");

    fs::remove_file(root.path().join(second_path)).unwrap();
    let (code, out, err) = pdd(
        root.path(),
        &sb,
        CLOSED,
        &["test", "--target", "code", "checkout"],
    );
    assert_eq!(code, 5, "{out}\n{err}");
    assert!(out.contains("uncovered criteria: AC2"), "{out}");
}

#[test]
fn scenario_only_is_a_boolean_option_for_hosted_tests_and_remote_lint() {
    use pdd_cli::dispatch::{build_lint_remote_check_options, build_test_check_options};
    use pdd_cli::OptionValue;

    let project = tempdir().unwrap();
    let root = project.path();
    let sb = sandbox();
    let cases = [
        (
            &[
                "test",
                "tests/demo.json",
                "--scenario-only",
                "--no-jit",
                "--fresh",
            ][..],
            false,
        ),
        (
            &["lint", "--remote", "tests/demo.json", "--scenario-only"][..],
            true,
        ),
    ];
    for (args, lint) in cases {
        let argv = args
            .iter()
            .map(|arg| (*arg).to_string())
            .collect::<Vec<_>>();
        let plan = parse_argv(&argv, |_| None).unwrap();
        assert_eq!(
            plan.options.get("--scenario-only"),
            Some(&OptionValue::Flag)
        );
        let options = if lint {
            build_lint_remote_check_options(&plan)
        } else {
            build_test_check_options(&plan)
        };
        assert!(options.scenario_only);
        assert_eq!(options.remote, lint);

        for extra in [&["--help"][..], &["--help", "--all"]] {
            let help = [args, extra].concat();
            let (code, out, err) = pdd(root, &sb, CLOSED, &help);
            assert_eq!(code, 0, "{err}");
            assert!(out.contains("--scenario-only"), "{out}");
        }
    }
}

#[test]
fn scenario_only_rejects_invalid_invocations_before_runtime_dispatch() {
    let project = tempdir().unwrap();
    let root = project.path();
    fs::create_dir(root.join("tests")).unwrap();
    let sb = sandbox();
    let (origin, seen) = fake_runtime(|_| panic!("invalid invocation reached the runtime"));
    let cases = [
        (
            &["test", "demo", "--scenario-only=foo"][..],
            "does not take a value",
        ),
        (
            &["test", "demo", "--scenario-only="],
            "does not take a value",
        ),
        (
            &["lint", "demo", "--scenario-only"],
            "requires pdd lint --remote",
        ),
        (
            &["lint", "--scenario-only", "--ai"],
            "requires pdd lint --remote",
        ),
        (&["test", "--scenario-only"], "requires explicit"),
        (
            &["lint", "--remote", "--scenario-only"],
            "requires explicit",
        ),
        (&["test", "--scenario-only", "tests"], "Directory operands"),
        (&["test", "--scenario-only", " . "], "Directory operands"),
        (&["test", "--scenario-only", " .. "], "Directory operands"),
        (&["test", "--scenario-only", "path/ "], "Directory operands"),
        (
            &["test", "--scenario-only", "path\\ "],
            "Directory operands",
        ),
        (&["test", "--scenario-only", " "], "Directory operands"),
        (
            &["test", "--scenario-only", "--read", "BATCH"],
            "combined with --read",
        ),
        (
            &["test", "--scenario-only", "--retry-unresolved"],
            "combined with --retry-unresolved",
        ),
        (
            &["test", "--scenario-only", "--offline"],
            "combined with --offline",
        ),
        (
            &["test", "--scenario-only", "--step=add"],
            "combined with --step",
        ),
        (
            &["test", "--scenario-only", "--target=code"],
            "combined with --target",
        ),
        (
            &["lint", "--remote", "--scenario-only", "--ai"],
            "combined with --ai",
        ),
        (
            &["lint", "--remote", "--scenario-only", "--fix"],
            "combined with --fix",
        ),
    ];
    for (args, message) in cases {
        let (code, out, err) = pdd(root, &sb, &origin, args);
        assert_eq!(code, 2, "{args:?}: {out}\n{err}");
        assert!(err.contains(message), "{args:?}: {err}");
    }
    assert!(seen.lock().unwrap().is_empty());
}
